import IxCC.Own.Plain.Proof.Owned.DeepSimulation
import IxCC.Own.Plain.Proof.Owned.DeepUniq

/-! # Dynamic Runtime Soundness of Semantic `@[no_rc]` (`NoRcEval`)

Operational execution bridge for `checkSemanticNoRc` (O2): proves that whenever a program passes
`checkSemanticNoRc F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap nc = true`, every
non-stuck dynamic execution of `Own.Plain.evalCall` starting at any exported `@[no_rc]` function
`f ∈ noRcFuns`:
1. Executes **zero** `.inc` actions and **zero** `.ensureUnique` dynamic clones;
2. Executes every `.dec x` via `PureFreeDrop` (`H.cell? l = some (.live 1 .dyn b)` transitioning
   directly to `.dead` for every reachable cell, or immediate `ImmVal`, with **zero** shared
   `rc ≥ 2 → rc - 1` decrements);
3. Executes every `.dropSlot s` via `PureFreeDrop` on a statically-unique `rc = 1` shell cell;
4. Executes every `.reset` and `.reuse` with `uniq = true` (static-unique fast path, zero `rc == 1`
   or `slot == 0` checks), and every `.reset` releases its dead fields strictly via `PureFreeDrop`
   (zero shared `rc ≥ 2 → rc - 1` decrements on dropped fields);
5. Executes every array operation under dynamic `DeepUniqVal` / `ImmVal` guarantees (`NoRcArrOp`),
   staying strictly within `noRcFuns` across all direct and tail calls. -/

set_option autoImplicit false

namespace IxCC.Own.Plain
open IxCC.Fir (Arg Var)
open IxCC.Own.Rc (Balance HeapOk refsIn dynCount edgeCount holdRoots balance_hold)

/-! ## Dynamic `@[no_rc]` execution trace predicate over `Own.Plain.eval` / `evalCall` -/

/-- Dynamic runtime property of an array operation under `@[no_rc]`:
* `.empty`, `.size`, `.get` perform zero RC mutations;
* `.replicate [_, fill]` replicates an immediate (`ImmVal`, zero `inc`);
* `.set`, `.push`, `.pop` operate on a deeply-unique array (`rc = 1`, zero copy-on-write,
  every reachable element has `rc = 1` so replaced/popped element drops are `PureFreeDrop`). -/
def NoRcArrOp {nc : Bool} (H : Heap nc) (ρo : Own.Env)
    (op : Src.ArrOp) (args : List Arg) : Prop :=
  match op with
  | .empty | .size | .get => True
  | .replicate =>
    match args with
    | [_, fill] => ∃ v, Own.evalArg ρo fill = some v ∧ ImmVal v
    | _ => False
  | .set =>
    match args with
    | [.var a, _, _] =>
      ∃ va, ρo.get? a = some va ∧
        ∀ q, ReachFromVal H va q → ∃ b, H.cell? q = some (.live 1 .dyn b)
    | _ => False
  | .push =>
    match args with
    | [.var a, _] =>
      ∃ va, ρo.get? a = some va ∧
        ∀ q, ReachFromVal H va q → ∃ b, H.cell? q = some (.live 1 .dyn b)
    | _ => False
  | .pop =>
    match args with
    | [.var a] =>
      ∃ va, ρo.get? a = some va ∧
        ∀ q, ReachFromVal H va q → ∃ b, H.cell? q = some (.live 1 .dyn b)
    | _ => False
  | _ => False

mutual
/-- Dynamic runtime `@[no_rc]` execution witness for `Own.Plain.eval P k ρ J H c slots`.
Every reachable step during evaluation executes without dynamic RC operations: every `.dec`,
`.dropSlot`, and `.reset` dead-field release is witnessed by `PureFreeDrop`, every `.reset`/`.reuse`
has `uniq = true`, `.inc` and `.ensureUnique` are unreachable, and every call/tail-call stays inside
`noRcFuns`. -/
def NoRcEval {nc : Bool} (P : Program) (noRcFuns : Src.NatSet) (k : Nat) (ρ : Own.Env)
    (J : List JEntry) (H : Heap nc) (c : Code) (slots : Src.NatMap RVal) : Prop :=
  match c with
  | .act (.inc _ _) _ => False
  | .act (.dec x) body =>
    ∃ v H', ρ.get? x = some v ∧
      PureFreeDrop H [v] H' ∧
      evalAction ρ H (.dec x) = .ok H' ∧
      NoRcEval P noRcFuns k ρ J H' body slots
  | .ensureUnique .. => False
  | .reset s x ctor fields uniq body =>
    uniq = true ∧
    match evalResetMask ρ H x ctor (fieldsMask fields) uniq with
    | .ok (sv, H') =>
      (∃ l b H₁,
        ρ.get? x = some (.loc l) ∧
        H.cell? l = some (.live 1 .dyn b) ∧
        Rc.reuseCell H l (resetShell ctor) = some (sv, H₁) ∧
        let deadFields := (b.fields.zipIdx).filterMap fun (u, j) =>
          if !Nat.testBit (fieldsMask fields) j then some u else none
        PureFreeDrop H₁ deadFields H' ∧
        Rc.dropAll H₁ deadFields = some H') ∧
      NoRcEval P noRcFuns k ρ J H' body (slots.insert s sv)
    | _ => True
  | .reuse x s ctor args uniq body =>
    uniq = true ∧
    match slots.get? s with
    | none => True
    | some sv =>
      match evalReuseVal ρ H sv ctor args uniq with
      | .ok (v, H') => NoRcEval P noRcFuns k (ρ.insert x v) J H' body (slots.erase s)
      | _ => True
  | .dropSlot s body =>
    ∃ sv H', slots.get? s = some sv ∧
      PureFreeDrop H [sv] H' ∧
      evalDropVal H sv = .ok H' ∧
      NoRcEval P noRcFuns k ρ J H' body (slots.erase s)
  | .bind x (.call g args) body =>
    noRcFuns.contains g = true ∧
    match Own.evalArgs ρ args with
    | none => True
    | some vs =>
      NoRcEvalCall P noRcFuns k g vs H ∧
      match evalCall P k g vs H with
      | .ok (v, H') => NoRcEval P noRcFuns k (ρ.insert x v) J H' body slots
      | _ => True
  | .bind x r body =>
    (match r with
     | .prim (.arr op) args => NoRcArrOp H ρ op args
     | _ => True) ∧
    match evalRhs P.tables ρ H r with
    | .ok (v, H') => NoRcEval P noRcFuns k (ρ.insert x v) J H' body slots
    | _ => True
  | .jp j ps _ rec jbody body =>
    NoRcEval P noRcFuns k ρ ({ id := j, charged := false, env := ρ, params := ps, body := jbody, isRec := rec } :: J)
      H body slots
  | .jmp j args =>
    match _h : lookupJ j J with
    | none => True
    | some (e, rest) =>
      match Own.evalArgs ρ args with
      | none => True
      | some vs =>
        if vs.length = e.params.length then
          if _hc : e.charged then
            match k with
            | 0 => True
            | k' + 1 => NoRcEval P noRcFuns k' (Own.bindAll e.env e.params vs) (e.after rest) H e.body .leaf
          else
            NoRcEval P noRcFuns k (Own.bindAll e.env e.params vs) (e.after rest) H e.body .leaf
        else True
  | .case x alts d =>
    match ρ.get? x with
    | none => True
    | some v =>
      match v.asCtor P.source.known H with
      | none => True
      | some (key, _) => NoRcEvalAlts P noRcFuns k ρ J H key alts d slots
  | .ret _ => True
  | .tcall g args =>
    noRcFuns.contains g = true ∧
    match Own.evalArgs ρ args with
    | none => True
    | some vs => NoRcEvalCall P noRcFuns k g vs H
  | .trap => True
termination_by (k, c.size + jweight J)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (apply Prod.Lex.right; have hm := jump_measure _h (Bool.eq_false_iff.mpr _hc); simp only [Code.size] at hm ⊢; omega)

def NoRcEvalAlts {nc : Bool} (P : Program) (noRcFuns : Src.NatSet) (k : Nat) (ρ : Own.Env)
    (J : List JEntry) (H : Heap nc) (key : Key.CtorKey) (alts : List Alt) (d : Option Code)
    (slots : Src.NatMap RVal) : Prop :=
  match alts with
  | [] =>
    match d with
    | none => True
    | some body => NoRcEval P noRcFuns k ρ J H body slots
  | .mk key' body :: rest =>
    if key' = key then NoRcEval P noRcFuns k ρ J H body slots
    else NoRcEvalAlts P noRcFuns k ρ J H key rest d slots
termination_by (k, Code.altsSize alts + Code.optSize d + jweight J + 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.right
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

def NoRcEvalCall {nc : Bool} (P : Program) (noRcFuns : Src.NatSet) (k : Nat) (f : Fir.FunId)
    (vs : List RVal) (H : Heap nc) : Prop :=
  match P.source.fun? f, P.bodies.get? f with
  | some fd, some body =>
    if vs.length = fd.params.length then
      match k with
      | 0 => True
      | k' + 1 => NoRcEval P noRcFuns k' (Own.bindAll .leaf (fd.params.map (·.1)) vs) [] H body .leaf
    else True
  | _, _ => True
termination_by (k, 0)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.left
  all_goals omega
end

/-! ## Helper lemmas -/

private theorem pureFreeDrop_erased_list {nc : Bool} (H : Heap nc) :
    ∀ n, PureFreeDrop H (List.replicate n .erased) H
  | 0 => .nil H
  | n + 1 => .imm (fun _ h => by cases h) (pureFreeDrop_erased_list H n)

private theorem noRc_selectUniqueVals_nil_us :
    ∀ (bs : List Bool) (vs : List RVal), selectUniqueVals bs [] vs = []
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | true :: bs, _ :: vs => noRc_selectUniqueVals_nil_us bs vs
  | false :: bs, _ :: vs => noRc_selectUniqueVals_nil_us bs vs

private theorem noRc_selectUniqueVals_zipAnd :
    ∀ (bs us ds : List Bool) (vs : List RVal) (v : RVal),
      v ∈ selectUniqueVals bs (zipAnd us ds) vs →
      v ∈ selectUniqueVals bs us vs ∧ v ∈ selectUniqueVals bs ds vs
  | bs, us, ds, [], _, h => by
    cases bs <;> cases us <;> cases ds <;> simp [selectUniqueVals] at h
  | true :: bs, [], _, _ :: vs, _, h => by
    simp [zipAnd, selectUniqueVals, noRc_selectUniqueVals_nil_us] at h
  | true :: bs, _ :: _, [], _ :: vs, _, h => by
    simp [zipAnd, selectUniqueVals, noRc_selectUniqueVals_nil_us] at h
  | true :: bs, _ :: us, _ :: ds, _ :: vs, v, h => by
    simp only [zipAnd, selectUniqueVals] at h ⊢
    exact noRc_selectUniqueVals_zipAnd bs us ds vs v h
  | false :: _, [], _, _ :: _, _, h => by
    simp [zipAnd, selectUniqueVals, noRc_selectUniqueVals_nil_us] at h
  | false :: _, _ :: _, [], _ :: _, _, h => by
    simp [zipAnd, selectUniqueVals, noRc_selectUniqueVals_nil_us] at h
  | false :: bs, u :: us, d :: ds, w :: vs, v, h => by
    cases u <;> cases d <;> simp only [zipAnd, Bool.and_false, Bool.and_true,
      selectUniqueVals, List.mem_cons] at h ⊢
    · exact noRc_selectUniqueVals_zipAnd bs us ds vs v h
    · exact ⟨(noRc_selectUniqueVals_zipAnd bs us ds vs v h).1,
        Or.inr (noRc_selectUniqueVals_zipAnd bs us ds vs v h).2⟩
    · exact ⟨Or.inr (noRc_selectUniqueVals_zipAnd bs us ds vs v h).1,
        (noRc_selectUniqueVals_zipAnd bs us ds vs v h).2⟩
    · rcases h with rfl | h'
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (noRc_selectUniqueVals_zipAnd bs us ds vs v h').1,
        Or.inr (noRc_selectUniqueVals_zipAnd bs us ds vs v h').2⟩
  | [], [], _, _ :: _, _, h => by simp [zipAnd, selectUniqueVals] at h
  | [], _ :: _, [], _ :: _, _, h => by simp [zipAnd, selectUniqueVals] at h
  | [], u :: us, d :: ds, w :: vs, v, h => by
    cases u <;> cases d <;> simp only [zipAnd, Bool.and_false, Bool.and_true,
      selectUniqueVals, List.mem_cons] at h ⊢
    · exact noRc_selectUniqueVals_zipAnd [] us ds vs v h
    · exact ⟨(noRc_selectUniqueVals_zipAnd [] us ds vs v h).1,
        Or.inr (noRc_selectUniqueVals_zipAnd [] us ds vs v h).2⟩
    · exact ⟨Or.inr (noRc_selectUniqueVals_zipAnd [] us ds vs v h).1,
        (noRc_selectUniqueVals_zipAnd [] us ds vs v h).2⟩
    · rcases h with rfl | h'
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (noRc_selectUniqueVals_zipAnd [] us ds vs v h').1,
        Or.inr (noRc_selectUniqueVals_zipAnd [] us ds vs v h').2⟩

private theorem noRc_evalArgs_mem_arg {ρo : Own.Env} :
    ∀ {args : List Arg} {vs : List RVal},
      Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → ∃ a, a ∈ args ∧ Own.evalArg ρo a = some v
  | [], _, h, _, hv => by simp [Own.evalArgs] at h; subst h; cases hv
  | a :: rest, _, h, v, hv => by
    simp only [Own.evalArgs] at h
    cases ha : Own.evalArg ρo a with
    | none => simp [ha] at h
    | some u =>
      simp only [ha] at h
      cases hrest : Own.evalArgs ρo rest with
      | none => simp [hrest] at h
      | some us =>
        simp only [hrest, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', hm, he⟩ := noRc_evalArgs_mem_arg hrest v hv'
          exact ⟨a', List.mem_cons_of_mem _ hm, he⟩

private theorem noRc_evalArgs_mem_idx {ρo : Own.Env} :
    ∀ {args : List Arg} {vs : List RVal},
      Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → ∃ (i : Nat) (a : Arg), args[i]? = some a ∧ Own.evalArg ρo a = some v
  | [], _, h, _, hv => by simp [Own.evalArgs] at h; subst h; cases hv
  | a :: rest, _, h, v, hv => by
    simp only [Own.evalArgs] at h
    cases ha : Own.evalArg ρo a with
    | none => simp [ha] at h
    | some u =>
      simp only [ha] at h
      cases hrest : Own.evalArgs ρo rest with
      | none => simp [hrest] at h
      | some us =>
        simp only [hrest, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨0, a, rfl, ha⟩
        · obtain ⟨i, a', hi, he⟩ := noRc_evalArgs_mem_idx hrest v hv'
          exact ⟨i + 1, a', hi, he⟩

private theorem noRc_evalArgs_mem_split {ρo : Own.Env} :
    ∀ (bs : List Bool) {args : List Arg} {vs : List RVal},
      Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs →
        v ∈ selectOwnedVals bs vs ∨ ∃ a, (true, a) ∈ bs.zip args ∧ Own.evalArg ρo a = some v
  | [], [], _, h, _, hv => by simp [Own.evalArgs] at h; subst h; cases hv
  | [], a :: rest, _, h, v, hv => by
    left; rw [selectOwnedVals_nil_left]; exact hv
  | _ :: _, [], _, h, _, hv => by simp [Own.evalArgs] at h; subst h; cases hv
  | b :: bs, a :: rest, _, h, v, hv => by
    simp only [Own.evalArgs] at h
    cases ha : Own.evalArg ρo a with
    | none => simp [ha] at h
    | some u =>
      simp only [ha] at h
      cases hrest : Own.evalArgs ρo rest with
      | none => simp [hrest] at h
      | some us =>
        simp only [hrest, Option.some.injEq] at h
        subst h
        cases b with
        | false =>
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact Or.inl (by simp [selectOwnedVals])
          · rcases noRc_evalArgs_mem_split bs hrest v hv' with h1 | ⟨a', hm, he⟩
            · exact Or.inl (by simp [selectOwnedVals, h1])
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, hm], he⟩
        | true =>
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact Or.inr ⟨a, by simp [List.zip_cons_cons], ha⟩
          · rcases noRc_evalArgs_mem_split bs hrest v hv' with h1 | ⟨a', hm, he⟩
            · exact Or.inl (by simp [selectOwnedVals, h1])
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, hm], he⟩

private theorem noRc_checkCallBorrowed_zip {Γ : Ctx} :
    ∀ {bs : List Bool} {args : List Arg},
      Γ.checkCallBorrowed bs args = .ok () →
      ∀ y, (true, Arg.var y) ∈ bs.zip args → Γ.borrowable y = true
  | [], _, _, _, hm => by simp [List.zip] at hm
  | _ :: _, [], _, _, hm => by simp [List.zip] at hm
  | false :: bs, _ :: args, h, y, hm => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, false_and,
      false_or] at hm
    simp only [Ctx.checkCallBorrowed] at h
    exact noRc_checkCallBorrowed_zip (bs := bs) (args := args) h y hm
  | true :: bs, a :: args, h, y, hm => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at hm
    cases a with
    | lit _ | erased =>
      simp only [Ctx.checkCallBorrowed] at h
      rcases hm with hbad | hm'
      · cases hbad
      · exact noRc_checkCallBorrowed_zip (bs := bs) (args := args) h y hm'
    | var z =>
      simp only [Ctx.checkCallBorrowed] at h
      cases hb : Γ.borrowable z with
      | false => simp [hb, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hb, ↓reduceIte] at h
        rcases hm with hEq | hm'
        · cases hEq; exact hb
        · exact noRc_checkCallBorrowed_zip (bs := bs) (args := args) h y hm'

private theorem noRc_take_dunSubUniq {Γ Γ' : DeepCtx} {x : Var}
    (hsub : ∀ y, Γ.isDun y = true → Γ.ctx.isUniq y = true)
    (ht : Γ.take x = .ok Γ') :
    ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
  intro y hy
  obtain ⟨htc, hdunI, hdunNI⟩ := DeepCtx.take_ctx ht
  rcases Ctx.take_ok htc with ⟨hi, hctxEq⟩ | ⟨hni, n, _, hctxEq⟩
  · have hd := hdunI hi
    rw [hctxEq]; exact hsub y (by simpa [DeepCtx.isDun, hd] using hy)
  · have hd := hdunNI hni
    by_cases hyx : y = x
    · subst y; simp [DeepCtx.isDun, hd, Src.NatMap.contains, Src.NatMap.get?_erase] at hy
    · have hy0 : Γ.isDun y = true := by
        simpa [DeepCtx.isDun, hd, Src.NatMap.contains, Src.NatMap.get?_erase, hyx] using hy
      have hu0 := hsub y hy0
      rw [hctxEq]
      simpa [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hyx] using hu0

private theorem noRc_takeOwnedUniqDunArgs_dunSubUniq :
    ∀ {Γ Γ' : DeepCtx} {bs us ds : List Bool} {args : List Arg},
      (∀ y, Γ.isDun y = true → Γ.ctx.isUniq y = true) →
      Γ.takeOwnedUniqDunArgs bs us ds args = .ok Γ' →
      ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true
  | _, _, _, _, _, [], hsub, h => by
    simp only [DeepCtx.takeOwnedUniqDunArgs, Except.ok.injEq] at h; subst h; exact hsub
  | Γ, Γ', true :: bs, us, ds, a :: args, hsub, h => by
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    exact noRc_takeOwnedUniqDunArgs_dunSubUniq hsub h
  | Γ, Γ', false :: bs, us, ds, a :: args, hsub, h => by
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    cases a with
    | lit _ | erased => exact noRc_takeOwnedUniqDunArgs_dunSubUniq hsub h
    | var x =>
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases ht : Γ.take x with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind] at h
        exact noRc_takeOwnedUniqDunArgs_dunSubUniq (noRc_take_dunSubUniq hsub ht) h
  | Γ, Γ', [], us, ds, a :: args, hsub, h => by
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    cases a with
    | lit _ | erased => exact noRc_takeOwnedUniqDunArgs_dunSubUniq hsub h
    | var x =>
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases ht : Γ.take x with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind] at h
        exact noRc_takeOwnedUniqDunArgs_dunSubUniq (noRc_take_dunSubUniq hsub ht) h

private theorem noRc_clearBorrowedUniqDun_dunSubUniq (Γ : DeepCtx) (bs : List Bool) (args : List Arg)
    (hsub : ∀ y, Γ.isDun y = true → Γ.ctx.isUniq y = true) :
    ∀ y, (Γ.clearBorrowedUniqDun bs args).release.isDun y = true →
      (Γ.clearBorrowedUniqDun bs args).release.ctx.isUniq y = true := by
  intro y hy
  have hy1 : (Γ.clearBorrowedUniqDun bs args).isDun y = true := hy
  have hstep : ∀ (Γc : DeepCtx) (bs' : List Bool) (args' : List Arg),
      (∀ z, Γc.isDun z = true → Γc.ctx.isUniq z = true) →
      (Γc.clearBorrowedUniqDun bs' args').isDun y = true →
      (Γc.clearBorrowedUniqDun bs' args').ctx.isUniq y = true := by
    intro Γc bs' args' hs
    induction bs' generalizing Γc args' with
    | nil =>
      intro h
      cases args' with
      | nil => exact hs y h
      | cons _ _ => simpa [DeepCtx.clearBorrowedUniqDun] using hs y (by simpa [DeepCtx.clearBorrowedUniqDun] using h)
    | cons b bs'' ih =>
      cases args' with
      | nil => intro h; exact hs y h
      | cons a' as' =>
        intro h
        cases b with
        | false =>
          simp only [DeepCtx.clearBorrowedUniqDun] at h ⊢
          exact ih Γc as' hs h
        | true =>
          cases a' with
          | lit _ | erased =>
            simp only [DeepCtx.clearBorrowedUniqDun] at h ⊢
            exact ih Γc as' hs h
          | var z =>
            simp only [DeepCtx.clearBorrowedUniqDun] at h ⊢
            cases hiz : Γc.ctx.isImm z with
            | true =>
              simp only [hiz, ↓reduceIte] at h ⊢
              exact ih Γc as' hs h
            | false =>
              simp only [hiz, Bool.false_eq_true, ↓reduceIte] at h ⊢
              apply ih _ as' (fun w hw => ?_) h
              have hw1 : (Γc.clearUniqDun z).isDun w = true :=
                ((DeepCtx.clearNonImmDun_ctx (Γc.clearUniqDun z)).2 w).mp hw |>.2
              have hctxEq : (Γc.clearUniqDun z).clearNonImmDun.ctx = (Γc.clearUniqDun z).ctx :=
                (DeepCtx.clearNonImmDun_ctx (Γc.clearUniqDun z)).1
              rw [hctxEq]
              by_cases hwz : w = z
              · subst w
                simp [DeepCtx.clearUniqDun, DeepCtx.isDun, Src.NatMap.contains, Src.NatMap.get?_erase] at hw1
              · simp only [DeepCtx.clearUniqDun, DeepCtx.isDun, Src.NatMap.contains,
                  Src.NatMap.get?_erase, hwz, ↓reduceIte] at hw1
                simp only [DeepCtx.clearUniqDun, Ctx.clearUniq, Ctx.isUniq, Src.NatMap.contains,
                  Src.NatMap.get?_erase, hwz, ↓reduceIte]
                exact hs w hw1
  have hu1 := hstep Γ bs args hsub hy1
  simpa [DeepCtx.release, Ctx.release, Ctx.isUniq] using hu1

private theorem noRc_takeOwnedUniqDunArgs_owned_idx {z : Var} :
    ∀ {Γ Γ' : DeepCtx} {bs us ds : List Bool} {args : List Arg} {i : Nat},
      Γ.takeOwnedUniqDunArgs bs us ds args = .ok Γ' →
      args[i]? = some (.var z) → bs.getD i false = false → Γ.ctx.isImm z = false →
      0 < Γ.ctx.tokens z ∧ Γ'.isDun z = false
  | _, _, _, _, _, [], _, _, hi, _, _ => by simp at hi
  | Γ, Γ', true :: bs, us, ds, _ :: args, 0, _, _, hb, _ => by simp at hb
  | Γ, Γ', true :: bs, us, ds, _ :: args, i + 1, h, hi, hb, hni => by
    simp only [List.getElem?_cons_succ] at hi
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    exact noRc_takeOwnedUniqDunArgs_owned_idx h hi (by simpa using hb) hni
  | Γ, Γ', false :: bs, us, ds, a :: args, 0, h, hi, _, hni => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    split at h; · cases h
    split at h; · cases h
    cases ht : Γ.take z with
    | error _ => simp [ht, bind, Except.bind] at h
    | ok Γ₁ =>
      simp only [ht, bind, Except.bind] at h
      obtain ⟨htc, _, hdunE⟩ := DeepCtx.take_ctx ht
      have htok : 0 < Γ.ctx.tokens z := by
        rcases Ctx.take_ok htc with ⟨hi0, _⟩ | ⟨_, n, hn, _⟩
        · rw [hni] at hi0; cases hi0
        · rw [Ctx.tokens_eq, hn]; exact Nat.succ_pos n
      have hdz1 : Γ₁.isDun z = false := by
        have he := hdunE hni
        simp [DeepCtx.isDun, he, Src.NatMap.contains, Src.NatMap.get?_erase]
      have hsubR := (DeepCtx.takeOwnedUniqDunArgs_ctx h).2 z
      refine ⟨htok, ?_⟩
      cases hdz' : Γ'.isDun z with
      | false => rfl
      | true => rw [hsubR hdz'] at hdz1; cases hdz1
  | Γ, Γ', [], us, ds, a :: args, 0, h, hi, _, hni => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    split at h; · cases h
    split at h; · cases h
    cases ht : Γ.take z with
    | error _ => simp [ht, bind, Except.bind] at h
    | ok Γ₁ =>
      simp only [ht, bind, Except.bind] at h
      obtain ⟨htc, _, hdunE⟩ := DeepCtx.take_ctx ht
      have htok : 0 < Γ.ctx.tokens z := by
        rcases Ctx.take_ok htc with ⟨hi0, _⟩ | ⟨_, n, hn, _⟩
        · rw [hni] at hi0; cases hi0
        · rw [Ctx.tokens_eq, hn]; exact Nat.succ_pos n
      have hdz1 : Γ₁.isDun z = false := by
        have he := hdunE hni
        simp [DeepCtx.isDun, he, Src.NatMap.contains, Src.NatMap.get?_erase]
      have hsubR := (DeepCtx.takeOwnedUniqDunArgs_ctx h).2 z
      refine ⟨htok, ?_⟩
      cases hdz' : Γ'.isDun z with
      | false => rfl
      | true => rw [hsubR hdz'] at hdz1; cases hdz1
  | Γ, Γ', false :: bs, us, ds, a :: args, i + 1, h, hi, hb, hni => by
    simp only [List.getElem?_cons_succ] at hi
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    cases a with
    | lit _ | erased =>
      exact noRc_takeOwnedUniqDunArgs_owned_idx h hi (by simpa using hb) hni
    | var y =>
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases ht : Γ.take y with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind] at h
        obtain ⟨htc, _, _⟩ := DeepCtx.take_ctx ht
        have hw := Ctx.take_weaker htc
        have hni1 : Γ₁.ctx.isImm z = false := by rw [hw.isImm z]; exact hni
        obtain ⟨htok1, hdz'⟩ := noRc_takeOwnedUniqDunArgs_owned_idx h hi (by simpa using hb) hni1
        exact ⟨Nat.lt_of_lt_of_le htok1 (hw.tokens z), hdz'⟩
  | Γ, Γ', [], us, ds, a :: args, i + 1, h, hi, hb, hni => by
    simp only [List.getElem?_cons_succ] at hi
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    cases a with
    | lit _ | erased =>
      exact noRc_takeOwnedUniqDunArgs_owned_idx h hi (by simp) hni
    | var y =>
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases ht : Γ.take y with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind] at h
        obtain ⟨htc, _, _⟩ := DeepCtx.take_ctx ht
        have hw := Ctx.take_weaker htc
        have hni1 : Γ₁.ctx.isImm z = false := by rw [hw.isImm z]; exact hni
        obtain ⟨htok1, hdz'⟩ := noRc_takeOwnedUniqDunArgs_owned_idx h hi (by simp) hni1
        exact ⟨Nat.lt_of_lt_of_le htok1 (hw.tokens z), hdz'⟩

private theorem checkNoRcAlts_cons {noRcFuns : Src.NatSet} {Δ : JCtx} {Γ : DeepCtx}
    {x : Var} {key : Key.CtorKey} {body : Code} {rest : List Alt}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {natCells : Bool}
    (h : checkNoRcAlts noRcFuns Δ Γ x (.mk key body :: rest) borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells = .ok ()) :
    checkNoRcCode noRcFuns Δ (Γ.setCtor x key) body borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells = .ok () ∧
    checkNoRcAlts noRcFuns Δ Γ x rest borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells = .ok () := by
  unfold checkNoRcAlts at h
  cases hb : checkNoRcCode noRcFuns Δ (Γ.setCtor x key) body borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells with
  | error e => simp [hb, bind, Except.bind] at h
  | ok u => cases u; simp only [hb, bind, Except.bind] at h; exact ⟨rfl, h⟩

/-- Dynamic `NoRcArrOp` soundness from static `arrOpNoRcOk` and `DeepOwnedState`. -/
private theorem arrOpNoRcOk_sound {nc : Bool} {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal} {jUniqs : JUniq} {jDuns : JDun}
    {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {op : Src.ArrOp} {args : List Arg}
    (hok : arrOpNoRcOk Γ op args = true) :
    NoRcArrOp H ρo op args := by
  cases op with
  | empty | size | get => trivial
  | replicate =>
    match args with
    | [_, fill] =>
      simp only [arrOpNoRcOk, DeepCtx.isImmArg] at hok
      cases fill with
      | lit l => exact ⟨.lit l, rfl, fun _ h => by cases h⟩
      | erased => exact ⟨.erased, rfl, fun _ h => by cases h⟩
      | var y =>
        have hi : Γ.ctx.isImm y = true := (Bool.and_eq_true _ _ |>.mp hok).1
        obtain ⟨v, hv, himm⟩ := st.flat.immOk y hi
        exact ⟨v, by simp [Own.evalArg, hv], himm⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp [arrOpNoRcOk] at hok
  | set =>
    match args with
    | [.var a, _, _] =>
      simp only [arrOpNoRcOk] at hok
      obtain ⟨va, hva, hd⟩ := st.dunOk a hok
      exact ⟨va, hva, fun q hr => let ⟨b, hc, _, _⟩ := hd.2 q hr; ⟨b, hc⟩⟩
    | [] | [_] | [_, _] | (.lit _ :: _ :: [_]) | (.erased :: _ :: [_]) | _ :: _ :: _ :: _ :: _ =>
      simp [arrOpNoRcOk] at hok
  | push =>
    match args with
    | [.var a, _] =>
      simp only [arrOpNoRcOk] at hok
      obtain ⟨va, hva, hd⟩ := st.dunOk a hok
      exact ⟨va, hva, fun q hr => let ⟨b, hc, _, _⟩ := hd.2 q hr; ⟨b, hc⟩⟩
    | [] | [_] | (.lit _ :: [_]) | (.erased :: [_]) | _ :: _ :: _ :: _ =>
      simp [arrOpNoRcOk] at hok
  | pop =>
    match args with
    | [.var a] =>
      simp only [arrOpNoRcOk] at hok
      obtain ⟨va, hva, hd⟩ := st.dunOk a hok
      exact ⟨va, hva, fun q hr => let ⟨b, hc, _, _⟩ := hd.2 q hr; ⟨b, hc⟩⟩
    | [] | [.lit _] | [.erased] | _ :: _ :: _ =>
      simp [arrOpNoRcOk] at hok
  | _ => simp [arrOpNoRcOk] at hok

private theorem deepCtx_dec_take {Γ Γ' : DeepCtx} {x : Var} (h : Γ.dec x = .ok Γ') :
    Γ.ctx.isImm x = true ∨ ∃ Γ₁, Γ.ctx.take x = .ok Γ₁ := by
  obtain ⟨hctx, _, _⟩ := DeepCtx.dec_ctx h
  unfold Ctx.dec at hctx
  cases hi : Γ.ctx.isImm x with
  | true => exact .inl rfl
  | false =>
    right
    cases ht : Γ.ctx.take x with
    | error _ => simp [ht] at hctx
    | ok Γ₁ => exact ⟨Γ₁, rfl⟩

/-- At any `.dec x` checked by `checkNoRcCode` under `DeepOwnedState`, `evalAction ρo H (.dec x)`
succeeds and is witnessed by `PureFreeDrop H [vx] H'` (zero shared-RC decrements). -/
private theorem noRc_dec_pureFree {nc : Bool} {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal} {jUniqs : JUniq} {jDuns : JDun}
    {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} (hdun : Γ.isDun x = true) (hdec : Γ.dec x = .ok Γ') :
    ∃ vx H' owned',
      ρo.get? x = some vx ∧
      PureFreeDrop H [vx] H' ∧
      evalAction ρo H (.dec x) = .ok H' ∧
      DeepOwnedState functions H' external live Γ' ρf ρo owned' lex Δ Jf Jo
        borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0 := by
  obtain ⟨H', owned', hact, st', _, _⟩ := deep_dec_step st hdec
  obtain ⟨vx, hvx, hdv⟩ := st.dunOk x hdun
  have hdrop : Rc.dropAll H [vx] = some H' := by
    simp only [evalAction, hvx, Sem.Result.ofOption] at hact
    cases hd : Rc.dropAll H [vx] with
    | none => simp [hd] at hact
    | some H1 => simp only [hd, Sem.Result.ok.injEq] at hact; subst H1; rfl
  rcases deepCtx_dec_take hdec with himm | ⟨Γ₁, ht⟩
  · obtain ⟨vx', hvx', himmV⟩ := st.flat.immOk x himm
    have : vx' = vx := Option.some.inj (hvx'.symm.trans hvx); subst vx'
    have hpfd : PureFreeDrop H [vx] H := .imm himmV (.nil H)
    have hEq : H' = H := Option.some.inj (hdrop.symm.trans hpfd.eq_dropAll)
    subst H'
    exact ⟨vx, H, owned', hvx, hpfd, hact, st'⟩
  · obtain ⟨vx', _, owned₁, hvx', _, _, _, hrefs, _⟩ := take_sem st.flat.takeInv ht
    have : vx' = vx := Option.some.inj (hvx'.symm.trans hvx); subst vx'
    have hrefsAll : SameRefs (owned ++ slotVals) (vx :: (owned₁ ++ slotVals)) := by
      intro l; have h1 := hrefs l; simp only [Rc.refsIn_append, Rc.refsIn] at h1 ⊢; omega
    obtain ⟨H₁, hpfd, hdrop₁, _, _, _⟩ :=
      deepUniq_dropAll_pureFree (hrefsAll.balance st.flat.counts) (hdv.sameRefs hrefsAll)
    have hEq : H' = H₁ := Option.some.inj (hdrop.symm.trans hdrop₁)
    subst hEq
    exact ⟨vx, H', owned', hvx, hpfd, hact, st'⟩

/-- At any `.dropSlot s` checked by `checkNoRcCode` (`rset.get? s = some (cls, true)`) under
`DeepOwnedState`, `evalDropVal H sv` succeeds and is witnessed by `PureFreeDrop H [sv] H'`. -/
private theorem noRc_dropSlot_pureFree {nc : Bool} {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal} {jUniqs : JUniq} {jDuns : JDun}
    {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {s cls : Nat} (hrs : Γ.ctx.rset.get? s = some (cls, true)) (hd : Γ.dropSlot s = .ok Γ') :
    ∃ sv H' slotVals',
      slots.get? s = some sv ∧
      PureFreeDrop H [sv] H' ∧
      evalDropVal H sv = .ok H' ∧
      DeepOwnedState functions H' external live Γ' ρf ρo owned lex Δ Jf Jo
        borrows uniqs duns retUniq retDun ctors K iso (slots.erase s) slotVals' jUniqs jDuns strictCtor0 := by
  obtain ⟨sv, H', slotVals', hsv, hev, st', _, _⟩ := deep_dropSlot_step st hd
  obtain ⟨sv', hsv', hcase⟩ := st.flat.rsetOk s cls true hrs
  have : sv' = sv := Option.some.inj (hsv'.symm.trans hsv); subst sv'
  rcases hcase with ⟨_, hbad⟩ | ⟨l, b, rfl, hcell, _, hfields, _, _, _⟩
  · cases hbad
  · have hpfd : PureFreeDrop H [.loc l] (Rc.setCell H l .dead) := by
      refine .free hcell ?_
      rw [hfields, List.append_nil]
      exact pureFreeDrop_erased_list _ b.ctor.arity
    have hdrop : Rc.dropAll H [.loc l] = some H' := by
      simp only [evalDropVal, Sem.Result.ofOption] at hev
      cases hda : Rc.dropAll H [.loc l] with
      | none => simp [hda] at hev
      | some H1 => simp only [hda, Sem.Result.ok.injEq] at hev; subst H1; rfl
    have hEq : H' = Rc.setCell H l .dead := Option.some.inj (hdrop.symm.trans hpfd.eq_dropAll)
    subst hEq
    exact ⟨.loc l, Rc.setCell H l .dead, slotVals', hsv, hpfd, hev, st'⟩

/-! ## Join-point stack carrying `checkNoRcCode` alongside `DeepOwnedEntry` -/

mutual
private def codeNoStaticReset : Code → Prop
  | .act _ k | .bind _ _ k | .reuse _ _ _ _ _ k | .dropSlot _ k | .ensureUnique _ _ k =>
      codeNoStaticReset k
  | .reset _ _ _ _ uniq k => uniq = false ∧ codeNoStaticReset k
  | .jp _ _ _ _ jb k => codeNoStaticReset jb ∧ codeNoStaticReset k
  | .case _ alts d =>
      altsNoStaticReset alts ∧ match d with | none => True | some dc => codeNoStaticReset dc
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => True

private def altsNoStaticReset : List Alt → Prop
  | [] => True
  | .mk _ b :: rest => codeNoStaticReset b ∧ altsNoStaticReset rest
end

mutual
private theorem checkDeepCode_false_noStaticReset {Δ : JCtx} {Γ : DeepCtx}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun} {nc : Bool} :
    ∀ (c : Code),
      checkDeepCode Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns false nc = .ok () →
      codeNoStaticReset c
  | .act (.inc _ _) k, h => by
    unfold checkDeepCode at h
    obtain ⟨Γ', _, hk⟩ := except_bind_ok h
    exact checkDeepCode_false_noStaticReset k hk
  | .act (.dec _) k, h => by
    unfold checkDeepCode at h
    obtain ⟨Γ', _, hk⟩ := except_bind_ok h
    exact checkDeepCode_false_noStaticReset k hk
  | .bind x r k, h => by
    unfold checkDeepCode at h
    split at h
    · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · obtain ⟨Γ', _, hk⟩ := except_bind_ok h
      exact checkDeepCode_false_noStaticReset k hk
  | .reset s x ctor fields uniq k, h => by
    unfold checkDeepCode at h
    cases uniq with
    | true => simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨Γ', _, hk⟩ := except_bind_ok h
      exact ⟨rfl, checkDeepCode_false_noStaticReset k hk⟩
  | .reuse x s ctor args uniq k, h => by
    unfold checkDeepCode at h
    obtain ⟨Γ', _, hk⟩ := except_bind_ok h
    exact checkDeepCode_false_noStaticReset k hk
  | .dropSlot s k, h => by
    unfold checkDeepCode at h
    obtain ⟨Γ', _, hk⟩ := except_bind_ok h
    exact checkDeepCode_false_noStaticReset k hk
  | .ensureUnique dst src k, h => by
    unfold checkDeepCode at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨Γ', _, hk⟩ := except_bind_ok h
    exact checkDeepCode_false_noStaticReset k hk
  | .jp j ps captured rec jb k, h => by
    unfold checkDeepCode at h
    cases hnd : nodupVars captured with
    | false => simp [hnd, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | true =>
      simp only [hnd, ↓reduceIte] at h
      obtain ⟨_, _, h1⟩ := except_bind_ok h
      obtain ⟨_, hjb, hk⟩ := except_bind_ok h1
      exact ⟨checkDeepCode_false_noStaticReset jb hjb, checkDeepCode_false_noStaticReset k hk⟩
  | .case x alts d, h => by
    unfold checkDeepCode at h
    obtain ⟨_, _, h1⟩ := except_bind_ok h
    obtain ⟨_, halts, hd⟩ := except_bind_ok h1
    unfold codeNoStaticReset
    refine ⟨checkDeepAlts_false_noStaticReset alts halts, ?_⟩
    cases d with
    | none => trivial
    | some dc => exact checkDeepCode_false_noStaticReset dc hd
  | .jmp _ _, _ | .ret _, _ | .tcall _ _, _ | .trap, _ => trivial

private theorem checkDeepAlts_false_noStaticReset {Δ : JCtx} {Γ : DeepCtx} {x : Var}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun} {nc : Bool} :
    ∀ (alts : List Alt),
      checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns false nc = .ok () →
      altsNoStaticReset alts
  | [], _ => trivial
  | .mk _ b :: rest, h => by
    unfold checkDeepAlts at h
    obtain ⟨_, hb, hrest⟩ := except_bind_ok h
    exact ⟨checkDeepCode_false_noStaticReset b hb, checkDeepAlts_false_noStaticReset rest hrest⟩
end

mutual
private theorem checkDeepCode_true_to_false {Δ : JCtx} {Γ : DeepCtx}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun} {nc : Bool} :
    ∀ (c : Code),
      checkDeepCode Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns true nc = .ok () →
      codeNoStaticReset c →
      checkDeepCode Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns false nc = .ok ()
  | .act (.inc _ _) k, h, hnr => by
    unfold checkDeepCode at h ⊢
    obtain ⟨Γ', h1, hk⟩ := except_bind_ok h
    rw [h1]; exact checkDeepCode_true_to_false k hk hnr
  | .act (.dec _) k, h, hnr => by
    unfold checkDeepCode at h ⊢
    obtain ⟨Γ', h1, hk⟩ := except_bind_ok h
    rw [h1]; exact checkDeepCode_true_to_false k hk hnr
  | .bind x r k, h, hnr => by
    unfold checkDeepCode at h ⊢
    cases hkn : Γ.ctx.known x with
    | true => simp [hkn, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hkn, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨Γ', h1, hk⟩ := except_bind_ok h
      rw [h1]; exact checkDeepCode_true_to_false k hk hnr
  | .reset s x ctor fields uniq k, h, hnr => by
    dsimp [codeNoStaticReset] at hnr
    obtain ⟨rfl, hnrk⟩ := hnr
    unfold checkDeepCode at h ⊢
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨Γ', h1, hk⟩ := except_bind_ok h
    rw [h1]; exact checkDeepCode_true_to_false k hk hnrk
  | .reuse x s ctor args uniq k, h, hnr => by
    unfold checkDeepCode at h ⊢
    obtain ⟨Γ', h1, hk⟩ := except_bind_ok h
    rw [h1]; exact checkDeepCode_true_to_false k hk hnr
  | .dropSlot s k, h, hnr => by
    unfold checkDeepCode at h ⊢
    obtain ⟨Γ', h1, hk⟩ := except_bind_ok h
    rw [h1]; exact checkDeepCode_true_to_false k hk hnr
  | .ensureUnique dst src k, h, _ => by
    simp [checkDeepCode, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | .jp j ps captured rec jb k, h, hnr => by
    dsimp [codeNoStaticReset] at hnr
    unfold checkDeepCode at h ⊢
    cases hnd : nodupVars captured with
    | false => simp [hnd, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | true =>
      simp only [hnd, ↓reduceIte] at h ⊢
      obtain ⟨_, h1, h2⟩ := except_bind_ok h
      obtain ⟨_, hjb, hk⟩ := except_bind_ok h2
      rw [h1, checkDeepCode_true_to_false jb hjb hnr.1]
      exact checkDeepCode_true_to_false k hk hnr.2
  | .case x alts d, h, hnr => by
    unfold codeNoStaticReset at hnr
    unfold checkDeepCode at h ⊢
    obtain ⟨_, h1, h2⟩ := except_bind_ok h
    obtain ⟨_, halts, hd⟩ := except_bind_ok h2
    rw [h1, checkDeepAlts_true_to_false alts halts hnr.1]
    cases d with
    | none => exact hd
    | some dc => exact checkDeepCode_true_to_false dc hd hnr.2
  | .jmp _ _, h, _ | .ret _, h, _ | .tcall _ _, h, _ | .trap, h, _ => h

private theorem checkDeepAlts_true_to_false {Δ : JCtx} {Γ : DeepCtx} {x : Var}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun} {nc : Bool} :
    ∀ (alts : List Alt),
      checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns true nc = .ok () →
      altsNoStaticReset alts →
      checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun ctors known jUniqs jDuns false nc = .ok ()
  | [], h, _ => h
  | .mk _ b :: rest, h, hnr => by
    unfold checkDeepAlts at h ⊢
    obtain ⟨_, hb, hrest⟩ := except_bind_ok h
    rw [checkDeepCode_true_to_false b hb hnr.1]
    exact checkDeepAlts_true_to_false rest hrest hnr.2
end

private theorem checkDeepCode_true_to_any {Δ : JCtx} {Γ : DeepCtx} {c : Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : JUniq} {jDuns : JDun}
    {strictCtor0 nc : Bool}
    (h : checkDeepCode Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns true nc = .ok ())
    (hnr : strictCtor0 = false → codeNoStaticReset c) :
    checkDeepCode Δ Γ c borrows uniqs duns retUniq retDun ctors known jUniqs jDuns strictCtor0 nc = .ok () := by
  cases strictCtor0 with
  | true => exact h
  | false => exact checkDeepCode_true_to_false c h (hnr rfl)

private inductive NoRcStack {nc : Bool} (noRcFuns : Src.NatSet) (borrows : BorrowSigs)
    (uniqs : UniqSigs) (duns : DunSigs) (retUniq retDun : Bool) (ctors : List Lam.CtorInfo)
    (known : Lam.Known) (Δ : JCtx) (jUniqs : JUniq) (jDuns : JDun) (strictCtor0 : Bool) :
    Src.NatSet → Fir.Env → Own.Env → List Var → Joins → List Fir.JEntry → List JEntry → Prop where
  | nil (pbrw : Src.NatSet) (ρf : Fir.Env) (ρo : Own.Env) (live : List Var) :
      NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
        pbrw ρf ρo live [] [] []
  | cons {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live lexd captured : List Var}
      {older : Joins} {Δd : JCtx} {Γd : DeepCtx} {ef : Fir.JEntry} {eo : JEntry}
      {jf : List Fir.JEntry} {jo : List JEntry}
      (entry : DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun ctors known
        Δ Δd pbrw Γd lexd captured jf ef eo jUniqs jDuns strictCtor0)
      (noRcBody : checkNoRcCode noRcFuns (if ef.isRec then Δd.insert ef.id captured else Δd)
        (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body
        borrows uniqs duns retUniq retDun ctors known jUniqs jDuns nc = .ok ())
      (oview : CaptureView eo.env ρo lexd live)
      (fview : ∀ x, x ∈ lexd → ef.env.get? x = ρf.get? x)
      (tail : NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
        Γd.ctx.pbrw ef.env eo.env lexd older jf jo) :
      NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
        pbrw ρf ρo live ((ef.id, lexd) :: older) (ef :: jf) (eo :: jo)

private theorem NoRcStack.toDeep {nc : Bool} {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool} {ctors : List Lam.CtorInfo}
    {known : Lam.Known} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Var}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo) :
    DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo := by
  induction h with
  | nil pbrw ρf ρo live => exact .nil pbrw ρf ρo live
  | cons entry _ oview fview _ ih => exact .cons entry oview fview ih

private theorem NoRcStack.bind {nc : Bool} {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool} {ctors : List Lam.CtorInfo}
    {known : Lam.Known} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Var}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo)
    (x : Var) (v : RVal) (w : Fir.Val) (hx : x ∉ live) :
    NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw (ρf.insert x w) (ρo.insert x v) (live ++ [x]) lex Jf Jo := by
  cases h with
  | nil => exact .nil _ _ _ _
  | cons entry hnr oview fview tail =>
    refine .cons entry hnr (oview.bind x v hx) (fun y hy => ?_) tail
    have hne : y ≠ x := fun he => hx (he ▸ oview.order.subset hy)
    rw [Src.NatMap.get?_insert_ne _ _ hne]
    exact fview y hy

private theorem NoRcStack.pbrwMono {nc : Bool} {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool} {ctors : List Lam.CtorInfo}
    {known : Lam.Known} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    {pbrw pbrw' : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Var}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo)
    (hsub : ∀ y, pbrw.contains y = true → pbrw'.contains y = true) :
    NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw' ρf ρo live lex Jf Jo := by
  cases h with
  | nil => exact .nil _ _ _ _
  | cons entry hnr oview fview tail =>
    exact .cons { entry with pbrwSub := fun y hy => hsub y (entry.pbrwSub y hy) } hnr oview fview tail

private theorem NoRcStack.extend {nc : Bool} {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool} {ctors : List Lam.CtorInfo}
    {known : Lam.Known} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Var}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo)
    {j : Fir.JoinId} {captured : List Var} (hfresh : ∀ e, e ∈ Jf → e.id ≠ j) :
    NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known
      (Δ.insert j captured) jUniqs jDuns strictCtor0 pbrw ρf ρo live lex Jf Jo := by
  induction h with
  | nil pbrw ρf ρo live => exact .nil pbrw ρf ρo live
  | cons entry hnr oview fview tail ih =>
    have hne : _ ≠ j := hfresh _ List.mem_cons_self
    refine .cons { entry with
      here := by rw [Src.NatMap.get?_insert_ne _ _ hne]; exact entry.here
      agree := fun e he => by
        rw [Src.NatMap.get?_insert_ne _ _ (hfresh e (List.mem_cons_of_mem _ he))]
        exact entry.agree e he } hnr oview fview
      (ih (fun e he => hfresh e (List.mem_cons_of_mem _ he)))

private theorem NoRcStack.lookup {nc : Bool} {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool} {ctors : List Lam.CtorInfo}
    {known : Lam.Known} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    {functions : Signatures}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Var}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {j : Fir.JoinId} {ef : Fir.JEntry} {restf : List Fir.JEntry}
    (hst : NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo)
    (hsc : StackScope functions live lex Jf)
    (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ lexd captured older Δd Γd eo resto,
      lookupJ j Jo = some (eo, resto) ∧
      DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun ctors known
        Δ Δd pbrw Γd lexd captured restf ef eo jUniqs jDuns strictCtor0 ∧
      checkNoRcCode noRcFuns (if ef.isRec then Δd.insert ef.id captured else Δd)
        (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body
        borrows uniqs duns retUniq retDun ctors known jUniqs jDuns nc = .ok () ∧
      CaptureView eo.env ρo lexd live ∧
      (∀ x, x ∈ lexd → ef.env.get? x = ρf.get? x) ∧
      NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
        Γd.ctx.pbrw ef.env eo.env lexd older restf resto ∧
      EntryScope functions lexd restf ef ∧
      StackScope functions lexd older restf := by
  revert hsc hl
  induction hst with
  | nil _ _ _ _ => intro _ hl; simp [Fir.lookupJ] at hl
  | @cons pbrw ρf ρo live lexd captured older Δd Γd ef₀ eo₀ jf jo entry hnr oview fview tail ih =>
    intro hsc hl
    obtain ⟨_, _, escope, tscope⟩ := StackScope.cons_inv hsc
    unfold Fir.lookupJ at hl
    by_cases hEq : ef₀.id = j
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨_, _, _, _, _, _, _, ?_, entry, hnr, oview, fview, tail, escope, tscope⟩
      simp [lookupJ, entry.id, hEq]
    · simp only [hEq, ↓reduceIte] at hl
      obtain ⟨lexd', captured', older', Δd', Γd', eo', resto', hlo, ent, hnr', ov, fv, tl, es, ts⟩ :=
        ih tscope hl
      refine ⟨lexd', captured', older', Δd', Γd', eo', resto', ?_,
        { ent with pbrwSub := fun y hy => entry.pbrwSub y (ent.pbrwSub y hy) }, hnr',
        ov.trans oview, fun x hx => (fv x hx).trans (fview x (ov.order.subset hx)),
        tl, es, ts⟩
      simp [lookupJ, entry.id, hEq, hlo]

private theorem NoRcStack.after_stack {nc : Bool} {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {retUniq retDun : Bool} {ctors : List Lam.CtorInfo}
    {known : Lam.Known} {Δ Δd : JCtx} {pbrw : Src.NatSet} {Γd : DeepCtx}
    {lexd captured : List Var} {older : Joins} {jf : List Fir.JEntry} {jo : List JEntry}
    {ef : Fir.JEntry} {eo : JEntry} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (entry : DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun ctors known
      Δ Δd pbrw Γd lexd captured jf ef eo jUniqs jDuns strictCtor0)
    (hnr : checkNoRcCode noRcFuns (if ef.isRec then Δd.insert ef.id captured else Δd)
      (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns nc = .ok ())
    (tail : NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      Γd.ctx.pbrw ef.env eo.env lexd older jf jo)
    (hnodup : lexd.Nodup) (hfresh : fresh lexd ef.params = true)
    (vs : List RVal) (ws : List Fir.Val) :
    NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known
      (if ef.isRec then Δd.insert ef.id captured else Δd) jUniqs jDuns strictCtor0
      (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])).ctx.pbrw
      (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs)
      (lexd ++ ef.params) (if ef.isRec then (ef.id, lexd) :: older else older)
      (ef.after jf) (eo.after jo) := by
  have restrict : ∀ {pbrw' : Src.NatSet} {ρf' : Fir.Env} {ρo' : Own.Env} {live' : List Var}
      {lex' : Joins} {Jf' : List Fir.JEntry} {Jo' : List JEntry},
      NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
        pbrw' ρf' ρo' live' lex' Jf' Jo' →
      (∀ e, e ∈ Jf' → Δd.get? e.id = Δ.get? e.id) →
      NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δd jUniqs jDuns strictCtor0
        pbrw' ρf' ρo' live' lex' Jf' Jo' := by
    intro pbrw' ρf' ρo' live' lex' Jf' Jo' h hagr
    induction h with
    | nil p ρf ρo l => exact .nil p ρf ρo l
    | cons ent hnr' ov fv tl ih =>
      refine .cons { ent with
        here := (hagr _ List.mem_cons_self).trans ent.here
        agree := fun e he => (ent.agree e he).trans (hagr e (List.mem_cons_of_mem _ he)).symm }
        hnr' ov fv (ih (fun e he => hagr e (List.mem_cons_of_mem _ he)))
  have tailD := restrict tail entry.agree
  have hpbrwEq : (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])).ctx.pbrw =
      Γd.ctx.pbrw := rfl
  rw [hpbrwEq]
  have hstackBind : ∀ {Δ' : JCtx} {pbrw' : Src.NatSet} {ρf' : Fir.Env} {ρo' : Own.Env}
      {live' : List Var} {lex' : Joins} {Jf' : List Fir.JEntry} {Jo' : List JEntry},
      NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ' jUniqs jDuns strictCtor0
        pbrw' ρf' ρo' live' lex' Jf' Jo' →
      live'.Nodup →
      fresh live' ef.params = true →
      NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known Δ' jUniqs jDuns strictCtor0
        pbrw' (Fir.bindAll ρf' ef.params ws) (Own.bindAll ρo' ef.params vs) (live' ++ ef.params)
        lex' Jf' Jo' := by
    intro Δ' pbrw' ρf' ρo' live' lex' Jf' Jo' h hnd' hf
    cases h with
    | nil => exact .nil _ _ _ _
    | cons ent hnr' ov fv tl =>
      refine .cons ent hnr'
        ⟨ov.order.trans (List.sublist_append_left live' ef.params), fresh_nodup_append hnd' hf, fun x hx => by
          rw [get_bindAll_untouched _ _ _ _ (fresh_avoids hf (ov.order.subset hx))]
          exact ov.agree x hx⟩
        (fun x hx => ?_) tl
      rw [Fir.Proof.bindAll_get_notin (fresh_avoids hf (ov.order.subset hx))]
      exact fv x hx
  unfold Fir.JEntry.after JEntry.after
  rw [entry.isRec, entry.params]
  cases hrec : ef.isRec with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hstackBind tailD hnodup hfresh
  | true =>
    simp only [↓reduceIte]
    have tailE := tailD.extend (captured := captured) entry.fresh
    have hrecO : eo.isRec = true := entry.isRec.trans hrec
    have entRec : DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun ctors known
        (Δd.insert ef.id captured) Δd Γd.ctx.pbrw Γd lexd captured jf
        { ef with charged := true, isRec := true } { eo with charged := true, isRec := true } jUniqs jDuns strictCtor0 :=
      { entry with
        charged := rfl
        isRec := rfl
        typed := by simpa [hrec] using entry.typed
        pbrwSub := fun _ hy => hy
        here := Src.NatMap.get?_insert_self ..
        agree := fun e he => by rw [Src.NatMap.get?_insert_ne _ _ (entry.fresh e he)] }
    have hnrRec : checkNoRcCode noRcFuns (Δd.insert ef.id captured)
        (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body
        borrows uniqs duns retUniq retDun ctors known jUniqs jDuns nc = .ok () := by
      simpa [hrec] using hnr
    have htop : NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun ctors known
        (Δd.insert ef.id captured) jUniqs jDuns strictCtor0 Γd.ctx.pbrw ef.env eo.env lexd
        ((ef.id, lexd) :: older)
        ({ ef with charged := true, isRec := true } :: jf)
        ({ eo with charged := true, isRec := true } :: jo) :=
      .cons entRec (by simpa [hrec] using hnrRec) (CaptureView.declare eo.env lexd hnodup) (fun _ _ => rfl) tailE
    have hres := hstackBind htop hnodup hfresh
    simpa only [entry.params] using hres

private theorem noRc_bindAll_get_entryUniqueParams {y : Var} :
    ∀ (ρ : Own.Env) (ps : List Var) (us : List Bool) (vs : List RVal),
      ps.Nodup → vs.length = ps.length → y ∈ Ctx.entryUniqueParams ps us →
      ∃ v, (Own.bindAll ρ ps vs).get? y = some v ∧ v ∈ selectUniqueVals [] us vs
  | _, [], _, _, _, _, hm => by simp [Ctx.entryUniqueParams] at hm
  | _, _ :: _, [], _, _, _, hm => by simp [Ctx.entryUniqueParams] at hm
  | _, _ :: _, false :: _, [], _, hlen, _ => by simp at hlen
  | _, _ :: _, true :: _, [], _, hlen, _ => by simp at hlen
  | ρ, p :: ps, false :: us, u :: vs, hnd, hlen, hm => by
    simp only [Ctx.entryUniqueParams] at hm
    simp only [Own.bindAll, selectUniqueVals]
    exact noRc_bindAll_get_entryUniqueParams (ρ.insert p u) ps us vs (List.nodup_cons.mp hnd).2
      (by simpa using hlen) hm
  | ρ, p :: ps, true :: us, u :: vs, hnd, hlen, hm => by
    obtain ⟨hpNot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [Ctx.entryUniqueParams, List.mem_cons] at hm
    simp only [Own.bindAll, selectUniqueVals]
    rcases hm with rfl | hm'
    · refine ⟨u, ?_, List.mem_cons_self⟩
      rw [get_bindAll_untouched _ _ _ _ hpNot, Src.NatMap.get?_insert_self]
    · obtain ⟨v, hv, hmem⟩ :=
        noRc_bindAll_get_entryUniqueParams (ρ.insert p u) ps us vs hnd' (by simpa using hlen) hm'
      exact ⟨v, hv, List.mem_cons_of_mem u hmem⟩

private theorem noRc_entryUniqueParams_zipAnd_sub :
    ∀ (ps : List Var) (us ds : List Bool) (y : Var),
      y ∈ Ctx.entryUniqueParams ps (zipAnd us ds) → y ∈ Ctx.entryUniqueParams ps us
  | [], _, _, _, h => by simp [Ctx.entryUniqueParams] at h
  | _ :: _, [], _, _, h => by simp [zipAnd, Ctx.entryUniqueParams] at h
  | _ :: _, _ :: _, [], _, h => by simp [zipAnd, Ctx.entryUniqueParams] at h
  | p :: ps, u :: us, d :: ds, y, h => by
    cases u with
    | false =>
      simp only [zipAnd, Bool.false_and, Ctx.entryUniqueParams] at h ⊢
      exact noRc_entryUniqueParams_zipAnd_sub ps us ds y h
    | true =>
      cases d with
      | false =>
        simp only [zipAnd, Bool.and_false, Ctx.entryUniqueParams] at h ⊢
        exact List.mem_cons_of_mem _ (noRc_entryUniqueParams_zipAnd_sub ps us ds y h)
      | true =>
        simp only [zipAnd, Bool.and_true, Ctx.entryUniqueParams, List.mem_cons] at h ⊢
        rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (noRc_entryUniqueParams_zipAnd_sub ps us ds y h')

private theorem noRc_takeOwnedUniqueArgs_nil_nil : ∀ (Γ : Ctx) (args : List Arg),
    Γ.takeOwnedUniqueArgs [] [] args = Γ.takeArgs args
  | _, [] => rfl
  | _, .lit _ :: as => noRc_takeOwnedUniqueArgs_nil_nil _ as
  | _, .erased :: as => noRc_takeOwnedUniqueArgs_nil_nil _ as
  | Γ, .var x :: as => by
    simp only [Ctx.takeOwnedUniqueArgs, Ctx.takeArgs, Ctx.takeArg]
    cases Γ.take x <;> simp [bind, Except.bind, noRc_takeOwnedUniqueArgs_nil_nil]

/-- Jump target `DeepOwnedState` builder parameterized by the exact looked-up `DeepOwnedEntry`
from `NoRcStack.lookup`, so the resulting `(Δb, Γb)` matches `NoRcStack.after_stack` definitionally. -/
private theorem noRc_jump_of_entry {nc : Bool} {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ Γ₁ Γ₂ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ Δd : JCtx} {Γd : DeepCtx}
    {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    {j : Fir.JoinId} {captured lexd : List Var} {older : Joins} {args : List Arg}
    {ef : Fir.JEntry} {restf : List Fir.JEntry} {eo : JEntry} {resto : List JEntry}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    (_hΔ : Δ.get? j = some captured)
    (h1 : Γ.takeOwnedUniqDunArgs [] (jUniqs.getD j [])
        (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) args = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂)
    {msg : String} (h3 : Γ₂.ctx.closed msg = .ok ())
    (hl : Fir.lookupJ j Jf = some (ef, restf))
    (entry : DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun ctors K
      Δ Δd Γ.ctx.pbrw Γd lexd captured restf ef eo jUniqs jDuns strictCtor0)
    (oview : CaptureView eo.env ρo lexd live)
    (fview : ∀ x, x ∈ lexd → ef.env.get? x = ρf.get? x)
    (tail : DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors K Δ jUniqs jDuns strictCtor0
      Γd.ctx.pbrw ef.env eo.env lexd older restf resto)
    (escope : EntryScope functions lexd restf ef)
    (tscope : StackScope functions lexd older restf) :
    ∃ vs ws,
      Own.evalArgs ρo args = some vs ∧
      Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧
      (ws.length = ef.params.length →
        ∃ owned',
          DeepOwnedState functions H external (lexd ++ ef.params)
            (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id []))
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned'
            (if ef.isRec then (ef.id, lexd) :: older else older)
            (if ef.isRec then Δd.insert ef.id captured else Δd)
            (ef.after restf) (eo.after resto)
            borrows uniqs duns retUniq retDun ctors K iso .leaf [] jUniqs jDuns strictCtor0 ∧
          scopeOk functions (lexd ++ ef.params) (stackArities (ef.after restf)) ef.body = true) := by
  have hid := Fir.lookupJ_id hl
  obtain ⟨h1c, _⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx h1
  obtain ⟨h2c, _⟩ := DeepCtx.takeVars_ctx h2
  have h1jmp : (if (jUniqs.getD j []).isEmpty then Γ.ctx.takeArgs args
      else Γ.ctx.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁.ctx := by
    cases hju : jUniqs.getD j [] with
    | nil =>
      rw [hju] at h1c
      simpa only [List.isEmpty_nil, ↓reduceIte, ← noRc_takeOwnedUniqueArgs_nil_nil] using h1c
    | cons _ _ => simpa only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hju] using h1c
  obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hUv, havArgs⟩ :=
    takeOwnedUniqueArgs_jmp_sem st.flat h1jmp
  have hDv := takeOwnedUniqDunArgs_deepUniq st.dunOk hvs h1
  obtain ⟨cvs, owned₂, hcvs, havail, inv₂, hs₂, hw₂⟩ := takeVars_sem inv₁ h2c
  obtain ⟨toks₂, htok₂, hr₂⟩ := inv₂.roots
  have hnil := closed_nil htok₂ h3
  subst hnil
  have ho₂ := EnvRoots.nil_inv hr₂
  subst ho₂
  obtain ⟨skeys, hsk, hsroots⟩ := st.flat.slotRoots
  have hsnil := (hsk.same (hw₂.trans hw₁).rset).closed_nil (closed_rset h3)
  subst hsnil
  have hsv := EnvRoots.nil_inv hsroots
  subst hsv
  have hvsNoIso : ∀ k, iso k → ∀ v, v ∈ vs → v ≠ .loc k := fun k hk =>
    evalArgs_avoid (fun y hy => st.isoNoVar k hk y hy) havArgs hvs
  refine ⟨vs, ws, hvs, hws, hds.length, fun hlen => ?_⟩
  let p : Var → Bool := fun c => !Γd.ctx.isImm c
  have hsubC : ∀ c, c ∈ captured → c ∈ lexd := entry.sub
  have hsav : ∀ c, c ∈ lexd → eo.env.get? c = ρo.get? c := oview.agree
  obtain ⟨cvsF, hcF, hsF⟩ := EnvRoots.filter p hcvs (fun c hc hpc => by
    have hi : Γd.ctx.isImm c = true := by simpa [p] using hpc
    obtain ⟨v, _, hv, _, himm, _, _, _⟩ := entry.imm c hi
    exact ⟨v, by rw [← hsav c (hsubC c hc)]; exact hv, himm⟩)
  have hfilt : ∀ c, c ∈ captured.filter p → c ∈ lexd := fun c hc => hsubC c ((List.mem_filter.mp hc).1)
  have hnlex : lexd.Nodup := oview.captured_nodup
  have hfreshF : fresh (captured.filter p) ef.params = true := fresh_mono escope.1 hfilt
  have hnodupE : (Γd.ctx.entered captured ef.params).Nodup :=
    fresh_nodup_append (entry.nodup.filter p) hfreshF
  have hcF' : EnvRoots eo.env (captured.filter p) cvsF := hcF.congr (fun c hc => hsav c (hfilt c hc))
  have hvlen : vs.length = ef.params.length := hds.length.trans hlen
  have hroots : EnvRoots (Own.bindAll eo.env eo.params vs) (Γd.ctx.entered captured ef.params)
      (cvsF ++ vs) := by
    rw [entry.params]; exact hcF'.bindAll ef.params vs hvlen hfreshF
  have hrefs : SameRefs owned (cvsF ++ vs) := by
    have h0 : SameRefs owned (vs ++ cvsF) :=
      hs₁.trans (SameRefs.append (SameRefs.refl vs) (hs₂.trans (by simpa using hsF)))
    exact h0.trans (SameRefs.comm vs cvsF)
  have hbal : Balance H external ((cvsF ++ vs) ++ []) := by
    simpa using hrefs.balance (by simpa using st.flat.counts)
  have hdenF : EnvDen H (captured.filter p) ef.env eo.env := by
    intro c hc
    have hcC : c ∈ captured := (List.mem_filter.mp hc).1
    obtain ⟨v, w, hv, hw, hd⟩ := inv₁.den c (havail c hcC)
    exact ⟨v, w, by rw [hsav c (hsubC c hcC)]; exact hv, by rw [fview c (hsubC c hcC)]; exact hw, hd⟩
  have hdenB := hdenF.bindAll ef.params hds hvlen
  have hbody : ∀ x, x ∈ lexd → (Own.bindAll eo.env eo.params vs).get? x = eo.env.get? x ∧
      (Fir.bindAll ef.env ef.params ws).get? x = ef.env.get? x := by
    intro x hx
    have hnp : x ∉ ef.params := fresh_avoids escope.1 hx
    refine ⟨?_, Fir.Proof.bindAll_get_notin hnp⟩
    rw [entry.params]; exact get_bindAll_untouched eo.env ef.params vs x hnp
  let us := jUniqs.getD ef.id []
  let ds := jDuns.getD ef.id []
  have hus_eq : us = jUniqs.getD j [] := by simp [us, hid]
  have hds_eq : ds = jDuns.getD j [] := by simp [ds, hid]
  have htokB := Ctx.Tokens.enterWith Γd.ctx captured ef.params us hnodupE
  have hown : ∀ y, (Γd.ctx.enterWith captured ef.params us).own.contains y = true →
      y ∈ Γd.ctx.entered captured ef.params := fun y hy => Ctx.ownHas_ofList hnodupE hy
  have hbrwB : ∀ y, (Γd.ctx.enterWith captured ef.params us).brw.get? y = none := fun _ => rfl
  have hbindParamMem : ∀ y v, y ∈ ef.params → (Own.bindAll eo.env eo.params vs).get? y = some v →
      v ∈ vs := by
    intro y v hy hv
    have hget : ∀ (ρ : Own.Env) (ps : List Var) (vals : List RVal),
        vals.length = ps.length → y ∈ ps → (Own.bindAll ρ ps vals).get? y = some v → v ∈ vals := by
      intro ρ ps
      induction ps generalizing ρ with
      | nil => intro _ _ hm; cases hm
      | cons q qs ih =>
        intro vals hlen' hm hv'
        cases vals with
        | nil => simp at hlen'
        | cons u us' =>
          by_cases hq : y ∈ qs
          · exact List.mem_cons_of_mem _ (ih (ρ.insert q u) us' (by simpa using hlen') hq hv')
          · rcases List.mem_cons.mp hm with rfl | hq'
            · simp only [Own.bindAll] at hv'
              rw [get_bindAll_untouched _ _ _ _ hq, Src.NatMap.get?_insert_self] at hv'
              cases hv'; exact List.mem_cons_self
            · exact absurd hq' hq
    rw [entry.params] at hv
    exact hget eo.env ef.params vs hvlen hy hv
  have hnodupAll := fresh_nodup_append hnlex escope.1
  have hpsNodup : ef.params.Nodup := (List.nodup_append.mp hnodupAll).2.1
  let Γb := Γd.enterWith captured ef.params us ds
  have hflat : OwnedState functions H external (lexd ++ ef.params) Γb.ctx
      (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) (cvsF ++ vs)
      [] .leaf [] [] borrows uniqs retUniq ctors K (fun _ => False) .leaf [] jUniqs strictCtor0 := by
    refine ⟨fun y hy => ?_, ⟨_, htokB, hroots⟩, ⟨[], Ctx.SlotKeys.empty rfl, rfl⟩, hbal,
      fun y hy => ?_, hnodupAll, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
      fun y e hy => ?_, fun _ _ hc => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hc,
      fun _ _ _ _ hp => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hp,
      fun _ _ _ hc => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hc,
      fun _ _ _ _ _ _ hp => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hp,
      fun y hy => ?_, fun _ _ _ hrs => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hrs,
      IsoClosed.empty _, fun _ h => False.elim h,
      fun _ h => False.elim h, .nil _ _ _ _, .nil _,
      fun y hy => Ctx.enterWith_dunSubUniq hy,
      fun y hy => by
        simp only [Γb, Ctx.isDun, DeepCtx.enterWith, Ctx.enterWith,
          zipAnd_nil_right, Ctx.entryUniqueParams_nil_right, List.foldl_nil, contains_interSet,
          Bool.and_eq_true] at hy
        obtain ⟨v, _, hv, _, _, himmU, _, _⟩ := entry.imm y hy.1
        exact ⟨v, by rw [(hbody y (entry.immIn y hy.1)).1]; exact hv,
          DunVal.of_immUniq (himmU hy.2)⟩⟩
    · simp only [Γb, DeepCtx.enterWith, Ctx.avail_eq, Ctx.borrowed_eq, hbrwB, Bool.or_eq_true,
        decide_eq_true_eq] at hy
      rcases hy with ((hi | hp) | hb) | hpb
      · obtain ⟨v, w, hv, hw, _, _, _, hall⟩ := entry.imm y hi
        obtain ⟨h1', h2'⟩ := hbody y (entry.immIn y hi)
        exact ⟨v, w, by rw [h1']; exact hv, by rw [h2']; exact hw, hall H⟩
      · have hm : y ∈ Γd.ctx.entered captured ef.params := htokB.mem hp
        rw [entry.params]; exact hdenB y hm
      · simp at hb
      · have hpbΓ : Γ.ctx.isPbrw y = true := entry.pbrwSub y hpb
        obtain ⟨v, w, hv, hw, hd⟩ := st.flat.den y (by simp [Ctx.avail_eq, hpbΓ])
        have hlex := entry.pbrwIn y hpb
        obtain ⟨h1', h2'⟩ := hbody y hlex
        exact ⟨v, w, by rw [h1', hsav y hlex]; exact hv, by rw [h2', fview y hlex]; exact hw, hd⟩
    · simp only [Γb, DeepCtx.enterWith, Ctx.known_eq, hbrwB, Option.isSome_none, Bool.or_false,
        Bool.or_eq_true] at hy
      rcases hy with (hi | ho) | hpb
      · exact List.mem_append_left _ (entry.immIn y hi)
      · rcases List.mem_append.mp (hown y ho) with hm | hm
        · exact List.mem_append_left _ (hfilt y hm)
        · exact List.mem_append_right _ hm
      · exact List.mem_append_left _ (entry.pbrwIn y hpb)
    · obtain ⟨v, _, hv, _, himm, _, _, _⟩ := entry.imm y hy
      exact ⟨v, by rw [(hbody y (entry.immIn y hy)).1]; exact hv, himm⟩
    · simp [Γb, DeepCtx.enterWith, Ctx.borrowed_eq, hbrwB] at hy
    · have hpbΓ : Γ.ctx.isPbrw y = true := entry.pbrwSub y hy
      obtain ⟨v, hv, hreach⟩ := st.flat.pbrwOk y hpbΓ
      have hlex := entry.pbrwIn y hy
      exact ⟨v, by rw [(hbody y hlex).1, hsav y hlex]; exact hv, hreach⟩
    · simp [Γb, DeepCtx.enterWith, hbrwB] at hy
    · simp only [Γb, DeepCtx.enterWith, Ctx.isUniq, Ctx.enterWith, Ctx.contains_foldl_insert_unit,
        contains_interSet, Bool.and_eq_true] at hy
      rcases hy with ⟨hi, hu⟩ | hparam
      · obtain ⟨v, _, hv, _, _, himmU, _, _⟩ := entry.imm y hi
        exact ⟨(fun hc => by simp only [Γb, DeepCtx.enterWith, Ctx.isImm, Ctx.enterWith] at hc; rw [hi] at hc; cases hc),
          v, by rw [(hbody y (entry.immIn y hi)).1]; exact hv, (himmU hu).toUniqVal⟩
      · have hyP : y ∈ ef.params := Ctx.entryUniqueParams_mem hparam
        have hyNotLex : y ∉ lexd := fun hx => fresh_avoids escope.1 hx hyP
        have hyNotPbrw : (Γd.ctx.enterWith captured ef.params us).isPbrw y = false := by
          cases hpb : Γd.ctx.isPbrw y with
          | false => exact hpb
          | true => exact absurd (entry.pbrwIn y hpb) hyNotLex
        have hyTok : (Γd.ctx.enterWith captured ef.params us).tokens y = 1 := by
          rw [← htokB.count y]
          have hm : y ∈ Γd.ctx.entered captured ef.params := List.mem_append_right _ hyP
          have := Ctx.count_nodup hnodupE (y := y)
          simpa [hm] using this
        obtain ⟨v, hv, hvU⟩ := noRc_bindAll_get_entryUniqueParams eo.env ef.params us vs hpsNodup hvlen hparam
        rw [hus_eq] at hvU
        have hvu : UniqVal ctors H external ((cvsF ++ vs) ++ []) v strictCtor0 :=
          (hUv v hvU).sameRefs (fun l => by simpa using hrefs l)
        refine ⟨fun _ => ⟨hyTok, hyNotPbrw⟩, v, ?_, hvu⟩
        rw [entry.params]; exact hv
  refine ⟨cvsF ++ vs, ⟨hflat, st.isoClosed, fun k hk y hy => ?_,
    fun _ _ _ hs => by simp [DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.contains, Src.NatMap.get?] at hs,
    fun y hy => ?_, fun y hy => ?_,
    entry.after_stack tail hnlex escope.1 vs ws, StackScope.after escope tscope⟩,
    by rw [stackArities_after]; exact escope.2⟩
  · simp only [DeepCtx.enterWith, Ctx.avail_eq, Ctx.borrowed_eq, Bool.or_eq_true,
      decide_eq_true_eq] at hy
    rcases hy with ((hi | hp) | hb) | hpb
    · obtain ⟨v, _, hv, _, himm, _, _, _⟩ := entry.imm y hi
      rw [(hbody y (entry.immIn y hi)).1, hv]
      intro hEq; cases hEq; exact himm k rfl
    · have hm : y ∈ Γd.ctx.entered captured ef.params := htokB.mem hp
      rcases List.mem_append.mp hm with hm' | hm'
      · have hcC : y ∈ captured := (List.mem_filter.mp hm').1
        rw [(hbody y (hfilt y hm')).1, hsav y (hfilt y hm')]
        exact st.isoNoVar k hk y (hw₁.avail (havail y hcC))
      · intro hEq
        exact hvsNoIso k hk (.loc k) (hbindParamMem y (.loc k) hm' hEq) rfl
    · rw [hbrwB] at hb; cases hb
    · have hpbΓ : Γ.ctx.isPbrw y = true := entry.pbrwSub y hpb
      have hlex := entry.pbrwIn y hpb
      rw [(hbody y hlex).1, hsav y hlex]
      exact st.isoNoVar k hk y (by simp [Ctx.avail_eq, hpbΓ])
  · simp only [DeepCtx.isDun, DeepCtx.enterWith, Ctx.isUniq, Ctx.enterWith,
      Ctx.contains_foldl_insert_unit, contains_interSet, Bool.and_eq_true] at hy ⊢
    rcases hy with ⟨hi, hd⟩ | hparam
    · obtain ⟨_, _, _, _, _, _, hdu, _⟩ := entry.imm y hi
      exact Or.inl ⟨hi, (hdu hd).1⟩
    · exact Or.inr (noRc_entryUniqueParams_zipAnd_sub ef.params us ds y hparam)
  · simp only [DeepCtx.isDun, DeepCtx.enterWith, Ctx.contains_foldl_insert_unit,
      contains_interSet, Bool.and_eq_true] at hy
    rcases hy with ⟨hi, hd⟩ | hparam
    · obtain ⟨v, _, hv, _, himm, _, hdu, _⟩ := entry.imm y hi
      refine ⟨v, by rw [(hbody y (entry.immIn y hi)).1]; exact hv, ?_⟩
      exact ⟨(hdu hd).2.toUniqVal, fun _ hr => False.elim (ReachFromVal.imm_false himm hr)⟩
    · obtain ⟨v, hv, hvD⟩ :=
        noRc_bindAll_get_entryUniqueParams eo.env ef.params (zipAnd us ds) vs hpsNodup hvlen hparam
      rw [hus_eq, hds_eq] at hvD
      have hdv0 := hDv v hvD
      refine ⟨v, by rw [entry.params]; exact hv, ?_⟩
      exact ⟨hdv0.1.sameRefs (fun l => by simpa using hrefs l), hdv0.2⟩

/-! ## Dynamic `@[no_rc]` Operational Execution Theorem -/

/-- Well-checked `@[no_rc]` function map predicate extracted from `checkSemanticNoRc`. -/
private def NoRcFunsChecked (F : Fir.Program) (candidate : Src.NatMap Code)
    (noRcFuns : Src.NatSet) (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (jUniqsMap : Src.NatMap JUniq) (jDunsMap : Src.NatMap JDun) (nc : Bool) : Prop :=
  ∀ f, f < F.size → noRcFuns.contains f = true →
    ∃ fd body, F.fun? f = some fd ∧ candidate.get? f = some body ∧
      eraseCode body = fd.body ∧
      checkNoRcCode noRcFuns .leaf
        (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
          (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
        body borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
        F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) nc = .ok ()

private theorem noRc_eval_and_call {nc strictCtor0 : Bool} {F : Fir.Program} {candidate : Src.NatMap Code}
    {noRcFuns : Src.NatSet} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun}
    (domain : contractProgramDomain F = true)
    (pins : BoolPinsOk F)
    (bodies : BodiesDeepChecked F candidate borrows uniqs duns strictCtor0 nc)
    (noRcChecked : NoRcFunsChecked F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap nc) :
    ∀ (k : Nat),
      (∀ {H : Heap nc} {external : Nat → Nat} {iso : Nat → Prop} {retUniq retDun : Bool}
         {live : List Var} {Γ : DeepCtx} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun}
         {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
         {slots : Src.NatMap RVal} {slotVals : List RVal}
         {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry} (c : Code),
        DeepOwnedState (signatures F) H external live Γ ρf ρo owned lex Δ Jf Jo
          borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0 →
        NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun F.ctors F.known Δ jUniqs jDuns strictCtor0
          Γ.ctx.pbrw ρf ρo live lex Jf Jo →
        scopeOk (signatures F) live (stackArities Jf) (eraseCode c) = true →
        checkNoRcCode noRcFuns Δ Γ c borrows uniqs duns retUniq retDun F.ctors F.known
          jUniqs jDuns nc = .ok () →
        (strictCtor0 = false → codeNoStaticReset c) →
        Fir.eval F k ρf Jf (eraseCode c) ≠ .stuck →
        NoRcEval { source := F, bodies := candidate, borrows, uniqs } noRcFuns k ρo Jo H c slots) ∧
      (∀ {f : Fir.FunId} (_ : f < F.size) (_ : noRcFuns.contains f = true)
         {H : Heap nc} {external : Nat → Nat} {iso : Nat → Prop}
         {vs : List RVal} {ws : List Fir.Val},
        Sem.Forall2 (Proof.Den H) vs ws →
        Balance H external (selectOwnedVals (borrows.getD f []) vs) →
        (∀ v, v ∈ selectBorrowedVals (borrows.getD f []) vs → ReachableFrom H external v) →
        (∀ v, v ∈ selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 vs →
          UniqVal F.ctors H external (selectOwnedVals (borrows.getD f []) vs) v strictCtor0) →
        (∀ v, v ∈ selectUniqueVals (borrows.getD f [])
          (zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) vs →
          DeepUniqVal F.ctors H external (selectOwnedVals (borrows.getD f []) vs) v strictCtor0) →
        IsoClosed H iso →
        (∀ l, iso l → ∀ v, v ∈ vs → v ≠ .loc l) →
        Fir.evalCall F k f ws ≠ .stuck →
        NoRcEvalCall { source := F, bodies := candidate, borrows, uniqs } noRcFuns k f vs H) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    have callNow : ∀ {f : Fir.FunId} (_ : f < F.size) (_ : noRcFuns.contains f = true)
        {H : Heap nc} {external : Nat → Nat} {iso : Nat → Prop}
        {vs : List RVal} {ws : List Fir.Val},
        Sem.Forall2 (Proof.Den H) vs ws →
        Balance H external (selectOwnedVals (borrows.getD f []) vs) →
        (∀ v, v ∈ selectBorrowedVals (borrows.getD f []) vs → ReachableFrom H external v) →
        (∀ v, v ∈ selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 vs →
          UniqVal F.ctors H external (selectOwnedVals (borrows.getD f []) vs) v strictCtor0) →
        (∀ v, v ∈ selectUniqueVals (borrows.getD f [])
          (zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) vs →
          DeepUniqVal F.ctors H external (selectOwnedVals (borrows.getD f []) vs) v strictCtor0) →
        IsoClosed H iso →
        (∀ l, iso l → ∀ v, v ∈ vs → v ≠ .loc l) →
        Fir.evalCall F k f ws ≠ .stuck →
        NoRcEvalCall { source := F, bodies := candidate, borrows, uniqs } noRcFuns k f vs H := by
      intro f hf hnr H external iso vs ws hd hb hbrw huniq hdun hisoC hisoArgs hns
      unfold NoRcEvalCall
      obtain ⟨fd, body, hfd, hbody, her, hcheck⟩ := noRcChecked f hf hnr
      simp only [hfd, hbody]
      by_cases har : vs.length = fd.params.length
      · simp only [har, ↓reduceIte]
        cases k with
        | zero => trivial
        | succ k' =>
          obtain ⟨_, hfresh, hscope⟩ := contractProgramDomain_function domain hf hfd
          have st0 := deepOwnedState_entry_exact (signatures F) H external
            (fd.params.map (·.1)) (borrows.getD f []) (uniqs.getD f ([], false)).1
            (duns.getD f ([], false)).1 vs ws hd (by simp [har]) hfresh hb hbrw
            borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
            F.ctors F.known iso strictCtor0 huniq hdun hisoC hisoArgs
            (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
          have hwar : ws.length = fd.params.length := hd.length.symm.trans har
          have hnsBody : Fir.eval F k' (Fir.bindAll .leaf (fd.params.map (·.1)) ws) [] (eraseCode body) ≠ .stuck := by
            rw [Fir.evalCall_of F (k' + 1) hfd, Fir.callFun] at hns
            simp only [hwar, ↓reduceIte, Sem.later] at hns
            rw [her]; exact hns
          have hnoResBody : strictCtor0 = false → codeNoStaticReset body := by
            intro hsc
            obtain ⟨body', _, _, hget', _, hdeepB⟩ := bodies f fd hf hfd
            have : body' = body := Option.some.inj (hget'.symm.trans hbody); subst body'
            rw [hsc] at hdeepB
            exact checkDeepCode_false_noStaticReset body hdeepB
          exact (ih k' (Nat.lt_succ_self k')).1 body st0 (.nil _ _ _ _) (by rw [her]; exact hscope)
            hcheck hnoResBody hnsBody
      · simp only [har, ↓reduceIte]
    have evalNow : ∀ (m : Nat) {H : Heap nc} {external : Nat → Nat} {iso : Nat → Prop}
        {retUniq retDun : Bool} {live : List Var} {Γ : DeepCtx} {Δ : JCtx}
        {jUniqs : JUniq} {jDuns : JDun} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
        {slots : Src.NatMap RVal} {slotVals : List RVal}
        {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry} (c : Code),
        c.size + jweight Jo ≤ m →
        DeepOwnedState (signatures F) H external live Γ ρf ρo owned lex Δ Jf Jo
          borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0 →
        NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun F.ctors F.known Δ jUniqs jDuns strictCtor0
          Γ.ctx.pbrw ρf ρo live lex Jf Jo →
        scopeOk (signatures F) live (stackArities Jf) (eraseCode c) = true →
        checkNoRcCode noRcFuns Δ Γ c borrows uniqs duns retUniq retDun F.ctors F.known
          jUniqs jDuns nc = .ok () →
        (strictCtor0 = false → codeNoStaticReset c) →
        Fir.eval F k ρf Jf (eraseCode c) ≠ .stuck →
        NoRcEval { source := F, bodies := candidate, borrows, uniqs } noRcFuns k ρo Jo H c slots := by
      intro m
      induction m using Nat.strongRecOn with
      | _ m ihm =>
        intro H external iso retUniq retDun live Γ Δ jUniqs jDuns ρf ρo owned slots slotVals
          lex Jf Jo c hm st hns hscope hchk hnoRes hnonstuck
        cases c with
        | act a body =>
          cases a with
          | inc x n =>
            simp [checkNoRcCode, throw, throwThe, MonadExceptOf.throw] at hchk
          | dec x =>
            unfold checkNoRcCode at hchk
            cases hdunX : Γ.isDun x with
            | false => simp [hdunX, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hchk
            | true =>
              simp only [hdunX, ↓reduceIte, bind, Except.bind] at hchk
              cases hdec : Γ.dec x with
              | error _ => simp [hdec] at hchk
              | ok Γ' =>
                simp only [hdec] at hchk
                obtain ⟨vx, H', owned', hvx, hpfd, hact, st'⟩ := noRc_dec_pureFree st hdunX hdec
                have hpbrw : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
                  have hctx := (DeepCtx.dec_ctx hdec).1
                  unfold Ctx.dec at hctx
                  cases ht : Γ.ctx.take x with
                  | error _ => simp [ht] at hctx
                  | ok Γ₁ => simp only [ht, Except.ok.injEq] at hctx; rw [← hctx]; exact (Ctx.take_weaker ht).pbrw
                unfold NoRcEval
                refine ⟨vx, H', hvx, hpfd, hact, ?_⟩
                exact ihm (body.size + jweight Jo) (by simp only [Code.size] at hm; omega)
                  body (Nat.le_refl _) st' (by rw [hpbrw]; exact hns) hscope hchk hnoRes hnonstuck
        | ensureUnique dst src body =>
          simp [checkNoRcCode, throw, throwThe, MonadExceptOf.throw] at hchk
        | reset s x ctor fields uniq body =>
          unfold checkNoRcCode at hchk
          cases uniq with
          | false => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hchk
          | true =>
            simp only [↓reduceIte, bind, Except.bind] at hchk
            cases hdunX : Γ.isDun x with
            | false => simp [hdunX, throw, throwThe, MonadExceptOf.throw] at hchk
            | true =>
              simp only [hdunX, ↓reduceIte] at hchk
              cases hres : Γ.reset F.ctors s x ctor fields true F.known with
              | error _ => simp [hres] at hchk
              | ok Γ' =>
                simp only [hres] at hchk
                have hallow : true = true → strictCtor0 = true := by
                  intro _
                  cases hsc : strictCtor0 with
                  | true => rfl
                  | false => exact absurd (hnoRes hsc).1 (by decide)
                obtain ⟨sv, H', owned', slotVals', hev, st', _, _⟩ := deep_reset_step st hres hallow
                have hresParts :
                    ctor.fieldless = false ∧
                    (∃ Γ₁, Γ.ctx.take x = .ok Γ₁) ∧
                    (∀ y, Γ.ctx.pbrw.contains y = true → Γ'.ctx.pbrw.contains y = true) := by
                  unfold DeepCtx.reset at hres
                  cases h1 : (Fir.CtorInfo.ofKey F.ctors ctor.key == some ctor) with
                  | false => simp [h1, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
                  | true =>
                    simp only [h1, ↓reduceIte] at hres
                    cases h2 : (F.known.natZero == some ctor.key || F.known.natSucc == some ctor.key) with
                    | true => simp [h2, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
                    | false =>
                      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hres
                      cases h3 : Ctx.validReuseCtor ctor with
                      | none => simp [h3, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hres
                      | some cls =>
                        simp only [h3] at hres
                        cases h4 : Γ.ctx.rset.contains s with
                        | true => simp [h4, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
                        | false =>
                          simp only [h4, Bool.false_eq_true, ↓reduceIte] at hres
                          cases h5 : (Γ.ctx.ctorOf.get? x == some ctor.key) with
                          | false => simp [h5, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
                          | true =>
                            simp only [h5, ↓reduceIte] at hres
                            cases h6 : (fields.length == ctor.arity) with
                            | false => simp [h6, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
                            | true =>
                              simp only [h6, ↓reduceIte] at hres
                              cases h7 : Γ.ctx.isImm x with
                              | true => simp [h7, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
                              | false =>
                                simp only [h7, Bool.false_eq_true, ↓reduceIte] at hres
                                cases h8 : (true && !Γ.ctx.isUniq x) with
                                | true => simp [h8, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hres
                                | false =>
                                  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hres
                                  obtain ⟨Γ₁, ht, hres1⟩ := except_bind_ok hres
                                  obtain ⟨Γ₂, hpr, hres2⟩ := except_bind_ok hres1
                                  have hEq := except_pure_ok hres2
                                  subst hEq
                                  have htc : Γ.ctx.take x = .ok Γ₁.ctx := (DeepCtx.take_ctx ht).1
                                  have hp1 : Γ₁.ctx.pbrw = Γ.ctx.pbrw := (Ctx.take_weaker htc).pbrw
                                  have hp2 : ∀ Γa Γb fs idx,
                                      DeepCtx.promoteResetFieldsDun Γ x ctor.key (Γ.isDun x) idx fs Γa = .ok Γb →
                                      Γb.ctx.pbrw = Γa.ctx.pbrw := by
                                    intro Γa Γb fs
                                    induction fs generalizing Γa Γb with
                                    | nil =>
                                      intro idx hp; simp [DeepCtx.promoteResetFieldsDun] at hp; rw [← hp]
                                    | cons f rest ihf =>
                                      intro idx hp
                                      cases f with
                                      | none => exact ihf _ _ _ hp
                                      | some v =>
                                        simp only [DeepCtx.promoteResetFieldsDun] at hp
                                        cases h1' : (v == x) with
                                        | true => simp [h1', throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hp
                                        | false =>
                                          simp only [h1', Bool.false_eq_true, ↓reduceIte] at hp
                                          cases h2' : (Γ.ctx.projOf.get? v == some (x, ctor.key, idx)) with
                                          | false => simp [h2', throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hp
                                          | true =>
                                            simp only [h2', ↓reduceIte] at hp
                                            cases h3' : Γ.ctx.avail v with
                                            | false => simp [h3', throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hp
                                            | true =>
                                              simp only [h3', ↓reduceIte] at hp
                                              have hstep := ihf _ _ _ hp
                                              rw [hstep]
                                              split
                                              · rfl
                                              · split <;> rfl
                                  refine ⟨(validReuseCtor_props h3).2, ⟨Γ₁.ctx, htc⟩, fun y hy => ?_⟩
                                  change Γ₂.ctx.pbrw.contains y = true
                                  rw [hp2 Γ₁ Γ₂ fields 0 hpr, hp1]; exact hy
                obtain ⟨hnotfl, ⟨Γ₁c, htc⟩, hpbrwSub⟩ := hresParts
                have hevInv : ∃ l b H₁,
                    ρo.get? x = some (.loc l) ∧
                    H.cell? l = some (.live 1 .dyn b) ∧
                    Rc.reuseCell H l (resetShell ctor) = some (sv, H₁) ∧
                    let deadFields := (b.fields.zipIdx).filterMap fun (u, j) =>
                      if !Nat.testBit (fieldsMask fields) j then some u else none
                    Rc.dropAll H₁ deadFields = some H' := by
                  have hev0 := hev
                  unfold evalResetMask at hev0
                  simp only [hnotfl, Bool.false_eq_true, ↓reduceIte] at hev0
                  cases hvx : ρo.get? x with
                  | none => simp [hvx] at hev0
                  | some vx =>
                    simp only [hvx] at hev0
                    cases vx with
                    | lit _ | ctor0 _ | erased => simp at hev0
                    | loc l =>
                      cases hcl : H.cell? l with
                      | none => simp [hcl] at hev0
                      | some cell =>
                        cases cell with
                        | dead => simp [hcl] at hev0
                        | live rc m b =>
                          cases rc with
                          | zero => simp [hcl] at hev0
                          | succ rc' =>
                            cases rc' with
                            | succ _ => simp [hcl] at hev0
                            | zero =>
                              cases m with
                              | static => simp [hcl] at hev0
                              | dyn =>
                                simp only [hcl] at hev0
                                cases hru : Rc.reuseCell H l (resetShell ctor) with
                                | none => simp [hru] at hev0
                                | some pair =>
                                  obtain ⟨sv₁, H₁⟩ := pair
                                  rw [hru] at hev0
                                  change Sem.Result.ofOption ((Rc.dropAll H₁ ((b.fields.zipIdx).filterMap fun (u, j) =>
                                      if !Nat.testBit (fieldsMask fields) j then some u else none)).map (sv₁, ·)) =
                                    .ok (sv, H') at hev0
                                  cases hdr : Rc.dropAll H₁ ((b.fields.zipIdx).filterMap fun (u, j) =>
                                      if !Nat.testBit (fieldsMask fields) j then some u else none) with
                                  | none =>
                                    rw [hdr] at hev0
                                    cases hev0
                                  | some H₂ =>
                                    rw [hdr] at hev0
                                    simp only [Option.map_some, Sem.Result.ofOption,
                                      Sem.Result.ok.injEq, Prod.mk.injEq] at hev0
                                    obtain ⟨rfl, rfl⟩ := hev0
                                    exact ⟨l, b, H₁, rfl, hcl, hru, hdr⟩
                obtain ⟨l, b, H₁, hvx, hcl, hreuse, hdropH'⟩ := hevInv
                obtain ⟨vx, hvxD, hdX⟩ := st.dunOk x hdunX
                have : vx = .loc l := Option.some.inj (hvxD.symm.trans hvx); subst vx
                obtain ⟨vx1, _, owned₁, hvx1, _, _, _, hs1, _⟩ := take_sem st.flat.takeInv htc
                have : vx1 = .loc l := Option.some.inj (hvx1.symm.trans hvx); subst vx1
                have hsame0 : SameRefs (owned ++ slotVals) (.loc l :: (owned₁ ++ slotVals)) := by
                  intro k0; rw [Rc.refsIn_append, hs1 k0]; simp [Rc.refsIn, Rc.refsIn_append]; omega
                have hb0 : Balance H external (.loc l :: (owned₁ ++ slotVals)) :=
                  hsame0.balance st.flat.counts
                have hdX0 : DeepUniqVal F.ctors H external (.loc l :: (owned₁ ++ slotVals)) (.loc l) strictCtor0 :=
                  ⟨hdX.1.sameRefs hsame0, hdX.2⟩
                let liveFields := (b.fields.zipIdx 0).filterMap fun (u', j) =>
                  if Nat.testBit (fieldsMask fields) j then some u' else none
                let deadFields := (b.fields.zipIdx 0).filterMap fun (u', j) =>
                  if !Nat.testBit (fieldsMask fields) j then some u' else none
                obtain ⟨H₂, hpfd, hdrop2, _, _⟩ :=
                  DeepUniqVal.reset_field_after_drop (liveFields := liveFields) (deadFields := deadFields)
                    hb0 hdX0 hcl hreuse
                    (fun k0 => by rw [Rc.refsIn_append]; exact (refsIn_zipIdx_partition (fieldsMask fields) b.fields 0 k0).symm)
                    (fun u' hu' => zipIdx_filterMap_mem_fst (fun j => Nat.testBit (fieldsMask fields) j) hu')
                    (fun u' hu' => zipIdx_filterMap_mem_fst (fun j => !Nat.testBit (fieldsMask fields) j) hu')
                have hH2Eq : H₂ = H' := Option.some.inj (hdrop2.symm.trans hdropH')
                subst H₂
                unfold NoRcEval
                refine ⟨rfl, ?_⟩
                rw [hev]
                refine ⟨⟨l, b, H₁, hvx, hcl, hreuse, hpfd, hdropH'⟩, ?_⟩
                exact ihm (body.size + jweight Jo) (by simp only [Code.size] at hm; omega)
                  body (Nat.le_refl _) st' (hns.pbrwMono hpbrwSub) hscope hchk
                  (fun hf => (hnoRes hf).2) hnonstuck
        | reuse x s ctor args uniq body =>
          unfold checkNoRcCode at hchk
          cases uniq with
          | false => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hchk
          | true =>
            simp only [↓reduceIte, bind, Except.bind] at hchk
            cases hreu : Γ.reuse F.ctors x s ctor args true F.known with
            | error _ => simp [hreu] at hchk
            | ok Γ' =>
              simp only [hreu] at hchk
              simp only [eraseCode, scopeOk, Bool.and_eq_true] at hscope
              obtain ⟨⟨hfresh, _⟩, hscopeK⟩ := hscope
              have hfresh' : x ∉ live := by simpa using hfresh
              rw [eraseCode, Fir.eval_bindRhs F k ρf Jf x (.ctor ctor args) (eraseCode body)
                (fun _ _ h => by cases h)] at hnonstuck
              rcases fir_rhs_pure F ρf (.ctor ctor args) rfl with hst | ⟨w, hevF⟩
              · rw [hst] at hnonstuck; exact absurd rfl hnonstuck
              · rw [hevF, Sem.Result.bind_ok] at hnonstuck
                obtain ⟨sv, v, H', owned', slotVals', hsv, hev, st', _, _⟩ :=
                  deep_reuse_step st hfresh' hreu hevF
                have hpbrw : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
                  obtain ⟨_, _, _, Γ₂, _, _, htad, hEq⟩ := DeepCtx.reuse_ctx hreu
                  have htc := (DeepCtx.takeArgsCheckDun_ctx htad).1
                  have hp2 : Γ₂.ctx.pbrw = Γ.ctx.pbrw := (Ctx.takeArgs_weaker htc).pbrw
                  rw [hEq]; exact hp2
                unfold NoRcEval
                refine ⟨rfl, ?_⟩
                simp only [hsv, hev]
                exact ihm (body.size + jweight Jo) (by simp only [Code.size] at hm; omega)
                  body (Nat.le_refl _) st' (by rw [hpbrw]; exact hns.bind x v w hfresh')
                  hscopeK hchk hnoRes hnonstuck
        | dropSlot s body =>
          unfold checkNoRcCode at hchk
          cases hrs : Γ.ctx.rset.get? s with
          | none => simp [hrs, throw, throwThe, MonadExceptOf.throw] at hchk
          | some p =>
            obtain ⟨cls, u⟩ := p
            cases u with
            | false => simp [hrs, throw, throwThe, MonadExceptOf.throw] at hchk
            | true =>
              simp only [hrs, bind, Except.bind] at hchk
              cases hds : Γ.dropSlot s with
              | error _ => simp [hds] at hchk
              | ok Γ' =>
                simp only [hds] at hchk
                obtain ⟨sv, H', slotVals', hsv, hpfd, hev, st'⟩ := noRc_dropSlot_pureFree st hrs hds
                have hpbrw : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
                  obtain ⟨hctx, _⟩ := DeepCtx.dropSlot_ctx hds
                  unfold Ctx.dropSlot at hctx
                  cases hc : Γ.ctx.rset.contains s with
                  | false => simp [hc, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hctx
                  | true => simp [hc, pure, Except.pure] at hctx; rw [← hctx]
                unfold NoRcEval
                refine ⟨sv, H', hsv, hpfd, hev, ?_⟩
                exact ihm (body.size + jweight Jo) (by simp only [Code.size] at hm; omega)
                  body (Nat.le_refl _) st' (by rw [hpbrw]; exact hns) hscope hchk hnoRes hnonstuck
        | bind x r body =>
          unfold checkNoRcCode at hchk
          cases hkn : Γ.ctx.known x with
          | true => simp [hkn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hchk
          | false =>
            simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hchk
            have parts : x ∉ live ∧ rhsIn (signatures F) live r = true ∧
                scopeOk (signatures F) (live ++ [x]) (stackArities Jf) (eraseCode body) = true := by
              simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using hscope
            obtain ⟨hx, hr, hc'⟩ := parts
            by_cases hcall : ∃ f args, r = .call f args
            · obtain ⟨f, args, rfl⟩ := hcall
              cases hfnr : noRcFuns.contains f with
              | false => simp [hfnr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hchk
              | true =>
                simp only [hfnr, ↓reduceIte, bind, Except.bind] at hchk
                cases hbs : Γ.bindStepDeepN x (.call f args) borrows uniqs duns F.ctors nc F.known.natSucc with
                | error _ => simp [hbs] at hchk
                | ok Γ' =>
                  simp only [hbs] at hchk
                  have hs : (signatures F).lookup f = some args.length ∧ args.all (argIn live) = true := by
                    simpa [rhsIn, Bool.and_eq_true] using hr
                  obtain ⟨fd, hf, _, _⟩ := signatures_lookup hs.1
                  let bs := borrows.getD f []
                  let us := (uniqs.getD f ([], false)).1
                  let retU := (uniqs.getD f ([], false)).2
                  let ds := (duns.getD f ([], false)).1
                  let retD := (duns.getD f ([], false)).2
                  have hbc : Γ.bindStepDeep x (.call f args) borrows uniqs duns F.ctors nc = .ok Γ' := by
                    rw [DeepCtx.bindStepDeepN_of_none
                      (succProj_of_not_proj (fun _ _ _ h => by cases h))] at hbs
                    exact hbs
                  simp only [DeepCtx.bindStepDeep] at hbc
                  obtain ⟨Γ₁, ht, hbc'⟩ := except_bind_ok hbc
                  obtain ⟨⟨⟩, hchkB, hΓ⟩ := except_bind_ok hbc'
                  have hΓ := except_pure_ok hΓ
                  subst hΓ
                  obtain ⟨htC, hsub1D⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx ht
                  obtain ⟨hclrCtx, hclrSubD, hclrBrw⟩ := DeepCtx.clearBorrowedUniqDun_ctx Γ₁ bs args
                  let Γ₂ : DeepCtx := (Γ₁.clearBorrowedUniqDun bs args).release
                  have hΓ₂ctx : Γ₂.ctx = (Γ₁.ctx.clearBorrowedUniq bs args).release := by
                    simp only [Γ₂, DeepCtx.release, hclrCtx]
                  obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hbrw, huniq, havArgs⟩ :=
                    takeOwnedUniqueArgs_call_sem st.flat htC hchkB
                  have hle₁ : ∀ l, refsIn l owned₁ ≤ refsIn l owned := fun l => by
                    have := hs₁ l; rw [Rc.refsIn_append] at this; omega
                  have hwkClr := Ctx.clearBorrowedUniq_weaker Γ₁.ctx bs args
                  have hownClr := Ctx.clearBorrowedUniq_own Γ₁.ctx bs args
                  obtain ⟨toks₁, htok₁, hroots₁⟩ := inv₁.roots
                  have hrootsClr : ∃ toks, Ctx.Tokens (Γ₁.ctx.clearBorrowedUniq bs args) toks ∧ EnvRoots ρo toks owned₁ :=
                    ⟨toks₁, htok₁.same hownClr.1 hownClr.2, hroots₁⟩
                  have pre₁ := st.flat.pre.weaker (hwkClr.trans hw₁) hrootsClr hle₁
                  have pre₂ := pre₁.release
                  have hbal_call : Balance H (holdRoots external (owned₁ ++ slotVals)) (selectOwnedVals bs vs) := by
                    apply balance_hold.mp
                    refine SameRefs.balance ?_ st.flat.counts
                    intro l; simp only [Rc.refsIn_append, hs₁ l]; dsimp only [bs]; omega
                  have hdunCall : ∀ v, v ∈ selectUniqueVals bs (zipAnd us ds) vs →
                      DeepUniqVal F.ctors H (holdRoots external (owned₁ ++ slotVals))
                        (selectOwnedVals bs vs) v strictCtor0 := by
                    intro v hv
                    obtain ⟨hvU, hvD⟩ := noRc_selectUniqueVals_zipAnd bs us ds vs v hv
                    have huCall := huniq v hvU
                    have hd0 := takeOwnedUniqDunArgs_deepUniq st.dunOk hvs ht v hvD
                    refine ⟨huCall, fun q hrq => ?_⟩
                    obtain ⟨bq, hcq, hextq, hleaf⟩ := hd0.2 q hrq
                    refine ⟨bq, hcq, ?_, hleaf⟩
                    simp only [holdRoots]
                    cases hrq with
                    | root hvEq =>
                      subst hvEq
                      obtain ⟨_, _, hextCall, _, _⟩ := huCall
                      exact hextCall
                    | @step p rc' m' bp' _ _ hcp' hmq' =>
                      have hbalQ := st.flat.counts q
                      have hdynQ : dynCount H q = 1 := by simp [dynCount, hcq]
                      have hposE : 0 < edgeCount H q := by
                        have h1 := Rc.refsIn_fields_le hcp' q
                        have h2 := Rc.refsIn_pos hmq'
                        omega
                      have hleQ := hle₁ q
                      rw [Rc.refsIn_append] at hbalQ ⊢
                      omega
                  let keepDun : Var → Prop := fun y => Γ₂.isDun y = true
                  let isoC : Nat → Prop := fun l => st.localIso keepDun l ∨ pre₂.localPriv l
                  have hisoC_closed : IsoClosed H isoC :=
                    IsoClosed.union (st.localIso_closed keepDun)
                      pre₂.localPriv_closed
                  have hprivArgs : ∀ l, pre₂.localPriv l → ∀ v, v ∈ vs → v ≠ .loc l := by
                    intro l hl v hv hEq; subst hEq
                    rcases hl with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hvz⟩ | ⟨z, vz, _, hzd, hzi, hvz, hrz⟩
                    · exact False.elim hp
                    · rcases noRc_evalArgs_mem_split bs hvs (.loc l) hv with hownV | ⟨a, hma, ha⟩
                      · obtain ⟨skeys, hsk, hsroots⟩ := st.flat.slotRoots
                        have hrs0 : Γ.ctx.rset.get? s = some (cls, u) := by
                          rw [← (hwkClr.trans hw₁).rset]; exact hrs
                        obtain ⟨sv, hsv, hcase⟩ := st.flat.rsetOk s cls u hrs0
                        have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
                        rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, _, _, hrefsL⟩
                        · cases hc0
                        · cases hEq'
                          have hmS : RVal.loc l ∈ slotVals :=
                            hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
                          have hp1 := Rc.refsIn_pos hmS
                          have hp2 := Rc.refsIn_pos hownV
                          rw [Rc.refsIn_append, hs₁ l, Rc.refsIn_append] at hrefsL; dsimp only [bs] at hp2; omega
                      · cases a with
                        | lit _ | erased => simp [Own.evalArg] at ha
                        | var y =>
                          have hbrwY := noRc_checkCallBorrowed_zip hchkB y hma
                          obtain ⟨skeys, hsk, hsroots⟩ := st.flat.slotRoots
                          have hrs0 : Γ.ctx.rset.get? s = some (cls, u) := by
                            rw [← (hwkClr.trans hw₁).rset]; exact hrs
                          obtain ⟨sv, hsv, hcase⟩ := st.flat.rsetOk s cls u hrs0
                          have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
                          rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, hextL, hedgeL, hrefsL⟩
                          · cases hc0
                          · cases hEq'
                            have hmS : RVal.loc l ∈ slotVals :=
                              hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
                            have hpS := Rc.refsIn_pos hmS
                            simp only [Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
                            rcases hbrwY with (hi | hpb) | htk
                            · obtain ⟨u', hu', himm⟩ := st.flat.immOk y (by rw [← hw₁.isImm y]; exact hi)
                              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                              exact himm l rfl
                            · obtain ⟨u', hu', hreach⟩ := st.flat.pbrwOk y (by rw [← hw₁.isPbrw y]; exact hpb)
                              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                              exact ReachableFrom.not_of_zero hextL hedgeL hreach
                            · have hpO := Rc.refsIn_pos (hroots₁.member (htok₁.mem htk) ha)
                              rw [Rc.refsIn_append, hs₁ l, Rc.refsIn_append] at hrefsL; omega
                    · rcases noRc_evalArgs_mem_split bs hvs (.loc l) hv with hownV | ⟨a, hma, ha⟩
                      · obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
                        have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
                        obtain ⟨_, _, _, _, hrefsL⟩ := hvu
                        have hrefs0 : refsIn l (owned ++ slotVals) = 1 := by
                          obtain ⟨_, v0, hv0, hvu0⟩ := st.flat.uniqOk z ((hwkClr.trans hw₁).isUniq z huz)
                          have : v0 = .loc l := Option.some.inj (hv0.symm.trans hvz); subst this
                          obtain ⟨_, _, _, _, hr0⟩ := hvu0; exact hr0
                        have hp1 := Rc.refsIn_pos hownV
                        rw [Rc.refsIn_append, hs₁ l, Rc.refsIn_append] at hrefs0
                        rw [Rc.refsIn_append] at hrefsL; dsimp only [bs] at hp1; omega
                      · cases a with
                        | lit _ | erased => simp [Own.evalArg] at ha
                        | var y =>
                          have hneYZ : y ≠ z := fun hEq => by
                            subst hEq
                            exact Ctx.clearBorrowedUniq_avoids Γ₁.ctx bs args huz hiz (.var y)
                              (List.mem_filterMap.mpr ⟨(true, .var y), hma, rfl⟩) rfl
                          have hbrwY := noRc_checkCallBorrowed_zip hchkB y hma
                          obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
                          have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
                          obtain ⟨_, _, hextL, hedgeL, hrefsL⟩ := hvu
                          simp only [Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
                          rcases hbrwY with (hi | hpb) | htk
                          · obtain ⟨u', hu', himm⟩ := st.flat.immOk y (by rw [← hw₁.isImm y]; exact hi)
                            have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                            exact himm l rfl
                          · obtain ⟨u', hu', hreach⟩ := st.flat.pbrwOk y (by rw [← hw₁.isPbrw y]; exact hpb)
                            have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                            exact ReachableFrom.not_of_zero hextL hedgeL hreach
                          · have hyMem : y ∈ toks₁ := htok₁.mem htk
                            have hzTok : Γ₁.ctx.tokens z = 1 := by
                              have h1 := (hmeta hiz).1
                              change (Γ₁.ctx.clearBorrowedUniq bs args).tokens z = 1 at h1
                              rw [Ctx.tokens_eq, hownClr.1] at h1; exact h1
                            have hzMem : z ∈ toks₁ := htok₁.mem (by omega)
                            have h2 := envRoots_distinct_ne hroots₁ hneYZ hyMem hzMem ha hvz
                            rw [Rc.refsIn_append] at hrefsL; omega
                    · have hzd₁ : (Γ₁.ctx.clearBorrowedUniq bs args).isDun z = true := hzd
                      have hzi₁ : (Γ₁.ctx.clearBorrowedUniq bs args).isImm z = false := hzi
                      rcases noRc_evalArgs_mem_split bs hvs (.loc l) hv with hownV | ⟨a, hma, ha⟩
                      · exact st.flat.callArg_avoid_dun (hwkClr.trans hw₁) (htok₁.same hownClr.1 hownClr.2)
                          hroots₁ (fun k => by have := hs₁ k; rw [Rc.refsIn_append] at this; exact this)
                          hzd₁ hzi₁ hvz hrz hownV
                      · cases a with
                        | lit _ | erased => simp [Own.evalArg] at ha
                        | var y =>
                          have hiy := Ctx.clearBorrowedUniq_dun_imm Γ₁.ctx bs args hzd₁ hzi₁ y
                            (List.mem_filterMap.mpr ⟨_, hma, by simp⟩)
                          obtain ⟨u', hu', himm⟩ := st.flat.immOk y (by rw [← hw₁.isImm y]; exact hiy)
                          have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                          exact himm l rfl
                  have hisoC_args : ∀ l, isoC l → ∀ v, v ∈ vs → v ≠ .loc l := by
                    intro l hl v hv hEq; subst hEq
                    rcases hl with hloc | hpriv
                    · rcases hloc with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨y, vy, hky, hyd, hni, hvy, hrl⟩
                      · obtain ⟨a, hma, ha⟩ := noRc_evalArgs_mem_arg hvs (.loc l) hv
                        cases a with
                        | lit _ | erased => simp [Own.evalArg] at ha
                        | var z => exact st.isoNoVar l hp z (havArgs z hma) ha
                      · obtain ⟨a, hma, ha⟩ := noRc_evalArgs_mem_arg hvs (.loc l) hv
                        cases a with
                        | lit _ | erased => simp [Own.evalArg] at ha
                        | var z => exact st.avail_avoid_slot hrs hsl z (havArgs z hma) ha
                      · obtain ⟨i, a, hiA, ha⟩ := noRc_evalArgs_mem_idx hvs (.loc l) hv
                        cases a with
                        | lit _ | erased => simp [Own.evalArg] at ha
                        | var z =>
                          cases hbsi : bs[i]? with
                          | some b =>
                            cases b with
                            | true =>
                              have hex : ∃ y', (Γ₁.clearBorrowedUniqDun bs args).isDun y' = true ∧
                                  (Γ₁.clearBorrowedUniqDun bs args).ctx.isImm y' = false := by
                                refine ⟨y, hky, ?_⟩
                                rw [hclrCtx, hwkClr.isImm y, hw₁.isImm y]; exact hni
                              have hiz1 : Γ₁.ctx.isImm z = true := hclrBrw hex i (.var z) hbsi hiA
                              have hiz0 : Γ.ctx.isImm z = true := by rw [← hw₁.isImm z]; exact hiz1
                              obtain ⟨vz, hvz, himmZ⟩ := st.flat.immOk z hiz0
                              have : vz = .loc l := Option.some.inj (hvz.symm.trans ha); subst vz
                              exact himmZ l rfl
                            | false =>
                              cases hiz0 : Γ.ctx.isImm z with
                              | true =>
                                obtain ⟨vz, hvz, himmZ⟩ := st.flat.immOk z hiz0
                                have : vz = .loc l := Option.some.inj (hvz.symm.trans ha); subst vz
                                exact himmZ l rfl
                              | false =>
                                obtain ⟨htokZ, hbdF⟩ := noRc_takeOwnedUniqDunArgs_owned_idx ht hiA
                                  (by dsimp only [bs] at hbsi; simp [hbsi]) hiz0
                                have hy1 : Γ₁.isDun y = true := hclrSubD y hky
                                have hneYZ : y ≠ z := fun he => by subst he; rw [hy1] at hbdF; cases hbdF
                                exact st.tok_avoid_dun hneYZ htokZ ha hyd hni hvy l hrl rfl
                          | none =>
                            cases hiz0 : Γ.ctx.isImm z with
                            | true =>
                              obtain ⟨vz, hvz, himmZ⟩ := st.flat.immOk z hiz0
                              have : vz = .loc l := Option.some.inj (hvz.symm.trans ha); subst vz
                              exact himmZ l rfl
                            | false =>
                              obtain ⟨htokZ, hbdF⟩ := noRc_takeOwnedUniqDunArgs_owned_idx ht hiA
                                (by dsimp only [bs] at hbsi; simp [hbsi]) hiz0
                              have hy1 : Γ₁.isDun y = true := hclrSubD y hky
                              have hneYZ : y ≠ z := fun he => by subst he; rw [hy1] at hbdF; cases hbdF
                              exact st.tok_avoid_dun hneYZ htokZ ha hyd hni hvy l hrl rfl
                    · exact hprivArgs l hpriv (.loc l) hv rfl
                  have hnsCall : Fir.evalCall F k f ws ≠ .stuck := by
                    rw [eraseCode, Fir.eval_bindCall, hws] at hnonstuck
                    simp only [Sem.Result.ofOption, Sem.Result.bind_ok] at hnonstuck
                    intro hst; rw [hst] at hnonstuck; exact hnonstuck rfl
                  have hcallRel := deep_call_of_smaller (k := k) domain bodies
                    (fun j _ => deep_refines_of domain pins bodies j) hf hds hbal_call hbrw huniq
                    hdunCall hisoC_closed hisoC_args
                  unfold NoRcEval
                  refine ⟨hfnr, ?_⟩
                  rw [hvs]
                  refine ⟨callNow hf hfnr hds hbal_call hbrw huniq hdunCall hisoC_closed hisoC_args hnsCall, ?_⟩
                  cases hevC : evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H with
                  | trap | stuck | timeout | resource _ => trivial
                  | ok p =>
                    obtain ⟨v, H'⟩ := p
                    rw [hevC] at hcallRel
                    cases hfC : Fir.evalCall F k f ws with
                    | stuck => exact absurd hfC hnsCall
                    | timeout | trap | resource _ =>
                      rw [hfC] at hcallRel; cases hcallRel
                    | ok w =>
                      rw [hfC] at hcallRel
                      cases hcallRel with
                      | ok hd' hb' _ hreach' hisoP' hisoC' hretNoIso' hretU' hretD' =>
                        have hnsK : Fir.eval F k (ρf.insert x w) Jf (eraseCode body) ≠ .stuck := by
                          rw [eraseCode, Fir.eval_bindCall, hws] at hnonstuck
                          simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hfC] at hnonstuck
                          exact hnonstuck
                        have hpriv' : PrivPreserved H H' pre₂.localPriv := fun l hl =>
                          ⟨(hisoP' l (Or.inr hl)).1, (hisoP' l (Or.inr hl)).2⟩
                        have pre₃ := pre₂.call (release_borrowed pre₁.epochs) hreach' hpriv'
                        have hbal_after : Balance H' external ((v :: owned₁) ++ slotVals) := by
                          have hr' := balance_resume hb'
                          refine SameRefs.balance ?_ hr'
                          intro l; simp only [List.cons_append, Rc.refsIn_append, Rc.refsIn]; omega
                        have hretNoPriv' : ∀ l, pre₂.localPriv l → v ≠ .loc l :=
                          fun l hl => hretNoIso' l (Or.inr hl)
                        have hsub1U := noRc_takeOwnedUniqDunArgs_dunSubUniq st.dunSubUniq ht
                        have hsub2U := noRc_clearBorrowedUniqDun_dunSubUniq Γ₁ bs args hsub1U
                        let Γres := if retU && retD then Γ₂.addDunOwn x else if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1
                        have buildState :
                            OwnedState (signatures F) H' external (live ++ [x]) Γres.ctx
                              (ρf.insert x w) (ρo.insert x v) (v :: owned₁) [] .leaf [] []
                              borrows uniqs retUniq F.ctors F.known (fun _ => False) slots slotVals
                              jUniqs strictCtor0 →
                            (retU = true → retD = true →
                              DeepUniqVal F.ctors H' external ((v :: owned₁) ++ slotVals) v strictCtor0) →
                            DeepOwnedState (signatures F) H' external (live ++ [x]) Γres
                              (ρf.insert x w) (ρo.insert x v) (v :: owned₁) lex Δ Jf Jo
                              borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals
                              jUniqs jDuns strictCtor0 := by
                          intro flat' hvDun'
                          have hsub' : ∀ y, Γres.isDun y = true → Γres.ctx.isUniq y = true := by
                            intro y hy
                            by_cases hru : retU = true
                            · by_cases hrd : retD = true
                              · simp only [Γres, hru, hrd, Bool.and_true, ↓reduceIte] at hy ⊢
                                by_cases hyx : y = x
                                · subst y; simp [DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn,
                                    Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
                                · simp only [DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert,
                                    Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx] at hy
                                  simp only [DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn,
                                    Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
                                  exact hsub2U y hy
                              · have hrdF : retD = false := Bool.eq_false_iff.mpr hrd
                                simp only [Γres, hru, hrdF, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hy ⊢
                                by_cases hyx : y = x
                                · subst y; simp [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn,
                                    Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
                                · simp only [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn,
                                    Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
                                  exact hsub2U y hy
                            · have hruF : retU = false := Bool.eq_false_iff.mpr hru
                              simp only [Γres, hruF, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hy ⊢
                              exact hsub2U y hy
                          have hdun' : ∀ y, Γres.isDun y = true →
                              ∃ u, (ρo.insert x v).get? y = some u ∧
                                DeepUniqVal F.ctors H' external ((v :: owned₁) ++ slotVals) u strictCtor0 := by
                            apply st.transportDun keepDun flat' (hisoP'.mono (fun _ h => Or.inl h)) hsub'
                            intro y hyd hnim
                            by_cases hyx : y = x
                            · subst y; right
                              refine ⟨v, Src.NatMap.get?_insert_self .., ?_⟩
                              by_cases hru : retU = true
                              · by_cases hrd : retD = true
                                · exact hvDun' hru hrd
                                · have hrdF : retD = false := Bool.eq_false_iff.mpr hrd
                                  simp only [Γres, hru, hrdF, Bool.and_false, Bool.false_eq_true,
                                    ↓reduceIte, DeepCtx.addUniqOwn, DeepCtx.isDun] at hyd
                                  have hx0 := hsub1D x (hclrSubD x hyd)
                                  rw [st.not_isDun_of_fresh hx] at hx0; cases hx0
                              · have hruF : retU = false := Bool.eq_false_iff.mpr hru
                                simp only [Γres, hruF, Bool.false_and, Bool.false_eq_true,
                                  ↓reduceIte, DeepCtx.addOwn, DeepCtx.isDun] at hyd
                                have hx0 := hsub1D x (hclrSubD x hyd)
                                rw [st.not_isDun_of_fresh hx] at hx0; cases hx0
                            · left
                              have hy2 : Γ₂.isDun y = true := by
                                by_cases hru : retU = true
                                · by_cases hrd : retD = true
                                  · simp only [Γres, hru, hrd, Bool.and_true, ↓reduceIte, DeepCtx.isDun,
                                      DeepCtx.addDunOwn, Src.NatSet.insert, Src.NatMap.contains,
                                      Src.NatMap.get?_insert_ne _ _ hyx] at hyd
                                    exact hyd
                                  · have hrdF : retD = false := Bool.eq_false_iff.mpr hrd
                                    simpa [Γres, hru, hrdF, DeepCtx.addUniqOwn, DeepCtx.isDun] using hyd
                                · have hruF : retU = false := Bool.eq_false_iff.mpr hru
                                  simpa [Γres, hruF, DeepCtx.addOwn, DeepCtx.isDun] using hyd
                              have hnim2 : Γ₂.ctx.isImm y = false := by
                                by_cases hru : retU = true
                                · by_cases hrd : retD = true
                                  · simpa [Γres, hru, hrd, DeepCtx.addDunOwn, Ctx.isImm, Ctx.addUniqOwn, Ctx.addOwn] using hnim
                                  · have hrdF : retD = false := Bool.eq_false_iff.mpr hrd
                                    simpa [Γres, hru, hrdF, DeepCtx.addUniqOwn, Ctx.isImm, Ctx.addUniqOwn, Ctx.addOwn] using hnim
                                · have hruF : retU = false := Bool.eq_false_iff.mpr hru
                                  simpa [Γres, hruF, DeepCtx.addOwn, Ctx.isImm, Ctx.addOwn] using hnim
                              have hnim0 : Γ.ctx.isImm y = false := by
                                rw [hΓ₂ctx] at hnim2
                                exact (hw₁.isImm y).symm.trans ((hwkClr.isImm y).symm.trans hnim2)
                              exact ⟨hy2, hsub1D y (hclrSubD y hy2), hnim0, Src.NatMap.get?_insert_ne _ _ hyx⟩
                          have hiso0' : IsoClosed H' iso := by
                            refine ⟨fun l hl => hisoC'.1 l (Or.inl (Or.inl hl)),
                              fun p rc' m' bp' hnp hcp l hl => ?_⟩
                            by_cases hpC : isoC p
                            · have hcp0 := (hisoP' p hpC).1.symm.trans hcp
                              exact st.isoClosed.2 p rc' m' bp' hnp hcp0 l hl
                            · exact hisoC'.2 p rc' m' bp' hpC hcp l (Or.inl (Or.inl hl))
                          have hrsetEq : Γres.ctx.rset = Γ.ctx.rset := by
                            have h2 : Γ₂.ctx.rset = Γ.ctx.rset := by rw [hΓ₂ctx]; exact (hwkClr.trans hw₁).rset
                            by_cases hru : retU = true
                            · by_cases hrd : retD = true
                              · simpa [Γres, hru, hrd, DeepCtx.addDunOwn, Ctx.addUniqOwn] using h2
                              · have hrdF : retD = false := Bool.eq_false_iff.mpr hrd
                                simpa [Γres, hru, hrdF, DeepCtx.addUniqOwn, Ctx.addUniqOwn] using h2
                            · have hruF : retU = false := Bool.eq_false_iff.mpr hru
                              simpa [Γres, hruF, DeepCtx.addOwn, Ctx.addOwn] using h2
                          have hpbrwEq : Γres.ctx.pbrw = Γ.ctx.pbrw := by
                            have h2 : Γ₂.ctx.pbrw = Γ.ctx.pbrw := by rw [hΓ₂ctx]; exact (hwkClr.trans hw₁).pbrw
                            by_cases hru : retU = true
                            · by_cases hrd : retD = true
                              · simpa [Γres, hru, hrd, DeepCtx.addDunOwn, Ctx.addUniqOwn] using h2
                              · have hrdF : retD = false := Bool.eq_false_iff.mpr hrd
                                simpa [Γres, hru, hrdF, DeepCtx.addUniqOwn, Ctx.addUniqOwn] using h2
                            · have hruF : retU = false := Bool.eq_false_iff.mpr hru
                              simpa [Γres, hruF, DeepCtx.addOwn, Ctx.addOwn] using h2
                          refine ⟨flat', hiso0', fun l hl y hy => ?_,
                            fun l hl s hs => st.isoNoSlot l hl s (by rw [← hrsetEq]; exact hs),
                            hsub', hdun', by rw [hpbrwEq]; exact st.stack.bind x v w hx,
                            st.scope.bind x⟩
                          by_cases hyx : y = x
                          · subst y; rw [Src.NatMap.get?_insert_self]
                            intro h; exact hretNoIso' l (Or.inl (Or.inl hl)) (Option.some.inj h)
                          · rw [Src.NatMap.get?_insert_ne _ _ hyx]
                            apply st.isoNoVar l hl y
                            apply (hwkClr.trans hw₁).avail
                            have hav2 : Γ₂.ctx.avail y = true := by
                              by_cases hru : retU = true
                              · by_cases hrd : retD = true
                                · simp only [Γres, hru, hrd, Bool.and_true, ↓reduceIte, DeepCtx.addDunOwn,
                                    Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                                    Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
                                  exact hy
                                · have hrdF : retD = false := Bool.eq_false_iff.mpr hrd
                                  simp only [Γres, hru, hrdF, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                                    DeepCtx.addUniqOwn, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq,
                                    Ctx.isPbrw, Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
                                  exact hy
                              · have hruF : retU = false := Bool.eq_false_iff.mpr hru
                                simp only [Γres, hruF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                                  DeepCtx.addOwn, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq,
                                  Ctx.isPbrw, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
                                exact hy
                            rw [hΓ₂ctx] at hav2
                            have he1 : ∀ z e, (Γ₁.ctx.clearBorrowedUniq bs args).brw.get? z = some e →
                                e ≤ (Γ₁.ctx.clearBorrowedUniq bs args).epoch := fun z e hz => by
                              rw [(hwkClr.trans hw₁).epoch]
                              exact st.flat.epochs z e (by rw [← (hwkClr.trans hw₁).brw]; exact hz)
                            simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                              Ctx.release, Bool.or_eq_true] at hav2 ⊢
                            rcases hav2 with ((hi | htk) | hb) | hpb
                            · exact Or.inl (Or.inl (Or.inl hi))
                            · exact Or.inl (Or.inl (Or.inr htk))
                            · have := he1 y ((Γ₁.ctx.clearBorrowedUniq bs args).epoch + 1) (eq_of_beq hb); omega
                            · exact Or.inr hpb
                        have st' : DeepOwnedState (signatures F) H' external (live ++ [x]) Γres
                            (ρf.insert x w) (ρo.insert x v) (v :: owned₁) lex Δ Jf Jo
                            borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals
                            jUniqs jDuns strictCtor0 := by
                          by_cases hru : retU = true
                          · have hvU : UniqVal F.ctors H' external ((v :: owned₁) ++ slotVals) v strictCtor0 := by
                              have hvU0 := hretU' hru
                              cases hvEq : v with
                              | lit _ | erased => trivial
                              | ctor0 c => simpa [hvEq, UniqVal] using hvU0
                              | loc l =>
                                rw [hvEq] at hvU0
                                obtain ⟨b, hc, hextH, hedge, _⟩ := hvU0
                                simp only [holdRoots, Rc.refsIn_append] at hextH
                                exact ⟨b, hc, by omega, hedge,
                                  by simp only [List.cons_append, Rc.refsIn_append, Rc.refsIn, ↓reduceIte]; omega⟩
                            have hflat0 := pre₃.bindUniqOwned hx hd' hbal_after hvU
                              (fun l hl => hretNoPriv' l (pre₂.localPrivK_of_privPreserved pre₃ hpriv' hl))
                            have hctxMatch : Γres.ctx = (Γ₁.ctx.clearBorrowedUniq bs args).release.addUniqOwn x := by
                              by_cases hrd : retD = true
                              · simp [Γres, hru, hrd, DeepCtx.addDunOwn, hΓ₂ctx]
                              · have hrdF : retD = false := Bool.eq_false_iff.mpr hrd
                                simp [Γres, hru, hrdF, DeepCtx.addUniqOwn, hΓ₂ctx]
                            refine buildState (by rw [hctxMatch]; exact hflat0) (fun _ hrd => ?_)
                            have hdR := hretD' hrd
                            refine ⟨hvU, fun q hrq => ?_⟩
                            obtain ⟨bq, hcq, hextH, hleaf⟩ := hdR.2 q hrq
                            simp only [holdRoots] at hextH
                            exact ⟨bq, hcq, by omega, hleaf⟩
                          · have hruF : retU = false := Bool.eq_false_iff.mpr hru
                            have hflat0 := pre₃.bindOwned hx hd' hbal_after
                              (fun l hl => hretNoPriv' l (pre₂.localPrivK_of_privPreserved pre₃ hpriv' hl))
                            have hctxMatch : Γres.ctx = (Γ₁.ctx.clearBorrowedUniq bs args).release.addOwn x 1 := by
                              simp [Γres, hruF, DeepCtx.addOwn, hΓ₂ctx]
                            exact buildState (by rw [hctxMatch]; exact hflat0) (fun h => absurd h hru)
                        have hpbrwRes : Γres.ctx.pbrw = Γ.ctx.pbrw := by
                          have h2 : Γ₂.ctx.pbrw = Γ.ctx.pbrw := by rw [hΓ₂ctx]; exact (hwkClr.trans hw₁).pbrw
                          by_cases hru : retU = true
                          · by_cases hrd : retD = true
                            · simpa [Γres, hru, hrd, DeepCtx.addDunOwn, Ctx.addUniqOwn] using h2
                            · have hrdF : retD = false := Bool.eq_false_iff.mpr hrd
                              simpa [Γres, hru, hrdF, DeepCtx.addUniqOwn, Ctx.addUniqOwn] using h2
                          · have hruF : retU = false := Bool.eq_false_iff.mpr hru
                            simpa [Γres, hruF, DeepCtx.addOwn, Ctx.addOwn] using h2
                        exact ihm (body.size + jweight Jo) (by simp only [Code.size] at hm; omega)
                          body (Nat.le_refl _) st' (by rw [hpbrwRes]; exact hns.bind x v w hx)
                          hc' hchk hnoRes hnsK
            · have hn : ∀ f args, r ≠ .call f args := fun f args h => hcall ⟨f, args, h⟩
              have hArrPart : ∀ (op : Src.ArrOp) (args : List Arg),
                  r = .prim (.arr op) args → arrOpNoRcOk Γ op args = true := by
                intro op args heq; subst heq
                cases haok : arrOpNoRcOk Γ op args with
                | false => simp [haok, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hchk
                | true => rfl
              have hbindStep : ∃ Γ', Γ.bindStepDeepN x r borrows uniqs duns F.ctors nc F.known.natSucc = .ok Γ' ∧
                  checkNoRcCode noRcFuns Δ Γ' body borrows uniqs duns retUniq retDun F.ctors F.known
                    jUniqs jDuns nc = .ok () := by
                cases r with
                | call f args => exact absurd rfl (hn f args)
                | arg _ | ctor _ _ | proj _ _ _ =>
                  simp only [bind, Except.bind] at hchk
                  cases hbs : Γ.bindStepDeepN x _ borrows uniqs duns F.ctors nc F.known.natSucc with
                  | error _ => simp [hbs] at hchk
                  | ok Γ' => simp only [hbs] at hchk; exact ⟨Γ', rfl, hchk⟩
                | prim op args =>
                  cases op with
                  | arr aop =>
                    have haok := hArrPart aop args rfl
                    simp only [haok, ↓reduceIte, bind, Except.bind] at hchk
                    cases hbs : Γ.bindStepDeepN x (.prim (.arr aop) args) borrows uniqs duns F.ctors nc
                        F.known.natSucc with
                    | error _ => simp [hbs] at hchk
                    | ok Γ' => simp only [hbs] at hchk; exact ⟨Γ', rfl, hchk⟩
                  | _ =>
                    simp only [bind, Except.bind] at hchk
                    cases hbs : Γ.bindStepDeepN x _ borrows uniqs duns F.ctors nc F.known.natSucc with
                    | error _ => simp [hbs] at hchk
                    | ok Γ' => simp only [hbs] at hchk; exact ⟨Γ', rfl, hchk⟩
              obtain ⟨Γ', hbs, hchkK⟩ := hbindStep
              have hpbrwSub : ∀ y, Γ.ctx.pbrw.contains y = true → Γ'.ctx.pbrw.contains y = true := by
                intro y hy
                obtain ⟨y', hsp⟩ | hsp : (∃ y', succProj nc F.known.natSucc r = some y') ∨
                    succProj nc F.known.natSucc r = none := by
                  cases succProj nc F.known.natSucc r <;> simp
                · obtain ⟨c, rfl, _, rfl⟩ := succProj_some hsp
                  simp only [DeepCtx.bindStepDeepN, hsp] at hbs
                  obtain ⟨hc, _⟩ := primStepDeep_succSig hbs
                  obtain ⟨_, hΓc⟩ := primStep_succSig hc
                  rw [hΓc]; exact hy
                rw [DeepCtx.bindStepDeepN_of_none hsp] at hbs
                have hctx := DeepCtx.bindStepDeep_ctx st.dunSubUniq hbs
                cases r with
                | call f args => exact absurd rfl (hn f args)
                | arg a =>
                  cases a with
                  | lit _ | erased =>
                    simp only [bindStep, bindCtx] at hctx
                    have hEq := Except.ok.inj hctx
                    rw [← hEq]; exact hy
                  | var z =>
                    simp only [bindStep, bindCtx] at hctx
                    split at hctx
                    · have hEq := Except.ok.inj hctx; rw [← hEq]; split <;> exact hy
                    · split at hctx
                      · have hEq := Except.ok.inj hctx; rw [← hEq]
                        simp only [Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains]
                        by_cases hyx : y = x
                        · subst y; simp [Src.NatMap.get?_insert]
                        · rw [Src.NatMap.get?_insert_ne _ _ hyx]; exact hy
                      · obtain ⟨Γ₁, ht, hfin⟩ := except_bind_ok hctx
                        have hEq := except_pure_ok hfin; rw [← hEq]
                        split <;> simp [(Ctx.take_weaker ht).pbrw, hy]
                | ctor c args =>
                  simp only [bindStep, bindCtx] at hctx
                  split at hctx
                  · have hEq := Except.ok.inj hctx; rw [← hEq]; split <;> exact hy
                  · obtain ⟨Γ₁, ht, hfin⟩ := except_bind_ok hctx
                    have hEq := except_pure_ok hfin; rw [← hEq]
                    simp [(Ctx.takeArgs_weaker ht).pbrw, hy]
                | proj z k' idx =>
                  simp only [bindStep, bindCtx] at hctx
                  obtain ⟨_, _, hfin⟩ := except_bind_ok hctx
                  have hEq := except_pure_ok hfin; rw [← hEq]
                  simp only [Ctx.pbrw_setProj]
                  split
                  · exact hy
                  · split
                    · simp only [Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains]
                      by_cases hyx : y = x
                      · subst y; simp [Src.NatMap.get?_insert]
                      · rw [Src.NatMap.get?_insert_ne _ _ hyx]; exact hy
                    · exact hy
                | prim op args =>
                  simp only [bindStep] at hctx
                  obtain ⟨Γ₁, _, htc, _, hEq⟩ := primStep_ok hctx
                  have htcPbrw : ∀ (Γa Γb : Ctx) (us' : List ArgUse) (as' : List Arg),
                      takeConsumed Γa us' as' = .ok Γb → Γb.pbrw = Γa.pbrw := by
                    intro Γa Γb us' as'
                    induction us' generalizing Γa as' with
                    | nil => intro h; cases as' <;> (simp only [takeConsumed, Except.ok.injEq] at h; rw [← h])
                    | cons u us'' ihu =>
                      cases as' with
                      | nil => intro h; cases u <;> (simp only [takeConsumed, Except.ok.injEq] at h; rw [← h])
                      | cons a' as'' =>
                        intro h
                        cases u with
                        | consume =>
                          cases a' with
                          | lit _ | erased =>
                            simp only [takeConsumed] at h
                            exact ihu _ _ h
                          | var v =>
                            simp only [takeConsumed] at h
                            obtain ⟨Γm, hta, hrest⟩ := except_bind_ok h
                            exact (ihu _ _ hrest).trans (Ctx.take_weaker hta).pbrw
                        | read | imm =>
                          simp only [takeConsumed] at h
                          exact ihu _ _ h
                  have hmiPbrw : ∀ (Γa : Ctx) (us' : List ArgUse) (as' : List Arg),
                      (markImm Γa us' as').pbrw = Γa.pbrw := by
                    intro Γa us' as'
                    induction us' generalizing Γa as' with
                    | nil => cases as' <;> rfl
                    | cons u us'' ihu =>
                      cases as' with
                      | nil => cases u <;> rfl
                      | cons a' as'' =>
                        cases u with
                        | imm =>
                          cases a' with
                          | var v => exact (ihu _ _).trans rfl
                          | lit _ | erased => exact ihu _ _
                        | consume | read => exact ihu _ _
                  have hpEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
                    rw [hEq, Ctx.pbrw_markDun]
                    have hbr : ∀ (c0 : Ctx) res, (bindResult c0 x res).pbrw = c0.pbrw := by
                      intro c0 res; cases res with | imm => rfl | fresh b => cases b <;> rfl | borrowed _ => rfl
                    rw [hbr]
                    have hrel : ((if (primSig F.ctors op args.length nc).release then
                        (markImm Γ₁ (primSig F.ctors op args.length nc).args args).release
                      else markImm Γ₁ (primSig F.ctors op args.length nc).args args).cutDunIf
                        (primSig F.ctors op args.length nc).shareRead).pbrw = Γ₁.pbrw := by
                      cases (primSig F.ctors op args.length nc).release <;> simp [Ctx.cutDunIf, hmiPbrw]
                    rw [hrel]; exact htcPbrw _ _ _ _ htc
                  rw [hpEq]; exact hy
              have hNoRcBind :
                  ((match r with | .prim (.arr op) args => NoRcArrOp H ρo op args | _ => True) ∧
                   match evalRhs ({ source := F, bodies := candidate, borrows, uniqs } : Program).tables ρo H r with
                   | .ok (v, H') => NoRcEval { source := F, bodies := candidate, borrows, uniqs } noRcFuns k
                       (ρo.insert x v) Jo H' body slots
                   | _ => True) →
                  NoRcEval { source := F, bodies := candidate, borrows, uniqs } noRcFuns k ρo Jo H
                    (.bind x r body) slots := by
                intro h
                cases r with
                | call f args => exact absurd rfl (hn f args)
                | arg _ | ctor _ _ | proj _ _ _ => unfold NoRcEval; exact h
                | prim op args =>
                  cases op with
                  | arr _ => unfold NoRcEval; exact h
                  | _ => unfold NoRcEval; exact h
              apply hNoRcBind
              refine ⟨?_, ?_⟩
              · cases r with
                | prim op args =>
                  cases op with
                  | arr aop => exact arrOpNoRcOk_sound st (hArrPart aop args rfl)
                  | _ => trivial
                | _ => trivial
              · rw [eraseCode, Fir.eval_bindRhs F k ρf Jf x r (eraseCode body) hn] at hnonstuck
                cases ha : r.isArrPrim with
                | false =>
                  rcases fir_rhs_pure F ρf r ha with hst | ⟨w, hw⟩
                  · rw [hst] at hnonstuck; exact absurd rfl hnonstuck
                  · rw [hw, Sem.Result.bind_ok] at hnonstuck
                    have hnsCtor : ∀ c args, r = .ctor c args → nc = true → c.nscalar = 0 := by
                      intro c args he _; subst he
                      simp only [rhsIn, Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1.1.2
                    obtain ⟨v, H', owned', hev, st', _, _⟩ :=
                      deep_rhs_stepN pins st hx hn ha hnsCtor hbs hw
                    change match evalRhs { ctors := F.ctors, known := F.known } ρo H r with
                      | .ok (v, H') => NoRcEval _ _ _ _ _ _ _ _ | _ => True
                    rw [hev]
                    exact ihm (body.size + jweight Jo) (by simp only [Code.size] at hm; omega)
                      body (Nat.le_refl _) st' ((hns.pbrwMono hpbrwSub).bind x v w hx)
                      hc' hchkK hnoRes hnonstuck
                | true =>
                  obtain ⟨aop, aargs, rfl⟩ := Fir.Rhs.isArrPrim_eq_true ha
                  rw [DeepCtx.bindStepDeepN_of_none
                    (succProj_of_not_proj (fun _ _ _ h => by cases h))] at hbs
                  rcases deep_arr_step st hx hbs with hst | ⟨_, hot⟩ |
                      ⟨w, v, H', owned', hw, hev, st', _, _⟩
                  · rw [hst] at hnonstuck; exact absurd rfl hnonstuck
                  · change match evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr aop) aargs) with
                      | .ok (v, H') => NoRcEval _ _ _ _ _ _ _ _ | _ => True
                    rw [hot]; trivial
                  · rw [hw, Sem.Result.bind_ok] at hnonstuck
                    change match evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr aop) aargs) with
                      | .ok (v, H') => NoRcEval _ _ _ _ _ _ _ _ | _ => True
                    rw [hev]
                    exact ihm (body.size + jweight Jo) (by simp only [Code.size] at hm; omega)
                      body (Nat.le_refl _) st' ((hns.pbrwMono hpbrwSub).bind x v w hx)
                      hc' hchkK hnoRes hnonstuck
        | jp j ps captured rec jbody body =>
          unfold checkNoRcCode at hchk
          cases hnd : nodupVars captured with
          | false => simp [hnd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hchk
          | true =>
            simp only [hnd, ↓reduceIte, bind, Except.bind] at hchk
            cases hneed : Γ.ctx.needCaptured j captured with
            | error _ => simp [hneed] at hchk
            | ok u =>
              cases u; simp only [hneed] at hchk
              cases hnb : checkNoRcCode noRcFuns (if rec then Δ.insert j captured else Δ)
                  (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) jbody
                  borrows uniqs duns retUniq retDun F.ctors F.known jUniqs jDuns nc with
              | error _ => simp [hnb] at hchk
              | ok u =>
                cases u; simp only [hnb] at hchk
                have parts : (stackArities Jf).lookup j = none ∧ fresh live ps = true ∧
                    scopeOk (signatures F) (live ++ ps)
                      (if rec then (j, ps.length) :: stackArities Jf else stackArities Jf) (eraseCode jbody) = true ∧
                    scopeOk (signatures F) live ((j, ps.length) :: stackArities Jf) (eraseCode body) = true := by
                  simpa [eraseCode, scopeOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hscope
                obtain ⟨hnone, hfr, hsb, hsk⟩ := parts
                have htb := checkDeepCode_true_to_any (checkNoRcCode_sound_parts hnb).2
                  (fun hf => (hnoRes hf).1)
                have st' := st.declare hnd hneed htb hnone hfr hsb
                have hfreshJ := lookup_none_fresh hnone
                have hcap := Ctx.needCaptured_avail hneed
                have entry : DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun F.ctors F.known
                    (Δ.insert j captured) Δ Γ.ctx.pbrw Γ live captured Jf
                    { id := j, charged := false, env := ρf, params := ps, body := eraseCode jbody, isRec := rec }
                    { id := j, charged := false, env := ρo, params := ps, body := jbody, isRec := rec }
                    jUniqs jDuns strictCtor0 := by
                  refine ⟨rfl, rfl, rfl, rfl, rfl, htb, fun y hi => ?_, fun y hi => st.flat.known y (by simp [Ctx.known_eq, hi]),
                    fun y hp => st.flat.known y (by simp [Ctx.known_eq, hp]), fun _ hp => hp,
                    fun c hc => st.flat.known c (Ctx.avail_known (hcap c hc)), nodupVars_nodup hnd,
                    Src.NatMap.get?_insert_self .., fun e he => (Src.NatMap.get?_insert_ne _ _ (hfreshJ e he)).symm,
                    hfreshJ⟩
                  obtain ⟨v, hv, himm⟩ := st.flat.immOk y hi
                  obtain ⟨v', w, hv', hw, hd⟩ := st.flat.den y (by simp [Ctx.avail_eq, hi])
                  have : v' = v := Option.some.inj (hv'.symm.trans hv); subst this
                  have himmU : Γ.ctx.isUniq y = true → ImmUniq F.ctors v' strictCtor0 := fun hux => by
                    obtain ⟨_, u', hu', hvu⟩ := st.flat.uniqOk y hux
                    have : u' = v' := Option.some.inj (hu'.symm.trans hv); subst this
                    refine ⟨himm, ?_⟩
                    cases u' with
                    | loc l => exact absurd rfl (himm l)
                    | ctor0 c => exact hvu
                    | lit _ | erased => trivial
                  exact ⟨v', w, hv, hw, himm, himmU, fun hdx => ⟨st.dunSubUniq y hdx, himmU (st.dunSubUniq y hdx)⟩,
                    fun H' => den_imm himm hd⟩
                have hns' : NoRcStack (nc := nc) noRcFuns borrows uniqs duns retUniq retDun F.ctors F.known
                    (Δ.insert j captured) jUniqs jDuns strictCtor0 Γ.ctx.pbrw ρf ρo live ((j, live) :: lex)
                    ({ id := j, charged := false, env := ρf, params := ps, body := eraseCode jbody, isRec := rec } :: Jf)
                    ({ id := j, charged := false, env := ρo, params := ps, body := jbody, isRec := rec } :: Jo) :=
                  .cons entry hnb (CaptureView.declare ρo live st.flat.distinct) (fun _ _ => rfl)
                    (hns.extend hfreshJ)
                rw [eraseCode, Fir.eval_jp] at hnonstuck
                unfold NoRcEval
                have hm' : body.size + jweight ({ id := j, charged := false, env := ρo, params := ps, body := jbody, isRec := rec } :: Jo) < m := by
                  simp only [Code.size] at hm
                  simp [jweight, JEntry.weight]
                  omega
                exact ihm _ hm' body (Nat.le_refl _) st' hns' (by simpa [stackArities] using hsk) hchk
                  (fun hf => (hnoRes hf).2) hnonstuck
        | jmp j args =>
          unfold checkNoRcCode at hchk
          cases hΔ : Δ.get? j with
          | none => simp [hΔ, throw, throwThe, MonadExceptOf.throw] at hchk
          | some captured =>
            simp only [hΔ, bind, Except.bind] at hchk
            cases h1 : Γ.takeOwnedUniqDunArgs [] (jUniqs.getD j [])
                (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) args with
            | error _ => simp [h1] at hchk
            | ok Γ₁ =>
              simp only [h1] at hchk
              cases h2 : Γ₁.takeVars captured with
              | error _ => simp [h2] at hchk
              | ok Γ₂ =>
                simp only [h2] at hchk
                have hs : (stackArities Jf).lookup j = some args.length := by
                  have : decide ((stackArities Jf).lookup j = some args.length) = true ∧
                      args.all (argIn live) = true := by
                    simpa only [eraseCode, scopeOk, Bool.and_eq_true] using hscope
                  simpa using this.1
                obtain ⟨ef, restf, hl, _⟩ := Fir.lookupJ_of_arity hs
                obtain ⟨lexd, captured', older, Δd, Γd, eo, resto, hlo, entry, hnrB, oview, fview,
                  tailN, escope, tscope⟩ := hns.lookup st.scope hl
                have hcEq : captured' = captured := by
                  have := entry.here; rw [Fir.lookupJ_id hl, hΔ] at this; exact (Option.some.inj this).symm
                subst captured'
                obtain ⟨vs, ws, hvs, hws, hlen', hbody⟩ :=
                  noRc_jump_of_entry st hΔ h1 h2 hchk hl entry oview fview tailN.toDeep escope tscope
                rw [eraseCode, Fir.eval_jmp_of F k ρf Jf hl hws, Fir.jumpTo] at hnonstuck
                by_cases hlen : ws.length = ef.params.length
                · have hloLen : vs.length = eo.params.length := by rw [entry.params, hlen', hlen]
                  simp only [hlen, ↓reduceIte] at hnonstuck
                  unfold NoRcEval
                  split
                  · next hnone => rw [hlo] at hnone; cases hnone
                  · next e' rest' hlo' =>
                    rw [hlo] at hlo'; simp only [Option.some.injEq, Prod.mk.injEq] at hlo'
                    obtain ⟨rfl, rfl⟩ := hlo'
                    simp only [hvs, hloLen, ↓reduceIte]
                    obtain ⟨owned', st', hscopeT⟩ := hbody hlen
                    have hnsTarget := NoRcStack.after_stack entry hnrB tailN oview.captured_nodup escope.1 vs ws
                    have hnoResT : strictCtor0 = false → codeNoStaticReset eo.body := fun hf => by
                      have hty := entry.typed; rw [hf] at hty
                      exact checkDeepCode_false_noStaticReset eo.body hty
                    split
                    · next hchO =>
                      have hchF : ef.charged = true := by rw [← entry.charged]; exact hchO
                      simp only [hchF, ↓reduceIte] at hnonstuck
                      cases k with
                      | zero => trivial
                      | succ k' =>
                        simp only [Sem.later] at hnonstuck
                        exact (ih k' (Nat.lt_succ_self k')).1 eo.body st' hnsTarget
                          (by rw [entry.erases]; exact hscopeT) hnrB hnoResT
                          (by rw [entry.erases]; exact hnonstuck)
                    · next hchO =>
                      have hchF : ef.charged = false := by
                        rw [← entry.charged]; exact Bool.eq_false_iff.mpr hchO
                      simp only [hchF, Bool.false_eq_true, ↓reduceIte] at hnonstuck
                      have hjm := jump_measure hlo (Bool.eq_false_iff.mpr hchO)
                      exact ihm (eo.body.size + jweight (eo.after resto))
                        (by simp only [Code.size] at hm hjm; omega)
                        eo.body (Nat.le_refl _) st' hnsTarget
                        (by rw [entry.erases]; exact hscopeT) hnrB hnoResT
                        (by rw [entry.erases]; exact hnonstuck)
                · simp only [hlen, ↓reduceIte] at hnonstuck
                  exact absurd rfl hnonstuck
        | case x alts d =>
          unfold checkNoRcCode at hchk
          cases hneed : Γ.ctx.need x "scrutinised" with
          | error _ => simp [hneed, bind, Except.bind] at hchk
          | ok u =>
            cases u; simp only [hneed, bind, Except.bind] at hchk
            cases halts : checkNoRcAlts noRcFuns Δ Γ x alts borrows uniqs duns retUniq retDun
                F.ctors F.known jUniqs jDuns nc with
            | error _ => simp [halts] at hchk
            | ok u =>
              cases u; simp only [halts] at hchk
              have parts : x ∈ live ∧ scopeAlts (signatures F) live (stackArities Jf) (eraseAlts alts) = true ∧
                  scopeOpt (signatures F) live (stackArities Jf) (eraseOpt d) = true := by
                simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using hscope
              obtain ⟨v, w, hv, hw, hd⟩ := st.flat.den x (Ctx.need_avail hneed)
              rw [eraseCode, Fir.eval_case, hw] at hnonstuck
              simp only [Sem.Result.ofOption, Sem.Result.bind_ok] at hnonstuck
              cases hk : w.asCtor F.known with
              | none => rw [hk] at hnonstuck; exact absurd rfl hnonstuck
              | some p =>
                obtain ⟨key, fs⟩ := p
                obtain ⟨fields, hfields, _⟩ := (Values.asCtor_den F.known hd).1 key fs hk
                rw [hk] at hnonstuck
                unfold NoRcEval
                simp only [hv, hfields]
                -- Walk `alts` and `d`
                have evalAltsNow : ∀ (alts' : List Alt),
                    Code.altsSize alts' + Code.optSize d + jweight Jo < m →
                    scopeAlts (signatures F) live (stackArities Jf) (eraseAlts alts') = true →
                    checkNoRcAlts noRcFuns Δ Γ x alts' borrows uniqs duns retUniq retDun
                      F.ctors F.known jUniqs jDuns nc = .ok () →
                    (strictCtor0 = false → altsNoStaticReset alts') →
                    Fir.evalAlts F k ρf Jf key (eraseAlts alts') (eraseOpt d) ≠ .stuck →
                    NoRcEvalAlts { source := F, bodies := candidate, borrows, uniqs } noRcFuns
                      k ρo Jo H key alts' d slots := by
                  intro alts'
                  induction alts' with
                  | nil =>
                    intro hmA _ _ _ hnsA
                    unfold NoRcEvalAlts
                    rw [eraseAlts, Fir.evalAlts_nil] at hnsA
                    cases d with
                    | none => trivial
                    | some dc =>
                      unfold checkNoRcOpt at hchk
                      exact ihm (dc.size + jweight Jo) (by simp only [Code.altsSize, Code.optSize] at hmA; omega)
                        dc (Nat.le_refl _) st hns (by simpa [eraseOpt, scopeOpt] using parts.2.2) hchk
                        (fun hf => by have h := hnoRes hf; unfold codeNoStaticReset at h; exact h.2) hnsA
                  | cons alt rest iha =>
                    intro hmA hsA hcA hnoResA hnsA
                    cases alt with
                    | mk key' abody =>
                      obtain ⟨hcb, hcr⟩ := checkNoRcAlts_cons hcA
                      simp only [eraseAlts, scopeAlts, Bool.and_eq_true] at hsA
                      rw [eraseAlts, Fir.evalAlts_cons] at hnsA
                      unfold NoRcEvalAlts
                      by_cases hkeq : key' = key
                      · subst hkeq
                        simp only [↓reduceIte] at hnsA ⊢
                        have st' := st.setCtor parts.1 hv hfields
                        exact ihm (abody.size + jweight Jo)
                          (by simp only [Code.altsSize] at hmA; omega)
                          abody (Nat.le_refl _) st' hns hsA.1 hcb
                          (fun hf => (hnoResA hf).1) hnsA
                      · simp only [hkeq, ↓reduceIte] at hnsA ⊢
                        exact iha (by simp only [Code.altsSize] at hmA; have := Code.size_pos abody; omega)
                          hsA.2 hcr (fun hf => (hnoResA hf).2) hnsA
                exact evalAltsNow alts (by simp only [Code.size] at hm; omega) parts.2.1 halts
                  (fun hf => by have h := hnoRes hf; unfold codeNoStaticReset at h; exact h.1) hnonstuck
        | ret _ =>
          unfold NoRcEval; trivial
        | tcall f args =>
          have hnrFull := hchk
          unfold checkNoRcCode at hchk
          cases hfnr : noRcFuns.contains f with
          | false => simp [hfnr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hchk
          | true =>
            simp only [hfnr, ↓reduceIte] at hchk
            have hdeepT : checkDeepCode Δ Γ (.tcall f args) borrows uniqs duns retUniq retDun
                F.ctors F.known jUniqs jDuns strictCtor0 nc = .ok () :=
              checkDeepCode_true_to_any (checkNoRcCode_sound_parts hnrFull).2 hnoRes
            obtain ⟨_, _, Γ₁, ht, hchkB, hcl⟩ := checkDeepCode_tcall hdeepT
            obtain ⟨htC, _⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx ht
            have hs : (signatures F).lookup f = some args.length := by
              have : decide ((signatures F).lookup f = some args.length) = true ∧
                  args.all (argIn live) = true := by
                simpa only [eraseCode, scopeOk, Bool.and_eq_true] using hscope
              simpa using this.1
            obtain ⟨fd, hf, _, _⟩ := signatures_lookup hs
            obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hbrw, huniq, havArgs⟩ :=
              takeOwnedUniqueArgs_tail_sem st.flat htC hchkB hcl
            obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
            have hnil := closed_nil htok₁ hcl; subst hnil
            have ho := EnvRoots.nil_inv hr₁; subst ho
            obtain ⟨skeys, hsk, hsr⟩ := st.flat.slotRoots
            have hsnil := (hsk.same hw₁.rset).closed_nil (closed_rset hcl); subst hsnil
            have hsv := EnvRoots.nil_inv hsr; subst hsv
            have hisoArgs : ∀ l, iso l → ∀ v, v ∈ vs → v ≠ .loc l := by
              intro l hl v hv hEq; subst hEq
              obtain ⟨a, hma, ha⟩ := noRc_evalArgs_mem_arg hvs (.loc l) hv
              cases a with
              | lit _ | erased => simp [Own.evalArg] at ha
              | var y => exact st.isoNoVar l hl y (havArgs y hma) ha
            have hdunCall : ∀ v, v ∈ selectUniqueVals (borrows.getD f [])
                (zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) vs →
                DeepUniqVal F.ctors H external (selectOwnedVals (borrows.getD f []) vs) v strictCtor0 := by
              intro v hv
              have hdv0 := takeOwnedUniqDunArgs_deepUniq st.dunOk hvs ht v
                (noRc_selectUniqueVals_zipAnd _ _ _ _ v hv).2
              exact ⟨hdv0.1.sameRefs (fun l => by simpa using hs₁ l), hdv0.2⟩
            have hnsCall : Fir.evalCall F k f ws ≠ .stuck := by
              rw [eraseCode, Fir.eval_tcall, hws] at hnonstuck
              simpa only [Sem.Result.ofOption, Sem.Result.bind_ok] using hnonstuck
            unfold NoRcEval
            refine ⟨hfnr, ?_⟩
            rw [hvs]
            exact callNow hf hfnr hds
              ((by simpa using hs₁ : SameRefs owned (selectOwnedVals (borrows.getD f []) vs)).balance
                (by simpa using st.flat.counts))
              hbrw huniq hdunCall st.isoClosed hisoArgs hnsCall
        | trap =>
          unfold NoRcEval; trivial
    exact ⟨fun c st hns hscope hchk hnoRes hnonstuck =>
      evalNow (c.size + jweight _) c (Nat.le_refl _) st hns hscope hchk hnoRes hnonstuck, callNow⟩

private theorem noRc_zipAnd_all_not_left : ∀ (us ds : List Bool),
    us.all (fun b => !b) = true → (zipAnd us ds).all (fun b => !b) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | false :: us, _ :: ds, h => by
    simp only [zipAnd, Bool.false_and, List.all_cons, Bool.not_false, Bool.true_and] at h ⊢
    exact noRc_zipAnd_all_not_left us ds h
  | true :: _, _ :: _, h => by simp at h

/-! ## Top-level Dynamic `@[no_rc]` Operational Theorems -/

/-- **Dynamic zero-RC execution theorem for `checkSemanticNoRc`**:
for any program accepted by `checkSemanticNoRc` and any exported entry point `f ∈ F.exports`
marked `@[no_rc]` (`noRcFuns.contains f = true`), every non-stuck execution of
`Own.Plain.evalCall` satisfies `NoRcEvalCall`:
- zero dynamic `.inc` instructions are reached;
- zero `.ensureUnique` instructions are reached;
- every `.reset` and `.reuse` executes with `uniq = true` (static-unique, no runtime RC check),
  and every `.reset` releases its dead fields via `PureFreeDrop` (zero shared-refcount decrements);
- every `.dec x` and `.dropSlot s` executes via `PureFreeDrop` (direct deallocation with zero
  shared-refcount decrements);
- every array primitive satisfies `NoRcArrOp` (zero refcount-triggered CoW copies);
- every direct and tail call stays within `noRcFuns`. -/
theorem checkSemanticNoRc_eval_export {nc : Bool} {F : Fir.Program} {candidate : Src.NatMap Code}
    {noRcFuns : Src.NatSet} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun}
    (checked : checkSemanticNoRc F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap nc = true)
    (k : Nat) {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports)
    (hnr : noRcFuns.contains f = true) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) (hns : Fir.evalCall F k f ws ≠ .stuck) :
    NoRcEvalCall { source := F, bodies := candidate, borrows, uniqs } noRcFuns k f vs H := by
  obtain ⟨hhon, _, hnoRc⟩ := checkSemanticNoRc_sound checked
  have hdeep : checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap nc = true :=
    (Bool.and_eq_true _ _ |>.mp hhon).1
  obtain ⟨domain, pins, hbv, huv, _, bodies⟩ := checkDeepOwned_parts hdeep
  have hnoRcChecked : NoRcFunsChecked F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap nc := by
    intro g hg hgm
    obtain ⟨fd, body, hfd, hbody, her, _, hchk⟩ := hnoRc g hg hgm
    exact ⟨fd, body, hfd, hbody, her, hchk⟩
  have hallB := borrowsValid_export hbv hexp
  have hallU := uniqsValid_export huv hexp
  have hallD := noRc_zipAnd_all_not_left _ (duns.getD f ([], false)).1 hallU
  exact (noRc_eval_and_call domain (checkBoolPins_sound pins) bodies hnoRcChecked k).2 hf hnr hd
    (by rw [selectOwnedVals_all_false _ _ hallB]; exact hb)
    (fun _ hm => by rw [selectBorrowedVals_all_false _ _ hallB] at hm; cases hm)
    (fun _ hm => by rw [selectUniqueVals_all_false _ _ _ hallU] at hm; cases hm)
    (fun _ hm => by rw [selectUniqueVals_all_false _ _ _ hallD] at hm; cases hm)
    (IsoClosed.empty H) (fun _ h => False.elim h) hns

/-- **Combined dynamic `@[no_rc]` zero-RC execution + semantic refinement + full reclamation**:
any exported `@[no_rc]` call accepted by `checkSemanticNoRc` that evaluates to `.ok w` in FIR
executes with `NoRcEvalCall` (zero dynamic RC ops / `PureFreeDrop` deallocation), returns a value
denoting `w`, and reclaims 100% of heap cells (`∀ l < released.size, released.cell? l = some .dead`). -/
theorem checkSemanticNoRc_eval_export_refines_reclaims {nc : Bool} {F : Fir.Program}
    {candidate : Src.NatMap Code} {noRcFuns : Src.NatSet} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {duns : DunSigs} {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun}
    (checked : checkSemanticNoRc F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap nc = true)
    (k : Nat) {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports)
    (hnr : noRcFuns.contains f = true) {H : Heap nc} {vs : List RVal} {ws : List Fir.Val}
    (hd : Sem.Forall2 (Proof.Den H) vs ws) (hb : Balance H (fun _ => 0) vs) (hh : HeapOk H)
    {w : Fir.Val} (source : Fir.evalCall F k f ws = .ok w) :
    NoRcEvalCall { source := F, bodies := candidate, borrows, uniqs } noRcFuns k f vs H ∧
    ∃ v after released,
      evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧
      Rc.dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  have hns : Fir.evalCall F k f ws ≠ .stuck := by rw [source]; intro h; cases h
  obtain ⟨hhon, _, _⟩ := checkSemanticNoRc_sound checked
  have hdeep : checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap nc = true :=
    (Bool.and_eq_true _ _ |>.mp hhon).1
  exact ⟨checkSemanticNoRc_eval_export checked k hf hexp hnr hd hb hns,
    checkDeepOwned_export_reclaims hdeep k hf hexp hd hb hh source⟩

end IxCC.Own.Plain
