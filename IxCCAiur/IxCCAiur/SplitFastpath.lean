import IxCC.Fir.Proof.Mono
import IxCC.Src.Proof.NatMap
import IxCCAiur.Schedule

/-! # Certified Fast-Path / Cold-Path Chip Outlining (`IxCCAiur.SplitFastpath`)

Zero-TCB certified FIR-to-FIR pass implementing `@[circuit_split_fastpath]` and
universal switch chunking / hot-constructor-first arm partitioning.
For any function `fd` marked `FnSchedule.splitFastpath = true` or exceeding size /
switch-width thresholds:
* outlines heavy cold `case` arms (`armNodes > coldMinSize`) into fresh zero-parameter
  non-recursive join points: `b ↦ .jp freshJ [] false b (.jmp freshJ [])`;
* partitions wide mixed `case` switches so hot lightweight arms stay in the narrow
  fast-path dispatcher chip while all heavy cold arms fold behind a single cold `.jp`
  fallback chip (with each cold arm individually outlined inside that cold chip).

`TypedLower` lowers each such `.jp` into a dedicated non-inline chip
`Prog::j<fid>_<uid>` capturing only its live free variables (`collectJpCaptures`),
so hot fast-path arms execute in a narrow fast-path dispatcher chip while heavy
cold arms pay columns only when taken.

## Soundness (Zero TCB)

* **Decidable syntactic certificate (`checkSplitProgram`)**: verifies that `P'`
  matches `P` up to wrapping arbitrary sub-expressions `c` in
  `.jp j [] false c' (.jmp j [])`, prefix `case`-switch splits, and hot-first
  order-preserving arm partitions (`extractHotAlts`), and that every function in
  `P` is present in `P'`.
* **Exact bidirectional operational equivalence (`evalCall_splitFastpath`,
  `evalCall_splitFastpath_fwd`, `evalCall_splitFastpath_ok_iff`)**:
  `checkSplitProgram P P' = true → (evalCall P' k f vs = .ok v ↔ evalCall P k f vs = .ok v)`
  at the exact same clock `k` and exact same value `v` (for ALL values, flat or
  structured!).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.SplitFastpath

open IxCC.Fir
open IxCC.Key (CtorKey)
open IxCC.Sem (Result later)

/-! ## 1. Certified Syntactic Checker (`checkSplitProgram`) -/

/-- Extract arms from `alts` matching `hotKeys` in the exact order of `hotKeys`,
returning `(hotAlts, coldAlts)` where `coldAlts` preserves the original order of
all remaining arms. Returns `none` if any key in `hotKeys` is absent. -/
def extractHotAlts : List Alt → List CtorKey → Option (List Alt × List Alt)
  | rem, [] => some ([], rem)
  | rem, k :: ks =>
    match rem.find? (·.key == k) with
    | none => none
    | some a =>
      let rem' := rem.filter (·.key != k)
      match extractHotAlts rem' ks with
      | none => none
      | some (hs, cs) => some (a :: hs, cs)

mutual

/-- Check that `c'` is a valid fast-path/cold-path outlining, prefix `case`-switch split,
or hot-first arm partition of `c`:
each wrapped sub-expression has the form `.jp j [] false b' (.jmp j [])` with
`checkSplitCode c b'`, and any `.case x alts d` may be split either in prefix order
or by partitioning hot arms `hotAlts` ahead of a cold fallback `rest'` checking
`.case x coldAlts d`. -/
def checkSplitCode : Code → Code → Bool
  | .jp j ps r b k, .jp j' ps' r' b' k' =>
    let asWrap :=
      match ps', r', k' with
      | [], false, .jmp j'' [] => j' == j'' && checkSplitCode (.jp j ps r b k) b'
      | _, _, _ => false
    let asSame :=
      decide (j = j' ∧ ps = ps' ∧ r = r') && checkSplitCode b b' && checkSplitCode k k'
    asWrap || asSame
  | c, .jp j' [] false b' (.jmp j'' []) =>
    j' == j'' && checkSplitCode c b'
  | .bind x r k, .bind x' r' k' =>
    decide (x = x' ∧ r = r') && checkSplitCode k k'
  | .case x alts d, .case x' alts' d' =>
    if x == x' then
      if alts'.length == alts.length then
        checkSplitAlts alts alts' && checkSplitOpt d d'
      else
        match d' with
        | some rest' =>
          (decide (alts'.length < alts.length) &&
            checkSplitAlts (alts.take alts'.length) alts' &&
            checkSplitCode (.case x (alts.drop alts'.length) d) rest') ||
          (decide (0 < alts'.length ∧ alts'.length < alts.length) &&
            match extractHotAlts alts (alts'.map (·.key)) with
            | some (hotAlts, coldAlts) =>
              checkSplitAlts hotAlts alts' &&
              checkSplitCode (.case x coldAlts d) rest'
            | none => false)
        | none => false
    else false
  | .jmp j as, .jmp j' as' => decide (j = j' ∧ as = as')
  | .ret a, .ret a' => decide (a = a')
  | .tcall f as, .tcall f' as' => decide (f = f' ∧ as = as')
  | .trap, .trap => true
  | _, _ => false
termination_by _ c' => c'.size
decreasing_by
  all_goals first
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, Code.optSize]; omega)

def checkSplitAlts : List Alt → List Alt → Bool
  | [], [] => true
  | .mk k b :: rest, .mk k' b' :: rest' =>
    decide (k = k') && checkSplitCode b b' && checkSplitAlts rest rest'
  | _, _ => false
termination_by _ alts' => Code.altsSize alts' + 1
decreasing_by
  all_goals simp only [Code.altsSize]
  all_goals have := Code.size_pos b'; omega

def checkSplitOpt : Option Code → Option Code → Bool
  | none, none => true
  | some c, some c' => checkSplitCode c c'
  | _, _ => false
termination_by _ d' => Code.optSize d' + 1
decreasing_by
  simp only [Code.optSize]; omega

end

/-- Check that one function `fd'` is a valid fast-path/cold-path outlining of `fd`. -/
def checkSplitFun (fd fd' : Fun) : Bool :=
  decide (fd.params = fd'.params) && checkSplitCode fd.body fd'.body

/-- Decidable equality check for `Lam.Known` (all six fields are `Option CtorKey`). -/
def checkKnownEq (k₁ k₂ : Lam.Known) : Bool :=
  decide (k₁.natZero = k₂.natZero ∧ k₁.natSucc = k₂.natSucc ∧
          k₁.boolFalse = k₂.boolFalse ∧ k₁.boolTrue = k₂.boolTrue ∧
          k₁.listNil = k₂.listNil ∧ k₁.listCons = k₂.listCons)

theorem checkKnownEq_eq {k₁ k₂ : Lam.Known} (h : checkKnownEq k₁ k₂ = true) : k₁ = k₂ := by
  cases k₁; cases k₂
  simp only [checkKnownEq, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

/-- Certified whole-program checker for fast-path/cold-path outlining.
Checks that `P'` preserves `known`, `ctors`, `exports`, `size`, that every function in `P'`
outlines a function of `P`, AND that every function in `P` is present in `P'` (ensuring
bidirectional simulation). -/
def checkSplitProgram (P P' : Program) : Bool :=
  checkKnownEq P'.known P.known &&
  decide (P'.ctors = P.ctors ∧ P'.exports = P.exports ∧ P'.size = P.size) &&
  P'.funs.toList.all (fun (f, fd') =>
    match P.fun? f with
    | some fd => checkSplitFun fd fd'
    | none => false) &&
  P.funs.toList.all fun (f, _) => (P'.fun? f).isSome

theorem checkSplitProgram_spec {P P' : Program} (h : checkSplitProgram P P' = true) :
    P'.known = P.known ∧
    P'.ctors = P.ctors ∧
    P'.exports = P.exports ∧
    P'.size = P.size ∧
    ∀ f fd', P'.fun? f = some fd' → ∃ fd, P.fun? f = some fd ∧ checkSplitFun fd fd' = true := by
  unfold checkSplitProgram at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hk, hc, he, hs⟩, hall⟩, _⟩ := h
  refine ⟨checkKnownEq_eq hk, hc, he, hs, fun f fd' hget => ?_⟩
  have hmem : (f, fd') ∈ P'.funs.toList := IxCC.Src.NatMap.mem_toList hget
  have hf := hall (f, fd') hmem
  cases hPf : P.fun? f with
  | none => simp [hPf] at hf
  | some fd =>
    simp only [hPf] at hf
    exact ⟨fd, rfl, hf⟩

theorem checkSplitProgram_spec_fwd {P P' : Program} (h : checkSplitProgram P P' = true) :
    ∀ f fd, P.fun? f = some fd → ∃ fd', P'.fun? f = some fd' ∧ checkSplitFun fd fd' = true := by
  have hSpec := checkSplitProgram_spec h
  unfold checkSplitProgram at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨_, hallP⟩ := h
  intro f fd hPf
  have hmem : (f, fd) ∈ P.funs.toList := IxCC.Src.NatMap.mem_toList hPf
  have hisSome := hallP (f, fd) hmem
  cases hPf' : P'.fun? f with
  | none => simp [hPf'] at hisSome
  | some fd' =>
    obtain ⟨fd0, hPf0, hcf⟩ := hSpec.2.2.2.2 f fd' hPf'
    rw [hPf, Option.some.injEq] at hPf0
    subst hPf0
    exact ⟨fd', rfl, hcf⟩

/-! ## 2. Join-Stack Relation & Exact Backward Simulation -/

/-- Join-stack relation: matching entries have identical ids, `charged`, `params`,
`isRec`, environments, and `checkSplitCode`-related bodies. -/
inductive JStackRel : List JEntry → List JEntry → Prop where
  | nil : JStackRel [] []
  | cons {e' e : JEntry} {J' J : List JEntry}
      (hid : e'.id = e.id)
      (hch : e'.charged = e.charged)
      (hps : e'.params = e.params)
      (hrec : e'.isRec = e.isRec)
      (henv : e'.env = e.env)
      (hbody : checkSplitCode e.body e'.body = true)
      (hrest : JStackRel J' J) :
      JStackRel (e' :: J') (e :: J)

private theorem lookupJ_rel {j : JoinId} :
    ∀ {J' J : List JEntry} {e' : JEntry} {rest' : List JEntry},
      JStackRel J' J →
      lookupJ j J' = some (e', rest') →
      ∃ e rest,
        lookupJ j J = some (e, rest) ∧
        e'.id = e.id ∧ e'.charged = e.charged ∧ e'.params = e.params ∧
        e'.isRec = e.isRec ∧ e'.env = e.env ∧
        checkSplitCode e.body e'.body = true ∧
        JStackRel rest' rest
  | [], [], _, _, .nil, h => by simp [lookupJ] at h
  | e' :: J', e :: J, _, _, .cons hid hch hps hrec henv hbody hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e, J, rfl, hid, hch, hps, hrec, henv, hbody, hrest⟩
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_rel hrest h

private theorem result_bind_ok_inv {α β : Type} {r : Result α} {f : α → Result β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | timeout | resource _ | trap | stuck => cases h

private theorem result_ofOption_ok_inv {α : Type} {o : Option α} {a : α}
    (h : Result.ofOption o = .ok a) : o = some a := by
  cases o with
  | some x => simp only [Result.ofOption, Result.ok.injEq] at h; subst h; rfl
  | none => cases h

private theorem eval_wrap_jp (P' : Program) (k : Nat) (ρ : Env) (J' : List JEntry)
    (j : JoinId) (b' : Code) :
    eval P' k ρ J' (.jp j [] false b' (.jmp j [])) = eval P' k ρ J' b' := by
  rw [eval_jp]
  have hlu : lookupJ j ({ id := j, charged := false, env := ρ, params := [], body := b', isRec := false } :: J') =
      some ({ id := j, charged := false, env := ρ, params := [], body := b', isRec := false }, J') := by
    simp [lookupJ]
  rw [eval_jmp_of P' k ρ _ hlu (show evalArgs ρ [] = some [] from rfl)]
  simp [jumpTo, bindAll, JEntry.after]

private theorem evalRhs_eq_of_known_ctors {P P' : Program}
    (hknown : P'.known = P.known) (hctors : P'.ctors = P.ctors)
    (ρ : Env) (r : Rhs) : evalRhs P' ρ r = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ | call _ _ => rfl
  | proj _ _ _ => simp [evalRhs, hknown]
  | prim _ _ =>
    simp only [evalRhs, primResult, boolVal, Program.ctorInfo?, hknown, hctors]

private abbrev SimIH (P P' : Program) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f vs v, evalCall P' j f vs = .ok v → evalCall P j f vs = .ok v) ∧
    (∀ ρ J' J c c' v,
      checkSplitCode c c' = true →
      JStackRel J' J →
      eval P' j ρ J' c' = .ok v →
      eval P j ρ J c = .ok v)

private theorem evalCall_step {P P' : Program} (hProg : checkSplitProgram P P' = true)
    {k : Nat} (ih : SimIH P P' k)
    {f : FunId} {vs : List Val} {v : Val}
    (heval : evalCall P' k f vs = .ok v) :
    evalCall P k f vs = .ok v := by
  rw [evalCall_eq] at heval
  cases hPf' : P'.fun? f with
  | none => rw [hPf'] at heval; cases heval
  | some fd' =>
    rw [hPf'] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨_, _, _, _, hfunSpec⟩ := checkSplitProgram_spec hProg
    obtain ⟨fd, hPf, hcf⟩ := hfunSpec f fd' hPf'
    unfold checkSplitFun at hcf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf
    obtain ⟨hpEq, hbody⟩ := hcf
    rw [evalCall_of P k hPf]
    unfold callFun
    rw [← hpEq] at heval
    split at heval
    · rename_i hlen
      simp only [hlen, ↓reduceIte]
      cases k with
      | zero => simp [later] at heval
      | succ j =>
        simp only [later] at heval ⊢
        exact (ih j (by omega)).2 _ [] [] fd.body fd'.body v hbody .nil heval
    · cases heval

private theorem evalAlts_rel {P P' : Program} {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {alts alts' : List Alt} {d d' : Option Code} {key : CtorKey} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize alts' + Code.optSize d' + 2 →
        checkSplitCode b b' = true →
        eval P' k ρ J' b' = .ok w →
        eval P k ρ J b = .ok w) →
      checkSplitAlts alts alts' = true →
      checkSplitOpt d d' = true →
      evalAlts P' k ρ J' key alts' d' = .ok v →
      evalAlts P k ρ J key alts d = .ok v
  | [], [], d, d', key, v, hEval, _, hd, hev => by
    cases d <;> cases d'
    · rw [evalAlts_nil] at hev; cases hev
    · simp [checkSplitOpt] at hd
    · simp [checkSplitOpt] at hd
    · rename_i c c'
      simp only [checkSplitOpt] at hd
      rw [evalAlts_nil] at hev ⊢
      exact hEval c c' v (by simp [Code.altsSize, Code.optSize]) hd hev
  | [], _ :: _, _, _, _, _, _, ha, _, _ => by simp [checkSplitAlts] at ha
  | _ :: _, [], _, _, _, _, _, ha, _, _ => by simp [checkSplitAlts] at ha
  | .mk ak ab :: rest, .mk ak' ab' :: rest', d, d', key, v, hEval, ha, hd, hev => by
    unfold checkSplitAlts at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨rfl, hab⟩, hrest⟩ := ha
    rw [evalAlts_cons] at hev ⊢
    split at hev
    · rename_i heq
      simp only [heq, ↓reduceIte]
      exact hEval ab ab' v (by simp [Code.altsSize]; omega) hab hev
    · rename_i hne
      simp only [hne, ↓reduceIte]
      exact evalAlts_rel
        (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
        hrest hd hev

private theorem evalAlts_split_rel {P P' : Program} {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {alts₁ alts₁' alts₂ : List Alt} {d : Option Code} {rest' : Code} {key : CtorKey} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize alts₁' + rest'.size + 2 →
        checkSplitCode b b' = true →
        eval P' k ρ J' b' = .ok w →
        eval P k ρ J b = .ok w) →
      (eval P' k ρ J' rest' = .ok v → evalAlts P k ρ J key alts₂ d = .ok v) →
      checkSplitAlts alts₁ alts₁' = true →
      evalAlts P' k ρ J' key alts₁' (some rest') = .ok v →
      evalAlts P k ρ J key (alts₁ ++ alts₂) d = .ok v
  | [], [], _, _, _, _, _, _, hRest, _, hev => by
    rw [evalAlts_nil] at hev
    exact hRest hev
  | [], _ :: _, _, _, _, _, _, _, _, ha, _ => by simp [checkSplitAlts] at ha
  | _ :: _, [], _, _, _, _, _, _, _, ha, _ => by simp [checkSplitAlts] at ha
  | .mk ak ab :: t₁, .mk ak' ab' :: t₁', alts₂, d, rest', key, v, hEval, hRest, ha, hev => by
    unfold checkSplitAlts at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨rfl, hab⟩, ht⟩ := ha
    rw [List.cons_append, evalAlts_cons]
    rw [evalAlts_cons] at hev
    split at hev
    · rename_i heq
      simp only [heq, ↓reduceIte]
      exact hEval ab ab' v (by simp [Code.altsSize]; omega) hab hev
    · rename_i hne
      simp only [hne, ↓reduceIte]
      exact evalAlts_split_rel
        (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
        hRest ht hev

private theorem evalAlts_of_find?_some {P : Program} {k : Nat} {ρ : Env} {J : List JEntry}
    {key : CtorKey} {d : Option Code} {a : Alt} :
    ∀ {alts : List Alt}, alts.find? (·.key == key) = some a →
      evalAlts P k ρ J key alts d = eval P k ρ J a.body
  | [], h => by simp at h
  | .mk ak ab :: rest, h => by
    simp only [List.find?_cons, Alt.key] at h
    rw [evalAlts_cons]
    by_cases heq : ak = key
    · subst heq
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp only [Alt.body, ↓reduceIte]
    · have hbf : (ak == key) = false := beq_false_of_ne heq
      simp only [hbf] at h
      simp only [heq, ↓reduceIte]
      exact evalAlts_of_find?_some h

private theorem evalAlts_filter_ne {P : Program} {k : Nat} {ρ : Env} {J : List JEntry}
    {key k0 : CtorKey} {d : Option Code} (hne : key ≠ k0) :
    ∀ (alts : List Alt),
      evalAlts P k ρ J key (alts.filter (·.key != k0)) d = evalAlts P k ρ J key alts d
  | [] => rfl
  | .mk ak ab :: rest => by
    simp only [List.filter_cons, Alt.key]
    by_cases hk0 : ak = k0
    · subst hk0
      have hne' : ak ≠ key := Ne.symm hne
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [evalAlts_cons]
      simp only [hne', ↓reduceIte]
      exact evalAlts_filter_ne hne rest
    · have hbt : (ak != k0) = true := bne_iff_ne.mpr hk0
      simp only [hbt, ↓reduceIte]
      rw [evalAlts_cons, evalAlts_cons]
      by_cases heq : ak = key
      · simp only [heq, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
        exact evalAlts_filter_ne hne rest

private theorem evalAlts_hot_split_rel {P P' : Program} {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {hotKeys : List CtorKey} {alts hotAlts hotAlts' coldAlts : List Alt}
      {d : Option Code} {rest' : Code} {key : CtorKey} {v : Val},
      extractHotAlts alts hotKeys = some (hotAlts, coldAlts) →
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize hotAlts' + rest'.size + 2 →
        checkSplitCode b b' = true →
        eval P' k ρ J' b' = .ok w →
        eval P k ρ J b = .ok w) →
      (eval P' k ρ J' rest' = .ok v → evalAlts P k ρ J key coldAlts d = .ok v) →
      checkSplitAlts hotAlts hotAlts' = true →
      evalAlts P' k ρ J' key hotAlts' (some rest') = .ok v →
      evalAlts P k ρ J key alts d = .ok v
  | [], alts, hotAlts, hotAlts', coldAlts, d, rest', key, v, hex, _, hRest, ha, hev => by
    simp only [extractHotAlts, Option.some.injEq, Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    cases hotAlts' with
    | cons _ _ => simp [checkSplitAlts] at ha
    | nil =>
      rw [evalAlts_nil] at hev
      exact hRest hev
  | k0 :: ks, alts, hotAlts, hotAlts', coldAlts, d, rest', key, v, hex, hEval, hRest, ha, hev => by
    unfold extractHotAlts at hex
    cases hfind : alts.find? (·.key == k0) with
    | none => simp [hfind] at hex
    | some a =>
      simp only [hfind] at hex
      cases hrec : extractHotAlts (alts.filter (·.key != k0)) ks with
      | none => simp [hrec] at hex
      | some p =>
        rcases p with ⟨hs, cs⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hex
        obtain ⟨rfl, rfl⟩ := hex
        cases hotAlts' with
        | nil => simp [checkSplitAlts] at ha
        | cons a' hs' =>
          cases a with | mk ak ab =>
          cases a' with | mk ak' ab' =>
          unfold checkSplitAlts at ha
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
          obtain ⟨⟨rfl, hab⟩, hhs⟩ := ha
          have hak0 : ak = k0 := beq_iff_eq.mp (by simpa only [Alt.key] using List.find?_some hfind)
          rw [evalAlts_cons] at hev
          by_cases hkey : ak = key
          · simp only [hkey, ↓reduceIte] at hev
            have hkeyEq : key = k0 := hkey.symm.trans hak0
            have hfindKey : alts.find? (·.key == key) = some (.mk ak ab) := by
              rw [hkeyEq]; exact hfind
            rw [evalAlts_of_find?_some hfindKey]
            dsimp only [Alt.body]
            exact hEval ab ab' v (by simp [Code.altsSize]; omega) hab hev
          · simp only [hkey, ↓reduceIte] at hev
            have hne : key ≠ k0 := fun h => hkey (hak0.trans h.symm)
            rw [← evalAlts_filter_ne hne alts]
            exact evalAlts_hot_split_rel hrec
              (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
              hRest hhs hev

private theorem eval_step {P P' : Program} (hProg : checkSplitProgram P P' = true)
    {k : Nat} (ih : SimIH P P' k) :
    ∀ (ρ : Env) (J' J : List JEntry) (c c' : Code) (v : Val),
      checkSplitCode c c' = true →
      JStackRel J' J →
      eval P' k ρ J' c' = .ok v →
      eval P k ρ J c = .ok v
  | ρ, J', J, c, .jp j' ps' r' b' rest', v, hchk, hJ, heval => by
      cases c with
      | jp j ps r b rest =>
        unfold checkSplitCode at hchk
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with hWrap | ⟨⟨⟨rfl, rfl, rfl⟩, hb⟩, hrest⟩
        · cases ps' with
          | cons _ _ => simp at hWrap
          | nil =>
            cases r' with
            | true => simp at hWrap
            | false =>
              cases rest' with
              | jmp j'' as'' =>
                cases as'' with
                | cons _ _ => simp at hWrap
                | nil =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hWrap
                  obtain ⟨rfl, hb⟩ := hWrap
                  rw [eval_wrap_jp] at heval
                  exact eval_step hProg ih ρ J' J (.jp j ps r b rest) b' v hb hJ heval
              | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap => simp at hWrap
        · rw [eval_jp] at heval ⊢
          exact eval_step hProg ih ρ
            ({ id := j, charged := false, env := ρ, params := ps, body := b', isRec := r } :: J')
            ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J)
            rest rest' v hrest (.cons rfl rfl rfl rfl rfl hb hJ) heval
      | bind _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        cases ps' with
        | cons _ _ => simp [checkSplitCode] at hchk
        | nil =>
          cases r' with
          | true => simp [checkSplitCode] at hchk
          | false =>
            cases rest' with
            | jmp j'' as'' =>
              cases as'' with
              | cons _ _ => simp [checkSplitCode] at hchk
              | nil =>
                simp only [checkSplitCode, Bool.and_eq_true, beq_iff_eq] at hchk
                obtain ⟨rfl, hb⟩ := hchk
                rw [eval_wrap_jp] at heval
                exact eval_step hProg ih ρ J' J _ b' v hb hJ heval
            | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
              simp [checkSplitCode] at hchk
  | ρ, J', J, c, .bind x' r' rest', v, hchk, hJ, heval => by
      obtain ⟨hknown, hctors, _, _, _⟩ := checkSplitProgram_spec hProg
      cases c with
      | bind x r rest =>
        unfold checkSplitCode at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨rfl, rfl⟩, hrest⟩ := hchk
        cases r with
        | call f as =>
          rw [eval_bindCall] at heval ⊢
          obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
          have hvs := result_ofOption_ok_inv hvsO
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
          rw [hvs]
          simp only [Result.ofOption, Result.bind_ok, evalCall_step hProg ih hval]
          exact eval_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hJ hcont
        | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors] at hval
          rw [hval]
          simp only [Result.bind_ok]
          exact eval_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hJ hcont
      | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap => simp [checkSplitCode] at hchk
  | ρ, J', J, c, .case x' alts' d', v, hchk, hJ, heval => by
      obtain ⟨hknown, _, _, _, _⟩ := checkSplitProgram_spec hProg
      cases c with
      | case x alts d =>
        unfold checkSplitCode at hchk
        split at hchk
        · rename_i hxEq
          obtain rfl := beq_iff_eq.mp hxEq
          split at hchk
          · simp only [Bool.and_eq_true] at hchk
            obtain ⟨ha, hd⟩ := hchk
            rw [eval_case] at heval ⊢
            obtain ⟨xv, hxO, hev1⟩ := result_bind_ok_inv heval
            have hx := result_ofOption_ok_inv hxO
            rw [hx]
            simp only [Result.ofOption, Result.bind_ok]
            rw [hknown] at hev1
            cases hct : xv.asCtor P.known with
            | none => simp [hct] at hev1
            | some pair =>
              rcases pair with ⟨key, fs⟩
              simp only [hct] at hev1
              exact evalAlts_rel
                (fun b b' w hsz hb hevB => eval_step hProg ih ρ J' J b b' w hb hJ hevB)
                ha hd hev1
          · cases hd' : d' with
            | none => simp [hd'] at hchk
            | some rest' =>
              simp only [hd', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
              rw [hd'] at heval
              rw [eval_case] at heval ⊢
              obtain ⟨xv, hxO, hev1⟩ := result_bind_ok_inv heval
              have hx := result_ofOption_ok_inv hxO
              rw [hx]
              simp only [Result.ofOption, Result.bind_ok]
              rw [hknown] at hev1
              cases hct : xv.asCtor P.known with
              | none => simp [hct] at hev1
              | some pair =>
                rcases pair with ⟨key, _⟩
                simp only [hct] at hev1
                rcases hchk with ⟨⟨_, ha⟩, hrestChk⟩ | ⟨_, hhot⟩
                · have hrestSim : eval P' k ρ J' rest' = .ok v →
                      evalAlts P k ρ J key (alts.drop alts'.length) d = .ok v := fun hEvRest => by
                    have hrestDec : rest'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                      rw [hd']; simp only [Code.size, Code.optSize]; omega
                    have hCaseDrop : eval P k ρ J (.case x (alts.drop alts'.length) d) = .ok v :=
                      eval_step hProg ih ρ J' J (.case x (alts.drop alts'.length) d) rest' v hrestChk hJ hEvRest
                    rw [eval_case, hx] at hCaseDrop
                    simp only [Result.ofOption, Result.bind_ok, hct] at hCaseDrop
                    exact hCaseDrop
                  rw [← List.take_append_drop alts'.length alts]
                  exact evalAlts_split_rel
                    (fun b b' w hsz hb hevB => by
                      have hbDec : b'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                        rw [hd']; simp only [Code.size, Code.optSize]; omega
                      exact eval_step hProg ih ρ J' J b b' w hb hJ hevB)
                    hrestSim ha hev1
                · cases hex : extractHotAlts alts (alts'.map (·.key)) with
                  | none => simp [hex] at hhot
                  | some hc =>
                    rcases hc with ⟨hotAlts, coldAlts⟩
                    simp only [hex, Bool.and_eq_true] at hhot
                    obtain ⟨ha, hrestChk⟩ := hhot
                    have hrestSim : eval P' k ρ J' rest' = .ok v →
                        evalAlts P k ρ J key coldAlts d = .ok v := fun hEvRest => by
                      have hrestDec : rest'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                        rw [hd']; simp only [Code.size, Code.optSize]; omega
                      have hCaseCold : eval P k ρ J (.case x coldAlts d) = .ok v :=
                        eval_step hProg ih ρ J' J (.case x coldAlts d) rest' v hrestChk hJ hEvRest
                      rw [eval_case, hx] at hCaseCold
                      simp only [Result.ofOption, Result.bind_ok, hct] at hCaseCold
                      exact hCaseCold
                    exact evalAlts_hot_split_rel hex
                      (fun b b' w hsz hb hevB => by
                        have hbDec : b'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                          rw [hd']; simp only [Code.size, Code.optSize]; omega
                        exact eval_step hProg ih ρ J' J b b' w hb hJ hevB)
                      hrestSim ha hev1
        · cases hchk
      | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap => simp [checkSplitCode] at hchk
  | ρ, J', J, c, .jmp j' as', v, hchk, hJ, heval => by
      cases c with
      | jmp j as =>
        unfold checkSplitCode at hchk
        simp only [decide_eq_true_eq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        rw [eval_jmp] at heval
        obtain ⟨⟨e', rest'⟩, hlu'O, hev1⟩ := result_bind_ok_inv heval
        have hlu' := result_ofOption_ok_inv hlu'O
        obtain ⟨vs, hvsO, hev2⟩ := result_bind_ok_inv hev1
        have hvs := result_ofOption_ok_inv hvsO
        obtain ⟨e, rest, hlu, hid, hch, hps, hrec, henv, hbody, hrestRel⟩ := lookupJ_rel hJ hlu'
        rw [eval_jmp_of P k ρ J hlu hvs]
        unfold jumpTo at hev2 ⊢
        rw [hps, hch, henv] at hev2
        split at hev2
        · rename_i hlen
          simp only [hlen, ↓reduceIte]
          have hAfter : JStackRel (e'.after rest') (e.after rest) := by
            unfold JEntry.after
            rw [hrec]
            split
            · exact .cons hid rfl hps rfl henv hbody hrestRel
            · exact hrestRel
          cases hce : e.charged with
          | true =>
            rw [hce] at hev2
            simp only [↓reduceIte] at hev2 ⊢
            cases k with
            | zero => simp [later] at hev2
            | succ k' =>
              simp only [later] at hev2 ⊢
              exact (ih k' (by omega)).2 _ _ _ e.body e'.body v hbody hAfter hev2
          | false =>
            rw [hce] at hev2
            simp only [Bool.false_eq_true, ↓reduceIte] at hev2 ⊢
            have hw : e'.body.size + jweight (e'.after rest') < Code.size (.jmp j as) + jweight J' := by
              have hlw := lookupJ_weight j hlu'
              rw [JEntry.jweight_after]
              simp only [Code.size, JEntry.weight, hch, hce, Bool.false_eq_true, ↓reduceIte] at hlw ⊢
              omega
            exact eval_step hProg ih _ _ _ e.body e'.body v hbody hAfter hev2
        · cases hev2
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap => simp [checkSplitCode] at hchk
  | ρ, J', J, c, .ret a', v, hchk, _, heval => by
      cases c with
      | ret a =>
        unfold checkSplitCode at hchk
        simp only [decide_eq_true_eq] at hchk; subst hchk
        rw [eval_ret] at heval ⊢; exact heval
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | tcall _ _ | trap => simp [checkSplitCode] at hchk
  | ρ, J', J, c, .tcall f' as', v, hchk, _, heval => by
      cases c with
      | tcall f as =>
        unfold checkSplitCode at hchk
        simp only [decide_eq_true_eq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        rw [eval_tcall] at heval ⊢
        obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
        have hvs := result_ofOption_ok_inv hvsO
        rw [hvs]
        simp only [Result.ofOption, Result.bind_ok]
        exact evalCall_step hProg ih hcall
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | trap => simp [checkSplitCode] at hchk
  | ρ, J', J, c, .trap, v, hchk, _, heval => by
      cases c with
      | trap => rw [eval_trap] at heval; cases heval
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ => simp [checkSplitCode] at hchk
termination_by _ J' _ _ c' _ _ _ _ => c'.size + jweight J'
decreasing_by
  all_goals first
    | exact hw
    | exact hrestDec
    | exact hbDec
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem sim_strong {P P' : Program} (hProg : checkSplitProgram P P' = true) :
    ∀ k, SimIH P P' k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk
    have ihJ : SimIH P P' j := ih j hjk
    exact ⟨fun _ _ _ hev => evalCall_step hProg ihJ hev,
           fun ρ J' J c c' v hchk hJ hev => eval_step hProg ihJ ρ J' J c c' v hchk hJ hev⟩

/-- **Main Exact Backward Soundness Theorem for Fast-Path / Cold-Path Outlining**:
if `checkSplitProgram P P' = true`, then every successful evaluation of `P'` is
an identical evaluation of `P` at the exact same clock `k` and exact same value `v`. -/
theorem evalCall_splitFastpath {P P' : Program} (hProg : checkSplitProgram P P' = true)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val}
    (heval : evalCall P' k f vs = .ok v) :
    evalCall P k f vs = .ok v :=
  evalCall_step hProg (sim_strong hProg k) heval

/-! ### Exact Forward Simulation & Bidirectional Equivalence -/

private theorem lookupJ_rel_fwd {j : JoinId} :
    ∀ {J' J : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackRel J' J →
      lookupJ j J = some (e, rest) →
      ∃ e' rest',
        lookupJ j J' = some (e', rest') ∧
        e'.id = e.id ∧ e'.charged = e.charged ∧ e'.params = e.params ∧
        e'.isRec = e.isRec ∧ e'.env = e.env ∧
        checkSplitCode e.body e'.body = true ∧
        JStackRel rest' rest
  | [], [], _, _, .nil, h => by simp [lookupJ] at h
  | e' :: J', e :: J, _, _, .cons hid hch hps hrec henv hbody hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e', J', rfl, hid, hch, hps, hrec, henv, hbody, hrest⟩
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_rel_fwd hrest h

private abbrev SimFwdIH (P P' : Program) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f vs v, evalCall P j f vs = .ok v → evalCall P' j f vs = .ok v) ∧
    (∀ ρ J' J c c' v,
      checkSplitCode c c' = true →
      JStackRel J' J →
      eval P j ρ J c = .ok v →
      eval P' j ρ J' c' = .ok v)

private theorem evalCall_fwd_step {P P' : Program} (hProg : checkSplitProgram P P' = true)
    {k : Nat} (ih : SimFwdIH P P' k)
    {f : FunId} {vs : List Val} {v : Val}
    (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f vs = .ok v := by
  rw [evalCall_eq] at heval
  cases hPf : P.fun? f with
  | none => rw [hPf] at heval; cases heval
  | some fd =>
    rw [hPf] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨fd', hPf', hcf⟩ := checkSplitProgram_spec_fwd hProg f fd hPf
    unfold checkSplitFun at hcf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf
    obtain ⟨hpEq, hbody⟩ := hcf
    rw [evalCall_of P' k hPf']
    unfold callFun
    rw [← hpEq]
    split at heval
    · rename_i hlen
      simp only [hlen, ↓reduceIte]
      cases k with
      | zero => simp [later] at heval
      | succ j =>
        simp only [later] at heval ⊢
        exact (ih j (by omega)).2 _ [] [] fd.body fd'.body v hbody .nil heval
    · cases heval

private theorem evalAlts_fwd_rel {P P' : Program} {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {alts alts' : List Alt} {d d' : Option Code} {key : CtorKey} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize alts' + Code.optSize d' + 2 →
        checkSplitCode b b' = true →
        eval P k ρ J b = .ok w →
        eval P' k ρ J' b' = .ok w) →
      checkSplitAlts alts alts' = true →
      checkSplitOpt d d' = true →
      evalAlts P k ρ J key alts d = .ok v →
      evalAlts P' k ρ J' key alts' d' = .ok v
  | [], [], d, d', key, v, hEval, _, hd, hev => by
    cases d <;> cases d'
    · rw [evalAlts_nil] at hev; cases hev
    · simp [checkSplitOpt] at hd
    · simp [checkSplitOpt] at hd
    · rename_i c c'
      simp only [checkSplitOpt] at hd
      rw [evalAlts_nil] at hev ⊢
      exact hEval c c' v (by simp [Code.altsSize, Code.optSize]) hd hev
  | [], _ :: _, _, _, _, _, _, ha, _, _ => by simp [checkSplitAlts] at ha
  | _ :: _, [], _, _, _, _, _, ha, _, _ => by simp [checkSplitAlts] at ha
  | .mk ak ab :: rest, .mk ak' ab' :: rest', d, d', key, v, hEval, ha, hd, hev => by
    unfold checkSplitAlts at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨rfl, hab⟩, hrest⟩ := ha
    rw [evalAlts_cons] at hev ⊢
    split at hev
    · rename_i heq
      simp only [heq, ↓reduceIte]
      exact hEval ab ab' v (by simp [Code.altsSize]; omega) hab hev
    · rename_i hne
      simp only [hne, ↓reduceIte]
      exact evalAlts_fwd_rel
        (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
        hrest hd hev

private theorem evalAlts_split_fwd_rel {P P' : Program} {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {alts₁ alts₁' alts₂ : List Alt} {d : Option Code} {rest' : Code} {key : CtorKey} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize alts₁' + rest'.size + 2 →
        checkSplitCode b b' = true →
        eval P k ρ J b = .ok w →
        eval P' k ρ J' b' = .ok w) →
      (evalAlts P k ρ J key alts₂ d = .ok v → eval P' k ρ J' rest' = .ok v) →
      checkSplitAlts alts₁ alts₁' = true →
      evalAlts P k ρ J key (alts₁ ++ alts₂) d = .ok v →
      evalAlts P' k ρ J' key alts₁' (some rest') = .ok v
  | [], [], _, _, _, _, _, _, hRest, _, hev => by
    rw [evalAlts_nil]
    exact hRest hev
  | [], _ :: _, _, _, _, _, _, _, _, ha, _ => by simp [checkSplitAlts] at ha
  | _ :: _, [], _, _, _, _, _, _, _, ha, _ => by simp [checkSplitAlts] at ha
  | .mk ak ab :: t₁, .mk ak' ab' :: t₁', alts₂, d, rest', key, v, hEval, hRest, ha, hev => by
    unfold checkSplitAlts at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨rfl, hab⟩, ht⟩ := ha
    rw [List.cons_append, evalAlts_cons] at hev
    rw [evalAlts_cons]
    split at hev
    · rename_i heq
      simp only [heq, ↓reduceIte]
      exact hEval ab ab' v (by simp [Code.altsSize]; omega) hab hev
    · rename_i hne
      simp only [hne, ↓reduceIte]
      exact evalAlts_split_fwd_rel
        (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
        hRest ht hev

private theorem evalAlts_hot_split_fwd_rel {P P' : Program} {k : Nat} {ρ : Env}
    {J' J : List JEntry} :
    ∀ {hotKeys : List CtorKey} {alts hotAlts hotAlts' coldAlts : List Alt}
      {d : Option Code} {rest' : Code} {key : CtorKey} {v : Val},
      extractHotAlts alts hotKeys = some (hotAlts, coldAlts) →
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize hotAlts' + rest'.size + 2 →
        checkSplitCode b b' = true →
        eval P k ρ J b = .ok w →
        eval P' k ρ J' b' = .ok w) →
      (evalAlts P k ρ J key coldAlts d = .ok v → eval P' k ρ J' rest' = .ok v) →
      checkSplitAlts hotAlts hotAlts' = true →
      evalAlts P k ρ J key alts d = .ok v →
      evalAlts P' k ρ J' key hotAlts' (some rest') = .ok v
  | [], alts, hotAlts, hotAlts', coldAlts, d, rest', key, v, hex, _, hRest, ha, hev => by
    simp only [extractHotAlts, Option.some.injEq, Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    cases hotAlts' with
    | cons _ _ => simp [checkSplitAlts] at ha
    | nil =>
      rw [evalAlts_nil]
      exact hRest hev
  | k0 :: ks, alts, hotAlts, hotAlts', coldAlts, d, rest', key, v, hex, hEval, hRest, ha, hev => by
    unfold extractHotAlts at hex
    cases hfind : alts.find? (·.key == k0) with
    | none => simp [hfind] at hex
    | some a =>
      simp only [hfind] at hex
      cases hrec : extractHotAlts (alts.filter (·.key != k0)) ks with
      | none => simp [hrec] at hex
      | some p =>
        rcases p with ⟨hs, cs⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hex
        obtain ⟨rfl, rfl⟩ := hex
        cases hotAlts' with
        | nil => simp [checkSplitAlts] at ha
        | cons a' hs' =>
          cases a with | mk ak ab =>
          cases a' with | mk ak' ab' =>
          unfold checkSplitAlts at ha
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
          obtain ⟨⟨rfl, hab⟩, hhs⟩ := ha
          have hak0 : ak = k0 := beq_iff_eq.mp (by simpa only [Alt.key] using List.find?_some hfind)
          rw [evalAlts_cons]
          by_cases hkey : ak = key
          · simp only [hkey, ↓reduceIte]
            have hkeyEq : key = k0 := hkey.symm.trans hak0
            have hfindKey : alts.find? (·.key == key) = some (.mk ak ab) := by
              rw [hkeyEq]; exact hfind
            rw [evalAlts_of_find?_some hfindKey] at hev
            dsimp only [Alt.body] at hev
            exact hEval ab ab' v (by simp [Code.altsSize]; omega) hab hev
          · simp only [hkey, ↓reduceIte]
            have hne : key ≠ k0 := fun h => hkey (hak0.trans h.symm)
            rw [← evalAlts_filter_ne hne alts] at hev
            exact evalAlts_hot_split_fwd_rel hrec
              (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
              hRest hhs hev

private theorem eval_fwd_step {P P' : Program} (hProg : checkSplitProgram P P' = true)
    {k : Nat} (ih : SimFwdIH P P' k) :
    ∀ (ρ : Env) (J' J : List JEntry) (c c' : Code) (v : Val),
      checkSplitCode c c' = true →
      JStackRel J' J →
      eval P k ρ J c = .ok v →
      eval P' k ρ J' c' = .ok v
  | ρ, J', J, c, .jp j' ps' r' b' rest', v, hchk, hJ, heval => by
      cases c with
      | jp j ps r b rest =>
        unfold checkSplitCode at hchk
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with hWrap | ⟨⟨⟨rfl, rfl, rfl⟩, hb⟩, hrest⟩
        · cases ps' with
          | cons _ _ => simp at hWrap
          | nil =>
            cases r' with
            | true => simp at hWrap
            | false =>
              cases rest' with
              | jmp j'' as'' =>
                cases as'' with
                | cons _ _ => simp at hWrap
                | nil =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hWrap
                  obtain ⟨rfl, hb⟩ := hWrap
                  rw [eval_wrap_jp]
                  exact eval_fwd_step hProg ih ρ J' J (.jp j ps r b rest) b' v hb hJ heval
              | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap => simp at hWrap
        · rw [eval_jp] at heval ⊢
          exact eval_fwd_step hProg ih ρ
            ({ id := j, charged := false, env := ρ, params := ps, body := b', isRec := r } :: J')
            ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J)
            rest rest' v hrest (.cons rfl rfl rfl rfl rfl hb hJ) heval
      | bind _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        cases ps' with
        | cons _ _ => simp [checkSplitCode] at hchk
        | nil =>
          cases r' with
          | true => simp [checkSplitCode] at hchk
          | false =>
            cases rest' with
            | jmp j'' as'' =>
              cases as'' with
              | cons _ _ => simp [checkSplitCode] at hchk
              | nil =>
                simp only [checkSplitCode, Bool.and_eq_true, beq_iff_eq] at hchk
                obtain ⟨rfl, hb⟩ := hchk
                rw [eval_wrap_jp]
                exact eval_fwd_step hProg ih ρ J' J _ b' v hb hJ heval
            | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
              simp [checkSplitCode] at hchk
  | ρ, J', J, c, .bind x' r' rest', v, hchk, hJ, heval => by
      obtain ⟨hknown, hctors, _, _, _⟩ := checkSplitProgram_spec hProg
      cases c with
      | bind x r rest =>
        unfold checkSplitCode at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨rfl, rfl⟩, hrest⟩ := hchk
        cases r with
        | call f as =>
          rw [eval_bindCall] at heval ⊢
          obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
          have hvs := result_ofOption_ok_inv hvsO
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
          rw [hvs]
          simp only [Result.ofOption, Result.bind_ok, evalCall_fwd_step hProg ih hval]
          exact eval_fwd_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hJ hcont
        | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors, hval]
          simp only [Result.bind_ok]
          exact eval_fwd_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hJ hcont
      | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap => simp [checkSplitCode] at hchk
  | ρ, J', J, c, .case x' alts' d', v, hchk, hJ, heval => by
      obtain ⟨hknown, _, _, _, _⟩ := checkSplitProgram_spec hProg
      cases c with
      | case x alts d =>
        unfold checkSplitCode at hchk
        split at hchk
        · rename_i hxEq
          obtain rfl := beq_iff_eq.mp hxEq
          split at hchk
          · simp only [Bool.and_eq_true] at hchk
            obtain ⟨ha, hd⟩ := hchk
            rw [eval_case] at heval ⊢
            obtain ⟨xv, hxO, hev1⟩ := result_bind_ok_inv heval
            have hx := result_ofOption_ok_inv hxO
            rw [hx]
            simp only [Result.ofOption, Result.bind_ok, hknown]
            cases hct : xv.asCtor P.known with
            | none => simp [hct] at hev1
            | some pair =>
              rcases pair with ⟨key, _⟩
              simp only [hct] at hev1 ⊢
              exact evalAlts_fwd_rel
                (fun b b' w hsz hb hevB => eval_fwd_step hProg ih ρ J' J b b' w hb hJ hevB)
                ha hd hev1
          · cases hd' : d' with
            | none => simp [hd'] at hchk
            | some rest' =>
              simp only [hd', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
              rw [eval_case] at heval ⊢
              obtain ⟨xv, hxO, hev1⟩ := result_bind_ok_inv heval
              have hx := result_ofOption_ok_inv hxO
              rw [hx]
              simp only [Result.ofOption, Result.bind_ok, hknown]
              cases hct : xv.asCtor P.known with
              | none => simp [hct] at hev1
              | some pair =>
                rcases pair with ⟨key, _⟩
                simp only [hct] at hev1 ⊢
                rcases hchk with ⟨⟨_, ha⟩, hrestChk⟩ | ⟨_, hhot⟩
                · have hrestSim : evalAlts P k ρ J key (alts.drop alts'.length) d = .ok v →
                      eval P' k ρ J' rest' = .ok v := fun hEvDrop => by
                    have hrestDec : rest'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                      rw [hd']; simp only [Code.size, Code.optSize]; omega
                    have hCaseDrop : eval P k ρ J (.case x (alts.drop alts'.length) d) = .ok v := by
                      rw [eval_case, hx]
                      simp only [Result.ofOption, Result.bind_ok, hct]
                      exact hEvDrop
                    exact eval_fwd_step hProg ih ρ J' J (.case x (alts.drop alts'.length) d) rest' v hrestChk hJ hCaseDrop
                  rw [← List.take_append_drop alts'.length alts] at hev1
                  exact evalAlts_split_fwd_rel
                    (fun b b' w hsz hb hevB => by
                      have hbDec : b'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                        rw [hd']; simp only [Code.size, Code.optSize]; omega
                      exact eval_fwd_step hProg ih ρ J' J b b' w hb hJ hevB)
                    hrestSim ha hev1
                · cases hex : extractHotAlts alts (alts'.map (·.key)) with
                  | none => simp [hex] at hhot
                  | some hc =>
                    rcases hc with ⟨hotAlts, coldAlts⟩
                    simp only [hex, Bool.and_eq_true] at hhot
                    obtain ⟨ha, hrestChk⟩ := hhot
                    have hrestSim : evalAlts P k ρ J key coldAlts d = .ok v →
                        eval P' k ρ J' rest' = .ok v := fun hEvCold => by
                      have hrestDec : rest'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                        rw [hd']; simp only [Code.size, Code.optSize]; omega
                      have hCaseCold : eval P k ρ J (.case x coldAlts d) = .ok v := by
                        rw [eval_case, hx]
                        simp only [Result.ofOption, Result.bind_ok, hct]
                        exact hEvCold
                      exact eval_fwd_step hProg ih ρ J' J (.case x coldAlts d) rest' v hrestChk hJ hCaseCold
                    exact evalAlts_hot_split_fwd_rel hex
                      (fun b b' w hsz hb hevB => by
                        have hbDec : b'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                          rw [hd']; simp only [Code.size, Code.optSize]; omega
                        exact eval_fwd_step hProg ih ρ J' J b b' w hb hJ hevB)
                      hrestSim ha hev1
        · cases hchk
      | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap => simp [checkSplitCode] at hchk
  | ρ, J', J, c, .jmp j' as', v, hchk, hJ, heval => by
      cases c with
      | jmp j as =>
        unfold checkSplitCode at hchk
        simp only [decide_eq_true_eq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        rw [eval_jmp] at heval
        obtain ⟨⟨e, rest⟩, hluO, hev1⟩ := result_bind_ok_inv heval
        have hlu := result_ofOption_ok_inv hluO
        obtain ⟨vs, hvsO, hev2⟩ := result_bind_ok_inv hev1
        have hvs := result_ofOption_ok_inv hvsO
        obtain ⟨e', rest', hlu', hid, hch, hps, hrec, henv, hbody, hrestRel⟩ := lookupJ_rel_fwd hJ hlu
        rw [eval_jmp_of P' k ρ J' hlu' hvs]
        unfold jumpTo at hev2 ⊢
        rw [hps, hch, henv]
        split at hev2
        · rename_i hlen
          simp only [hlen, ↓reduceIte]
          have hAfter : JStackRel (e'.after rest') (e.after rest) := by
            unfold JEntry.after
            rw [hrec]
            split
            · exact .cons hid rfl hps rfl henv hbody hrestRel
            · exact hrestRel
          cases hce : e.charged with
          | true =>
            rw [hce] at hev2
            simp only [↓reduceIte] at hev2 ⊢
            cases k with
            | zero => simp [later] at hev2
            | succ k' =>
              simp only [later] at hev2 ⊢
              exact (ih k' (by omega)).2 _ _ _ e.body e'.body v hbody hAfter hev2
          | false =>
            rw [hce] at hev2
            simp only [Bool.false_eq_true, ↓reduceIte] at hev2 ⊢
            have hw : e'.body.size + jweight (e'.after rest') < Code.size (.jmp j as) + jweight J' := by
              have hlw := lookupJ_weight j hlu'
              rw [JEntry.jweight_after]
              simp only [Code.size, JEntry.weight, hch, hce, Bool.false_eq_true, ↓reduceIte] at hlw ⊢
              omega
            exact eval_fwd_step hProg ih _ _ _ e.body e'.body v hbody hAfter hev2
        · cases hev2
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap => simp [checkSplitCode] at hchk
  | ρ, J', J, c, .ret a', v, hchk, _, heval => by
      cases c with
      | ret a =>
        unfold checkSplitCode at hchk
        simp only [decide_eq_true_eq] at hchk; subst hchk
        rw [eval_ret] at heval ⊢; exact heval
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | tcall _ _ | trap => simp [checkSplitCode] at hchk
  | ρ, J', J, c, .tcall f' as', v, hchk, _, heval => by
      cases c with
      | tcall f as =>
        unfold checkSplitCode at hchk
        simp only [decide_eq_true_eq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        rw [eval_tcall] at heval ⊢
        obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
        have hvs := result_ofOption_ok_inv hvsO
        rw [hvs]
        simp only [Result.ofOption, Result.bind_ok]
        exact evalCall_fwd_step hProg ih hcall
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | trap => simp [checkSplitCode] at hchk
  | ρ, J', J, c, .trap, v, hchk, _, heval => by
      cases c with
      | trap => rw [eval_trap] at heval; cases heval
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ => simp [checkSplitCode] at hchk
termination_by _ J' _ _ c' _ _ _ _ => c'.size + jweight J'
decreasing_by
  all_goals first
    | exact hw
    | exact hrestDec
    | exact hbDec
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem sim_fwd_strong {P P' : Program} (hProg : checkSplitProgram P P' = true) :
    ∀ k, SimFwdIH P P' k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk
    have ihJ : SimFwdIH P P' j := ih j hjk
    exact ⟨fun _ _ _ hev => evalCall_fwd_step hProg ihJ hev,
           fun ρ J' J c c' v hchk hJ hev => eval_fwd_step hProg ihJ ρ J' J c c' v hchk hJ hev⟩

/-- **Exact Forward Simulation Theorem for Fast-Path / Cold-Path Outlining**:
if `checkSplitProgram P P' = true`, then every successful evaluation of `P` is
an identical evaluation of `P'` at the exact same clock `k` and exact same value `v`. -/
theorem evalCall_splitFastpath_fwd {P P' : Program} (hProg : checkSplitProgram P P' = true)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val}
    (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f vs = .ok v :=
  evalCall_fwd_step hProg (sim_fwd_strong hProg k) heval

/-- **Exact Bidirectional Equivalence Theorem for Fast-Path / Cold-Path Outlining**:
if `checkSplitProgram P P' = true`, then `P'` and `P` have identical successful call
evaluations at every clock `k`, function `f`, arguments `vs`, and value `v`. -/
theorem evalCall_splitFastpath_ok_iff {P P' : Program} (hProg : checkSplitProgram P P' = true)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val} :
    evalCall P' k f vs = .ok v ↔ evalCall P k f vs = .ok v :=
  ⟨evalCall_splitFastpath hProg, evalCall_splitFastpath_fwd hProg⟩

/-! ## 3. Untrusted Fast-Path / Cold-Path Planner & Fail-Closed Runner -/

mutual

private def maxJoinIdCode (acc : Nat) : Code → Nat
  | .bind _ _ k => maxJoinIdCode acc k
  | .jp j _ _ b k => maxJoinIdCode (maxJoinIdCode (max acc (j + 1)) b) k
  | .case _ alts d => maxJoinIdOpt (maxJoinIdAlts acc alts) d
  | .jmp j _ => max acc (j + 1)
  | .ret _ | .tcall _ _ | .trap => acc

private def maxJoinIdAlts (acc : Nat) : List Alt → Nat
  | [] => acc
  | .mk _ b :: rest => maxJoinIdAlts (maxJoinIdCode acc b) rest

private def maxJoinIdOpt (acc : Nat) : Option Code → Nat
  | none => acc
  | some c => maxJoinIdCode acc c

end

private def isOutlinedJpWrap (j : JoinId) : Code → Bool
  | .jmp j' [] => j == j'
  | _ => false

private def isAlreadyTrivialTail : Code → Bool
  | .ret _ | .tcall _ _ | .jmp _ _ | .trap => true
  | .jp j [] false _ (.jmp j' []) => j == j'
  | _ => false

mutual

/-- Maximum arm count of any `case` expression in `c`. -/
private def maxCaseAltsCode : Code → Nat
  | .bind _ _ k => maxCaseAltsCode k
  | .jp _ _ _ b k => max (maxCaseAltsCode b) (maxCaseAltsCode k)
  | .case _ alts d => max alts.length (max (maxCaseAltsAlts alts) (maxCaseAltsOpt d))
  | .jmp .. | .ret _ | .tcall .. | .trap => 0

private def maxCaseAltsAlts : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => max (maxCaseAltsCode b) (maxCaseAltsAlts rest)

private def maxCaseAltsOpt : Option Code → Nat
  | none => 0
  | some c => maxCaseAltsCode c

end

mutual

/-- Effective AST size remaining inside the enclosing chip after `TypedLower` lifts
recursive join points, explicit outlining wrappers (`.jp j [] false b (.jmp j [])`),
and oversized non-inline join points (`b.size > 192`) into separate chips. -/
private def inChipSize : Code → Nat
  | .bind _ _ k => 1 + inChipSize k
  | .jp j _ isRec b k =>
    if isRec || isOutlinedJpWrap j k || b.size > 192 then 4 + inChipSize k
    else 1 + inChipSize b + inChipSize k
  | .case _ alts d => 2 + inChipAltsSize alts + inChipOptSize d
  | .jmp .. | .ret _ | .tcall .. | .trap => 1

private def inChipAltsSize : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => inChipSize b + inChipAltsSize rest

private def inChipOptSize : Option Code → Nat
  | none => 0
  | some c => inChipSize c

end

/-- Estimated column/lookup weight of one FIR RHS inside its enclosing chip.
Calls contribute dedicated LogUp send channels and argument/result wiring;
primitives and heap-stored constructors are heavier than copies and projections. -/
private def rhsWeight : Rhs → Nat
  | .call _ _ => 5
  | .prim _ _ => 2
  | .ctor _ _ => 2
  | .proj _ _ _ | .arg _ => 1

mutual

/-- Call- and primitive-weighted AST cost remaining inside the enclosing chip
after `TypedLower` lifts recursive join points, explicit outlining wrappers,
and oversized non-inline join points (`b.size > 192`). -/
private def inChipWeight : Code → Nat
  | .bind _ r k => rhsWeight r + inChipWeight k
  | .jp j _ isRec b k =>
    if isRec || isOutlinedJpWrap j k || b.size > 192 then 6 + inChipWeight k
    else 1 + inChipWeight b + inChipWeight k
  | .case _ alts d => 2 + inChipAltsWeight alts + inChipOptWeight d
  | .tcall _ _ => 5
  | .jmp .. | .ret _ | .trap => 1

private def inChipAltsWeight : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => inChipWeight b + inChipAltsWeight rest

private def inChipOptWeight : Option Code → Nat
  | none => 0
  | some c => inChipWeight c

end

private def bagCount (bag : List (FunId × Nat)) (f : FunId) : Nat :=
  match bag.find? (·.1 == f) with
  | some (_, n) => n
  | none => 0

private def bagInc (f : FunId) : List (FunId × Nat) → List (FunId × Nat)
  | [] => [(f, 1)]
  | (g, n) :: rest => if g == f then (g, n + 1) :: rest else (g, n) :: bagInc f rest

private def bagSetMax (f : FunId) (n : Nat) : List (FunId × Nat) → List (FunId × Nat)
  | [] => if n == 0 then [] else [(f, n)]
  | (g, m) :: rest =>
    if g == f then (g, max m n) :: rest
    else (g, m) :: bagSetMax f n rest

private def bagAdd (a b : List (FunId × Nat)) : List (FunId × Nat) :=
  a.foldl (init := b) fun acc (f, n) =>
    let prev := bagCount acc f
    bagSetMax f (prev + n) acc

private def bagMax (a b : List (FunId × Nat)) : List (FunId × Nat) :=
  a.foldl (init := b) fun acc (f, n) => bagSetMax f n acc

private def bagTotal (bag : List (FunId × Nat)) : Nat :=
  bag.foldl (init := 0) fun acc (_, n) => acc + n

private def bagExcess (arm otherMax : List (FunId × Nat)) : Nat :=
  arm.foldl (init := 0) fun acc (f, n) => acc + (n - bagCount otherMax f)

mutual

/-- Per-callee in-chip call multiplicity bag matching `Aiur.Optimized.LookupCalls`
merging: sequential calls sum (`bagAdd`/`bagInc`), mutually exclusive `case` arms
merge by pointwise maximum (`bagMax`), and lifted join points stop traversal. -/
private def inChipCallBag : Code → List (FunId × Nat)
  | .bind _ r k =>
    let kBag := inChipCallBag k
    match r with
    | .call f _ => bagInc f kBag
    | _ => kBag
  | .jp j _ isRec b k =>
    if isRec || isOutlinedJpWrap j k || b.size > 192 then inChipCallBag k
    else bagAdd (inChipCallBag b) (inChipCallBag k)
  | .case _ alts d => bagMax (inChipAltsCallBag alts) (inChipOptCallBag d)
  | .tcall f _ => [(f, 1)]
  | .jmp .. | .ret _ | .trap => []

private def inChipAltsCallBag : List Alt → List (FunId × Nat)
  | [] => []
  | .mk _ b :: rest => bagMax (inChipCallBag b) (inChipAltsCallBag rest)

private def inChipOptCallBag : Option Code → List (FunId × Nat)
  | none => []
  | some c => inChipCallBag c

end

/-- Identify a strictly unique multi-call outlier arm in a wide (`≥ 8`-arm) `case`
whose outlining strictly reduces the enclosing chip's merged LogUp call slots
(`excess ≥ 4`) while leaving cold switches and hot/light arms 1-hop in place. -/
private def outlierArmIdx? (alts : List Alt) (d : Option Code) : Option Nat :=
  if alts.length < 8 then none
  else
    let armCodes : List Code := alts.map (·.body) ++ match d with | some c => [c] | none => []
    let bags : List (List (FunId × Nat)) := armCodes.map inChipCallBag
    let totals : List Nat := bags.map bagTotal
    let (maxIdx, maxTot, secondMax, lightArms) :=
      totals.zipIdx.foldl (init := (0, 0, 0, 0)) fun (mi, mx, smx, lgt) (t, i) =>
        let lgt' := if t ≤ 1 then lgt + 1 else lgt
        if t > mx then (i, t, mx, lgt')
        else if t > smx then (mi, mx, t, lgt')
        else (mi, mx, smx, lgt')
    if maxTot ≥ 6 && maxTot ≥ secondMax + 4 && lightArms ≥ 2 then
      match armCodes[maxIdx]?, bags[maxIdx]? with
      | some armCode, some armBag =>
        if isAlreadyTrivialTail armCode then none
        else
          let otherMax := bags.zipIdx.foldl (init := ([] : List (FunId × Nat))) fun acc (b, i) =>
            if i == maxIdx then acc else bagMax b acc
          if bagExcess armBag otherMax ≥ 4 then some maxIdx else none
      | _, _ => none
    else none

mutual

private def hasMultiCallOutlierCase : Code → Bool
  | .bind _ _ k => hasMultiCallOutlierCase k
  | .jp _ _ _ b k => hasMultiCallOutlierCase b || hasMultiCallOutlierCase k
  | .case _ alts d =>
    (outlierArmIdx? alts d).isSome || hasMultiCallOutlierAlts alts || hasMultiCallOutlierOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

private def hasMultiCallOutlierAlts : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasMultiCallOutlierCase b || hasMultiCallOutlierAlts rest

private def hasMultiCallOutlierOpt : Option Code → Bool
  | none => false
  | some c => hasMultiCallOutlierCase c

end

private def outlineWeightedAltsM (minArmWeight : Nat) : List Alt → StateM (Nat × Nat) (List Alt)
  | [] => pure []
  | .mk k b :: rest => do
    let bOut ←
      if inChipWeight b > minArmWeight && !isAlreadyTrivialTail b then
        let (nextJ, cnt) ← get
        set (nextJ + 1, cnt + 1)
        pure (.jp nextJ [] false b (.jmp nextJ []))
      else pure b
    return .mk k bOut :: (← outlineWeightedAltsM minArmWeight rest)

private def outlineWeightedOptM (minArmWeight : Nat) : Option Code → StateM (Nat × Nat) (Option Code)
  | none => pure none
  | some c => do
    if inChipWeight c > minArmWeight && !isAlreadyTrivialTail c then
      let (nextJ, cnt) ← get
      set (nextJ + 1, cnt + 1)
      pure (some (.jp nextJ [] false c (.jmp nextJ [])))
    else pure (some c)

private def outlineAltAtM (idx : Nat) : List Alt → StateM (Nat × Nat) (List Alt)
  | [] => pure []
  | .mk k b :: rest => do
    match idx with
    | 0 =>
      if !isAlreadyTrivialTail b then
        let (nextJ, cnt) ← get
        set (nextJ + 1, cnt + 1)
        return .mk k (.jp nextJ [] false b (.jmp nextJ [])) :: rest
      else return .mk k b :: rest
    | i + 1 => return .mk k b :: (← outlineAltAtM i rest)

private def outlineAtIdxM (idx : Nat) (alts : List Alt) (d : Option Code) :
    StateM (Nat × Nat) (List Alt × Option Code) := do
  if idx < alts.length then
    return (← outlineAltAtM idx alts, d)
  else
    match d with
    | some c =>
      if !isAlreadyTrivialTail c then
        let (nextJ, cnt) ← get
        set (nextJ + 1, cnt + 1)
        return (alts, some (.jp nextJ [] false c (.jmp nextJ [])))
      else return (alts, some c)
    | none => return (alts, none)

private def outlineHeavyAltsM (minArmSize : Nat) : List Alt → StateM (Nat × Nat) (List Alt)
  | [] => pure []
  | .mk k b :: rest => do
    let bOut ←
      if inChipSize b > minArmSize && !isAlreadyTrivialTail b then
        let (nextJ, cnt) ← get
        set (nextJ + 1, cnt + 1)
        pure (.jp nextJ [] false b (.jmp nextJ []))
      else pure b
    return .mk k bOut :: (← outlineHeavyAltsM minArmSize rest)

private def outlineHeavyOptM (minArmSize : Nat) : Option Code → StateM (Nat × Nat) (Option Code)
  | none => pure none
  | some c => do
    if inChipSize c > minArmSize && !isAlreadyTrivialTail c then
      let (nextJ, cnt) ← get
      set (nextJ + 1, cnt + 1)
      pure (some (.jp nextJ [] false c (.jmp nextJ [])))
    else pure (some c)

/-- Partition `alts` into non-empty order-preserving chunks each having at most
`maxAlts` arms and cumulative `inChipSize ≤ maxChunkNodes` (always taking at least
one arm per chunk). -/
private def chunkAlts (maxAlts maxChunkNodes : Nat) (alts : List Alt) : List (List Alt) :=
  let rec go (cur : List Alt) (curLen curNodes : Nat) (acc : List (List Alt)) :
      List Alt → List (List Alt)
    | [] =>
      let acc' := if cur.isEmpty then acc else cur.reverse :: acc
      acc'.reverse
    | a :: rest =>
      let w := inChipSize a.body
      if curLen > 0 && (curLen ≥ maxAlts || curNodes + w > maxChunkNodes) then
        go [a] 1 w (cur.reverse :: acc) rest
      else
        go (a :: cur) (curLen + 1) (curNodes + w) acc rest
  go [] 0 0 [] alts

private def buildCaseChunksM (x : Var) (d' : Option Code) :
    List (List Alt) → StateM (Nat × Nat) Code
  | [] => pure (.case x [] d')
  | [lastChunk] => pure (.case x lastChunk d')
  | chunk :: rest => do
    let tailCode ← buildCaseChunksM x d' rest
    let (nextJ, cnt) ← get
    set (nextJ + 1, cnt + 1)
    pure (.case x chunk (some (.jp nextJ [] false tailCode (.jmp nextJ []))))

private def altsKeysNodup : List Alt → Bool
  | [] => true
  | .mk k _ :: rest => !(rest.any (·.key == k)) && altsKeysNodup rest

/-- An arm is an early exit (e.g. `.error e`, `.none`, `false`, trivial return/trap)
when it is already a trivial tail or tiny in both size and call weight. Auto-splitting
never outlines the sole heavy continuation arm paired with early-exit siblings, which
otherwise creates lockstep join-point chains executed on almost every call. -/
private def isEarlyExitArm (c : Code) : Bool :=
  isAlreadyTrivialTail c || (inChipSize c ≤ 24 && inChipWeight c ≤ 32)

private def countNonExitArms (alts : List Alt) (d : Option Code) : Nat :=
  let altCnt := alts.foldl (init := 0) fun acc a =>
    if isEarlyExitArm a.body then acc else acc + 1
  match d with
  | some c => if isEarlyExitArm c then altCnt else altCnt + 1
  | none => altCnt

private def countHeavyWeightedArms (minArmWeight : Nat) (alts : List Alt) (d : Option Code) : Nat :=
  let altCnt := alts.foldl (init := 0) fun acc a =>
    if inChipWeight a.body > minArmWeight && !isAlreadyTrivialTail a.body then acc + 1 else acc
  match d with
  | some c =>
    if inChipWeight c > minArmWeight && !isAlreadyTrivialTail c then altCnt + 1 else altCnt
  | none => altCnt

mutual

private def splitCodeM (coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes : Nat)
    (isExplicit autoSplit : Bool) (bindRun : Nat) : Code → StateM (Nat × Nat) Code
  | .bind x r k => do
    let bindRunCap := max 512 (autoSplitFunSize / 2)
    if autoSplit && bindRun ≥ bindRunCap then
      let k' ← splitCodeM coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes isExplicit autoSplit 0 k
      if inChipSize k' > 256 && !isAlreadyTrivialTail k' then
        let (nextJ, cnt) ← get
        set (nextJ + 1, cnt + 1)
        return .bind x r (.jp nextJ [] false k' (.jmp nextJ []))
      else
        return .bind x r k'
    else
      let k' ← splitCodeM coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes isExplicit autoSplit (bindRun + 1) k
      return .bind x r k'
  | .jp j ps isRec b k => do
    let bAuto := autoSplit || b.size > autoSplitFunSize || maxCaseAltsCode b > maxCaseAlts
    let b' ← splitCodeM coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes isExplicit bAuto 0 b
    let k' ← splitCodeM coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes isExplicit autoSplit 0 k
    return .jp j ps isRec b' k'
  | .case x alts d => do
    let alts1 ← splitAltsRecM coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes isExplicit autoSplit alts
    let d1 ← splitOptRecM coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes isExplicit autoSplit d
    let explicitOutline :=
      if isExplicit then
        let armSizes := alts.map (fun a => a.body.size) ++ match d with | some c => [c.size] | none => []
        armSizes.any (· ≤ coldMinSize) && armSizes.any (· > coldMinSize)
      else false
    let caseWeight := 2 + inChipAltsWeight alts1 + inChipOptWeight d1
    let autoMinArm := 450
    let nonExitArms := countNonExitArms alts1 d1
    let heavyArms := countHeavyWeightedArms autoMinArm alts1 d1
    let autoOutline :=
      autoSplit && caseWeight > 960 &&
        (heavyArms ≥ 2 || (nonExitArms ≥ 2 && caseWeight > 1600))
    let hotMax := min coldMinSize 28
    -- Hot-first arm partitioning (explicit `@[circuit_split_fastpath]` only): when a mixed
    -- case (≥ 4 arms, unique keys) has both lightweight hot arms (≤ hotMax) and ≥ 2 heavy
    -- cold arms (> hotMax), keep only the hot arms in the narrow fast-path dispatcher and
    -- fold all cold arms behind one `.jp` fallback chip. Auto-split functions use direct
    -- 1-hop `outlineWeightedAltsM` below to avoid 2-hop (`fn → coldJ → armJ`) dispatch rows.
    if explicitOutline && alts1.length ≥ 4 && altsKeysNodup alts1 then
      let hotAlts := alts1.filter fun a => inChipSize a.body ≤ hotMax
      let coldAlts := alts1.filter fun a => inChipSize a.body > hotMax
      if !hotAlts.isEmpty && coldAlts.length ≥ 2 then
        let coldAlts2 ← outlineHeavyAltsM hotMax coldAlts
        let d2 ← outlineHeavyOptM hotMax d1
        let coldTotalW := inChipAltsSize coldAlts2
        let coldBody ←
          if coldAlts2.length > maxCaseAlts ||
              (autoSplit && coldAlts2.length > 2 && coldTotalW > maxChunkNodes) then
            let cChunks := chunkAlts maxCaseAlts maxChunkNodes coldAlts2
            if cChunks.length ≥ 2 then buildCaseChunksM x d2 cChunks
            else pure (.case x coldAlts2 d2)
          else pure (.case x coldAlts2 d2)
        let (coldJ, cnt) ← get
        set (coldJ + 1, cnt + 1)
        let coldWrap : Option Code := some (.jp coldJ [] false coldBody (.jmp coldJ []))
        let hotTotalW := inChipAltsSize hotAlts
        if hotAlts.length > maxCaseAlts ||
            (autoSplit && hotAlts.length > 2 && hotTotalW > maxChunkNodes) then
          let hChunks := chunkAlts maxCaseAlts maxChunkNodes hotAlts
          if hChunks.length ≥ 2 then
            return (← buildCaseChunksM x coldWrap hChunks)
          else
            return .case x hotAlts coldWrap
        else
          return .case x hotAlts coldWrap
    let minArm := if explicitOutline then min coldMinSize 40 else autoMinArm
    let (alts2, d2) ←
      if explicitOutline then do
        let a' ← outlineHeavyAltsM minArm alts1
        let d' ← outlineHeavyOptM minArm d1
        pure (a', d')
      else if autoOutline then do
        let a' ← outlineWeightedAltsM minArm alts1
        let d' ← outlineWeightedOptM minArm d1
        pure (a', d')
      else
        match outlierArmIdx? alts1 d1 with
        | some idx => outlineAtIdxM idx alts1 d1
        | none => pure (alts1, d1)
    let totalAltsWeight := inChipAltsSize alts2
    if alts2.length > maxCaseAlts || (autoSplit && alts2.length > 2 && totalAltsWeight > maxChunkNodes) then
      let chunks := chunkAlts maxCaseAlts maxChunkNodes alts2
      if chunks.length ≥ 2 then
        buildCaseChunksM x d2 chunks
      else
        pure (.case x alts2 d2)
    else
      pure (.case x alts2 d2)
  | c => pure c

private def splitAltsRecM (coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes : Nat)
    (isExplicit autoSplit : Bool) : List Alt → StateM (Nat × Nat) (List Alt)
  | [] => pure []
  | .mk k b :: rest => do
    let b' ← splitCodeM coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes isExplicit autoSplit 0 b
    let rest' ← splitAltsRecM coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes isExplicit autoSplit rest
    return .mk k b' :: rest'

private def splitOptRecM (coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes : Nat)
    (isExplicit autoSplit : Bool) : Option Code → StateM (Nat × Nat) (Option Code)
  | none => pure none
  | some c => do
    return some (← splitCodeM coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes isExplicit autoSplit 0 c)

end

/-- Run fast-path / cold-path arm outlining on functions marked
`FnSchedule.splitFastpath = true`, targeted multi-call outlier outlining on wide
(`≥ 6`-arm) switches, AND high-threshold VK-safety splitting on genuinely huge
functions (`body.size > autoSplitFunSize` or `maxCaseAlts > maxCaseAlts`) so no
single circuit approaches Protocol v6's `u16` verifying-key node limit while hot
bind chains and early-exit `Option`/`Except` continuations stay inline without
creating lockstep join-point chips. Validated fail-closed via `checkSplitProgram`.
Returns `(P', outlinedRegionCount)`. -/
def runSplitFastpath (P : Program) (sched : Schedule.CircuitSchedule)
    (coldMinSize : Nat := 32)
    (autoSplitFunSize : Nat := 6000)
    (maxCaseAlts : Nat := 48)
    (maxChunkNodes : Nat := 6000) : Program × Nat :=
  let targets := P.funList.filter fun (fid, fd) =>
    let fs := sched.forFun fid
    fs.intrinsic.isNone &&
      (fs.splitFastpath || fd.body.size > autoSplitFunSize ||
        maxCaseAltsCode fd.body > maxCaseAlts || hasMultiCallOutlierCase fd.body)
  if targets.isEmpty then (P, 0)
  else
    let (funs', totalOutlined) := targets.foldl (init := (P.funs, 0)) fun (m, tot) (fid, fd) =>
      let fs := sched.forFun fid
      let isExplicit := fs.splitFastpath
      let autoSplit := fd.body.size > autoSplitFunSize || maxCaseAltsCode fd.body > maxCaseAlts
      let initJ := max fd.joins (maxJoinIdCode 0 fd.body)
      let (body', (nextJ, cnt)) :=
        (splitCodeM coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes isExplicit autoSplit 0 fd.body).run (initJ, 0)
      if cnt > 0 then
        let fd' := { fd with body := body', joins := nextJ }
        if checkSplitFun fd fd' then
          (m.insert fid fd', tot + cnt)
        else (m, tot)
      else (m, tot)
    if totalOutlined == 0 then (P, 0)
    else
      let P' : Program := { P with funs := funs' }
      if checkSplitProgram P P' then (P', totalOutlined)
      else (P, 0)

section PlannerGuardTests

private def mkCallChain : Nat → Code
  | 0 => .ret (.var 0)
  | n + 1 => .bind (n + 1) (.call 0 [.var n]) (mkCallChain n)

private def mkTestProg (body : Code) : Program :=
  let fd : Fun := { (default : Fun) with params := [(0, .word)], body := body }
  let base : Program := default
  { base with funs := base.funs.insert 0 fd, size := 1, exports := [0] }

-- 1. Medium bind chains (e.g. 200 sequential binds) are NOT sliced into lockstep join points.
private def testBindChainNotSplit : Bool :=
  let P := mkTestProg (mkCallChain 200)
  let (_, cnt) := runSplitFastpath P {}
  cnt == 0

#guard testBindChainNotSplit

-- 2. Early-exit 2-arm case (`| err => ret | ok => heavy` with `caseWeight > 960`) is NOT
--    auto-outlined even when `autoSplit = true`, preventing lockstep `.ok` continuation chains.
private def testEarlyExitNotAutoOutlined : Bool :=
  let body : Code := .case 0 [.mk (.src 0) (.ret (.var 0)), .mk (.src 1) (mkCallChain 200)] none
  let P := mkTestProg body
  let (_, cnt) := runSplitFastpath P {} 32 50 48 2400
  cnt == 0

#guard testEarlyExitNotAutoOutlined

-- 3. Genuinely huge multi-branch switch (`≥ 2` heavy arms > 360 weight, `caseWeight > 960`)
--    IS auto-outlined when `autoSplit = true` and passes `checkSplitProgram`.
private def testMultiHeavyAutoOutlined : Bool :=
  let body : Code :=
    .case 0 [.mk (.src 0) (mkCallChain 100), .mk (.src 1) (mkCallChain 100)] none
  let P := mkTestProg body
  let (P', cnt) := runSplitFastpath P {} 32 50 48 2400
  cnt == 2 && checkSplitProgram P P'

#guard testMultiHeavyAutoOutlined

-- 4. Explicit `@[circuit_split_fastpath]` continues to outline cold arms and passes checker.
private def testExplicitStillSplits : Bool :=
  let body : Code :=
    .case 0 [.mk (.src 0) (.ret (.var 0)), .mk (.src 1) (mkCallChain 50)] none
  let P := mkTestProg body
  let sched : Schedule.CircuitSchedule := { byFun := [(0, { splitFastpath := true })] }
  let (P', cnt) := runSplitFastpath P sched
  cnt == 1 && checkSplitProgram P P'

#guard testExplicitStillSplits

-- 5. Dropping a function from `P.funs` is rejected by `checkSplitProgram` (S3-9 completeness check).
private def testDroppedFunRejected : Bool :=
  let P := mkTestProg (.ret (.var 0))
  let PEmpty : Program := { P with funs := .leaf }
  !checkSplitProgram P PEmpty

#guard testDroppedFunRejected

end PlannerGuardTests

/-! ## 4. Axiom Audit (`#print axioms`) -/

/-- info: 'IxCC.AiurBackend.SplitFastpath.evalCall_splitFastpath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_splitFastpath

/-- info: 'IxCC.AiurBackend.SplitFastpath.evalCall_splitFastpath_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_splitFastpath_fwd

/-- info: 'IxCC.AiurBackend.SplitFastpath.evalCall_splitFastpath_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_splitFastpath_ok_iff

end IxCC.AiurBackend.SplitFastpath
