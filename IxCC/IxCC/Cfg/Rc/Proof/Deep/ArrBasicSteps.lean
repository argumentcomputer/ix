import IxCC.Cfg.Rc.Proof.Deep.ArrActivation
import IxCC.Cfg.Rc.Proof.Deep.BasicSteps
import IxCC.Cfg.Rc.Proof.Deep.ReuseSteps
import IxCC.Cfg.Rc.Proof.Array.BasicSteps
import IxCC.Cfg.Rc.Proof.Array.UniqOps
import IxCC.Own.Plain.Proof.Owned.DeepArr

/-! # Basic, Action, Allocation, Projection & Boxed-Array Steps (`ArrBasicSteps.lean`)

Proves all non-branching physical simulation steps for the boxed-array deep-uniqueness
count-free static-free route (`Native.lowerDeepArr` / `Public.lowerDeepArr`):
1. `maskEmptyArrVal` / `maskEmptyArrEnv`, `deepArr_scalar_cursor_step`, `deepArr_projection_cursor`,
   and `deepArr_checked_binding_bounds`.
2. `deepArr_physical_inc`, `deepArr_physical_dec` (dispatching count-free `freeDeepArr_wrapper_step`
   when `sites.decKind f x = .freeDeep` and dynamic `decArr_wrapper_step` otherwise), plus the
   impossible reuse/ensureUnique steps (`deepArr_physical_reset`, `deepArr_physical_reuse`,
   `deepArr_physical_dropSlot`, `deepArr_physical_ensureUnique`).
3. `deepArr_argument_result`, `deepArr_fieldless_result`, `deepArr_scalar_prim_result`,
   `deepArr_allocation_result`, `deepArr_projection_result`, and `deepArr_prim_result`
   (all 12 `.boxed` array ops including `wrapSetUniq` when `op == .set && uniqSets.isUniqSet f x`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Deep

open IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.ArrayNative IxCC.Cfg.Rc.Proof.Array
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (DeepCtx JCtx checkDeepCode)

/-! ## Section 1: Empty-Array Masking Bridge, Scalar & Projection Cursors, Bounds Helpers -/

/-- Replace canonical empty boxed array `.ctor0 (Fir.arrInfo 0)` with `.erased`.
Both encode to tagged word `1`, letting `Scalar.cursor_step` run unmodified on environments
containing empty boxed arrays. -/
def maskEmptyArrVal : Own.RVal → Own.RVal
  | .ctor0 c => if c == Fir.arrInfo 0 then .erased else .ctor0 c
  | v => v

def maskEmptyArrEnv (ρ : Own.Env) : Own.Env :=
  ρ.map maskEmptyArrVal

theorem maskEmptyArrEnv_get? (ρ : Own.Env) (x : Nat) :
    (maskEmptyArrEnv ρ).get? x = (ρ.get? x).map maskEmptyArrVal :=
  Src.NatMap.get?_map maskEmptyArrVal ρ x

theorem valueWord_maskEmptyArrVal (addresses : AddressMap) (v : Own.RVal) :
    valueWord addresses (maskEmptyArrVal v) = valueWord addresses v := by
  cases v with
  | lit _ | loc _ | erased => rfl
  | ctor0 c =>
    simp only [maskEmptyArrVal]
    by_cases hc : (c == Fir.arrInfo 0) = true
    · have hEq : c = Fir.arrInfo 0 := beq_iff_eq.mp hc
      subst hEq; rfl
    · simp [hc]

theorem valueCtorOk_maskEmptyArrVal {T : Rt.Lower.Tables} {v : Own.RVal}
    (h : ArrValueCtorOk T v) : ValueCtorOk T (maskEmptyArrVal v) := by
  cases v with
  | lit _ | loc _ | erased => trivial
  | ctor0 c =>
    simp only [maskEmptyArrVal]
    rcases h with hok | rfl
    · by_cases hc : (c == Fir.arrInfo 0) = true
      · simp [hc, ValueCtorOk]
      · simp [hc]; exact hok
    · simp [ValueCtorOk]

theorem bounded_maskEmptyArrVal {n : Nat} {v : Own.RVal} (h : Own.Plain.Bounded n v) :
    Own.Plain.Bounded n (maskEmptyArrVal v) := by
  cases v with
  | lit _ | loc _ | erased => exact h
  | ctor0 c =>
    simp only [maskEmptyArrVal]
    by_cases hc : (c == Fir.arrInfo 0) = true
    · simp [hc]; trivial
    · simp [hc]; trivial

theorem fusedWords_toMask {addresses : AddressMap} {D : Nat → Prop} {bound : Nat}
    {ρ : Own.Env} {ρl : Lir.Env}
    (h : FusedWords addresses D bound ρ ρl) :
    FusedWords addresses D bound (maskEmptyArrEnv ρ) ρl where
  dom := fun {x v} hv => by
    rw [maskEmptyArrEnv_get?, Option.map_eq_some_iff] at hv
    obtain ⟨u, hu, _⟩ := hv
    exact h.dom hu
  word := fun {x v} hv hnd => by
    rw [maskEmptyArrEnv_get?, Option.map_eq_some_iff] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨w, hvw, hget⟩ := h.word hu hnd
    exact ⟨w, (valueWord_maskEmptyArrVal addresses u).trans hvw, hget⟩

theorem fusedWords_ofMaskInsert {addresses : AddressMap} {D : Nat → Prop} {bound : Nat}
    {ρ : Own.Env} {ρl : Lir.Env} {x : Nat} {v : Own.RVal}
    (h : FusedWords addresses D bound ((maskEmptyArrEnv ρ).insert x (maskEmptyArrVal v)) ρl) :
    FusedWords addresses D bound (ρ.insert x v) ρl where
  dom := fun {y u} hu => by
    by_cases hyx : y = x
    · subst hyx
      rw [Src.NatMap.get?_insert_self] at hu; cases hu
      exact h.dom (Src.NatMap.get?_insert_self ..)
    · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hu
      exact h.dom (by rw [Src.NatMap.get?_insert_ne _ _ hyx, maskEmptyArrEnv_get?, hu]; rfl)
  word := fun {y u} hu hnd => by
    by_cases hyx : y = x
    · subst hyx
      rw [Src.NatMap.get?_insert_self] at hu; cases hu
      obtain ⟨w, hvw, hget⟩ := h.word (Src.NatMap.get?_insert_self ..) hnd
      exact ⟨w, (valueWord_maskEmptyArrVal addresses v).symm.trans hvw, hget⟩
    · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hu
      obtain ⟨w, hvw, hget⟩ := h.word
        (by rw [Src.NatMap.get?_insert_ne _ _ hyx, maskEmptyArrEnv_get?, hu]; rfl) hnd
      exact ⟨w, (valueWord_maskEmptyArrVal addresses u).symm.trans hvw, hget⟩

theorem evalArg_maskEmptyArrEnv (ρ : Own.Env) (a : Fir.Arg) :
    Own.evalArg (maskEmptyArrEnv ρ) a = (Own.evalArg ρ a).map maskEmptyArrVal := by
  cases a with
  | var x => exact maskEmptyArrEnv_get? ρ x
  | lit _ | erased => rfl

theorem evalArgs_maskEmptyArrEnv (ρ : Own.Env) (args : List Fir.Arg) :
    Own.evalArgs (maskEmptyArrEnv ρ) args = (Own.evalArgs ρ args).map (List.map maskEmptyArrVal) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [Own.evalArgs, evalArg_maskEmptyArrEnv, ih]
    cases Own.evalArg ρ a <;> cases Own.evalArgs ρ rest <;> rfl

theorem evalArgs_maskInsert (ρ : Own.Env) (x : Nat) (v : Own.RVal) (args : List Fir.Arg) :
    Own.evalArgs ((maskEmptyArrEnv ρ).insert x (maskEmptyArrVal v)) args =
      (Own.evalArgs (ρ.insert x v) args).map (List.map maskEmptyArrVal) := by
  have harg : ∀ a, Own.evalArg ((maskEmptyArrEnv ρ).insert x (maskEmptyArrVal v)) a =
      (Own.evalArg (ρ.insert x v) a).map maskEmptyArrVal := fun a => by
    cases a with
    | lit _ | erased => rfl
    | var y =>
      by_cases hyx : y = x
      · subst hyx; simp [Own.evalArg, Src.NatMap.get?_insert_self]
      · simp [Own.evalArg, Src.NatMap.get?_insert_ne _ _ hyx, maskEmptyArrEnv_get?]
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [Own.evalArgs, harg a, ih]
    cases Own.evalArg (ρ.insert x v) a <;> cases Own.evalArgs (ρ.insert x v) rest <;> rfl

theorem maskEmptyArrVal_eq_of_imm_nonArr {v : Own.RVal}
    (h : ∀ c, v = .ctor0 c → c ≠ Fir.arrInfo 0) :
    maskEmptyArrVal v = v := by
  cases v with
  | lit _ | loc _ | erased => rfl
  | ctor0 c =>
    have hne := h c rfl
    simp [maskEmptyArrVal, hne]

/-- `Scalar.cursor_step` lifted to `ArrFusedCtorOk` via `maskEmptyArrEnv` for `arrTablesOf P pairs`. -/
theorem deepArr_scalar_cursor_step {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    (bools : Rt.Proof.BoolsOk (arrTablesOf P pairs))
    (pow : lp.funcs[(arrTablesOf P pairs).natPow]? = some Rt.Procs.natPow)
    (gcd : lp.funcs[(arrTablesOf P pairs).natGcd]? = some Rt.Procs.natGcd)
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : (consumed P pairs).fun? source.fn = some fd)
    (cursor : Cursor (arrTablesOf P pairs) (consumed P pairs) lp source target)
    {addresses : AddressMap} {bound size : Nat}
    (words : FusedWords addresses (Omit (arrTablesOf P pairs) source.fn fd) bound source.env target.env)
    (ctors : ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) fd) source.env)
    (bounded : Own.Plain.EnvBounded size source.env)
    (supply : bound ≤ Rt.Proof.supOf fd)
    {x : Nat} {rhs : Own.Rhs} {tail : List Cfg.Instr}
    (head : source.rest = .bind x rhs :: tail) (pureRhs : PureRhs rhs) (real : x < bound)
    {H : Own.Heap} {value : Own.RVal}
    (effectMask : Own.evalRhs .rc (Rt.Proof.ownTables (arrTablesOf P pairs)) (maskEmptyArrEnv source.env) H rhs =
      .ok (maskEmptyArrVal value, H))
    (hvalBnd : Own.Plain.Bounded size value)
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ charge after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) charge
        (Lir.atState mem context after.fn after.label after.pos after.env callers) ∧
      Cursor (arrTablesOf P pairs) (consumed P pairs) lp
        { source with rest := tail, env := source.env.insert x value } after ∧
      FusedWords addresses (Omit (arrTablesOf P pairs) source.fn fd) bound
        (source.env.insert x value) after.env ∧
      ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) fd)
        (source.env.insert x value) ∧
      Own.Plain.EnvBounded size (source.env.insert x value) ∧
      ∀ block, fd.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) fd block
          { source with rest := tail, env := source.env.insert x value }) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  have hnoRaw : ∀ y, (arrTablesOf P pairs).rawVar source.fn y = false := fun _ => rfl
  have hctorsM : FusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) fd)
      (maskEmptyArrEnv source.env) := by
    intro y u hu hnf
    rw [maskEmptyArrEnv_get?, Option.map_eq_some_iff] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact valueCtorOk_maskEmptyArrVal (ctors y v hv hnf)
  have hbndM : Own.Plain.EnvBounded size (maskEmptyArrEnv source.env) := by
    intro y u hu
    rw [maskEmptyArrEnv_get?, Option.map_eq_some_iff] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact bounded_maskEmptyArrVal (bounded y v hv)
  have hcurM : Cursor (arrTablesOf P pairs) (consumed P pairs) lp
      { source with env := maskEmptyArrEnv source.env } target :=
    cursor.withEnvs (maskEmptyArrEnv source.env) target.env target.dsts
  rcases (cursor_step (source := { source with env := maskEmptyArrEnv source.env }) bools pow gcd
      lookup hcurM (fusedWords_toMask words) (RawWords.of_noRaw hnoRaw) hctorsM hbndM supply head
      pureRhs real (.inl hnoRaw) effectMask mem context callers).2 with
      ⟨charge, after, hdst, htrace, hcur', hwords', _, hctors', _, hfusedM⟩ | hfail
  · have hctorsArr' : ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) fd)
        (source.env.insert x value) := by
      intro z val hz hnf
      by_cases hzx : z = x
      · subst hzx
        rw [Src.NatMap.get?_insert_self] at hz; cases hz
        by_cases hArr : value = .ctor0 (Fir.arrInfo 0)
        · rw [hArr]; exact .inr rfl
        · have hmask : maskEmptyArrVal value = value := by
            cases value with
            | ctor0 c =>
              simp only [maskEmptyArrVal]
              have hne : c ≠ Fir.arrInfo 0 := fun h => hArr (congrArg Own.RVal.ctor0 h)
              simp [hne]
            | _ => rfl
          have hvc := hctors' z (maskEmptyArrVal value) (Src.NatMap.get?_insert_self ..) hnf
          rw [hmask] at hvc
          exact ArrValueCtorOk.of_valueCtorOk hvc
      · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz
        exact ctors z val hz hnf
    refine .inl ⟨charge, after, hdst, htrace, ?_, fusedWords_ofMaskInsert hwords', hctorsArr', ?_, ?_⟩
    · exact hcur'.withEnvs (source.env.insert x value) after.env after.dsts
    · intro z v hz
      by_cases hzx : z = x
      · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd
      · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact bounded z v hz
    · intro block hblk init cond a b hf hrest
      have hfd := hfusedM block hblk init cond a b hf hrest
      obtain ⟨y, op, va, vb, res, hbody, hargsM, hres, hgetM⟩ := hfd
      rw [evalArgs_maskInsert, Option.map_eq_some_iff] at hargsM
      obtain ⟨vsOrig, hvsOrig, hmapEq⟩ := hargsM
      cases vsOrig with
      | nil => simp at hmapEq
      | cons va0 r1 =>
        cases r1 with
        | nil => simp at hmapEq
        | cons vb0 r2 =>
          cases r2 with
          | cons _ _ => simp at hmapEq
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmapEq
            obtain ⟨hva0, hvb0⟩ := hmapEq
            have hneErasedA : va ≠ .erased := by
              intro hE; subst hE; simp [Own.primResult, Own.natArgs] at hres
            have hneErasedB : vb ≠ .erased := by
              intro hE; subst hE
              cases va <;> simp [Own.primResult, Own.natArgs] at hres
              rename_i l; cases l <;> simp [Own.natArgs] at hres
            have hneErasedR : res ≠ .erased := by
              intro hE; subst hE
              unfold Own.primResult at hres
              cases hna : Own.natArgs [va, vb] with
              | none => simp [hna] at hres
              | some ns =>
                simp only [hna] at hres
                cases hsem : op.sem ns with
                | none => simp [hsem] at hres
                | some pv =>
                  cases pv with
                  | nat n => simp [hsem] at hres
                  | bool b =>
                    simp only [hsem] at hres
                    split at hres
                    · rename_i ck _
                      unfold Own.ctor0Of at hres
                      cases hfk : Fir.CtorInfo.ofKey (Rt.Proof.ownTables (arrTablesOf P pairs)).ctors ck with
                      | none => simp [hfk, Sem.Result.ofOption] at hres
                      | some ci =>
                        by_cases hfl : ci.fieldless = true <;> simp [hfk, hfl, Sem.Result.ofOption] at hres
                    · simp at hres
            have hvaEq : va0 = va := by
              cases va0 with
              | lit _ | loc _ | erased => exact hva0
              | ctor0 c =>
                simp only [maskEmptyArrVal] at hva0
                by_cases hc : (c == Fir.arrInfo 0) = true
                · simp only [hc, ↓reduceIte] at hva0; exact absurd hva0.symm hneErasedA
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hva0; exact hva0
            have hvbEq : vb0 = vb := by
              cases vb0 with
              | lit _ | loc _ | erased => exact hvb0
              | ctor0 c =>
                simp only [maskEmptyArrVal] at hvb0
                by_cases hc : (c == Fir.arrInfo 0) = true
                · simp only [hc, ↓reduceIte] at hvb0; exact absurd hvb0.symm hneErasedB
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hvb0; exact hvb0
            subst hvaEq; subst hvbEq
            have hgetOrig : ((source.env.insert x value).get? y).map maskEmptyArrVal = some res := by
              by_cases hyx : y = x
              · subst hyx; rw [Src.NatMap.get?_insert_self] at hgetM ⊢; exact hgetM
              · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hgetM ⊢
                rw [maskEmptyArrEnv_get?] at hgetM; exact hgetM
            rw [Option.map_eq_some_iff] at hgetOrig
            obtain ⟨res0, hres0, hresEq⟩ := hgetOrig
            have hres0Eq : res0 = res := by
              cases res0 with
              | lit _ | loc _ | erased => exact hresEq
              | ctor0 c =>
                simp only [maskEmptyArrVal] at hresEq
                by_cases hc : (c == Fir.arrInfo 0) = true
                · simp only [hc, ↓reduceIte] at hresEq; exact absurd hresEq.symm hneErasedR
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hresEq; exact hresEq
            subst hres0Eq
            exact ⟨y, op, va0, vb0, res0, hbody, hvsOrig, hres, hres0⟩
  · exact .inr hfail

/-- Projection cursor step over `UnifiedAllocatorReady` + `ArrHeapCtorOk` + `ArrFusedCtorOk`. -/
theorem deepArr_projection_cursor {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    (noArrCtor : (!P.base.ctors.any (·.key == .arr)) = true)
    (noArrNatSucc : P.base.known.natSucc ≠ some .arr)
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : (consumed P pairs).fun? source.fn = some fd)
    (cursor : Cursor (arrTablesOf P pairs) (consumed P pairs) lp source target)
    {addresses : AddressMap} {bound : Nat} {H : Own.Heap} {mem : X86.Memory}
    {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (compatible : ArrHeapCtorOk (arrTablesOf P pairs) H)
    (ordered : Own.Rc.HeapOk H)
    (words : FusedWords addresses (Omit (arrTablesOf P pairs) source.fn fd) bound source.env target.env)
    (ctors : ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) fd) source.env)
    (bounded : Own.Plain.EnvBounded H.size source.env)
    {x y i : Nat} {key : Key.CtorKey} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.proj y key i) :: tail) (real : x < bound)
    {value : Own.RVal}
    (effect : Own.evalRhs .rc (Rt.Proof.ownTables (arrTablesOf P pairs)) source.env H (.proj y key i) =
      .ok (value, H))
    (callers : List Lir.Frame) :
    (∃ after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) 0
        (Lir.atState mem context after.fn after.label after.pos after.env callers) ∧
      Cursor (arrTablesOf P pairs) (consumed P pairs) lp
        { source with rest := tail, env := source.env.insert x value } after ∧
      FusedWords addresses (Omit (arrTablesOf P pairs) source.fn fd) bound
        (source.env.insert x value) after.env ∧
      ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) fd)
        (source.env.insert x value) ∧
      Own.Plain.EnvBounded H.size (source.env.insert x value) ∧
      ∀ block, fd.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) fd block
          { source with rest := tail, env := source.env.insert x value }) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  let T := arrTablesOf P pairs
  obtain ⟨_, parent, fields, hpar, view, field⟩ := Rt.Proof.evalRhs_proj effect
  have valueBound := Own.Plain.asCtor_bounded ordered T.known view value (List.mem_of_getElem? field)
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have live : ¬ Rt.Proof.Fused T fd y :=
    Rt.Proof.instr_live blockLookup body y (by simp [Cfg.Check.rhsVars])
  have kept : ¬ Omit T source.fn fd y := by
    rintro (omitted | raw)
    · exact live omitted
    · cases raw
  have unfused : (Rt.Lower.fusable T (Rt.Lower.useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨_, _, _, _⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, impossible, _⟩ := Rt.Proof.fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at impossible
    cases impossible.2
  obtain ⟨continues, next, lowered, ⟨rfl, rest⟩ | ⟨rfl, rfl⟩⟩ := Rt.Proof.rest_cons lowering unfused
  · obtain ⟨grows, labeled', opened'⟩ := Rt.Proof.instr_mono lowered labeled opened
    have nextExt : Rt.Proof.Ext chunk next := (Rt.Proof.rest_grows rest labeled' opened').ext extension
    have projection : (Rt.Lower.proj source.fn T x y key i).run state = .ok ((), next) := by
      simp only [Rt.Lower.instr, bind, StateT.bind, StateT.run, pure, StateT.pure,
        Except.bind, Except.pure] at lowered
      revert lowered
      cases h : Rt.Lower.proj source.fn T x y key i state with
      | error e => simp
      | ok v =>
        intro lowered; simp only [Except.ok.injEq, Prod.mk.injEq] at lowered
        rw [StateT.run, h, ← lowered.2]
    obtain ⟨wy, hvwY, hρy⟩ := words.word hpar kept
    have hstep : ∃ w', valueWord addresses value = some w' ∧ ArrValueCtorOk T value ∧
        Sem.Star (Lir.semStep lp)
          (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers) 0
          (Lir.atState mem context source.fn (off + next.cur) next.acc.length
            (target.env.insert x w') callers) := by
      rcases Rt.Proof.proj_run projection with ⟨hs, rfl, rfl⟩ | ⟨hs, hz, info, hk, hi, rfl⟩
      · have hval : ∃ n, parent = .lit (.nat (n + 1)) ∧ value = .lit (.nat n) := by
          cases parent with
          | lit l =>
            cases l with
            | nat n =>
              cases n with
              | zero =>
                simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at view
                obtain ⟨_, -, -, rfl⟩ := view; simp at field
              | succ n =>
                simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at view
                obtain ⟨_, -, -, rfl⟩ := view
                simp only [List.getElem?_cons_zero, Option.some.injEq] at field
                exact ⟨n, rfl, field.symm⟩
            | str _ => simp [Own.RVal.asCtor] at view
          | ctor0 _ =>
            simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at view
            obtain ⟨-, rfl⟩ := view; simp at field
          | erased => simp [Own.RVal.asCtor] at view
          | loc ℓ =>
            simp only [Own.RVal.asCtor] at view
            cases hcl : H.cell? ℓ with
            | none => simp [hcl] at view
            | some c =>
              cases c with
              | dead => simp [hcl] at view
              | live rc mode bd =>
                simp only [hcl, Option.some.injEq, Prod.mk.injEq] at view
                obtain ⟨rfl, _⟩ := view
                rcases (compatible ℓ rc mode bd hcl).1 with ⟨hcok, _⟩ | ⟨harrBd, _⟩ | ⟨nb, hnatBd, _⟩
                · have hnn := hcok.notNat
                  simp only [Rt.Lower.isNatKey, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnn
                  exact absurd hs hnn.2
                · rw [harrBd] at hs; exact absurd hs noArrNatSucc
                · rw [hnatBd] at hs; exact absurd hs noArrNatSucc
        obtain ⟨n, rfl, rfl⟩ := hval
        have hrel : ValRel T addresses (.lit (.nat (n + 1))) wy := ValRel.of_words hvwY trivial
        have hpred := Rt.Proof.natPred_word hrel
        have hw1 : wy ≠ 1 := by
          intro e; subst e; have := (Rt.Proof.natWord_iff.1 hrel).2; simp at this
        simp only [Nat.add_sub_cancel, hw1, ↓reduceIte] at hpred
        have hvw' : valueWord addresses (.lit (.nat n)) = some (wy - 2) := hpred
        refine ⟨wy - 2, hvw', trivial,
          Rt.Proof.straight_star targetLookup held nextExt opened (by simp [Lir.Stmt.isCall])
            (by simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hρy, Lir.BinOp.eval])⟩
      · have hkeyNeArr : key ≠ .arr := by
          intro hEq; subst hEq
          rw [arrTablesOf_ctors] at hk
          unfold Fir.CtorInfo.ofKey at hk
          cases hf : P.base.ctors.find? (·.key == .arr) with
          | none => simp [hf] at hk
          | some c' =>
            have hany : P.base.ctors.any (·.key == .arr) = true :=
              List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
                List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
            simp [hany] at noArrCtor
        have hcell : ∃ ℓ rc mode b, parent = .loc ℓ ∧ H.cell? ℓ = some (.live rc mode b) ∧
            b.ctor.key = key ∧ fields = b.fields := by
          cases parent with
          | lit l =>
            cases l with
            | nat n =>
              cases n with
              | zero =>
                simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at view
                obtain ⟨_, h, rfl, -⟩ := view; exact absurd h hz
              | succ n =>
                simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at view
                obtain ⟨_, h, rfl, -⟩ := view; exact absurd h hs
            | str _ => simp [Own.RVal.asCtor] at view
          | ctor0 _ =>
            simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at view
            obtain ⟨-, rfl⟩ := view; simp at field
          | erased => simp [Own.RVal.asCtor] at view
          | loc ℓ =>
            simp only [Own.RVal.asCtor] at view
            cases hcl : H.cell? ℓ with
            | none => simp [hcl] at view
            | some c =>
              cases c with
              | dead => simp [hcl] at view
              | live rc mode bd =>
                simp only [hcl, Option.some.injEq, Prod.mk.injEq] at view
                exact ⟨ℓ, rc, mode, bd, rfl, hcl, view.1, view.2.symm⟩
        obtain ⟨ℓ, rc, mode, bd, rfl, hcl, hkeyBd, rfl⟩ := hcell
        obtain ⟨rfl, _⟩ := ready.idle.placed ℓ rc mode bd hcl
        obtain ⟨_, slot, _, _, ha, hlc⟩ := ready.idle.live_slot hcl
        have heqW : wy = slot.address := Option.some.inj (hvwY.symm.trans ha)
        subst heqW
        cases hlc with
        | nat _ _ _ _ _ hnc => cases hnc
        | arr hctorArr _ _ _ _ _ =>
          exfalso; apply hkeyNeArr; rw [← hkeyBd, hctorArr]; rfl
        | ctor _ _ hliveCtor =>
          have hsc : i < bd.ctor.nobj := by
            have := hliveCtor.arity
            have := (List.getElem?_eq_some_iff.mp field).1
            have hsc0 : bd.ctor.nscalar = 0 := by
              rcases (compatible ℓ rc .dyn bd hcl).1 with ⟨hcok, _⟩ | ⟨harrBd, _⟩ | ⟨nb, hnatBd, _⟩
              · exact hcok.scanned
              · exact absurd (by rw [← hkeyBd, harrBd]; rfl) hkeyNeArr
              · exact absurd (by rw [← hkeyBd, hnatBd]; rfl) hkeyNeArr
            omega
          obtain ⟨w', hrep', hbytes⟩ := hliveCtor.scanned field hsc
          have hload : Lir.Rhs.eval target.env mem context
              (.load .w64 .zero (Rt.Lower.mem y (Rt.fieldOffset i))) = some w' := by
            rw [Rt.Proof.fieldOffset_nat]
            have addressEval := Rt.Proof.eval_mem (ctx := context) hρy (8 + 8 * i)
            simp only [Lir.Rhs.eval, addressEval, Option.bind_eq_bind, Option.bind_some,
              Lir.loadWord, hbytes.read64]
          refine ⟨w', hrep', (compatible ℓ rc .dyn bd hcl).2 value (List.mem_of_getElem? field),
            Rt.Proof.straight_star targetLookup held nextExt opened (by simp [Lir.Stmt.isCall])
              (by simp [Lir.execList, Lir.Stmt.exec, hload])⟩
    obtain ⟨w', hvw', hvalCtor, htrace⟩ := hstep
    let after : Lir.Frame :=
      { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := target.env.insert x w' }
    refine .inl ⟨after, rfl, by simpa only [fn, label, pos] using htrace,
      ⟨fd, block, function, starts, off, chunk, next, final, lookup, blockLookup, targetLookup,
        layout, start, held, rest, extension, labeled', opened', Nat.le_trans fresh grows.fresh,
        ⟨pre ++ [.bind x (.proj y key i)], by simpa using body⟩, rfl, rfl, rfl⟩,
      words.bind real hvw', ctors.bind x hvalCtor, bounded.insert x valueBound, ?_⟩
    intro block' blockLookup'
    rw [blockLookup] at blockLookup'; cases blockLookup'
    intro init cond a b fused empty
    dsimp only at empty
    exact False.elim (unfused (by rw [fused]; rfl) empty)
  · right
    rw [fn, label, pos]
    exact Rt.Proof.instr_fails targetLookup held lowered extension opened mem target.env callers

theorem deepArr_checked_sup_of_lookup
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    {f : Nat} (range : f < F.size) {sourceFd : Fir.Fun} {actualFd : Cfg.Fun}
    (sourceLookup : F.fun? f = some sourceFd)
    (actualLookup : (consumed P pairs).fun? f = some actualFd) :
    funcFirst bodies f sourceFd ≤ Rt.Proof.supOf actualFd := by
  have size := generate_size (checkScopedProgramDeep_generate checked)
  have rangeP : f < P.base.size := by rw [size]; exact range
  obtain ⟨orig, act, horig, hcons, hact⟩ := arrConsumeAll_entry consuming rangeP
  have hactEq : act = actualFd := Option.some.inj (hact.symm.trans actualLookup)
  subst act
  have hvarsEq : actualFd.vars = orig.vars := (arrConsume_function_parts hcons).2.2.1
  obtain ⟨fd', _, targetLookup, _, s', body', sLookup', bodyLookup', lowering, _, _⟩ :=
    generate_entry (checkScopedProgramDeep_generate checked) range
  have : s' = sourceFd := Option.some.inj (sLookup'.symm.trans sourceLookup); subst s'
  have hvars' : fd'.vars = sourceFd.vars + Own.Plain.slotBound body' + actionCount body' := by
    rw [lowering]; rfl
  have : fd' = orig := Option.some.inj (targetLookup.symm.trans horig); subst orig
  rw [funcFirst_eq bodyLookup']
  unfold Rt.Proof.supOf
  omega

theorem deepArr_checked_bind_real
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {source : Cfg.Frame} {sourceFd : Fir.Fun}
    {env : Own.Env} {joins : List Own.Plain.JEntry} {x : Nat} {rhs : Fir.Rhs}
    {cont : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (sourceLookup : F.fun? source.fn = some sourceFd)
    (atBind : AtSlot sourceFd.vars F P source env joins (.bind x rhs cont) rslots) :
    x < funcFirst bodies source.fn sourceFd := by
  obtain ⟨_, _, _, _, _, _, _, _, range, _, _, _, _, _, _, _, vb, _, _⟩ := atBind
  simp only [varsBelow, Bool.and_eq_true, decide_eq_true_eq] at vb
  obtain ⟨_, _, _, _, s', body', sLookup', bodyLookup', _, _, _⟩ :=
    generate_entry (checkScopedProgramDeep_generate checked) range
  have : s' = sourceFd := Option.some.inj (sLookup'.symm.trans sourceLookup); subst s'
  rw [funcFirst_eq bodyLookup']
  have hlt : x < sourceFd.vars := vb.1
  omega

theorem deepArr_consumed_call_live {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : DeepArrConsumedCursor F P pairs lp source target uniqSets)
    {instr : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instr :: tail)
    {x callee : Nat} {args : List Fir.Arg}
    (hcons : ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn instr uniqSets false =
      .ok (.bind x (.fir (.call callee args))))
    {fd : Cfg.Fun} (hfd : (consumed P pairs).fun? source.fn = some fd)
    (a : Fir.Arg) (ha : a ∈ args) :
    Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) fd) a := by
  obtain ⟨actual, rest, hcons', _, pos⟩ := cursor.next head
  rw [hcons] at hcons'; cases hcons'
  obtain ⟨fd', blk, _, _, _, _, _, _, hfd', hblk', _, _, _, _, _, _, _, _, _, ⟨pre, hbody⟩, _, _, _⟩ := pos
  rw [hfd] at hfd'; cases hfd'
  intro y hy
  exact Rt.Proof.instr_live hblk' hbody y (by
    simp only [Cfg.Check.rhsVars]
    exact Rt.Proof.argVars_of_mem (hy ▸ ha))

theorem deepArr_consumed_call_done {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    {fd : Cfg.Fun} (hfd : (consumed P pairs).fun? source.fn = some fd)
    (cursor : DeepArrConsumedCursor F P pairs lp source target uniqSets)
    {instr : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instr :: tail)
    {x callee : Nat} {args : List Fir.Arg}
    (hcons : ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn instr uniqSets false =
      .ok (.bind x (.fir (.call callee args))))
    (env' : Own.Env) :
    ∀ block, fd.blocks[source.blk]? = some block →
      Rt.Proof.FusedDone (arrTablesOf P pairs) fd block { source with rest := tail, env := env' } := by
  obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
  rw [hcons] at hcons'; cases hcons'
  obtain ⟨fd', blk, _, _, _, _, _, _, hfd', hblk', _, _, _, _, _, _, _, _, _, ⟨pre, hbody⟩, _, _, _⟩ := pos
  rw [hfd] at hfd'; cases hfd'
  intro block hblk init cond a b hf hrest
  rw [hblk'] at hblk; cases hblk
  dsimp only at hrest
  rw [hrest] at hrem
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrem
  subst rest
  obtain ⟨_, _, _, _, himp, _⟩ := Rt.Proof.fused_last hf (by simpa using hbody)
  simp only [Cfg.Instr.bind.injEq] at himp
  cases himp.2

/-! ## Section 2: `inc`, Count-Free `freeDeepArr` / Dynamic `decArr`, and Impossible Reuse/EnsureUnique -/

theorem operandsAt_nil (f : Nat) :
    ∀ (args : List Fir.Arg), Rt.Lower.operandsAt f [] args = Rt.Lower.operands f args
  | [] => rfl
  | a :: rest => by
    simp only [Rt.Lower.operandsAt, Rt.Lower.operands, List.headD_nil, List.tail_nil,
      Rt.Proof.operandAt_false, operandsAt_nil f rest]

theorem operandsAt_arrTables {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {f g : Nat} {args : List Fir.Arg} :
    Rt.Lower.operandsAt f ((arrTablesOf P pairs).rawParams g 0) args =
      Rt.Lower.operands f args :=
  operandsAt_nil f args

/-- Helper: evaluate lowered `Lir.Arg` operands from `FusedWords` when all vars are live and tagged. -/
theorem evalOperands_fusedWords {f : Nat}
    {addresses : AddressMap} {D : Nat → Prop} {bound : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (hwords : FusedWords addresses D bound ρ ρl) :
    ∀ {args : List Fir.Arg} {ops : List Lir.Arg} {vs : List Own.RVal},
      Rt.Lower.operands f args = .ok (some ops) →
      (∀ a ∈ args, Rt.Proof.LiveArg D a) →
      Own.evalArgs ρ args = some vs →
      ∃ ws, Lir.evalArgs ρl ops = some ws ∧
        Sem.Forall2 (fun v w => valueWord addresses v = some w) vs ws
  | [], ops, vs, hops, _, hvs => by
    simp only [Rt.Lower.operands, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hops
    simp only [Own.evalArgs, Option.some.injEq] at hvs
    subst hops; subst hvs
    exact ⟨[], rfl, .nil⟩
  | a :: rest, ops, vs, hops, hlive, hvs => by
    simp only [Rt.Lower.operands] at hops
    cases ha : Rt.Lower.operand f a with
    | error _ => simp [ha, bind, Except.bind] at hops
    | ok oa =>
      cases oa with
      | none =>
        cases hr : Rt.Lower.operands f rest <;>
          simp [ha, hr, bind, Except.bind, pure, Except.pure] at hops
      | some op0 =>
        cases hrest : Rt.Lower.operands f rest with
        | error _ => simp [ha, hrest, bind, Except.bind] at hops
        | ok or =>
          cases or with
          | none => simp [ha, hrest, bind, Except.bind, pure, Except.pure] at hops
          | some ops' =>
            simp only [ha, hrest, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
              Option.some.injEq] at hops
            subst hops
            cases hva : Own.evalArg ρ a with
            | none => simp [Own.evalArgs, hva] at hvs
            | some v0 =>
              cases hvr : Own.evalArgs ρ rest with
              | none => simp [Own.evalArgs, hva, hvr] at hvs
              | some vs' =>
                simp only [Own.evalArgs, hva, hvr, Option.some.injEq] at hvs
                subst hvs
                obtain ⟨w0, hev0, hrep0, _⟩ :=
                  fused_operand_word hwords ha (hlive a List.mem_cons_self) hva
                obtain ⟨ws', hev', hrel'⟩ :=
                  evalOperands_fusedWords hwords hrest
                    (fun b hb => hlive b (List.mem_cons_of_mem _ hb)) hvr
                exact ⟨w0 :: ws', by
                  simp only [Lir.evalArgs, List.mapM_cons, hev0, bind, Option.bind]
                  change (Lir.evalArgs ρl ops').bind (fun xs => some (w0 :: xs)) = some (w0 :: ws')
                  rw [hev']; rfl, .cons hrep0 hrel'⟩

/-- **`inc x n`** under `DeepArrActivation` (runs on `arrMaskedStage`, transports to `deepArrStage`). -/
theorem deepArr_physical_inc
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {x : Fir.Var} {n : Nat} {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs
      duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.act (.inc x n) k)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hinc, typed⟩ := Own.Plain.checkDeepCode_inc before.typed
  obtain ⟨hctx, _, _⟩ := Own.Plain.DeepCtx.inc_ctx hinc
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
    rcases (Own.Plain.Ctx.inc_ok hctx).2 with ⟨_, hEq⟩ | ⟨_, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;>
      rw [hEq] <;> rfl
  obtain ⟨value, H_f, owned_f, rfl, ownLookup, permission, ownAction_f, flat_f, _, _, refs_f, _⟩ :=
    Own.Plain.inc_step_refs before.owned.flat hctx
  obtain ⟨H', owned', ownAction, state, hreach, hiso⟩ :=
    Own.Plain.deep_inc_step before.owned hinc
  have hHeq : H' = H_f := by
    have := ownAction.symm.trans ownAction_f; injection this
  subst H_f
  have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (value :: (roots ++ slotVals)) := by
    have hbal := balance_sameRefs state.flat.counts flat_f.counts
    intro l
    have h1 := hbal l; have h2 := refs_f l
    simp only [refsIn_append, refsIn] at h1 h2 ⊢; omega
  have sub := before.lexical.1
  have frameLookup : source.env.get? x = some value := sub x value ownLookup
  obtain ⟨fd, scope, params, acc, nextB, first, lo, lookup, range, layout, cursor,
    sub0, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let tail := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors sourceFunction.vars)
  have head' : source.rest = marker P.base.size first (.inc x 1) :: tail := by
    simpa only [skeleton, Cfg.Proof.spine, markerRhs_eq, tail] using cursor
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have member : marker P.base.size first (.inc x 1) ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.act (.inc x 1) k) F.ctors sourceFunction.vars) := by
    simp [skeleton, Cfg.Proof.spine, markerRhs_eq]
  have markerBound : funcFirst bodies source.fn sourceFunction ≤ first :=
    (checked_marker_bounds_deep admission.gate range sourceLookup lookup blockLookup
      member (reserved_marker P.base.size first (.inc x 1))
      (decode_marker P.base.size first (.inc x 1))).1
  have absent : source.env.get? first = none := before.frame.words.reserved_absent markerBound
  have after : AtSlot sourceFunction.vars F P {source with rest := tail} ownedEnv ownedJoins k rslots :=
    ⟨fd, scope, params, marker P.base.size first (.inc x 1) :: acc, nextB, first + 1, lo,
      lookup, range, impl_after_action layout, rfl, sub0, below, loSlot, slotSub,
      scopedNames, vb, rc, joins⟩
  have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
  have hcons : ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn
      (marker P.base.size first (.inc x 1)) uniqSets false =
      .ok (.bind first (.fir (.call P.base.size [.var x, .lit (.nat 1)]))) :=
    arrConsume_inc_tagged P (layoutOf P) (Raw.trivialArrLayout F) source.fn first x uniqSets false rfl
  have liveOperand : ¬ Rt.Proof.Fused (arrTablesOf P pairs) function x :=
    deepArr_consumed_call_live before.frame.cursor head' hcons before.frame.lookup (.var x) (by simp) x rfl
  have notOmit : ¬ Omit (arrTablesOf P pairs) source.fn function x := by
    rintro (hf | hr)
    · exact liveOperand hf
    · simp [arrTablesOf_rawVar] at hr
  obtain ⟨word, hvw, hreg⟩ := before.frame.words.word frameLookup notOmit
  have frameMask := before.frame.toMasked admission.consuming
  obtain ⟨actual, rest, hcons', hrem, posMask⟩ := frameMask.cursor.next head'
  rw [hcons] at hcons'; cases hcons'
  let lpM := arrMaskedStage P (rawDeepArrSource config P pairs) main ll
  rcases posMask.call rfl memory context callers with
    ⟨operands, nativeFn, block, lowered, fnLookup, blkLookup, position, stmt, contMask⟩ | failed
  · rw [operandsAt_arrTables] at lowered
    have operandsKnown : Rt.Lower.operands source.fn [.var x, .lit (.nat 1)] =
        .ok (some [.v x, .imm 3]) := rfl
    rw [operandsKnown] at lowered; cases lowered
    have hwrap := arrMaskedStage_incWrapper P (rawDeepArrSource config P pairs) main ll
    have hproc := arrMaskedStage_incProc P (rawDeepArrSource config P pairs) main ll
    have hwrapId : (layoutOf P).incWrapper = P.base.size := rfl
    rw [hwrapId] at hwrap
    let cont : Lir.Frame := { target with pos := target.pos + 1, dsts := [first] }
    let wrapEnv : Lir.Env := (({} : Lir.Env).insert 0 word).insert 1 3
    let wrapFrame : Lir.Frame := { fn := P.base.size, label := 0, pos := 0, env := wrapEnv }
    let wrapAfter : Lir.Frame := { fn := P.base.size, label := 0, pos := 1, env := wrapEnv, dsts := [] }
    have hstep1 := Lir.step_call (p := lpM) (mem := memory) (ctx := context) (rest := callers)
      (fr := target) (callee := wrapFrame) fnLookup blkLookup position stmt (vs := [word, 3])
      (by simp [Lir.evalArgs, Lir.Arg.eval, hreg])
      (by simp [Lir.enter, lpM, hwrap, Native.incrementWrapper, Lir.bindParams, wrapFrame, wrapEnv])
    have hwrapBlk0 : (Native.incrementWrapper (layoutOf P).incProc).blocks[0]? =
        some { body := #[.call [] (layoutOf P).incProc [.v 0]], term := .ret [.imm 1] } := rfl
    have hw0 : wrapEnv[0]? = some word := by
      show ((({} : Lir.Env).insert 0 word).insert 1 3)[0]? = some word
      rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_self]
    have hstep2 := Lir.step_call (p := lpM) (mem := memory) (ctx := context) (rest := cont :: callers)
      (fr := wrapFrame)
      (callee := { fn := (layoutOf P).incProc, label := 0, pos := 0, env := Rt.Rc.Procs.incEnv word })
      hwrap hwrapBlk0 (by simp [wrapFrame]) rfl (vs := [word])
      (by simp [Lir.evalArgs, Lir.Arg.eval, wrapFrame, hw0])
      (by simp [Lir.enter, lpM, hproc, Rt.Rc.Procs.inc, Lir.bindParams, Rt.Rc.Procs.incEnv])
    rcases heap.arr.ready.inc_or_fails hproc hvw permission with
      ⟨H₂, mem', hincH, hincStep, ready', _, hret0⟩ | hoom
    · have hHeq2 : H' = H₂ := by
        simp only [Own.Plain.evalAction, ownLookup, hincH, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
        exact ownAction.symm
      subst H₂
      have hincStar : Sem.Star (Lir.semStep lpM)
          { mem := memory, ctx := context,
            stack := { fn := (layoutOf P).incProc, label := 0, pos := 0, env := Rt.Rc.Procs.incEnv word } :: wrapAfter :: cont :: callers }
          0
          { mem := mem', ctx := context, stack := wrapAfter :: cont :: callers } :=
        hret0 wrapAfter (cont :: callers) rfl
      have hretWrap := Lir.step_ret_caller (p := lpM) (vals := [1]) (ρ := target.env.insert first 1)
        (mem := mem') (ctx := context) (fr := wrapAfter) (caller := cont) (rest' := callers)
        hwrap hwrapBlk0 (by simp [wrapAfter]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval]) (by simp [cont, Lir.bindParams])
      have htraceMask : Sem.Star (Lir.semStep lpM)
          { mem := memory, ctx := context, stack := target :: callers } 2
          { mem := mem', ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } := by
        have hjoin := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans
          ((Sem.Star.single (Lir.semStep_next.mpr hstep2)).trans
            (hincStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))))
        simpa [cont, wrapFrame, wrapAfter] using hjoin
      have htop : TopUnmaskedArr (layoutOf P)
          { mem := mem', ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } := by
        show isMaskedArr (layoutOf P) target.fn = false
        rw [before.frame.cursor.fn_eq]
        exact isMaskedArr_of_lt_source (layoutOf P) hsrcLt
      have trace := (arrMasked_star_to_deepArr (sites := sites) htraceMask htop).2
      have hsingle := evalActions_single ownAction
      have hsz : H'.size = H.size := actions_size hsingle
      have hlb : LiveBack H H' := LiveBack.of_inc hincH
      have htag : LiveTagPreserved H' addresses memory mem' :=
        heap.arr.ready.incAll_liveTagPreserved (vs := [value]) (ys := [word])
          (.cons hvw .nil) (by intro u hu; simp at hu; subst hu; exact permission)
          (.cons hincStep (.nil mem')) heap.arr.ordered (by simp [Own.Plain.incList, hincH])
      have hbox' : AllBoxedHeap H' addresses mem' :=
        heap.boxed.of_liveTagPreserved hsz hlb htag
      have hready' : UnifiedAllocatorReady H' addresses mem' (holdRoots external (owned' ++ slotVals))
          context base bump limit slots lists := by
        have heq : (fun k => holdRoots external (roots ++ slotVals) k + refsIn k [value]) =
            holdRoots external (owned' ++ slotVals) := by
          funext l
          have hr := refsAll l
          simp only [holdRoots, refsIn] at hr ⊢; omega
        rw [← heq]; exact ready'
      have heap' : DeepArrHeapState P pairs H' addresses mem' external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨⟨hready', actions_heapOk heap.arr.ordered hsingle,
          heap.arr.compatible.evalAction ownAction, heap.arr.extent⟩, hbox'⟩
      have curAfterMask : DeepArrConsumedCursor F P pairs lpM
          { source with rest := tail }
          { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } uniqSets :=
        ⟨rest, hrem, contMask.withEnvs source.env (target.env.insert first 1) []⟩
      have words' : FusedWords addresses (Omit (arrTablesOf P pairs) source.fn function)
          (funcFirst bodies source.fn sourceFunction) source.env (target.env.insert first 1) :=
        before.frame.words.marker_fresh absent 1
      have frame' : DeepArrFrameState F P pairs
          (arrSourceStage P (rawDeepArrSource config P pairs) main ll) addresses H'.size
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail }
          { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } uniqSets :=
        ⟨before.frame.lookup, curAfterMask.ofMasked hsrcLt, words',
          by rw [hsz]; exact before.frame.bounded, before.frame.compatible⟩
      have activation : DeepArrActivation F P pairs
          (arrSourceStage P (rawDeepArrSource config P pairs) main ll) H' addresses external
          live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail }
          { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) uniqSets :=
        ⟨state, typed, after, frame', before.scope, rfl,
          deepArr_consumed_call_done before.frame.lookup before.frame.cursor head' hcons source.env,
          before.sitesOk Γ' hinc, before.setUniqOk Γ' hinc, hpbrwEq ▸ before.sitesStack,
          before.noToList, before.joinsNoToList⟩
      have history : HeapHistory H.size addresses H'.size addresses := ⟨by omega, fun _ _ => rfl⟩
      exact DeepArrResultAt.prefix trace hreach hiso history (by omega)
        (next H' addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ' Δ
          sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function
          { source with rest := tail }
          { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } mem'
          context base bump limit regionBytes slots lists callers sourceLookup activation heap')
    · have hreachMask : Sem.Reaches (Lir.semStep lpM)
          { mem := memory, ctx := context, stack := target :: callers } 2 (.resource .heap) :=
        .charge (Lir.semStep_next.mpr hstep1)
          (.charge (Lir.semStep_next.mpr hstep2) (hoom (wrapAfter :: cont :: callers) 0))
      have hreachDeep := arrMasked_reaches_to_deepArr (sites := sites) hreachMask
        (by intro h; cases h) (by intro h; cases h)
      exact DeepArrResultAt.of_fails (reaches_resource_fails hreachDeep)
  · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
        ({ mem := memory, ctx := context, stack := target :: callers } : Lir.State) := by
      have hr := before.running; cases target; simp_all [Lir.atState]
    rw [same] at failed
    exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failed)

/-- **`dec x`** under `DeepArrActivation`:
* when `sites` marks `x` as `.freeDeep`, `DeepSitesOk` yields `Γ.isDun x = true`, `DeepUniqVal`
  yields `PureUniqueTokens`, and execution runs count-free `freeDeepArrWrapper` → `Rt.Rc.Gen.freeDeepArr`
  (zero live `+4` RC count operations on the array or any reachable element!);
* when `sites` leaves `x` as `.dynamic` / `none`, execution runs dynamic `decrementWrapper` →
  `Rt.Rc.Gen.decArr`. -/
theorem deepArr_physical_dec
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {x : Fir.Var} {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs
      duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.act (.dec x) k)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdec, typed⟩ := Own.Plain.checkDeepCode_dec before.typed
  obtain ⟨hctx, _, _⟩ := Own.Plain.DeepCtx.dec_ctx hdec
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
    obtain ⟨Γ₁, ht, hEq⟩ := Own.Plain.Ctx.dec_ok hctx
    rw [hEq]; exact (Own.Plain.Ctx.take_weaker ht).pbrw
  obtain ⟨value, H_f, owned_f, ownLookup, refs_f, ownAction_f, flat_f, _, _, _⟩ :=
    Own.Plain.dec_step_refs before.owned.flat hctx
  obtain ⟨H', owned', ownAction, state, hreach, hiso⟩ :=
    Own.Plain.deep_dec_step before.owned hdec
  have hHeq : H' = H_f := by
    have := ownAction.symm.trans ownAction_f; injection this
  subst H_f
  have hbal : Own.Plain.SameRefs (owned' ++ slotVals) (owned_f ++ slotVals) :=
    balance_sameRefs state.flat.counts flat_f.counts
  have refsAll : Own.Plain.SameRefs (roots ++ slotVals) (value :: (owned' ++ slotVals)) := by
    intro l
    have h1 := refs_f l; have h2 := hbal l
    simp only [refsIn_append, refsIn] at h1 h2 ⊢; omega
  have sub := before.lexical.1
  have frameLookup : source.env.get? x = some value := sub x value ownLookup
  obtain ⟨fd, scope, params, acc, nextB, first, lo, lookup, range, layout, cursor,
    sub0, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let tail := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors sourceFunction.vars)
  have head' : source.rest = marker P.base.size first (.dec x) :: tail := by
    simpa only [skeleton, Cfg.Proof.spine, markerRhs_eq, tail] using cursor
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have member : marker P.base.size first (.dec x) ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.act (.dec x) k) F.ctors sourceFunction.vars) := by
    simp [skeleton, Cfg.Proof.spine, markerRhs_eq]
  have markerBound : funcFirst bodies source.fn sourceFunction ≤ first :=
    (checked_marker_bounds_deep admission.gate range sourceLookup lookup blockLookup
      member (reserved_marker P.base.size first (.dec x))
      (decode_marker P.base.size first (.dec x))).1
  have absent : source.env.get? first = none := before.frame.words.reserved_absent markerBound
  have after : AtSlot sourceFunction.vars F P {source with rest := tail} ownedEnv ownedJoins k rslots :=
    ⟨fd, scope, params, marker P.base.size first (.dec x) :: acc, nextB, first + 1, lo,
      lookup, range, impl_after_action layout, rfl, sub0, below, loSlot, slotSub,
      scopedNames, vb, rc, joins⟩
  have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
  have hcons : ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn
      (marker P.base.size first (.dec x)) uniqSets false =
      .ok (.bind first (.fir (.call (P.base.size + 1) [.var x]))) :=
    arrConsume_dec_tagged P (layoutOf P) (Raw.trivialArrLayout F) source.fn first x uniqSets false rfl
      (trivialArrLayout_staticDrop F uniqSets source.fn x)
  have liveOperand : ¬ Rt.Proof.Fused (arrTablesOf P pairs) function x :=
    deepArr_consumed_call_live before.frame.cursor head' hcons before.frame.lookup (.var x) (by simp) x rfl
  have notOmit : ¬ Omit (arrTablesOf P pairs) source.fn function x := by
    rintro (hf | hr)
    · exact liveOperand hf
    · simp [arrTablesOf_rawVar] at hr
  obtain ⟨word, hvw, hreg⟩ := before.frame.words.word frameLookup notOmit
  have frameMask := before.frame.toMasked admission.consuming
  obtain ⟨actual, rest, hcons', hrem, posMask⟩ := frameMask.cursor.next head'
  rw [hcons] at hcons'; cases hcons'
  let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) main ll
  rcases posMask.call rfl memory context callers with
    ⟨operands, nativeFn, block, lowered, fnLookupM, blkLookupM, positionM, stmtM, contMask⟩ | failed
  · rw [operandsAt_arrTables] at lowered
    have operandsKnown : Rt.Lower.operands source.fn [.var x] = .ok (some [.v x]) := rfl
    rw [operandsKnown] at lowered; cases lowered
    have htfn : target.fn = source.fn := before.frame.cursor.fn_eq
    have htfnLt : target.fn < P.base.size := htfn ▸ hsrcLt
    rw [arrMaskedStage_get_lt P (rawDeepArrSource config P pairs) main ll htfnLt] at fnLookupM
    obtain ⟨fnLookupD, blkLookupD, positionD, stmtRaw⟩ :=
      deepArrStage_source_stmt (sites := sites) htfnLt fnLookupM blkLookupM positionM stmtM
    have hsingle := evalActions_single ownAction
    have hsz : H'.size = H.size := actions_size hsingle
    have heapSplit : DeepArrHeapState P pairs H addresses memory external (value :: (owned' ++ slotVals))
        context base bump limit regionBytes slots lists :=
      ⟨⟨by rw [← holdRoots_sameRefs refsAll]; exact heap.arr.ready,
        heap.arr.ordered, heap.arr.compatible, heap.arr.extent⟩, heap.boxed⟩
    have hfinish : ∀ mem' slots' lists' cost,
        DeepArrHeapState P pairs H' addresses mem' external (owned' ++ slotVals)
          context base bump limit regionBytes slots' lists' →
        Sem.Star (Lir.semStep lpD)
          { mem := memory, ctx := context, stack := target :: callers } cost
          { mem := mem', ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } →
        DeepArrResultAt P pairs lpD H addresses external context base limit regionBytes clock
          { mem := memory, ctx := context, stack := target :: callers } callers
          (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode k))
          F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies) := by
      intro mem' slots' lists' cost heap' trace
      have curAfterMask : DeepArrConsumedCursor F P pairs
          (arrMaskedStage P (rawDeepArrSource config P pairs) main ll)
          { source with rest := tail }
          { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } uniqSets :=
        ⟨rest, hrem, contMask.withEnvs source.env (target.env.insert first 1) []⟩
      have words' : FusedWords addresses (Omit (arrTablesOf P pairs) source.fn function)
          (funcFirst bodies source.fn sourceFunction) source.env (target.env.insert first 1) :=
        before.frame.words.marker_fresh absent 1
      have frame' : DeepArrFrameState F P pairs
          (arrSourceStage P (rawDeepArrSource config P pairs) main ll) addresses H'.size
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail }
          { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } uniqSets :=
        ⟨before.frame.lookup, curAfterMask.ofMasked hsrcLt, words',
          by rw [hsz]; exact before.frame.bounded, before.frame.compatible⟩
      have activation : DeepArrActivation F P pairs
          (arrSourceStage P (rawDeepArrSource config P pairs) main ll) H' addresses external
          live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail }
          { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
          borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) uniqSets :=
        ⟨state, typed, after, frame', before.scope, rfl,
          deepArr_consumed_call_done before.frame.lookup before.frame.cursor head' hcons source.env,
          before.sitesOk.2.2 Γ' hdec, before.setUniqOk Γ' hdec, hpbrwEq ▸ before.sitesStack,
          before.noToList, before.joinsNoToList⟩
      have history : HeapHistory H.size addresses H'.size addresses := ⟨by omega, fun _ _ => rfl⟩
      exact DeepArrResultAt.prefix trace hreach hiso history (by omega)
        (next H' addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ' Δ
          sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function
          { source with rest := tail }
          { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } mem'
          context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
    let cont : Lir.Frame := { target with pos := target.pos + 1, dsts := [first] }
    have hdecId : P.base.size + 1 = (layoutOf P).decWrapper := rfl
    cases hsite : (sites.getD source.fn {}).decs.get? x with
    | some kind =>
      cases kind with
      | freeDeep =>
        -- Count-free deep boxed-array release via `freeDeepArrWrapper` → `Rt.Rc.Gen.freeDeepArr`!
        have hdunx : Γ.isDun x = true := before.sitesOk.1 hsite
        obtain ⟨vd, hvd, hdu⟩ := before.owned.dunOk x hdunx
        have : vd = value := Option.some.inj (hvd.symm.trans ownLookup); subst vd
        have hpure : Rt.Rc.Gen.PureUniqueTokens H [value] := deepUniqVal_pureUniqueTokens hdu
        have hsite' : (sites.getD target.fn {}).decs.get? x = some .freeDeep := by
          rw [htfn]; exact hsite
        have statement : (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD target.fn {}) block).body[target.pos]'positionD =
            .call [first] (layoutOf P).freeDeepArrWrapper [.v x] := by
          simpa [StaticFree.rewriteArrStmt, hdecId, hsite'] using stmtRaw
        have hwrap := deepArrStage_freeDeepArrWrapper P sites (rawDeepArrSource config P pairs) main ll
        let wrapFrame : Lir.Frame :=
          { fn := (layoutOf P).freeDeepArrWrapper, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 word }
        have hstep1 := Lir.step_call (p := lpD) (mem := memory) (ctx := context) (rest := callers)
          (fr := target) (callee := wrapFrame) fnLookupD blkLookupD positionD statement (vs := [word])
          (by simp [Lir.evalArgs, Lir.Arg.eval, hreg])
          (by simp [Lir.enter, lpD, hwrap, freeDeepArrWrapperFunc, Native.decrementWrapper, Lir.bindParams, wrapFrame])
        obtain ⟨H₂, mem', slots', lists', charges, hda, heap', hfdTrace⟩ :=
          freeDeepArr_wrapper_step heapSplit hvw hpure (dst := first) (caller := cont) (callers := callers) rfl
        have hHeq2 : H' = H₂ := by
          simp only [Own.Plain.evalAction, ownLookup, hda, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
          exact ownAction.symm
        subst H₂
        have htrace : Sem.Star (Lir.semStep lpD)
            { mem := memory, ctx := context, stack := target :: callers } (1 + charges)
            { mem := mem', ctx := context,
              stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } := by
          have hjoin := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans hfdTrace
          simpa [cont, wrapFrame] using hjoin
        exact hfinish mem' slots' lists' (1 + charges) heap' htrace
      | freeLeaf =>
        exact absurd hsite before.sitesOk.2.1
      | dynamic =>
        have hsite' : (sites.getD target.fn {}).decs.get? x = some .dynamic := by
          rw [htfn]; exact hsite
        have statement : (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD target.fn {}) block).body[target.pos]'positionD =
            .call [first] (layoutOf P).decWrapper [.v x] := by
          simpa [StaticFree.rewriteArrStmt, hdecId, hsite'] using stmtRaw
        have hwrap := deepArrStage_decWrapper P sites (rawDeepArrSource config P pairs) main ll
        let wrapFrame : Lir.Frame :=
          { fn := (layoutOf P).decWrapper, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 word }
        have hstep1 := Lir.step_call (p := lpD) (mem := memory) (ctx := context) (rest := callers)
          (fr := target) (callee := wrapFrame) fnLookupD blkLookupD positionD statement (vs := [word])
          (by simp [Lir.evalArgs, Lir.Arg.eval, hreg])
          (by simp [Lir.enter, lpD, hwrap, Native.decrementWrapper, Lir.bindParams, wrapFrame])
        obtain ⟨H₂, mem', slots', lists', charges, hda, heap', hdecTrace⟩ :=
          decArr_wrapper_step heapSplit hvw (dst := first) (caller := cont) (callers := callers) rfl
        have hHeq2 : H' = H₂ := by
          simp only [Own.Plain.evalAction, ownLookup, hda, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
          exact ownAction.symm
        subst H₂
        have htrace : Sem.Star (Lir.semStep lpD)
            { mem := memory, ctx := context, stack := target :: callers } (1 + charges)
            { mem := mem', ctx := context,
              stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } := by
          have hjoin := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans hdecTrace
          simpa [cont, wrapFrame] using hjoin
        exact hfinish mem' slots' lists' (1 + charges) heap' htrace
    | none =>
      have hsite' : (sites.getD target.fn {}).decs.get? x = none := by
        rw [htfn]; exact hsite
      have statement : (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD target.fn {}) block).body[target.pos]'positionD =
          .call [first] (layoutOf P).decWrapper [.v x] := by
        simpa [StaticFree.rewriteArrStmt, hdecId, hsite'] using stmtRaw
      have hwrap := deepArrStage_decWrapper P sites (rawDeepArrSource config P pairs) main ll
      let wrapFrame : Lir.Frame :=
        { fn := (layoutOf P).decWrapper, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 word }
      have hstep1 := Lir.step_call (p := lpD) (mem := memory) (ctx := context) (rest := callers)
        (fr := target) (callee := wrapFrame) fnLookupD blkLookupD positionD statement (vs := [word])
        (by simp [Lir.evalArgs, Lir.Arg.eval, hreg])
        (by simp [Lir.enter, lpD, hwrap, Native.decrementWrapper, Lir.bindParams, wrapFrame])
      obtain ⟨H₂, mem', slots', lists', charges, hda, heap', hdecTrace⟩ :=
        decArr_wrapper_step heapSplit hvw (dst := first) (caller := cont) (callers := callers) rfl
      have hHeq2 : H' = H₂ := by
        simp only [Own.Plain.evalAction, ownLookup, hda, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
        exact ownAction.symm
      subst H₂
      have htrace : Sem.Star (Lir.semStep lpD)
          { mem := memory, ctx := context, stack := target :: callers } (1 + charges)
          { mem := mem', ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } := by
        have hjoin := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans hdecTrace
        simpa [cont, wrapFrame] using hjoin
      exact hfinish mem' slots' lists' (1 + charges) heap' htrace
  · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
        ({ mem := memory, ctx := context, stack := target :: callers } : Lir.State) := by
      have hr := before.running; cases target; simp_all [Lir.atState]
    rw [same] at failed
    exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failed)

/-- **`reset`**, **`reuse`**, **`dropSlot`**, and **`ensureUnique`** are all statically rejected
by `ArrayNative.consume` under `Raw.trivialArrLayout F`. -/
theorem deepArr_physical_reset
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}
    {slot : Nat} {x : Fir.Var} {ctor : Fir.CtorInfo} {fields : List (Option Fir.Var)}
    {unique : Bool} {k : Own.Plain.Code} :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins
      (.reset slot x ctor fields unique k) borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers _ before _
  obtain ⟨_, _, _, _, _, first, _, _, _, _, cursor, _⟩ := before.layout
  have hhead : source.rest = resetMarker P.base.size (sourceFunction.vars + slot) x
      (heapCtorIndex F.ctors ctor.key) (Own.Plain.fieldsMask fields) unique ::
      Cfg.Proof.spine (skeleton P.base.size first k F.ctors sourceFunction.vars) := cursor
  obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next hhead
  exact False.elim (arrConsume_not_reuse hcons (isReuseOp_resetMarker ..))

theorem deepArr_physical_reuse
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}
    {x : Fir.Var} {slot : Nat} {ctor : Fir.CtorInfo} {args : List Fir.Arg}
    {unique : Bool} {k : Own.Plain.Code} :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins
      (.reuse x slot ctor args unique k) borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers _ before _
  obtain ⟨_, _, _, _, _, first, _, _, _, _, cursor, _⟩ := before.layout
  have hhead : source.rest = reuseMarker P.base.size x (sourceFunction.vars + slot)
      (heapCtorIndex F.ctors ctor.key) unique args ::
      Cfg.Proof.spine (skeleton P.base.size first k F.ctors sourceFunction.vars) := cursor
  obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next hhead
  exact False.elim (arrConsume_not_reuse hcons (isReuseOp_reuseMarker ..))

private theorem envRoots_perm_sameRefs {m : Src.NatMap Own.RVal} {l₁ l₂ : List Nat}
    (hp : l₁.Perm l₂) : ∀ {xs ys : List Own.RVal},
    Own.Plain.EnvRoots m l₁ xs → Own.Plain.EnvRoots m l₂ ys → Own.Plain.SameRefs xs ys := by
  have hcons : ∀ {a : Nat} {v : Own.RVal} {ks : List Nat} {vs : List Own.RVal},
      m.get? a = some v → Own.Plain.EnvRoots m ks vs → Own.Plain.EnvRoots m (a :: ks) (v :: vs) := by
    intro a v ks vs hma hks
    show Own.evalArgs m (Fir.Arg.var a :: ks.map Fir.Arg.var) = some (v :: vs)
    simp only [Own.evalArgs, Own.evalArg, hma]
    have hks' : Own.evalArgs m (ks.map Fir.Arg.var) = some vs := hks
    rw [hks']
  have hinv : ∀ {a : Nat} {ks : List Nat} {vs : List Own.RVal},
      Own.Plain.EnvRoots m (a :: ks) vs →
      ∃ v vs', m.get? a = some v ∧ Own.Plain.EnvRoots m ks vs' ∧ vs = v :: vs' := by
    intro a ks vs h
    change Own.evalArgs m (Fir.Arg.var a :: ks.map Fir.Arg.var) = some vs at h
    cases hma : m.get? a with
    | none => simp [Own.evalArgs, Own.evalArg, hma] at h
    | some v =>
      cases hks : Own.evalArgs m (ks.map Fir.Arg.var) with
      | none => simp [Own.evalArgs, Own.evalArg, hma, hks] at h
      | some vs' =>
        simp only [Own.evalArgs, Own.evalArg, hma, hks, Option.some.injEq] at h
        exact ⟨v, vs', rfl, hks, h.symm⟩
  induction hp with
  | nil =>
    intro xs ys hx hy
    have h1 := Own.Plain.EnvRoots.nil_inv hx; have h2 := Own.Plain.EnvRoots.nil_inv hy
    subst h1; subst h2; exact Own.Plain.SameRefs.refl []
  | cons a _ ih =>
    intro xs ys hx hy
    obtain ⟨v1, xs', h1, hxs', rfl⟩ := hinv hx
    obtain ⟨v2, ys', h2, hys', rfl⟩ := hinv hy
    have : v1 = v2 := Option.some.inj (h1.symm.trans h2); subst this
    intro l; have h := ih hxs' hys' l; simp only [refsIn] at h ⊢; omega
  | swap a b rest =>
    intro xs ys hx hy
    obtain ⟨vb1, xs1, hmb1, hx1, rfl⟩ := hinv hx
    obtain ⟨va1, xs2, hma1, hx2, rfl⟩ := hinv hx1
    obtain ⟨va2, ys1, hma2, hy1, rfl⟩ := hinv hy
    obtain ⟨vb2, ys2, hmb2, hy2, rfl⟩ := hinv hy1
    have h1 : va1 = va2 := Option.some.inj (hma1.symm.trans hma2); subst h1
    have h2 : vb1 = vb2 := Option.some.inj (hmb1.symm.trans hmb2); subst h2
    have h3 : xs2 = ys2 := Option.some.inj (hx2.symm.trans hy2); subst h3
    intro l; simp only [refsIn]; omega
  | trans hp1 _ ih1 ih2 =>
    intro xs ys hx hy
    have hex : ∀ {l : List Nat} {zs : List Own.RVal}, Own.Plain.EnvRoots m l zs →
        ∀ l', l.Perm l' → ∃ zs', Own.Plain.EnvRoots m l' zs' := by
      intro l zs hzs l' hperm
      induction hperm generalizing zs with
      | nil => have h1 := Own.Plain.EnvRoots.nil_inv hzs; subst h1; exact ⟨[], rfl⟩
      | cons a _ ihp =>
        obtain ⟨v, zs', hma, hzs', rfl⟩ := hinv hzs
        obtain ⟨zs'', hz'⟩ := ihp hzs'
        exact ⟨v :: zs'', hcons hma hz'⟩
      | swap a b rest =>
        obtain ⟨vb, zs1, hmb, h1, rfl⟩ := hinv hzs
        obtain ⟨va, zs2, hma, h2, rfl⟩ := hinv h1
        exact ⟨va :: vb :: zs2, hcons hma (hcons hmb h2)⟩
      | trans _ _ ihp1 ihp2 =>
        obtain ⟨z1, hz1⟩ := ihp1 hzs; exact ihp2 hz1
    obtain ⟨zm, hzm⟩ := hex hx _ hp1
    exact (ih1 hx hzm).trans (ih2 hzm hy)

theorem deepArr_physical_dropSlot
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {s : Nat} {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs
      duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins
      (.dropSlot s k) borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdrop, typed⟩ := Own.Plain.checkDeepCode_dropSlot before.typed
  obtain ⟨hdropC, _⟩ := Own.Plain.DeepCtx.dropSlot_ctx hdrop
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
    unfold Own.Plain.Ctx.dropSlot at hdropC
    cases hc : Γ.ctx.rset.contains s with
    | false => simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdropC
    | true => simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdropC; rw [← hdropC]; rfl
  obtain ⟨sv, H', slotVals', hsv, hev, state, hreach, hiso⟩ :=
    Own.Plain.deep_dropSlot_step before.owned hdrop
  obtain ⟨fd, scope, params, acc, nextB, first, lo, lookup, range, layout, cursor,
    sub0, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let slotBase := sourceFunction.vars
  let tail := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase)
  have head' : source.rest = marker P.base.size first (.dec (slotBase + s)) :: tail := by
    simpa only [skeleton, Cfg.Proof.spine, markerRhs_eq, tail, slotBase] using cursor
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have member : marker P.base.size first (.dec (slotBase + s)) ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.dropSlot s k) F.ctors slotBase) := by
    simp [skeleton, Cfg.Proof.spine, markerRhs_eq, slotBase]
  have markerBound : funcFirst bodies source.fn sourceFunction ≤ first :=
    (checked_marker_bounds_deep admission.gate range sourceLookup lookup blockLookup
      member (reserved_marker P.base.size first (.dec (slotBase + s)))
      (decode_marker P.base.size first (.dec (slotBase + s)))).1
  have absent : source.env.get? first = none := before.frame.words.reserved_absent markerBound
  have frameLookup : source.env.get? (slotBase + s) = some sv := slotSub s sv hsv
  have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
  have hcons : ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn
      (marker P.base.size first (.dec (slotBase + s))) uniqSets false =
      .ok (.bind first (.fir (.call (P.base.size + 1) [.var (slotBase + s)]))) :=
    arrConsume_dec_tagged P (layoutOf P) (Raw.trivialArrLayout F) source.fn first (slotBase + s) uniqSets false rfl
      (trivialArrLayout_staticDrop F uniqSets source.fn (slotBase + s))
  have liveOperand : ¬ Rt.Proof.Fused (arrTablesOf P pairs) function (slotBase + s) :=
    deepArr_consumed_call_live before.frame.cursor head' hcons before.frame.lookup
      (.var (slotBase + s)) (by simp) (slotBase + s) rfl
  have notOmit : ¬ Omit (arrTablesOf P pairs) source.fn function (slotBase + s) := by
    rintro (hf | hr)
    · exact liveOperand hf
    · simp [arrTablesOf_rawVar] at hr
  obtain ⟨word, hvw, hreg⟩ := before.frame.words.word frameLookup notOmit
  have frameMask := before.frame.toMasked admission.consuming
  obtain ⟨actual, rest, hcons', hrem, posMask⟩ := frameMask.cursor.next head'
  rw [hcons] at hcons'; cases hcons'
  let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) main ll
  rcases posMask.call rfl memory context callers with
    ⟨operands, nativeFn, block, lowered, fnLookupM, blkLookupM, positionM, stmtM, contMask⟩ | failed
  · rw [operandsAt_arrTables] at lowered
    have operandsKnown : Rt.Lower.operands source.fn [.var (slotBase + s)] = .ok (some [.v (slotBase + s)]) := rfl
    rw [operandsKnown] at lowered; cases lowered
    have htfn : target.fn = source.fn := before.frame.cursor.fn_eq
    have htfnLt : target.fn < P.base.size := htfn ▸ hsrcLt
    rw [arrMaskedStage_get_lt P (rawDeepArrSource config P pairs) main ll htfnLt] at fnLookupM
    obtain ⟨fnLookupD, blkLookupD, positionD, stmtRaw⟩ :=
      deepArrStage_source_stmt (sites := sites) htfnLt fnLookupM blkLookupM positionM stmtM
    have hnotFreeDeep : (sites.getD target.fn {}).decs.get? (slotBase + s) ≠ some .freeDeep := by
      rw [htfn]; exact before.sitesOk.1
    have hdecId : P.base.size + 1 = (layoutOf P).decWrapper := rfl
    have statement : (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD target.fn {}) block).body[target.pos]'positionD =
        .call [first] (layoutOf P).decWrapper [.v (slotBase + s)] := by
      cases hs : (sites.getD target.fn {}).decs.get? (slotBase + s) with
      | none => simpa [StaticFree.rewriteArrStmt, hdecId, hs] using stmtRaw
      | some knd =>
        cases knd with
        | freeDeep => exact absurd hs hnotFreeDeep
        | freeLeaf | dynamic => simpa [StaticFree.rewriteArrStmt, hdecId, hs] using stmtRaw
    have hscont : Γ.ctx.rset.contains s = true ∧ Γ'.ctx.rset = Γ.ctx.rset.erase s := by
      unfold Own.Plain.Ctx.dropSlot at hdropC
      cases hc : Γ.ctx.rset.contains s with
      | false => simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdropC
      | true =>
        simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdropC
        exact ⟨rfl, by rw [← hdropC]⟩
    have refsAll : Own.Plain.SameRefs (roots ++ slotVals) (sv :: (roots ++ slotVals')) := by
      obtain ⟨skeys, hsk, hsroots⟩ := before.owned.flat.slotRoots
      obtain ⟨skeys', hsk', hsroots'⟩ := state.flat.slotRoots
      obtain ⟨hsmem, hsk₁⟩ := hsk.erase hscont.1 (Γ' := Γ'.ctx) hscont.2
      obtain ⟨slotVals₁, hsroots₁_old, hssame⟩ := Own.Plain.EnvRoots.erase hsv hsroots hsmem
      have hsroots₁ : Own.Plain.EnvRoots (rslots.erase s) (skeys.erase s) slotVals₁ :=
        hsroots₁_old.congr (fun s' hs' => by
          have hne : s' ≠ s := (hsk.nodup.mem_erase_iff.mp hs').1
          simp [Src.NatMap.get?_erase, hne])
      have hperm : (skeys.erase s).Perm skeys' :=
        (List.perm_ext_iff_of_nodup hsk₁.nodup hsk'.nodup).mpr (fun s' => by
          rw [hsk₁.mem s', hsk'.mem s'])
      have hsr := envRoots_perm_sameRefs hperm hsroots₁ hsroots'
      intro l
      have h1 := hssame l; have h2 := hsr l
      simp only [refsIn_append, refsIn] at h1 h2 ⊢; omega
    have heapSplit : DeepArrHeapState P pairs H addresses memory external (sv :: (roots ++ slotVals'))
        context base bump limit regionBytes slots lists :=
      ⟨⟨by rw [← holdRoots_sameRefs refsAll]; exact heap.arr.ready,
        heap.arr.ordered, heap.arr.compatible, heap.arr.extent⟩, heap.boxed⟩
    let cont : Lir.Frame := { target with pos := target.pos + 1, dsts := [first] }
    have hwrap := deepArrStage_decWrapper P sites (rawDeepArrSource config P pairs) main ll
    let wrapFrame : Lir.Frame :=
      { fn := (layoutOf P).decWrapper, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 word }
    have hstep1 := Lir.step_call (p := lpD) (mem := memory) (ctx := context) (rest := callers)
      (fr := target) (callee := wrapFrame) fnLookupD blkLookupD positionD statement (vs := [word])
      (by simp [Lir.evalArgs, Lir.Arg.eval, hreg])
      (by simp [Lir.enter, lpD, hwrap, Native.decrementWrapper, Lir.bindParams, wrapFrame])
    obtain ⟨H₂, mem', slots', lists', charges, hda, heap', hdecTrace⟩ :=
      decArr_wrapper_step heapSplit hvw (dst := first) (caller := cont) (callers := callers) rfl
    have hHeq2 : H' = H₂ := by
      simp only [Own.Plain.evalDropVal, hda, Sem.Result.ofOption, Sem.Result.ok.injEq] at hev
      exact hev.symm
    subst H₂
    have hsz : H'.size = H.size := dropAll_size H [sv] hda
    have htrace : Sem.Star (Lir.semStep lpD)
        { mem := memory, ctx := context, stack := target :: callers } (1 + charges)
        { mem := mem', ctx := context,
          stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } := by
      have hjoin := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans hdecTrace
      simpa [cont, wrapFrame] using hjoin
    have after : AtSlot slotBase F P { source with rest := tail } ownedEnv ownedJoins k (rslots.erase s) :=
      ⟨fd, scope, params, marker P.base.size first (.dec (slotBase + s)) :: acc, nextB, first + 1, lo,
        lookup, range, impl_after_dropSlot layout, rfl, sub0, below, loSlot, slotSub.erase s,
        scopedNames, vb, rc, joins⟩
    have curAfterMask : DeepArrConsumedCursor F P pairs
        (arrMaskedStage P (rawDeepArrSource config P pairs) main ll)
        { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } uniqSets :=
      ⟨rest, hrem, contMask.withEnvs source.env (target.env.insert first 1) []⟩
    have words' : FusedWords addresses (Omit (arrTablesOf P pairs) source.fn function)
        (funcFirst bodies source.fn sourceFunction) source.env (target.env.insert first 1) :=
      before.frame.words.marker_fresh absent 1
    have frame' : DeepArrFrameState F P pairs
        (arrSourceStage P (rawDeepArrSource config P pairs) main ll) addresses H'.size
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } uniqSets :=
      ⟨before.frame.lookup, curAfterMask.ofMasked hsrcLt, words',
        by rw [hsz]; exact before.frame.bounded, before.frame.compatible⟩
    have activation : DeepArrActivation F P pairs
        (arrSourceStage P (rawDeepArrSource config P pairs) main ll) H' addresses external
        live Γ' Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
        borrows uniqs duns retUniq retDun iso (rslots.erase s) slotVals' jUniqs jDuns
        (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) uniqSets :=
      ⟨state, typed, after, frame', before.scope, rfl,
        deepArr_consumed_call_done before.frame.lookup before.frame.cursor head' hcons source.env,
        before.sitesOk.2 Γ' hdrop, before.setUniqOk Γ' hdrop, hpbrwEq ▸ before.sitesStack,
        before.noToList, before.joinsNoToList⟩
    have history : HeapHistory H.size addresses H'.size addresses := ⟨by omega, fun _ _ => rfl⟩
    exact DeepArrResultAt.prefix htrace hreach hiso history (by omega)
      (next H' addresses external retUniq retDun iso (rslots.erase s) slotVals' jUniqs jDuns live Γ' Δ
        sourceEnv ownedEnv roots lex ownedJoins sourceFunction function
        { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } mem'
        context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
  · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
        ({ mem := memory, ctx := context, stack := target :: callers } : Lir.State) := by
      have hr := before.running; cases target; simp_all [Lir.atState]
    rw [same] at failed
    exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failed)

theorem deepArr_physical_ensureUnique
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}
    {dst src : Fir.Var} {k : Own.Plain.Code} :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins
      (.ensureUnique dst src k) borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers _ before _
  obtain ⟨_, _, _, _, _, first, _, _, _, _, cursor, _⟩ := before.layout
  have hhead : source.rest = ensureUniqMarker P.base.size dst src ::
      Cfg.Proof.spine (skeleton P.base.size first k F.ctors sourceFunction.vars) := cursor
  obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next hhead
  have h := (arrConsume_ensureUnique hcons).1
  rw [trivialArrLayout_isArrVar] at h
  cases h

end IxCC.Cfg.Rc.Proof.Deep
