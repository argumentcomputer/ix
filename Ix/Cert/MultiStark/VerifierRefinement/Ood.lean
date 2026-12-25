import Ix.Cert.MultiStark.VerifierRefinement.Basic

set_option maxRecDepth 8000

/-! # Endpoint 1 Verifier Refinement, Part 2: circuit OOD AIR / LogUp / quotient

`checkCircuitOod` (the executable per-circuit OOD check of
`Ix.Cert.MultiStark.Air`) refines `Cryptix.CertiFRI.Stark.circuitOk`.
-/

namespace Ix.Cert.MultiStark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-! ## 4. Circuit OOD AIR, LogUp & Quotient Refinement -/

section CircuitOodRefinement

private theorem array_getD_of_getElem?_some {α : Type} {a : Array α} {i : Nat} {v d : α}
    (h : a[i]? = some v) : a.getD i d = v := by
  rw [Array.getD_eq_getD_getElem?, h]; rfl

private theorem forIn_range_eq_list_range {m : Type → Type} [Monad m] {β : Type}
    (n : Nat) (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [:n] init f = forIn (List.range n) init f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have h : ([:n]).start = 0 ∧ ([:n]).size = n ∧ ([:n]).step = 1 :=
    ⟨rfl, by simp [Std.Legacy.Range.size], rfl⟩
  rw [h.1, h.2.1, h.2.2, ← List.range_eq_range']

private theorem forIn_list_yield_eq_foldlM {α β : Type} (l : List α) (init : β)
    (f : β → α → Option β) :
    forIn (m := Option) l init (fun a b => Option.bind (f b a) (fun b' => some (.yield b'))) =
      l.foldlM (m := Option) f init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons, List.foldlM_cons]
    cases hfa : f init a with
    | none => rfl
    | some b' => exact ih b'

/-- A `for` loop in `Option` whose body always yields, written as a `List.foldlM`. -/
private theorem forIn_option_eq_foldlM_of {σ α : Type} (l : List α) (init : σ)
    (body : α → σ → Option (ForInStep σ)) (step : σ → α → Option σ)
    (hbs : ∀ a s, body a s = (step s a).map ForInStep.yield) :
    forIn l init body = l.foldlM step init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons, List.foldlM_cons, hbs]
    cases step init a with
    | none => rfl
    | some b => exact ih b

private theorem range'_split (s n t : Nat) (ht : t ≤ n) :
    List.range' s n = List.range' s t ++ List.range' (s + t) (n - t) := by
  have h := (List.range'_append (s := s) (m := t) (n := n - t) (step := 1))
  rw [Nat.one_mul, Nat.add_sub_of_le ht] at h
  exact h.symm

private theorem range'_snoc (s n : Nat) :
    List.range' s (n + 1) = List.range' s n ++ [s + n] := by
  rw [range'_split s (n + 1) n (by omega), show n + 1 - n = 1 by omega]
  rfl

private theorem foldlM_option_append {σ α : Type} (f : σ → α → Option σ) (b : σ)
    (l l' : List α) :
    (l ++ l').foldlM f b = (l.foldlM f b).bind (fun s => l'.foldlM f s) := by
  induction l generalizing b with
  | nil => rfl
  | cons a rest ih =>
    show (f b a).bind (fun s => (rest ++ l').foldlM f s) =
      ((f b a).bind fun s => rest.foldlM f s).bind (fun s => l'.foldlM f s)
    cases f b a with
    | none => rfl
    | some s => exact ih s

private theorem foldlM_option_singleton {σ α : Type} (f : σ → α → Option σ) (b : σ) (x : α) :
    [x].foldlM f b = f b x := by
  show (f b x).bind (fun s => some s) = f b x
  cases f b x <;> rfl

private theorem option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => exact absurd h (by simp)
  | some a => exact ⟨a, rfl, h⟩

private theorem opt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (some a).bind f = f a := rfl

private theorem opt_bind_some' {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem ofFn3_eq (f : Fin 3 → EF) : Array.ofFn f = #[f 0, f 1, f 2] := by
  apply Array.ext
  · simp
  · intro i h1 _
    have hi : i < 3 := by simpa using h1
    interval_cases i <;> rfl

private theorem triple_ext {a b c a' b' c' : EF} (h0 : a = a') (h1 : b = b') (h2 : c = c') :
    #[a, b, c] = #[a', b', c'] := by
  subst h0 h1 h2; rfl

private theorem ef_mul_comm (a b : EF) : a * b = b * a := goldilocksExt3_mul_comm a b

private theorem goldilocksExt3_sub_eq_zero_iff (a b : EF) :
    a.sub b = GoldilocksExt3.zero ↔ a = b := by
  constructor
  · intro h
    apply goldilocksExt3_toModel_injective
    have hm : a.toModel - b.toModel = 0 := by
      rw [← toModel_sub', h]
      exact GoldilocksExt3.toModel_zero
    exact sub_eq_zero.mp hm
  · rintro rfl
    apply goldilocksExt3_toModel_injective
    rw [toModel_sub', sub_self]
    exact GoldilocksExt3.toModel_zero.symm

/-- `traceSelectors?` refines `Cryptix.CertiFRI.Stark.selectorsAt` and certifies `ζ ≠ 0` and
`ζ^(2^logDeg) ≠ 1`. -/
theorem traceSelectors?_refines {zeta : EF} {logDeg : Nat} {isFirst isLast isTrans invVan : EF}
    (h : traceSelectors? zeta logDeg = some (isFirst, isLast, isTrans, invVan)) :
    let sels := Cryptix.CertiFRI.Stark.selectorsAt (F := F) logDeg zeta
    !(zeta == 0) = true ∧ !(Cryptix.CertiFRI.fieldPowTwo zeta logDeg == 1) = true ∧
      isFirst = sels.isFirstRow ∧ isLast = sels.isLastRow ∧
      isTrans = sels.isTransition ∧ invVan = sels.invVanishing := by
  unfold traceSelectors? at h
  by_cases h0 : (zeta == GoldilocksExt3.zero || decide (logDeg > 32)) = true
  · simp [h0] at h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    have hzeta : (zeta == 0) = false := by
      cases hz : (zeta == GoldilocksExt3.zero)
      · rfl
      · simp [hz] at h0
    by_cases hzh : ((efPow2 zeta logDeg).sub GoldilocksExt3.one == GoldilocksExt3.zero) = true
    · simp [hzh] at h
    · simp only [hzh, Bool.false_eq_true, ↓reduceIte] at h
      have hne1 : (Cryptix.CertiFRI.fieldPowTwo zeta logDeg == 1) = false := by
        cases h1 : (Cryptix.CertiFRI.fieldPowTwo zeta logDeg == 1)
        · rfl
        · exfalso
          have heq : Cryptix.CertiFRI.fieldPowTwo zeta logDeg = 1 := beq_iff_eq.mp h1
          have heq' : efPow2 zeta logDeg = GoldilocksExt3.one := by
            rw [efPow2_eq_fieldPowTwo]; exact heq
          have hsub0 : (efPow2 zeta logDeg).sub GoldilocksExt3.one = GoldilocksExt3.zero :=
            (goldilocksExt3_sub_eq_zero_iff _ _).mpr heq'
          exact hzh (by rw [hsub0]; rfl)
      by_cases hden : ((zeta.sub GoldilocksExt3.one == GoldilocksExt3.zero) ||
          (zeta.sub (GoldilocksExt3.embed (TwoAdicOps.twoAdicGenerator (F := F) logDeg).inv) ==
            GoldilocksExt3.zero)) = true
      · simp [hden] at h
      · simp only [hden, Bool.false_eq_true, ↓reduceIte, pure, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        dsimp only
        refine ⟨by simp [hzeta], by simp [hne1], ?_, ?_, ?_, ?_⟩
        · unfold Cryptix.CertiFRI.Stark.selectorsAt; rw [efPow2_eq_fieldPowTwo]; rfl
        · unfold Cryptix.CertiFRI.Stark.selectorsAt; rw [efPow2_eq_fieldPowTwo]; rfl
        · rfl
        · have hsel : (Cryptix.CertiFRI.Stark.selectorsAt (F := F) logDeg zeta).invVanishing =
              (Cryptix.CertiFRI.fieldPowTwo zeta logDeg - 1)⁻¹ := rfl
          rw [hsel, efPow2_eq_fieldPowTwo]
          generalize Cryptix.CertiFRI.fieldPowTwo zeta logDeg = w
          rfl

/-- `sweepGraph?` refines `Cryptix.CertiFRI.Stark.Graph.sweep` on `nodes.map GraphNode.toCertiFri`. -/
theorem sweepGraph?_refines (nodes : Array GraphNode)
    (prepCur prepNext mainCur mainNext s2Cur s2Next publics : Array EF)
    (isFirst isLast isTrans : EF) {vals : Array EF}
    (h : sweepGraph? nodes prepCur prepNext mainCur mainNext s2Cur s2Next publics
      isFirst isLast isTrans = some vals) :
    let view : Cryptix.CertiFRI.Stark.RowValues EF := {
      preprocessed := prepCur, preprocessedNext := prepNext,
      main := mainCur, mainNext := mainNext,
      stage2 := s2Cur, stage2Next := s2Next,
      publics := publics, isFirstRow := isFirst,
      isLastRow := isLast, isTransition := isTrans
    }
    vals = (nodes.map GraphNode.toCertiFri).foldl
      (fun buf node => buf.push (Cryptix.CertiFRI.Stark.evalNode (F := F) view buf node))
      (Array.mkEmpty nodes.size) := by
  dsimp only
  let view : Cryptix.CertiFRI.Stark.RowValues EF := {
    preprocessed := prepCur, preprocessedNext := prepNext,
    main := mainCur, mainNext := mainNext,
    stage2 := s2Cur, stage2Next := s2Next,
    publics := publics, isFirstRow := isFirst,
    isLastRow := isLast, isTransition := isTrans
  }
  let step : Array EF → GraphNode → Option (Array EF) := fun acc node =>
    Option.bind (match node with
      | .const c => some (GoldilocksExt3.embed c)
      | .var src off col =>
        let row := match src, off with
          | .preprocessed, .current => prepCur
          | .preprocessed, .next => prepNext
          | .main, .current => mainCur
          | .main, .next => mainNext
          | .stage2, .current => s2Cur
          | .stage2, .next => s2Next
        row[col]?
      | .publicInput idx => publics[idx]?
      | .isFirstRow => some isFirst
      | .isLastRow => some isLast
      | .isTransition => some isTrans
      | .add a b => Option.bind acc[a]? fun va => Option.bind acc[b]? fun vb => some (va.add vb)
      | .sub a b => Option.bind acc[a]? fun va => Option.bind acc[b]? fun vb => some (va.sub vb)
      | .mul a b => Option.bind acc[a]? fun va => Option.bind acc[b]? fun vb => some (va.mul vb)
      | .neg a => Option.bind acc[a]? fun va => some va.neg)
      (fun v => some (acc.push v))
  have hstep_eq : ∀ (acc : Array EF) (node : GraphNode) (acc' : Array EF),
      step acc node = some acc' →
      acc' = acc.push (Cryptix.CertiFRI.Stark.evalNode (F := F) view acc node.toCertiFri) := by
    intro acc node acc' hs
    cases node with
    | const c =>
      simp only [step, Option.bind_some, Option.some.injEq] at hs
      exact hs.symm
    | var src off col =>
      cases src with
      | preprocessed =>
        cases off with
        | current =>
          dsimp only [step] at hs
          cases hg : prepCur[col]? with
          | none => rw [hg] at hs; cases hs
          | some v =>
            rw [hg] at hs; simp only [Option.bind_some, Option.some.injEq] at hs
            rw [← hs]; simp [Cryptix.CertiFRI.Stark.evalNode, Cryptix.CertiFRI.Stark.RowValues.var, view,
              GraphNode.toCertiFri, ColSource.toCertiFri, RowOffset.toBool,
              array_getD_of_getElem?_some hg]
        | next =>
          dsimp only [step] at hs
          cases hg : prepNext[col]? with
          | none => rw [hg] at hs; cases hs
          | some v =>
            rw [hg] at hs; simp only [Option.bind_some, Option.some.injEq] at hs
            rw [← hs]; simp [Cryptix.CertiFRI.Stark.evalNode, Cryptix.CertiFRI.Stark.RowValues.var, view,
              GraphNode.toCertiFri, ColSource.toCertiFri, RowOffset.toBool,
              array_getD_of_getElem?_some hg]
      | main =>
        cases off with
        | current =>
          dsimp only [step] at hs
          cases hg : mainCur[col]? with
          | none => rw [hg] at hs; cases hs
          | some v =>
            rw [hg] at hs; simp only [Option.bind_some, Option.some.injEq] at hs
            rw [← hs]; simp [Cryptix.CertiFRI.Stark.evalNode, Cryptix.CertiFRI.Stark.RowValues.var, view,
              GraphNode.toCertiFri, ColSource.toCertiFri, RowOffset.toBool,
              array_getD_of_getElem?_some hg]
        | next =>
          dsimp only [step] at hs
          cases hg : mainNext[col]? with
          | none => rw [hg] at hs; cases hs
          | some v =>
            rw [hg] at hs; simp only [Option.bind_some, Option.some.injEq] at hs
            rw [← hs]; simp [Cryptix.CertiFRI.Stark.evalNode, Cryptix.CertiFRI.Stark.RowValues.var, view,
              GraphNode.toCertiFri, ColSource.toCertiFri, RowOffset.toBool,
              array_getD_of_getElem?_some hg]
      | stage2 =>
        cases off with
        | current =>
          dsimp only [step] at hs
          cases hg : s2Cur[col]? with
          | none => rw [hg] at hs; cases hs
          | some v =>
            rw [hg] at hs; simp only [Option.bind_some, Option.some.injEq] at hs
            rw [← hs]; simp [Cryptix.CertiFRI.Stark.evalNode, Cryptix.CertiFRI.Stark.RowValues.var, view,
              GraphNode.toCertiFri, ColSource.toCertiFri, RowOffset.toBool,
              array_getD_of_getElem?_some hg]
        | next =>
          dsimp only [step] at hs
          cases hg : s2Next[col]? with
          | none => rw [hg] at hs; cases hs
          | some v =>
            rw [hg] at hs; simp only [Option.bind_some, Option.some.injEq] at hs
            rw [← hs]; simp [Cryptix.CertiFRI.Stark.evalNode, Cryptix.CertiFRI.Stark.RowValues.var, view,
              GraphNode.toCertiFri, ColSource.toCertiFri, RowOffset.toBool,
              array_getD_of_getElem?_some hg]
    | publicInput idx =>
      dsimp only [step] at hs
      cases hg : publics[idx]? with
      | none => simp [hg] at hs
      | some v =>
        simp only [hg, Option.bind_some, Option.some.injEq] at hs
        rw [← hs]
        simp [Cryptix.CertiFRI.Stark.evalNode, view, GraphNode.toCertiFri,
          array_getD_of_getElem?_some hg]
    | isFirstRow =>
      simp only [step, Option.bind_some, Option.some.injEq] at hs; exact hs.symm
    | isLastRow =>
      simp only [step, Option.bind_some, Option.some.injEq] at hs; exact hs.symm
    | isTransition =>
      simp only [step, Option.bind_some, Option.some.injEq] at hs; exact hs.symm
    | add a b =>
      dsimp only [step] at hs
      cases ha : acc[a]? with
      | none => simp [ha] at hs
      | some va =>
        cases hb : acc[b]? with
        | none => simp [ha, hb] at hs
        | some vb =>
          simp only [ha, hb, Option.bind_some, Option.some.injEq] at hs
          rw [← hs]
          simp [Cryptix.CertiFRI.Stark.evalNode, GraphNode.toCertiFri,
            array_getD_of_getElem?_some ha, array_getD_of_getElem?_some hb]
          rfl
    | sub a b =>
      dsimp only [step] at hs
      cases ha : acc[a]? with
      | none => simp [ha] at hs
      | some va =>
        cases hb : acc[b]? with
        | none => simp [ha, hb] at hs
        | some vb =>
          simp only [ha, hb, Option.bind_some, Option.some.injEq] at hs
          rw [← hs]
          simp [Cryptix.CertiFRI.Stark.evalNode, GraphNode.toCertiFri,
            array_getD_of_getElem?_some ha, array_getD_of_getElem?_some hb]
          rfl
    | mul a b =>
      dsimp only [step] at hs
      cases ha : acc[a]? with
      | none => simp [ha] at hs
      | some va =>
        cases hb : acc[b]? with
        | none => simp [ha, hb] at hs
        | some vb =>
          simp only [ha, hb, Option.bind_some, Option.some.injEq] at hs
          rw [← hs]
          simp [Cryptix.CertiFRI.Stark.evalNode, GraphNode.toCertiFri,
            array_getD_of_getElem?_some ha, array_getD_of_getElem?_some hb]
          rfl
    | neg a =>
      dsimp only [step] at hs
      cases ha : acc[a]? with
      | none => simp [ha] at hs
      | some va =>
        simp only [ha, Option.bind_some, Option.some.injEq] at hs
        rw [← hs]
        simp [Cryptix.CertiFRI.Stark.evalNode, GraphNode.toCertiFri, array_getD_of_getElem?_some ha]
        rfl
  have hgo : ∀ (l : List GraphNode) (acc : Array EF),
      l.foldlM (m := Option) step acc = some vals →
      vals = (l.map GraphNode.toCertiFri).foldl
        (fun buf node => buf.push (Cryptix.CertiFRI.Stark.evalNode (F := F) view buf node)) acc := by
    intro l
    induction l with
    | nil =>
      intro acc h'
      simp only [List.foldlM_nil, pure, Option.some.injEq] at h'
      exact h'.symm
    | cons nd rest ih =>
      intro acc h'
      rw [List.foldlM_cons] at h'
      cases hs : step acc nd with
      | none => rw [hs] at h'; change none = some vals at h'; cases h'
      | some acc1 =>
        rw [hs] at h'
        change rest.foldlM (m := Option) step acc1 = some vals at h'
        rw [List.map_cons, List.foldl_cons, ← hstep_eq acc nd acc1 hs]
        exact ih acc1 h'
  rw [← Array.foldl_toList, Array.toList_map]
  apply hgo nodes.toList (Array.mkEmpty nodes.size)
  unfold sweepGraph? at h
  have hfor_eq : forIn (m := Option) nodes (Array.mkEmpty nodes.size)
      (fun node acc => Option.bind (step acc node) fun acc' => some (.yield acc')) = some vals := by
    have h' : Option.bind (forIn (m := Option) nodes (Array.mkEmpty nodes.size) fun node __s =>
        match node with
        | .const c => Option.bind (some (GoldilocksExt3.embed c)) fun v => some (.yield (__s.push v))
        | .var src off col =>
          let row := match src, off with
            | .preprocessed, .current => prepCur
            | .preprocessed, .next => prepNext
            | .main, .current => mainCur
            | .main, .next => mainNext
            | .stage2, .current => s2Cur
            | .stage2, .next => s2Next
          Option.bind row[col]? fun v => some (.yield (__s.push v))
        | .publicInput idx => Option.bind publics[idx]? fun v => some (.yield (__s.push v))
        | .isFirstRow => Option.bind (some isFirst) fun v => some (.yield (__s.push v))
        | .isLastRow => Option.bind (some isLast) fun v => some (.yield (__s.push v))
        | .isTransition => Option.bind (some isTrans) fun v => some (.yield (__s.push v))
        | .add a b => Option.bind __s[a]? fun va => Option.bind __s[b]? fun vb => some (.yield (__s.push (va.add vb)))
        | .sub a b => Option.bind __s[a]? fun va => Option.bind __s[b]? fun vb => some (.yield (__s.push (va.sub vb)))
        | .mul a b => Option.bind __s[a]? fun va => Option.bind __s[b]? fun vb => some (.yield (__s.push (va.mul vb)))
        | .neg a => Option.bind __s[a]? fun va => some (.yield (__s.push va.neg)))
        some = some vals := h
    rw [Option.bind_fun_some] at h'
    convert h' using 2
    funext node acc
    cases node with
    | const _ | isFirstRow | isLastRow | isTransition => rfl
    | var src off col =>
      cases src with
      | preprocessed =>
        cases off with
        | current => dsimp only [step]; cases prepCur[col]? <;> rfl
        | next => dsimp only [step]; cases prepNext[col]? <;> rfl
      | main =>
        cases off with
        | current => dsimp only [step]; cases mainCur[col]? <;> rfl
        | next => dsimp only [step]; cases mainNext[col]? <;> rfl
      | stage2 =>
        cases off with
        | current => dsimp only [step]; cases s2Cur[col]? <;> rfl
        | next => dsimp only [step]; cases s2Next[col]? <;> rfl
    | publicInput idx =>
      dsimp only [step]; cases publics[idx]? <;> rfl
    | add a b =>
      dsimp only [step]; cases acc[a]? <;> [rfl; (cases acc[b]? <;> rfl)]
    | sub a b =>
      dsimp only [step]; cases acc[a]? <;> [rfl; (cases acc[b]? <;> rfl)]
    | mul a b =>
      dsimp only [step]; cases acc[a]? <;> [rfl; (cases acc[b]? <;> rfl)]
    | neg a =>
      dsimp only [step]; cases acc[a]? <;> rfl
  rw [← Array.forIn_toList, forIn_list_yield_eq_foldlM] at hfor_eq
  exact hfor_eq

/-- `logupFingerprint?` refines `Cryptix.CertiFRI.Stark.lookupMessage`. -/
theorem logupFingerprint?_refines (vals : Array EF) (beta gamma : EF) (lk : CompiledLookup)
    {f0 f1 f2 : EF}
    (h : logupFingerprint? vals (GoldilocksExt3.embed gamma.c0) (GoldilocksExt3.embed gamma.c1)
      (GoldilocksExt3.embed gamma.c2) lk.args = some (f0, f1, f2)) :
    Cryptix.CertiFRI.Stark.lookupMessage 3 (Cryptix.CertiFRI.Stark.basisTable Goldilocks)
      #[GoldilocksExt3.embed beta.c0, GoldilocksExt3.embed beta.c1, GoldilocksExt3.embed beta.c2]
      #[GoldilocksExt3.embed gamma.c0, GoldilocksExt3.embed gamma.c1, GoldilocksExt3.embed gamma.c2]
      vals lk.toCertiFri =
      #[f0.add (GoldilocksExt3.embed beta.c0),
        f1.add (GoldilocksExt3.embed beta.c1),
        f2.add (GoldilocksExt3.embed beta.c2)] := by
  let g0 := GoldilocksExt3.embed gamma.c0
  let g1 := GoldilocksExt3.embed gamma.c1
  let g2 := GoldilocksExt3.embed gamma.c2
  let b0 := GoldilocksExt3.embed beta.c0
  let b1 := GoldilocksExt3.embed beta.c1
  let b2 := GoldilocksExt3.embed beta.c2
  have hfp : ∀ (l : List Nat) (r0 r1 r2 : EF),
      l.foldrM (m := Option) (init := (GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero))
        (fun nodeId (x0, x1, x2) =>
          Option.bind vals[nodeId]? fun av =>
            let (m0, m1, m2) := tripleMul x0 x1 x2 g0 g1 g2
            some (m0.add av, m1, m2)) = some (r0, r1, r2) →
      l.foldr (fun arg acc =>
        let shifted := Cryptix.CertiFRI.Stark.coordMul 3 (Cryptix.CertiFRI.Stark.basisTable Goldilocks) acc #[g0, g1, g2]
        Array.ofFn (n := 3) fun k =>
          if k.val = 0 then shifted.getD 0 0 + vals.getD arg 0 else shifted.getD k.val 0)
        (Array.ofFn (n := 3) fun _ => (0 : EF)) = #[r0, r1, r2] := by
    intro l
    induction l with
    | nil =>
      intro r0 r1 r2 h'
      simp only [List.foldrM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      apply Array.ext
      · simp
      · intro k hk1 _
        have hk : k < 3 := by simpa using hk1
        interval_cases k <;> rfl
    | cons nid rest ih =>
      intro r0 r1 r2 h'
      rw [List.foldrM_cons] at h'
      cases hr : rest.foldrM (m := Option) (init := (GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero))
          (fun nodeId (x0, x1, x2) =>
            Option.bind vals[nodeId]? fun av =>
              let (m0, m1, m2) := tripleMul x0 x1 x2 g0 g1 g2
              some (m0.add av, m1, m2)) with
      | none => rw [hr] at h'; change none = some (r0, r1, r2) at h'; cases h'
      | some p =>
        obtain ⟨x0, x1, x2⟩ := p
        rw [hr] at h'
        dsimp only [bind, Option.bind] at h'
        cases hv : vals[nid]? with
        | none => rw [hv] at h'; cases h'
        | some av =>
          rw [hv] at h'
          simp only [Option.some.injEq, Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl, rfl⟩ := h'
          rw [List.foldr_cons, ih x0 x1 x2 hr]
          dsimp only
          have htm := tripleMul_eq_coordMul x0 x1 x2 g0 g1 g2
          dsimp only at htm
          rw [htm, array_getD_of_getElem?_some hv]
          apply Array.ext
          · simp
          · intro k hk1 _
            have hk : k < 3 := by simpa using hk1
            interval_cases k <;> rfl
  unfold logupFingerprint? at h
  rw [← Array.foldrM_toList] at h
  have hfp' := hfp lk.args.toList f0 f1 f2 (by convert h using 2)
  unfold Cryptix.CertiFRI.Stark.lookupMessage CompiledLookup.toCertiFri
  dsimp only
  rw [← Array.foldr_toList, hfp']
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    interval_cases k <;> rfl

/-! ### Algebraic laws for `coordMul 3 (basisTable Goldilocks)` and `groupConstraint` -/

private abbrev g3Tbl : Array EF := Cryptix.CertiFRI.Stark.basisTable Goldilocks (EF := EF)
private abbrev cMul3 (a b : Array EF) : Array EF := Cryptix.CertiFRI.Stark.coordMul 3 g3Tbl a b

private def vec3Add (a b : Array EF) : Array EF :=
  #[a.getD 0 0 + b.getD 0 0, a.getD 1 0 + b.getD 1 0, a.getD 2 0 + b.getD 2 0]

private def vec3Sub (a b : Array EF) : Array EF :=
  #[a.getD 0 0 - b.getD 0 0, a.getD 1 0 - b.getD 1 0, a.getD 2 0 - b.getD 2 0]

private def vec3Scale (s : EF) (a : Array EF) : Array EF :=
  #[s * a.getD 0 0, s * a.getD 1 0, s * a.getD 2 0]

private theorem array_eq_triple {a : Array EF} (h : a.size = 3) :
    a = #[a.getD 0 0, a.getD 1 0, a.getD 2 0] := by
  apply Array.ext
  · simp [h]
  · intro k hk1 _
    have hk : k < 3 := by omega
    interval_cases k <;> simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk1]

private theorem cMul3_size (a b : Array EF) : (cMul3 a b).size = 3 := by
  simp [cMul3, Cryptix.CertiFRI.Stark.coordMul]

private theorem coordOne_3_eq : Cryptix.CertiFRI.Stark.coordOne (EF := EF) 3 = #[1, 0, 0] := by
  apply Array.ext
  · simp [Cryptix.CertiFRI.Stark.coordOne]
  · intro k hk1 _
    have hk : k < 3 := by simpa [Cryptix.CertiFRI.Stark.coordOne] using hk1
    interval_cases k <;> rfl

private theorem cMul3_eq_tripleMul (a b : Array EF) (ha : a.size = 3) (hb : b.size = 3) :
    cMul3 a b =
      #[(tripleMul (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0)).1,
        (tripleMul (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0)).2.1,
        (tripleMul (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0)).2.2] := by
  rw [array_eq_triple ha, array_eq_triple hb]
  exact tripleMul_eq_coordMul _ _ _ _ _ _

private theorem cMul3_one_left {a : Array EF} (ha : a.size = 3) :
    cMul3 (Cryptix.CertiFRI.Stark.coordOne 3) a = a := by
  conv_rhs => rw [array_eq_triple ha]
  rw [coordOne_3_eq, cMul3_eq_tripleMul #[1, 0, 0] a rfl ha]
  dsimp only [getD_triple_0, getD_triple_1, getD_triple_2]
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    interval_cases k <;>
    · simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      apply goldilocksExt3_toModel_injective
      unfold tripleMul
      simp only [toModel_add', toModel_sub', toModel_mul',
        GoldilocksExt3.toModel_zero, GoldilocksExt3.toModel_one]
      ring

private theorem cMul3_comm {a b : Array EF} (ha : a.size = 3) (hb : b.size = 3) :
    cMul3 a b = cMul3 b a := by
  rw [cMul3_eq_tripleMul a b ha hb, cMul3_eq_tripleMul b a hb ha]
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    interval_cases k <;>
    · simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      apply goldilocksExt3_toModel_injective
      unfold tripleMul
      simp only [toModel_add', toModel_sub', toModel_mul']
      ring

private theorem cMul3_assoc {a b c : Array EF} (ha : a.size = 3) (hb : b.size = 3) (hc : c.size = 3) :
    cMul3 (cMul3 a b) c = cMul3 a (cMul3 b c) := by
  rw [cMul3_eq_tripleMul (cMul3 a b) c (cMul3_size a b) hc,
    cMul3_eq_tripleMul a (cMul3 b c) ha (cMul3_size b c),
    cMul3_eq_tripleMul a b ha hb, cMul3_eq_tripleMul b c hb hc]
  simp only [getD_triple_0, getD_triple_1, getD_triple_2]
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    interval_cases k <;>
    · simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      apply goldilocksExt3_toModel_injective
      unfold tripleMul
      simp only [toModel_add', toModel_sub', toModel_mul']
      ring

private theorem cMul3_add_left {a b c : Array EF} (ha : a.size = 3) (hb : b.size = 3) (hc : c.size = 3) :
    cMul3 (vec3Add a b) c = vec3Add (cMul3 a c) (cMul3 b c) := by
  have hsz : (vec3Add a b).size = 3 := rfl
  rw [cMul3_eq_tripleMul (vec3Add a b) c hsz hc,
    cMul3_eq_tripleMul a c ha hc, cMul3_eq_tripleMul b c hb hc]
  unfold vec3Add
  simp only [getD_triple_0, getD_triple_1, getD_triple_2]
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    interval_cases k <;>
    · simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      apply goldilocksExt3_toModel_injective
      unfold tripleMul
      simp only [GoldilocksExt3.toModel_add, toModel_add', toModel_sub', toModel_mul']
      ring

private theorem cMul3_scale_left (s : EF) {a b : Array EF} (ha : a.size = 3) (hb : b.size = 3) :
    cMul3 (vec3Scale s a) b = vec3Scale s (cMul3 a b) := by
  have hsz : (vec3Scale s a).size = 3 := rfl
  rw [cMul3_eq_tripleMul (vec3Scale s a) b hsz hb, cMul3_eq_tripleMul a b ha hb]
  unfold vec3Scale
  simp only [getD_triple_0, getD_triple_1, getD_triple_2]
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    interval_cases k <;>
    · simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      apply goldilocksExt3_toModel_injective
      unfold tripleMul
      simp only [GoldilocksExt3.toModel_mul, toModel_add', toModel_sub', toModel_mul']
      ring

private theorem cMul3_zero_left {a : Array EF} (ha : a.size = 3) :
    cMul3 #[0, 0, 0] a = #[0, 0, 0] := by
  rw [cMul3_eq_tripleMul #[0, 0, 0] a rfl ha]
  simp only [getD_triple_0, getD_triple_1, getD_triple_2]
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    interval_cases k <;>
    · simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      apply goldilocksExt3_toModel_injective
      unfold tripleMul
      simp only [toModel_add', toModel_sub', toModel_mul', GoldilocksExt3.toModel_zero]
      ring

private theorem vec3Sub_vec3Add (base x y : Array EF) :
    vec3Sub (vec3Sub base x) y = vec3Sub base (vec3Add x y) := by
  unfold vec3Sub vec3Add
  dsimp only [getD_triple_0, getD_triple_1, getD_triple_2]
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    interval_cases k <;>
    · simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      apply goldilocksExt3_toModel_injective
      simp only [GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_sub]
      ring

private theorem vec3Sub_zero {a : Array EF} (ha : a.size = 3) :
    vec3Sub a #[0, 0, 0] = a := by
  rw [array_eq_triple ha]
  unfold vec3Sub
  dsimp only [getD_triple_0, getD_triple_1, getD_triple_2]
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    interval_cases k <;>
    · simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      apply goldilocksExt3_toModel_injective
      simp only [GoldilocksExt3.toModel_sub, GoldilocksExt3.toModel_zero]
      ring

private def logupRunStep (st : Array EF × Array EF) (mc : Array EF × EF) : Array EF × Array EF :=
  (cMul3 st.1 mc.1, vec3Add (cMul3 st.2 mc.1) (vec3Scale mc.2 st.1))

private theorem logupRunStep_size {p r m : Array EF} {c : EF} :
    (logupRunStep (p, r) (m, c)).1.size = 3 ∧ (logupRunStep (p, r) (m, c)).2.size = 3 :=
  ⟨cMul3_size p m, rfl⟩

/-- Running `(p, r)` LogUp step equals `Cryptix.CertiFRI.Stark.groupConstraint` for any chunk of
`(message, multiplicity)` pairs. -/
private theorem logupRun_eq_groupConstraint (ls : List (Array EF × EF))
    (hls : ∀ mc ∈ ls, mc.1.size = 3) (diff : Array EF) (_hdiff : diff.size = 3) :
    let st := ls.foldl logupRunStep (Cryptix.CertiFRI.Stark.coordOne 3, #[0, 0, 0])
    vec3Sub (cMul3 st.1 diff) st.2 =
      Cryptix.CertiFRI.Stark.groupConstraint 3 g3Tbl
        (ls.map Prod.fst).toArray (ls.map Prod.snd).toArray diff := by
  -- Prove the invariant for `p` and `r` simultaneously by snoc induction (`List.reverseRecOn`)
  have hinv : ∀ (l : List (Array EF × EF)),
      (∀ mc ∈ l, mc.1.size = 3) →
      let st := l.foldl logupRunStep (Cryptix.CertiFRI.Stark.coordOne 3, #[0, 0, 0])
      st.1.size = 3 ∧ st.2.size = 3 ∧
      st.1 = (l.map Prod.fst).foldl cMul3 (Cryptix.CertiFRI.Stark.coordOne 3) ∧
      ∀ base : Array EF, base.size = 3 →
        vec3Sub base st.2 =
          (List.range l.length).foldl (fun acc j =>
            let others := (List.range l.length).foldl
              (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
              (Cryptix.CertiFRI.Stark.coordOne 3)
            Array.ofFn (n := 3) fun k =>
              acc.getD k.val 0 - others.getD k.val 0 * (l.map Prod.snd).toArray.getD j 0)
            base := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨by rw [coordOne_3_eq]; rfl, rfl, rfl, fun base hbase => ?_⟩
      simpa using vec3Sub_zero hbase
    | append_singleton l mc ih =>
      intro hl
      have hl' : ∀ x ∈ l, x.1.size = 3 := fun x hx => hl x (List.mem_append_left _ hx)
      have hmc : mc.1.size = 3 := hl mc (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨hp_sz, hr_sz, hp_eq, hsub_eq⟩ := ih hl'
      set st := l.foldl logupRunStep (Cryptix.CertiFRI.Stark.coordOne 3, #[0, 0, 0])
      have hfold : (l ++ [mc]).foldl logupRunStep (Cryptix.CertiFRI.Stark.coordOne 3, #[0, 0, 0]) =
          logupRunStep st mc := by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      refine ⟨cMul3_size st.1 mc.1, rfl, ?_, ?_⟩
      · simp only [logupRunStep, List.map_append, List.map_cons, List.map_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, hp_eq]
      · intro base hbase
        simp only [logupRunStep, List.length_append, List.length_singleton, List.range_succ,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        -- Helper: indexing into `((l ++ [mc]).map f).toArray`
        have hget_fst_lt : ∀ i < l.length,
            ((l ++ [mc]).map Prod.fst).toArray.getD i #[] = (l.map Prod.fst).toArray.getD i #[] := by
          intro i hi
          have hi' : i < (l.map Prod.fst).length := by rw [List.length_map]; exact hi
          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.map_append,
            List.getElem?_append_left hi']
        have hget_fst_eq :
            ((l ++ [mc]).map Prod.fst).toArray.getD l.length #[] = mc.1 := by
          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.map_append,
            List.getElem?_append_right (by simp : (l.map Prod.fst).length ≤ l.length),
            List.length_map, Nat.sub_self, List.map_cons, List.getElem?_cons_zero, Option.getD_some]
        have hget_snd_lt : ∀ i < l.length,
            ((l ++ [mc]).map Prod.snd).toArray.getD i 0 = (l.map Prod.snd).toArray.getD i 0 := by
          intro i hi
          have hi' : i < (l.map Prod.snd).length := by rw [List.length_map]; exact hi
          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.map_append,
            List.getElem?_append_left hi']
        have hget_snd_eq :
            ((l ++ [mc]).map Prod.snd).toArray.getD l.length 0 = mc.2 := by
          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.map_append,
            List.getElem?_append_right (by simp : (l.map Prod.snd).length ≤ l.length),
            List.length_map, Nat.sub_self, List.map_cons, List.getElem?_cons_zero, Option.getD_some]
        -- Last term `j = l.length`: `others = st.1`
        have hlast_others :
            (List.range l.length).foldl
              (fun prod i => if i = l.length then prod else cMul3 prod (((l ++ [mc]).map Prod.fst).toArray.getD i #[]))
              (Cryptix.CertiFRI.Stark.coordOne 3) = st.1 := by
          rw [hp_eq]
          have haux : ∀ (k : Nat) (hk : k ≤ l.length) (init : Array EF),
              (List.range k).foldl
                (fun prod i => if i = l.length then prod else cMul3 prod (((l ++ [mc]).map Prod.fst).toArray.getD i #[]))
                init =
              ((l.take k).map Prod.fst).foldl cMul3 init := by
            intro k
            induction k with
            | zero => intro _ init; simp
            | succ k ihk =>
              intro hk init
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                ihk (by omega)]
              have hne : k ≠ l.length := by omega
              simp only [hne, ↓reduceIte, hget_fst_lt k (by omega)]
              have htake : l.take (k + 1) = l.take k ++ [l[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
              rw [htake, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
                List.foldl_cons, List.foldl_nil]
              congr 1
              simp [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
                List.getElem?_eq_getElem (by omega : k < l.length)]
          simpa using haux l.length (Nat.le_refl _) (Cryptix.CertiFRI.Stark.coordOne 3)
        -- For each `j < l.length`, `others_{n+1}(j) = cMul3 (others_n(j)) mc.1`
        have hothers_lt : ∀ j < l.length,
            (List.range l.length).foldl
              (fun prod i => if i = j then prod else cMul3 prod (((l ++ [mc]).map Prod.fst).toArray.getD i #[]))
              (Cryptix.CertiFRI.Stark.coordOne 3) =
            (List.range l.length).foldl
              (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
              (Cryptix.CertiFRI.Stark.coordOne 3) := by
          intro j _
          have haux : ∀ (k : Nat) (hk : k ≤ l.length) (init : Array EF),
              (List.range k).foldl
                (fun prod i => if i = j then prod else cMul3 prod (((l ++ [mc]).map Prod.fst).toArray.getD i #[]))
                init =
              (List.range k).foldl
                (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                init := by
            intro k
            induction k with
            | zero => intro _ _; simp only [List.range_zero, List.foldl_nil]
            | succ k ihk =>
              intro hk init
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                List.foldl_append, List.foldl_cons, List.foldl_nil, ihk (by omega),
                hget_fst_lt k (by omega)]
          exact haux l.length (Nat.le_refl _) (Cryptix.CertiFRI.Stark.coordOne 3)
        -- Prove that subtracting `(cMul3 others_n(j) mc.1) * c_j` for all `j < l.length`
        -- equals `vec3Sub base (cMul3 st.2 mc.1)`!
        have hsum_mul : ∀ (k : Nat) (hk : k ≤ l.length) (b0 s0 : Array EF),
            b0.size = 3 → s0.size = 3 →
            (List.range k).foldl (fun acc j =>
              let o := (List.range l.length).foldl
                (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                (Cryptix.CertiFRI.Stark.coordOne 3)
              Array.ofFn (n := 3) fun t =>
                acc.getD t.val 0 - (cMul3 o mc.1).getD t.val 0 * (l.map Prod.snd).toArray.getD j 0)
              (vec3Sub b0 (cMul3 s0 mc.1)) =
            vec3Sub b0 (cMul3 ((List.range k).foldl (fun acc j =>
              let o := (List.range l.length).foldl
                (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                (Cryptix.CertiFRI.Stark.coordOne 3)
              vec3Add acc (vec3Scale ((l.map Prod.snd).toArray.getD j 0) o)) s0) mc.1) := by
          intro k
          induction k with
          | zero => intro _ _ _ _ _; simp only [List.range_zero, List.foldl_nil]
          | succ k ihk =>
            intro hk b0 s0 hb0 hs0
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, ihk (by omega) b0 s0 hb0 hs0]
            set sK := (List.range k).foldl (fun acc j =>
              let o := (List.range l.length).foldl
                (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                (Cryptix.CertiFRI.Stark.coordOne 3)
              vec3Add acc (vec3Scale ((l.map Prod.snd).toArray.getD j 0) o)) s0
            have hsK_sz : sK.size = 3 := by
              have hsz_f : ∀ (ks : List Nat) (a : Array EF), a.size = 3 →
                  (ks.foldl (fun acc j =>
                    let o := (List.range l.length).foldl
                      (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                      (Cryptix.CertiFRI.Stark.coordOne 3)
                    vec3Add acc (vec3Scale ((l.map Prod.snd).toArray.getD j 0) o)) a).size = 3 := by
                intro ks
                induction ks with
                | nil => intro a ha; exact ha
                | cons _ rest ihr => intro a _; exact ihr _ rfl
              exact hsz_f (List.range k) s0 hs0
            set oK := (List.range l.length).foldl
              (fun prod i => if i = k then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
              (Cryptix.CertiFRI.Stark.coordOne 3)
            have hoK_sz : oK.size = 3 := by
              have hsz_o : ∀ (is : List Nat) (a : Array EF), a.size = 3 →
                  (is.foldl (fun prod i => if i = k then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[])) a).size = 3 := by
                intro is
                induction is with
                | nil => intro a ha; exact ha
                | cons i rest iho =>
                  intro a ha
                  by_cases hik : i = k
                  · simp only [List.foldl_cons, hik, ↓reduceIte]; exact iho a ha
                  · simp only [List.foldl_cons, hik, ↓reduceIte]; exact iho _ (cMul3_size _ _)
              exact hsz_o (List.range l.length) (Cryptix.CertiFRI.Stark.coordOne 3) (by rw [coordOne_3_eq]; rfl)
            set cj := (l.map Prod.snd).toArray.getD k 0
            rw [cMul3_add_left hsK_sz rfl hmc, cMul3_scale_left cj hoK_sz hmc, ← vec3Sub_vec3Add]
            apply Array.ext
            · simp [vec3Sub]
            · intro t ht1 _
              have ht : t < 3 := by simpa using ht1
              interval_cases t <;>
              · simp only [Array.getElem_ofFn, vec3Sub, vec3Scale,
                  List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
                  getD_triple_0, getD_triple_1, getD_triple_2]
                rw [ef_mul_comm]
        -- Express `st.2` as the sum over `j < l.length` of `vec3Scale c_j o_j` using `hsub_eq` at `base = #[0, 0, 0]`!
        have hst2_eq :
            st.2 = (List.range l.length).foldl (fun acc j =>
              let o := (List.range l.length).foldl
                (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                (Cryptix.CertiFRI.Stark.coordOne 3)
              vec3Add acc (vec3Scale ((l.map Prod.snd).toArray.getD j 0) o)) #[0, 0, 0] := by
          have hsub0 := hsub_eq #[0, 0, 0] rfl
          have hfold_sub : ∀ (k : Nat) (s : Array EF),
              (List.range k).foldl (fun acc j =>
                let o := (List.range l.length).foldl
                  (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                  (Cryptix.CertiFRI.Stark.coordOne 3)
                Array.ofFn (n := 3) fun t =>
                  acc.getD t.val 0 - o.getD t.val 0 * (l.map Prod.snd).toArray.getD j 0)
                (vec3Sub #[0, 0, 0] s) =
              vec3Sub #[0, 0, 0] ((List.range k).foldl (fun acc j =>
                let o := (List.range l.length).foldl
                  (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                  (Cryptix.CertiFRI.Stark.coordOne 3)
                vec3Add acc (vec3Scale ((l.map Prod.snd).toArray.getD j 0) o)) s) := by
            intro k
            induction k with
            | zero => intro _; simp only [List.range_zero, List.foldl_nil]
            | succ k ihk =>
              intro s
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                List.foldl_append, List.foldl_cons, List.foldl_nil, ihk s, ← vec3Sub_vec3Add]
              apply Array.ext
              · simp [vec3Sub]
              · intro t ht1 _
                have ht : t < 3 := by simpa using ht1
                interval_cases t <;>
                · simp only [Array.getElem_ofFn, vec3Sub, vec3Scale,
                    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
                    getD_triple_0, getD_triple_1, getD_triple_2]
                  rw [ef_mul_comm]
          have hfs := hfold_sub l.length #[0, 0, 0]
          rw [vec3Sub_zero (a := #[0, 0, 0]) rfl] at hfs
          have heq := hsub0.trans hfs
          -- From `vec3Sub #[0,0,0] st.2 = vec3Sub #[0,0,0] rhs` deduce `st.2 = rhs`!
          have hrhs_sz : ((List.range l.length).foldl (fun acc j =>
              let o := (List.range l.length).foldl
                (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                (Cryptix.CertiFRI.Stark.coordOne 3)
              vec3Add acc (vec3Scale ((l.map Prod.snd).toArray.getD j 0) o)) #[0, 0, 0]).size = 3 := by
            have hsz_f : ∀ (ks : List Nat) (a : Array EF), a.size = 3 →
                (ks.foldl (fun acc j =>
                  let o := (List.range l.length).foldl
                    (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                    (Cryptix.CertiFRI.Stark.coordOne 3)
                  vec3Add acc (vec3Scale ((l.map Prod.snd).toArray.getD j 0) o)) a).size = 3 := by
              intro ks
              induction ks with
              | nil => intro a ha; exact ha
              | cons _ rest ihr => intro a _; exact ihr _ rfl
            exact hsz_f (List.range l.length) #[0, 0, 0] rfl
          rw [array_eq_triple hr_sz, array_eq_triple hrhs_sz]
          apply Array.ext
          · simp
          · intro t ht1 _
            have ht : t < 3 := by simpa using ht1
            have ht_eq := congrArg (fun arr => arr.getD t 0) heq
            interval_cases t <;>
            · simp only [vec3Sub, getD_triple_0, getD_triple_1, getD_triple_2] at ht_eq
              simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
              apply goldilocksExt3_toModel_injective
              have hm := congrArg GoldilocksExt3.toModel ht_eq
              simp only [GoldilocksExt3.toModel_sub, GoldilocksExt3.toModel_zero, zero_sub,
                neg_inj] at hm
              exact hm
        -- Rewrite the first `l.length` iterations of the outer fold
        have houter_first :
            (List.range l.length).foldl (fun acc j =>
              let others := (List.range l.length).foldl
                (fun prod i => if i = j then prod else cMul3 prod (((l ++ [mc]).map Prod.fst).toArray.getD i #[]))
                (Cryptix.CertiFRI.Stark.coordOne 3)
              let others' := if l.length = j then others else cMul3 others (((l ++ [mc]).map Prod.fst).toArray.getD l.length #[])
              Array.ofFn (n := 3) fun k =>
                acc.getD k.val 0 - others'.getD k.val 0 * ((l ++ [mc]).map Prod.snd).toArray.getD j 0) base =
            vec3Sub base (cMul3 st.2 mc.1) := by
          have hrew : ∀ (k : Nat) (hk : k ≤ l.length),
              (List.range k).foldl (fun acc j =>
                let others := (List.range l.length).foldl
                  (fun prod i => if i = j then prod else cMul3 prod (((l ++ [mc]).map Prod.fst).toArray.getD i #[]))
                  (Cryptix.CertiFRI.Stark.coordOne 3)
                let others' := if l.length = j then others else cMul3 others (((l ++ [mc]).map Prod.fst).toArray.getD l.length #[])
                Array.ofFn (n := 3) fun t =>
                  acc.getD t.val 0 - others'.getD t.val 0 * ((l ++ [mc]).map Prod.snd).toArray.getD j 0) base =
              (List.range k).foldl (fun acc j =>
                let o := (List.range l.length).foldl
                  (fun prod i => if i = j then prod else cMul3 prod ((l.map Prod.fst).toArray.getD i #[]))
                  (Cryptix.CertiFRI.Stark.coordOne 3)
                Array.ofFn (n := 3) fun t =>
                  acc.getD t.val 0 - (cMul3 o mc.1).getD t.val 0 * (l.map Prod.snd).toArray.getD j 0) base := by
            intro k
            induction k with
            | zero => intro _; simp only [List.range_zero, List.foldl_nil]
            | succ k ihk =>
              intro hk
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                List.foldl_append, List.foldl_cons, List.foldl_nil, ihk (by omega)]
              dsimp only
              have hne : l.length ≠ k := by omega
              simp only [hne, ↓reduceIte]
              rw [hothers_lt k (by omega), hget_fst_eq, hget_snd_lt k (by omega)]
          rw [hrew l.length (Nat.le_refl _)]
          have hsm := hsum_mul l.length (Nat.le_refl _) base #[0, 0, 0] hbase rfl
          rw [cMul3_zero_left hmc, vec3Sub_zero hbase, ← hst2_eq] at hsm
          exact hsm
        rw [houter_first, hlast_others, ite_true, hget_snd_eq, ← vec3Sub_vec3Add]
        apply Array.ext
        · simp [vec3Sub]
        · intro t ht1 _
          have ht : t < 3 := by simpa [vec3Sub] using ht1
          interval_cases t <;>
          · simp only [Array.getElem_ofFn, vec3Sub, vec3Scale,
              List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
              getD_triple_0, getD_triple_1, getD_triple_2]
            rw [ef_mul_comm]
  obtain ⟨_, _, hp_eq, hsub_eq⟩ := hinv ls hls
  unfold Cryptix.CertiFRI.Stark.groupConstraint
  have hfa : ((ls.map Prod.fst).toArray).foldl (Cryptix.CertiFRI.Stark.coordMul 3 g3Tbl)
      (Cryptix.CertiFRI.Stark.coordOne 3) = (ls.foldl logupRunStep (Cryptix.CertiFRI.Stark.coordOne 3, #[0, 0, 0])).1 := by
    rw [← Array.foldl_toList, List.toList_toArray]; exact hp_eq.symm
  have hsz : ((ls.map Prod.fst).toArray).size = ls.length := by simp
  rw [hfa, hsz]
  exact hsub_eq (cMul3 _ diff) (cMul3_size _ diff)

private theorem deltaScaled_eq (beta gamma accPrev accNext : EF) (injNorm : F) :
    (Array.ofFn (n := 3) fun j : Fin 3 =>
      ((Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext).getD (9 + j.val) 0 -
        (Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext).getD (6 + j.val) 0) *
        ExtensionOps.embed injNorm) =
    #[(GoldilocksExt3.embed accNext.c0 - GoldilocksExt3.embed accPrev.c0) * GoldilocksExt3.embed injNorm,
      (GoldilocksExt3.embed accNext.c1 - GoldilocksExt3.embed accPrev.c1) * GoldilocksExt3.embed injNorm,
      (GoldilocksExt3.embed accNext.c2 - GoldilocksExt3.embed accPrev.c2) * GoldilocksExt3.embed injNorm] := by
  rw [ofFn3_eq]; rfl

private theorem groupConstraint_empty (table m diff : Array EF) :
    Cryptix.CertiFRI.Stark.groupConstraint 3 table #[] m diff =
      Cryptix.CertiFRI.Stark.coordMul 3 table (Cryptix.CertiFRI.Stark.coordOne 3) diff := by
  unfold Cryptix.CertiFRI.Stark.groupConstraint
  simp

private theorem array_foldl_oodFold_append (alpha init : EF) (a b : Array EF) :
    (a ++ b).foldl (fun folded v => folded * alpha + v) init =
      b.foldl (fun folded v => folded * alpha + v)
        (a.foldl (fun folded v => folded * alpha + v) init) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]

private theorem list_range_split_chunks (lcount k : Nat) (hk : 0 < k) :
    let groups := (lcount + (k - 1)) / k
    List.range lcount =
      (List.range groups).flatMap (fun g => List.range' (g * k) (min k (lcount - g * k))) := by
  dsimp only
  set groups := (lcount + (k - 1)) / k
  have hgk_ge : lcount ≤ groups * k := by
    have hdiv : k * groups + (lcount + (k - 1)) % k = lcount + (k - 1) := Nat.div_add_mod _ k
    have hmod : (lcount + (k - 1)) % k < k := Nat.mod_lt _ hk
    have hm : groups * k = k * groups := Nat.mul_comm groups k
    omega
  have haux : ∀ m : Nat,
      (List.range m).flatMap (fun g => List.range' (g * k) (min k (lcount - g * k))) =
        List.range (min lcount (m * k)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihm]
      by_cases hle : m * k ≤ lcount
      · have hmin1 : min lcount (m * k) = m * k := Nat.min_eq_right hle
        have hmin2 : min lcount ((m + 1) * k) = m * k + min k (lcount - m * k) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hmin1, hmin2, List.range_eq_range', List.range_eq_range',
          ← List.range'_append]
        simp
      · have hmin1 : min lcount (m * k) = lcount := Nat.min_eq_left (by omega)
        have hmin2 : min lcount ((m + 1) * k) = lcount := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.min_eq_left (by omega)
        have hsub0 : lcount - m * k = 0 := by omega
        rw [hmin1, hmin2, hsub0, Nat.min_zero, List.range'_zero, List.append_nil]
  rw [haux groups, Nat.min_eq_left hgk_ge]

private abbrev OodLoopState := EF × Nat × Nat × EF × EF × EF × EF × EF × EF

private def oodLoopStep (c : SysCircuit) (vals s2Cur s2Next : Array EF)
    (b0 b1 b2 g0 g1 g2 inj0 inj1 inj2 alpha : EF) (k : Nat)
    (st : OodLoopState) (j : Nat) : Option OodLoopState :=
  let (curComp, groupIdx, rem, p0, p1, p2, r0, r1, r2) := st
  Option.bind c.lookups[j]? fun lk =>
  Option.bind (logupFingerprint? vals g0 g1 g2 lk.args) fun (f0, f1, f2) =>
  let m0 := f0.add b0; let m1 := f1.add b1; let m2 := f2.add b2
  Option.bind vals[lk.multiplicity]? fun mv =>
  let (rm0, rm1, rm2) := tripleMul r0 r1 r2 m0 m1 m2
  let nr0 := rm0.add (mv.mul p0); let nr1 := rm1.add (mv.mul p1); let nr2 := rm2.add (mv.mul p2)
  let (np0, np1, np2) := tripleMul p0 p1 p2 m0 m1 m2
  if j + 1 == c.lookups.size then
    let g3 := 3 * groupIdx
    Option.bind s2Cur[g3]? fun s0 =>
    Option.bind s2Cur[g3 + 1]? fun s1 =>
    Option.bind s2Cur[g3 + 2]? fun s2 =>
    Option.bind s2Next[0]? fun nt0 =>
    Option.bind s2Next[1]? fun nt1 =>
    Option.bind s2Next[2]? fun nt2 =>
    let t0 := nt0.add inj0; let t1 := nt1.add inj1; let t2 := nt2.add inj2
    let (c0, c1, c2) := tripleMul np0 np1 np2 (t0.sub s0) (t1.sub s1) (t2.sub s2)
    let curComp' := oodFold (oodFold (oodFold curComp alpha (c0.sub nr0)) alpha (c1.sub nr1)) alpha (c2.sub nr2)
    some (curComp', groupIdx, rem, p0, p1, p2, r0, r1, r2)
  else if rem == 1 then
    let g3 := 3 * groupIdx
    Option.bind s2Cur[g3]? fun s0 =>
    Option.bind s2Cur[g3 + 1]? fun s1 =>
    Option.bind s2Cur[g3 + 2]? fun s2 =>
    Option.bind s2Cur[g3 + 3]? fun t0 =>
    Option.bind s2Cur[g3 + 4]? fun t1 =>
    Option.bind s2Cur[g3 + 5]? fun t2 =>
    let (c0, c1, c2) := tripleMul np0 np1 np2 (t0.sub s0) (t1.sub s1) (t2.sub s2)
    let curComp' := oodFold (oodFold (oodFold curComp alpha (c0.sub nr0)) alpha (c1.sub nr1)) alpha (c2.sub nr2)
    some (curComp', groupIdx + 1, k, GoldilocksExt3.one, GoldilocksExt3.zero, GoldilocksExt3.zero,
      GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero)
  else
    some (curComp, groupIdx, rem - 1, np0, np1, np2, nr0, nr1, nr2)

private theorem oodLoop_one_group (c : SysCircuit) (vals s2Cur s2Next : Array EF)
    (beta gamma accPrev accNext isLast alpha : EF) (injNorm : F)
    (_hl : 0 < c.lookups.size) (g : Nat)
    (hg : g < (c.lookups.size + (max 1 c.lookupGroupSize - 1)) / max 1 c.lookupGroupSize)
    (curComp : EF) (stOut : OodLoopState)
    (hstep : (List.range' (g * max 1 c.lookupGroupSize)
        (min (max 1 c.lookupGroupSize) (c.lookups.size - g * max 1 c.lookupGroupSize))).foldlM
      (m := Option)
      (oodLoopStep c vals s2Cur s2Next
        (GoldilocksExt3.embed beta.c0) (GoldilocksExt3.embed beta.c1) (GoldilocksExt3.embed beta.c2)
        (GoldilocksExt3.embed gamma.c0) (GoldilocksExt3.embed gamma.c1) (GoldilocksExt3.embed gamma.c2)
        (isLast.mul (((GoldilocksExt3.embed accNext.c0).sub (GoldilocksExt3.embed accPrev.c0)).mul (GoldilocksExt3.embed injNorm)))
        (isLast.mul (((GoldilocksExt3.embed accNext.c1).sub (GoldilocksExt3.embed accPrev.c1)).mul (GoldilocksExt3.embed injNorm)))
        (isLast.mul (((GoldilocksExt3.embed accNext.c2).sub (GoldilocksExt3.embed accPrev.c2)).mul (GoldilocksExt3.embed injNorm)))
        alpha (max 1 c.lookupGroupSize))
      (curComp, g, max 1 c.lookupGroupSize, GoldilocksExt3.one, GoldilocksExt3.zero,
        GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero) =
      some stOut) :
    let k := max 1 c.lookupGroupSize
    let groups := (c.lookups.size + (k - 1)) / k
    let publics := Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext
    let deltaScaled : Array EF := Array.ofFn (n := 3) fun j =>
      (publics.getD (9 + j.val) 0 - publics.getD (6 + j.val) 0) * ExtensionOps.embed injNorm
    let wrap : Array EF := Array.ofFn (n := 3) fun r =>
      s2Next.getD r.val 0 + isLast * deltaScaled.getD r.val 0
    let chunk := c.toCertiFri.graph.lookups.extract (g * k) ((g + 1) * k)
    let diff : Array EF := Array.ofFn (n := 3) fun r =>
      (if g + 1 < groups then s2Cur.getD ((g + 1) * 3 + r.val) 0 else wrap.getD r.val 0)
        - s2Cur.getD (g * 3 + r.val) 0
    let gc := Cryptix.CertiFRI.Stark.groupConstraint 3 g3Tbl
      (chunk.map (Cryptix.CertiFRI.Stark.lookupMessage 3 g3Tbl
        #[GoldilocksExt3.embed beta.c0, GoldilocksExt3.embed beta.c1, GoldilocksExt3.embed beta.c2]
        #[GoldilocksExt3.embed gamma.c0, GoldilocksExt3.embed gamma.c1, GoldilocksExt3.embed gamma.c2] vals))
      (chunk.map fun lk => vals.getD lk.multiplicity 0) diff
    stOut.1 = gc.foldl (fun folded v => folded * alpha + v) curComp ∧
      (g + 1 < groups →
        stOut = (stOut.1, g + 1, k, GoldilocksExt3.one, GoldilocksExt3.zero, GoldilocksExt3.zero,
          GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero)) := by
  set k := max 1 c.lookupGroupSize
  have hkpos : 0 < k := by omega
  set groups := (c.lookups.size + (k - 1)) / k
  set b0 := GoldilocksExt3.embed beta.c0
  set b1 := GoldilocksExt3.embed beta.c1
  set b2 := GoldilocksExt3.embed beta.c2
  set g0 := GoldilocksExt3.embed gamma.c0
  set g1 := GoldilocksExt3.embed gamma.c1
  set g2 := GoldilocksExt3.embed gamma.c2
  set inormEF := GoldilocksExt3.embed injNorm
  set inj0 := isLast.mul (((GoldilocksExt3.embed accNext.c0).sub (GoldilocksExt3.embed accPrev.c0)).mul inormEF)
  set inj1 := isLast.mul (((GoldilocksExt3.embed accNext.c1).sub (GoldilocksExt3.embed accPrev.c1)).mul inormEF)
  set inj2 := isLast.mul (((GoldilocksExt3.embed accNext.c2).sub (GoldilocksExt3.embed accPrev.c2)).mul inormEF)
  set stepFn := oodLoopStep c vals s2Cur s2Next b0 b1 b2 g0 g1 g2 inj0 inj1 inj2 alpha k
  have hgk_lt : g * k < c.lookups.size := by
    have hdiv : k * groups + (c.lookups.size + (k - 1)) % k = c.lookups.size + (k - 1) :=
      Nat.div_add_mod _ k
    have hmod : (c.lookups.size + (k - 1)) % k < k := Nat.mod_lt _ hkpos
    have hm : groups * k = k * groups := Nat.mul_comm groups k
    have hle : (g + 1) * k ≤ groups * k := Nat.mul_le_mul_right k hg
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  set len := min k (c.lookups.size - g * k)
  have hlen_pos : 0 < len := by omega
  have hlen_le_k : len ≤ k := Nat.min_le_left _ _
  -- Helper: prefix `t ≤ len - 1` takes the `else` branch and matches `logupRunStep`
  let mcOf : Nat → Array EF × EF := fun j =>
    let lk := (c.lookups.getD j default).toCertiFri
    (Cryptix.CertiFRI.Stark.lookupMessage 3 g3Tbl #[b0, b1, b2] #[g0, g1, g2] vals lk,
      vals.getD lk.multiplicity 0)
  have hmc_sz : ∀ j, (mcOf j).1.size = 3 := by
    intro j; simp [mcOf, Cryptix.CertiFRI.Stark.lookupMessage]
  have hprefix_some : ∀ t, t ≤ len → ∃ stMid,
      (List.range' (g * k) t).foldlM (m := Option) stepFn
        (curComp, g, k, GoldilocksExt3.one, GoldilocksExt3.zero, GoldilocksExt3.zero,
          GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero) = some stMid := by
    intro t ht
    have hs := hstep
    rw [range'_split (g * k) len t ht, foldlM_option_append] at hs
    obtain ⟨stMid, hmid, _⟩ := option_bind_eq_some hs
    exact ⟨stMid, hmid⟩
  have hpref : ∀ (t : Nat), t ≤ len - 1 →
      ∃ p0 p1 p2 r0 r1 r2,
        (List.range' (g * k) t).foldlM (m := Option) stepFn
          (curComp, g, k, GoldilocksExt3.one, GoldilocksExt3.zero, GoldilocksExt3.zero,
            GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero) =
          some (curComp, g, k - t, p0, p1, p2, r0, r1, r2) ∧
        (#[p0, p1, p2], #[r0, r1, r2]) =
          ((List.range' (g * k) t).map mcOf).foldl logupRunStep (Cryptix.CertiFRI.Stark.coordOne 3, #[0, 0, 0]) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨GoldilocksExt3.one, GoldilocksExt3.zero, GoldilocksExt3.zero,
        GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero, rfl,
        Prod.ext (by rw [coordOne_3_eq]; rfl) rfl⟩
    | succ t iht =>
      intro ht
      obtain ⟨p0, p1, p2, r0, r1, r2, hfold_t, hrun_t⟩ := iht (by omega)
      obtain ⟨stMid1, hmid1⟩ := hprefix_some (t + 1) (by omega)
      rw [range'_snoc, foldlM_option_append, hfold_t] at hmid1
      have hst : stepFn (curComp, g, k - t, p0, p1, p2, r0, r1, r2) (g * k + t) = some stMid1 := by
        have h2 : [g * k + t].foldlM (m := Option) stepFn
            (curComp, g, k - t, p0, p1, p2, r0, r1, r2) = some stMid1 := hmid1
        rwa [foldlM_option_singleton] at h2
      have hstep_j := hst
      unfold stepFn oodLoopStep at hstep_j
      dsimp only at hstep_j
      cases hlk : c.lookups[g * k + t]? with
      | none => rw [hlk] at hstep_j; simp at hstep_j
      | some lk =>
        rw [hlk, opt_bind_some] at hstep_j; try dsimp only at hstep_j
        cases hfp : logupFingerprint? vals g0 g1 g2 lk.args with
        | none => rw [hfp] at hstep_j; simp at hstep_j
        | some fp =>
          obtain ⟨f0, f1, f2⟩ := fp
          rw [hfp, opt_bind_some] at hstep_j; try dsimp only at hstep_j
          cases hmv : vals[lk.multiplicity]? with
          | none => rw [hmv] at hstep_j; simp at hstep_j
          | some mv =>
            rw [hmv, opt_bind_some] at hstep_j; try dsimp only at hstep_j
            have hne_end : (g * k + t + 1 == c.lookups.size) = false :=
              beq_false_of_ne (by omega)
            have hne_rem : (k - t == 1) = false :=
              beq_false_of_ne (by omega)
            rw [hne_end, hne_rem] at hstep_j
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep_j
            set m0 := f0.add b0; set m1 := f1.add b1; set m2 := f2.add b2
            set rm := tripleMul r0 r1 r2 m0 m1 m2
            set np := tripleMul p0 p1 p2 m0 m1 m2
            set nr0 := rm.1.add (mv.mul p0); set nr1 := rm.2.1.add (mv.mul p1); set nr2 := rm.2.2.add (mv.mul p2)
            refine ⟨np.1, np.2.1, np.2.2, nr0, nr1, nr2, ?_, ?_⟩
            · rw [range'_snoc, foldlM_option_append, hfold_t]
              show [g * k + t].foldlM (m := Option) stepFn (curComp, g, k - t, p0, p1, p2, r0, r1, r2) = _
              rw [foldlM_option_singleton, hst, ← hstep_j, show k - t - 1 = k - (t + 1) by omega]
            · rw [range'_snoc, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
                List.foldl_cons, List.foldl_nil, ← hrun_t]
              have hmc_eq : mcOf (g * k + t) = (#[m0, m1, m2], mv) := by
                have hget : c.lookups.getD (g * k + t) default = lk := array_getD_of_getElem?_some hlk
                have hfp_ref := logupFingerprint?_refines vals beta gamma lk hfp
                have hmv_get : vals.getD lk.multiplicity 0 = mv := array_getD_of_getElem?_some hmv
                simp only [mcOf, hget, Prod.mk.injEq]
                exact ⟨hfp_ref, hmv_get⟩
              rw [hmc_eq]
              show _ = (cMul3 #[p0, p1, p2] #[m0, m1, m2],
                vec3Add (cMul3 #[r0, r1, r2] #[m0, m1, m2]) (vec3Scale mv #[p0, p1, p2]))
              rw [cMul3_eq_tripleMul _ _ rfl rfl, cMul3_eq_tripleMul _ _ rfl rfl]
              rfl
  -- Now run the prefix `len - 1` steps and then the final step `jLast = g * k + (len - 1)`!
  obtain ⟨p0, p1, p2, r0, r1, r2, hfold_pre, hrun_pre⟩ := hpref (len - 1) (Nat.le_refl _)
  have hsplit_all : List.range' (g * k) len = List.range' (g * k) (len - 1) ++ [g * k + (len - 1)] := by
    have hlen_eq : len = (len - 1) + 1 := by omega
    conv_lhs => rw [hlen_eq]
    exact range'_snoc _ _
  rw [hsplit_all, foldlM_option_append, hfold_pre] at hstep
  have hstep_last : stepFn (curComp, g, k - (len - 1), p0, p1, p2, r0, r1, r2)
      (g * k + (len - 1)) = some stOut := by
    have h2 : [g * k + (len - 1)].foldlM (m := Option) stepFn
        (curComp, g, k - (len - 1), p0, p1, p2, r0, r1, r2) = some stOut := hstep
    rwa [foldlM_option_singleton] at h2
  unfold stepFn oodLoopStep at hstep_last
  dsimp only at hstep_last
  cases hlk : c.lookups[g * k + (len - 1)]? with
  | none => rw [hlk] at hstep_last; simp at hstep_last
  | some lk =>
    rw [hlk, opt_bind_some] at hstep_last; try dsimp only at hstep_last
    cases hfp : logupFingerprint? vals g0 g1 g2 lk.args with
    | none => rw [hfp] at hstep_last; simp at hstep_last
    | some fp =>
      obtain ⟨f0, f1, f2⟩ := fp
      rw [hfp, opt_bind_some] at hstep_last; try dsimp only at hstep_last
      cases hmv : vals[lk.multiplicity]? with
      | none => rw [hmv] at hstep_last; simp at hstep_last
      | some mv =>
        rw [hmv, opt_bind_some] at hstep_last; try dsimp only at hstep_last
        set m0 := f0.add b0; set m1 := f1.add b1; set m2 := f2.add b2
        set rm := tripleMul r0 r1 r2 m0 m1 m2
        set np := tripleMul p0 p1 p2 m0 m1 m2
        set nr0 := rm.1.add (mv.mul p0); set nr1 := rm.2.1.add (mv.mul p1); set nr2 := rm.2.2.add (mv.mul p2)
        -- Connect `chunk` to `(List.range' (g * k) len).map mcOf`!
        have hchunk_toList :
            (c.toCertiFri.graph.lookups.extract (g * k) ((g + 1) * k)).toList =
              (List.range' (g * k) len).map fun j => (c.lookups.getD j default).toCertiFri := by
          have hstop : min ((g + 1) * k) c.toCertiFri.graph.lookups.size = g * k + len := by
            simp only [SysCircuit.toCertiFri, Array.size_map, len, Nat.add_mul, Nat.one_mul]
            omega
          apply List.ext_getElem
          · simp [SysCircuit.toCertiFri, Nat.add_mul, len]
          · intro idx h1 h2
            have hidx : idx < len := by simpa using h2
            simp only [Array.getElem_toList, Array.getElem_extract, SysCircuit.toCertiFri,
              Array.getElem_map, List.getElem_map, List.getElem_range', Nat.one_mul]
            have hlt : g * k + idx < c.lookups.size := by omega
            have hget : c.lookups.getD (g * k + idx) default = c.lookups[g * k + idx] := by
              simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
            rw [hget]
        have hfull_run :
            (#[np.1, np.2.1, np.2.2], #[nr0, nr1, nr2]) =
              ((List.range' (g * k) len).map mcOf).foldl logupRunStep (Cryptix.CertiFRI.Stark.coordOne 3, #[0, 0, 0]) := by
          rw [hsplit_all, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
            List.foldl_cons, List.foldl_nil, ← hrun_pre]
          have hmc_eq : mcOf (g * k + (len - 1)) = (#[m0, m1, m2], mv) := by
            have hget : c.lookups.getD (g * k + (len - 1)) default = lk := array_getD_of_getElem?_some hlk
            have hfp_ref := logupFingerprint?_refines vals beta gamma lk hfp
            have hmv_get : vals.getD lk.multiplicity 0 = mv := array_getD_of_getElem?_some hmv
            simp only [mcOf, hget, Prod.mk.injEq]
            exact ⟨hfp_ref, hmv_get⟩
          rw [hmc_eq]
          show _ = (cMul3 #[p0, p1, p2] #[m0, m1, m2],
            vec3Add (cMul3 #[r0, r1, r2] #[m0, m1, m2]) (vec3Scale mv #[p0, p1, p2]))
          rw [cMul3_eq_tripleMul _ _ rfl rfl, cMul3_eq_tripleMul _ _ rfl rfl]
          rfl
        have hgc_eq : ∀ diff : Array EF, diff.size = 3 →
            vec3Sub (cMul3 #[np.1, np.2.1, np.2.2] diff) #[nr0, nr1, nr2] =
              Cryptix.CertiFRI.Stark.groupConstraint 3 g3Tbl
                ((c.toCertiFri.graph.lookups.extract (g * k) ((g + 1) * k)).map
                  (Cryptix.CertiFRI.Stark.lookupMessage 3 g3Tbl #[b0, b1, b2] #[g0, g1, g2] vals))
                ((c.toCertiFri.graph.lookups.extract (g * k) ((g + 1) * k)).map
                  fun lk => vals.getD lk.multiplicity 0) diff := by
          intro diff hdiff
          have hlr := logupRun_eq_groupConstraint ((List.range' (g * k) len).map mcOf)
            (fun mc hmc => by
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmc
              exact hmc_sz j) diff hdiff
          dsimp only at hlr
          rw [← hfull_run] at hlr
          have hmap1 : (((List.range' (g * k) len).map mcOf).map Prod.fst).toArray =
              (c.toCertiFri.graph.lookups.extract (g * k) ((g + 1) * k)).map
                (Cryptix.CertiFRI.Stark.lookupMessage 3 g3Tbl #[b0, b1, b2] #[g0, g1, g2] vals) := by
            apply Array.ext'
            rw [List.toList_toArray, Array.toList_map, hchunk_toList, List.map_map, List.map_map]
            rfl
          have hmap2 : (((List.range' (g * k) len).map mcOf).map Prod.snd).toArray =
              (c.toCertiFri.graph.lookups.extract (g * k) ((g + 1) * k)).map
                fun lk => vals.getD lk.multiplicity 0 := by
            apply Array.ext'
            rw [List.toList_toArray, Array.toList_map, hchunk_toList, List.map_map, List.map_map]
            rfl
          rw [hmap1, hmap2] at hlr
          exact hlr
        -- The `diff` vector of group `g`, as it appears in `logupConstraintValues`.
        have hdiffE : ∀ (gg : Nat), (Array.ofFn (n := 3) fun r : Fin 3 =>
              (if gg + 1 < groups then s2Cur.getD ((gg + 1) * 3 + r.val) 0
               else (Array.ofFn (n := 3) fun r' : Fin 3 =>
                 s2Next.getD r'.val 0 + isLast *
                   (Array.ofFn (n := 3) fun j : Fin 3 =>
                     ((Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext).getD (9 + j.val) 0 -
                      (Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext).getD (6 + j.val) 0) *
                       ExtensionOps.embed injNorm).getD r'.val 0).getD r.val 0) -
                s2Cur.getD (gg * 3 + r.val) 0) =
            #[(if gg + 1 < groups then s2Cur.getD (3 * gg + 3) 0 else s2Next.getD 0 0 + isLast *
                  ((GoldilocksExt3.embed accNext.c0 - GoldilocksExt3.embed accPrev.c0) *
                    GoldilocksExt3.embed injNorm)) - s2Cur.getD (3 * gg) 0,
              (if gg + 1 < groups then s2Cur.getD (3 * gg + 4) 0 else s2Next.getD 1 0 + isLast *
                  ((GoldilocksExt3.embed accNext.c1 - GoldilocksExt3.embed accPrev.c1) *
                    GoldilocksExt3.embed injNorm)) - s2Cur.getD (3 * gg + 1) 0,
              (if gg + 1 < groups then s2Cur.getD (3 * gg + 5) 0 else s2Next.getD 2 0 + isLast *
                  ((GoldilocksExt3.embed accNext.c2 - GoldilocksExt3.embed accPrev.c2) *
                    GoldilocksExt3.embed injNorm)) - s2Cur.getD (3 * gg + 2) 0] := by
          intro gg
          rw [deltaScaled_eq, ofFn3_eq, ofFn3_eq]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, getD_triple_0, getD_triple_1, getD_triple_2,
            show (gg + 1) * 3 + 0 = 3 * gg + 3 by omega, show (gg + 1) * 3 + 1 = 3 * gg + 4 by omega,
            show (gg + 1) * 3 + 2 = 3 * gg + 5 by omega, show gg * 3 + 0 = 3 * gg by omega,
            show gg * 3 + 1 = 3 * gg + 1 by omega, show gg * 3 + 2 = 3 * gg + 2 by omega]
        have hdiv : k * groups + (c.lookups.size + (k - 1)) % k = c.lookups.size + (k - 1) :=
          Nat.div_add_mod _ k
        have hmod : (c.lookups.size + (k - 1)) % k < k := Nat.mod_lt _ hkpos
        have hm : groups * k = k * groups := Nat.mul_comm groups k
        have hsg : (g + 1) * k = g * k + k := Nat.succ_mul g k
        -- Split on whether `g + 1 < groups` (internal group boundary) or `g + 1 = groups` (last group)
        by_cases hlast : g + 1 < groups
        · -- Internal group: `len = k`, `g * k + (k - 1) + 1 < c.lookups.size`, `k - (k - 1) = 1`
          have hgk1_lt : (g + 1) * k < c.lookups.size := by
            have hle : (g + 2) * k ≤ groups * k := Nat.mul_le_mul_right k hlast
            have hsg2 : (g + 2) * k = (g + 1) * k + k := Nat.succ_mul (g + 1) k
            omega
          have hlen_k : len = k := Nat.min_eq_left (by omega)
          have hne_end : (g * k + (len - 1) + 1 == c.lookups.size) = false :=
            beq_false_of_ne (by omega)
          have heq_rem : (k - (len - 1) == 1) = true := beq_iff_eq.mpr (by omega)
          rw [hne_end, heq_rem] at hstep_last
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep_last
          cases hs0 : s2Cur[3 * g]? with | none => rw [hs0] at hstep_last; simp at hstep_last | some s0 =>
          cases hs1 : s2Cur[3 * g + 1]? with | none => rw [hs0, hs1] at hstep_last; simp at hstep_last | some s1 =>
          cases hs2 : s2Cur[3 * g + 2]? with | none => rw [hs0, hs1, hs2] at hstep_last; simp at hstep_last | some s2 =>
          cases ht0 : s2Cur[3 * g + 3]? with | none => rw [hs0, hs1, hs2, ht0] at hstep_last; simp at hstep_last | some t0 =>
          cases ht1 : s2Cur[3 * g + 4]? with | none => rw [hs0, hs1, hs2, ht0, ht1] at hstep_last; simp at hstep_last | some t1 =>
          cases ht2 : s2Cur[3 * g + 5]? with | none => rw [hs0, hs1, hs2, ht0, ht1, ht2] at hstep_last; simp at hstep_last | some t2 =>
          rw [hs0, hs1, hs2, ht0, ht1, ht2] at hstep_last
          simp only [opt_bind_some, Option.some.injEq] at hstep_last
          subst hstep_last
          refine ⟨?_, fun _ => rfl⟩
          dsimp only
          rw [hdiffE g]
          simp only [hlast, ↓reduceIte, array_getD_of_getElem?_some ht0, array_getD_of_getElem?_some ht1,
            array_getD_of_getElem?_some ht2, array_getD_of_getElem?_some hs0,
            array_getD_of_getElem?_some hs1, array_getD_of_getElem?_some hs2]
          rw [← hgc_eq #[t0 - s0, t1 - s1, t2 - s2] rfl]
          rw [cMul3_eq_tripleMul _ _ rfl rfl]
          rfl
        · -- Final group: `g + 1 = groups`, `g * k + (len - 1) + 1 = c.lookups.size`
          have hge_end : c.lookups.size ≤ (g + 1) * k := by
            have hge : groups ≤ g + 1 := by omega
            have hle : groups * k ≤ (g + 1) * k := Nat.mul_le_mul_right k hge
            omega
          have hlen_end : len = c.lookups.size - g * k := Nat.min_eq_right (by omega)
          have heq_end : (g * k + (len - 1) + 1 == c.lookups.size) = true :=
            beq_iff_eq.mpr (by omega)
          rw [heq_end] at hstep_last
          simp only [↓reduceIte] at hstep_last
          cases hs0 : s2Cur[3 * g]? with | none => rw [hs0] at hstep_last; simp at hstep_last | some s0 =>
          cases hs1 : s2Cur[3 * g + 1]? with | none => rw [hs0, hs1] at hstep_last; simp at hstep_last | some s1 =>
          cases hs2 : s2Cur[3 * g + 2]? with | none => rw [hs0, hs1, hs2] at hstep_last; simp at hstep_last | some s2 =>
          cases ht0 : s2Next[0]? with | none => rw [hs0, hs1, hs2, ht0] at hstep_last; simp at hstep_last | some nt0 =>
          cases ht1 : s2Next[1]? with | none => rw [hs0, hs1, hs2, ht0, ht1] at hstep_last; simp at hstep_last | some nt1 =>
          cases ht2 : s2Next[2]? with | none => rw [hs0, hs1, hs2, ht0, ht1, ht2] at hstep_last; simp at hstep_last | some nt2 =>
          rw [hs0, hs1, hs2, ht0, ht1, ht2] at hstep_last
          simp only [opt_bind_some, Option.some.injEq] at hstep_last
          subst hstep_last
          refine ⟨?_, fun habs => absurd habs hlast⟩
          dsimp only
          rw [hdiffE g]
          simp only [hlast, ↓reduceIte, array_getD_of_getElem?_some ht0, array_getD_of_getElem?_some ht1,
            array_getD_of_getElem?_some ht2, array_getD_of_getElem?_some hs0,
            array_getD_of_getElem?_some hs1, array_getD_of_getElem?_some hs2]
          rw [← hgc_eq _ rfl]
          rw [cMul3_eq_tripleMul _ _ rfl rfl]
          rfl

/-- `oodComposition?` refines the α-folded composition of `graph.constraintValues ++ logupConstraintValues`
in `Cryptix.CertiFRI.Stark.circuitOk`. -/
theorem oodComposition?_refines (c : SysCircuit) (vals s2Cur s2Next : Array EF)
    (beta gamma accPrev accNext isLast alpha : EF) (injNorm : F) {comp : EF}
    (h : oodComposition? c vals s2Cur s2Next beta gamma accPrev accNext isLast alpha injNorm = some comp) :
    let publics := Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext
    let deltaScaled : Array EF := Array.ofFn (n := 3) fun j =>
      (publics.getD (9 + j.val) 0 - publics.getD (6 + j.val) 0) * ExtensionOps.embed injNorm
    comp = (c.toCertiFri.graph.constraintValues vals ++
      Cryptix.CertiFRI.Stark.logupConstraintValues F c.toCertiFri.graph.lookups vals s2Cur s2Next
        publics deltaScaled isLast c.toCertiFri.lookupGroupSize).foldl
      (fun folded v => folded * alpha + v) 0 := by
  dsimp only
  set publics := Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext with hpubdef
  set deltaScaled : Array EF := Array.ofFn (n := 3) fun j =>
    (publics.getD (9 + j.val) 0 - publics.getD (6 + j.val) 0) * ExtensionOps.embed injNorm
  let b0 := GoldilocksExt3.embed beta.c0
  let b1 := GoldilocksExt3.embed beta.c1
  let b2 := GoldilocksExt3.embed beta.c2
  let g0 := GoldilocksExt3.embed gamma.c0
  let g1 := GoldilocksExt3.embed gamma.c1
  let g2 := GoldilocksExt3.embed gamma.c2
  let inormEF := GoldilocksExt3.embed injNorm
  let inj0 := isLast.mul (((GoldilocksExt3.embed accNext.c0).sub (GoldilocksExt3.embed accPrev.c0)).mul inormEF)
  let inj1 := isLast.mul (((GoldilocksExt3.embed accNext.c1).sub (GoldilocksExt3.embed accPrev.c1)).mul inormEF)
  let inj2 := isLast.mul (((GoldilocksExt3.embed accNext.c2).sub (GoldilocksExt3.embed accPrev.c2)).mul inormEF)
  have hpub : publics = #[b0, b1, b2, g0, g1, g2,
      GoldilocksExt3.embed accPrev.c0, GoldilocksExt3.embed accPrev.c1, GoldilocksExt3.embed accPrev.c2,
      GoldilocksExt3.embed accNext.c0, GoldilocksExt3.embed accNext.c1, GoldilocksExt3.embed accNext.c2] := by rw [hpubdef]; rfl
  have hpub_beta : publics.extract 0 3 = #[b0, b1, b2] := by rw [hpub]; rfl
  have hpub_gamma : publics.extract 3 (2 * 3) = #[g0, g1, g2] := by rw [hpub]; rfl
  have hinj0 : isLast * deltaScaled.getD 0 0 = inj0 := rfl
  have hinj1 : isLast * deltaScaled.getD 1 0 = inj1 := rfl
  have hinj2 : isLast * deltaScaled.getD 2 0 = inj2 := rfl
  -- Part 1: user constraints loop
  unfold oodComposition? at h
  dsimp only at h
  cases hzloop : forIn (m := Option) c.zeros GoldilocksExt3.zero (fun z __s => do
      let v ← vals[z]?
      pure (.yield (oodFold __s alpha v))) with
  | none =>
    rw [hzloop] at h
    change none = some comp at h
    cases h
  | some comp0 =>
    rw [hzloop] at h
    have hcomp0 : comp0 = (c.toCertiFri.graph.constraintValues vals).foldl
        (fun folded v => folded * alpha + v) 0 := by
      unfold Cryptix.CertiFRI.Stark.Graph.constraintValues SysCircuit.toCertiFri
      dsimp only
      rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
      rw [← Array.forIn_toList] at hzloop
      have hz' : c.zeros.toList.foldlM (m := Option) (fun acc z =>
          Option.bind vals[z]? fun v => some (oodFold acc alpha v)) GoldilocksExt3.zero = some comp0 := by
        rw [← forIn_list_yield_eq_foldlM]
        convert hzloop using 2
        funext z acc
        dsimp only [bind, pure, Option.bind]
        cases vals[z]? <;> rfl
      have hgo : ∀ (l : List Nat) (init : EF),
          l.foldlM (m := Option) (fun acc z => Option.bind vals[z]? fun v => some (oodFold acc alpha v)) init =
            some comp0 →
          comp0 = l.foldl (fun folded z => folded * alpha + vals.getD z 0) init := by
        intro l
        induction l with
        | nil =>
          intro init h'; simp only [List.foldlM_nil, pure, Option.some.injEq] at h'; exact h'.symm
        | cons z rest ih =>
          intro init h'
          rw [List.foldlM_cons] at h'
          cases hv : vals[z]? with
          | none => rw [hv] at h'; change none = some comp0 at h'; cases h'
          | some v =>
            rw [hv] at h'
            change rest.foldlM (m := Option) _ (oodFold init alpha v) = some comp0 at h'
            rw [List.foldl_cons, array_getD_of_getElem?_some hv]
            exact ih (oodFold init alpha v) h'
      exact hgo c.zeros.toList GoldilocksExt3.zero hz'
    rw [array_foldl_oodFold_append, ← hcomp0]
    -- Part 2: LogUp constraints
    unfold Cryptix.CertiFRI.Stark.logupConstraintValues
    simp only [ExtensionOps.degree, hpub_beta, hpub_gamma]
    by_cases hl0 : c.lookups.size = 0
    · -- Zero lookups branch
      have hl0b : (c.lookups.size == 0) = true := beq_iff_eq.mpr hl0
      simp only [hl0b, ↓reduceIte, bind, Option.bind] at h
      cases hs0 : s2Cur[0]? with | none => simp [hs0] at h | some s0 =>
      cases hs1 : s2Cur[1]? with | none => simp [hs0, hs1] at h | some s1 =>
      cases hs2 : s2Cur[2]? with | none => simp [hs0, hs1, hs2] at h | some s2 =>
      cases ht0 : s2Next[0]? with | none => simp [hs0, hs1, hs2, ht0] at h | some t0 =>
      cases ht1 : s2Next[1]? with | none => simp [hs0, hs1, hs2, ht0, ht1] at h | some t1 =>
      cases ht2 : s2Next[2]? with | none => simp [hs0, hs1, hs2, ht0, ht1, ht2] at h | some t2 =>
      simp only [hs0, hs1, hs2, ht0, ht1, ht2, pure, Option.some.injEq] at h
      have hgroups : Cryptix.CertiFRI.Stark.lookupGroups c.toCertiFri.graph.lookups.size
          c.toCertiFri.lookupGroupSize = 1 := by
        unfold Cryptix.CertiFRI.Stark.lookupGroups SysCircuit.toCertiFri
        simp only [Array.size_map, hl0, Nat.zero_add]
        have hkpos : 1 ≤ max (max 1 c.lookupGroupSize) 1 := by omega
        rw [Nat.div_eq_of_lt (by omega)]
        rfl
      rw [hgroups]
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, Array.empty_append]
      have hchunk : ∀ a b, c.toCertiFri.graph.lookups.extract a b = #[] := by
        intro a b
        apply Array.ext
        · simp [SysCircuit.toCertiFri, hl0]
        · intro i hi _; simp [SysCircuit.toCertiFri, hl0] at hi
      rw [hchunk]
      simp only [Array.map_empty, groupConstraint_empty]
      have hdiff_eq : (Array.ofFn (n := 3) fun k : Fin 3 =>
          (if 0 + 1 < 1 then s2Cur.getD ((0 + 1) * 3 + k.val) 0
           else (Array.ofFn (n := 3) fun k : Fin 3 =>
             s2Next.getD k.val 0 + isLast * deltaScaled.getD k.val 0).getD k.val 0) -
            s2Cur.getD (0 * 3 + k.val) 0) =
          #[(t0.sub s0).add inj0, (t1.sub s1).add inj1, (t2.sub s2).add inj2] := by
        rw [ofFn3_eq, ofFn3_eq]
        simp only [show ¬(0 + 1 < 1) by omega, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
          getD_triple_0, getD_triple_1, getD_triple_2, Nat.zero_mul, Nat.zero_add,
          array_getD_of_getElem?_some ht0, array_getD_of_getElem?_some ht1,
          array_getD_of_getElem?_some ht2, array_getD_of_getElem?_some hs0,
          array_getD_of_getElem?_some hs1, array_getD_of_getElem?_some hs2, hinj0, hinj1, hinj2]
        refine triple_ext ?_ ?_ ?_ <;>
        · apply goldilocksExt3_toModel_injective
          simp only [GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_sub, toModel_add', toModel_sub']
          ring
      rw [hdiff_eq, show Cryptix.CertiFRI.Stark.coordMul 3 (Cryptix.CertiFRI.Stark.basisTable Goldilocks)
          (Cryptix.CertiFRI.Stark.coordOne 3) #[(t0.sub s0).add inj0, (t1.sub s1).add inj1, (t2.sub s2).add inj2] =
          #[(t0.sub s0).add inj0, (t1.sub s1).add inj1, (t2.sub s2).add inj2] from cMul3_one_left rfl]
      rw [← h]
      rfl
    · -- Nonzero lookups branch (`lcount > 0`)
      have hlpos : 0 < c.lookups.size := Nat.pos_of_ne_zero hl0
      have hl0b : (c.lookups.size == 0) = false := beq_false_of_ne hl0
      simp only [hl0b, Bool.false_eq_true, ↓reduceIte] at h
      set k := max 1 c.lookupGroupSize with hk
      have hkpos : 0 < k := by omega
      have hksym : max c.toCertiFri.lookupGroupSize 1 = k := by
        unfold SysCircuit.toCertiFri; dsimp only; omega
      have hgroups : Cryptix.CertiFRI.Stark.lookupGroups c.toCertiFri.graph.lookups.size
          c.toCertiFri.lookupGroupSize = (c.lookups.size + (k - 1)) / k := by
        unfold Cryptix.CertiFRI.Stark.lookupGroups SysCircuit.toCertiFri
        simp only [Array.size_map]
        rw [← hk, show max k 1 = k by omega]
        have hge1 : 1 ≤ (c.lookups.size + (k - 1)) / k := by
          rw [Nat.le_div_iff_mul_le hkpos]; omega
        exact Nat.max_eq_left hge1
      rw [hksym, hgroups]
      set groups := (c.lookups.size + (k - 1)) / k
      set stepFn := oodLoopStep c vals s2Cur s2Next b0 b1 b2 g0 g1 g2 inj0 inj1 inj2 alpha k
      set initSt : OodLoopState :=
        (comp0, 0, k, GoldilocksExt3.one, GoldilocksExt3.zero, GoldilocksExt3.zero,
          GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero)
      -- Match the `do`-desugared `for j in [0:c.lookups.size]` loop in `h` to `foldlM stepFn`
      have hloop : ∃ stF : OodLoopState,
          (List.range c.lookups.size).foldlM (m := Option) stepFn initSt = some stF ∧
          stF.1 = comp := by
        change (forIn [:c.lookups.size] initSt _ >>= fun s => pure s.1) = some comp at h
        obtain ⟨stF, hfor, hfin⟩ := option_bind_eq_some h
        rw [forIn_range_eq_list_range, forIn_option_eq_foldlM_of _ _ _ stepFn ?hbs] at hfor
        · refine ⟨stF, hfor, ?_⟩
          simpa using hfin
        case hbs =>
          intro j st
          obtain ⟨cc, gi, rem, p0, p1, p2, r0, r1, r2⟩ := st
          simp only [stepFn, oodLoopStep, b0, b1, b2, g0, g1, g2, inj0, inj1, inj2, inormEF]
          cases c.lookups[j]? with
          | none => rfl
          | some lk =>
            simp only [opt_bind_some, opt_bind_some']
            cases logupFingerprint? vals (GoldilocksExt3.embed gamma.c0) (GoldilocksExt3.embed gamma.c1)
                (GoldilocksExt3.embed gamma.c2) lk.args with
            | none => rfl
            | some fp =>
              obtain ⟨f0, f1, f2⟩ := fp
              simp only [opt_bind_some, opt_bind_some']
              cases vals[lk.multiplicity]? with
              | none => rfl
              | some mv =>
                simp only [opt_bind_some, opt_bind_some']
                by_cases hc1 : (j + 1 == c.lookups.size) = true
                · simp only [hc1, ↓reduceIte]
                  cases s2Cur[3 * gi]? <;> cases s2Cur[3 * gi + 1]? <;> cases s2Cur[3 * gi + 2]? <;>
                    cases s2Next[0]? <;> cases s2Next[1]? <;> cases s2Next[2]? <;> rfl
                · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
                  by_cases hc2 : (rem == 1) = true
                  · simp only [hc2, ↓reduceIte]
                    cases s2Cur[3 * gi]? <;> cases s2Cur[3 * gi + 1]? <;> cases s2Cur[3 * gi + 2]? <;>
                      cases s2Cur[3 * gi + 3]? <;> cases s2Cur[3 * gi + 4]? <;>
                      cases s2Cur[3 * gi + 5]? <;> rfl
                  · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
                    rfl
      obtain ⟨stF, hfold_all, hcomp_eq⟩ := hloop
      rw [list_range_split_chunks c.lookups.size k hkpos] at hfold_all
      -- Induct over `m ≤ groups` chunks!
      have hind : ∀ (m : Nat), m ≤ groups →
          ∀ stM : OodLoopState,
            ((List.range m).flatMap fun g => List.range' (g * k) (min k (c.lookups.size - g * k))).foldlM
              (m := Option) stepFn initSt = some stM →
            stM.1 = ((List.range m).foldl (fun out g =>
              let chunk := c.toCertiFri.graph.lookups.extract (g * k) ((g + 1) * k)
              let diff : Array EF := Array.ofFn (n := 3) fun r =>
                (if g + 1 < groups then s2Cur.getD ((g + 1) * 3 + r.val) 0
                 else (Array.ofFn (n := 3) fun r' =>
                   s2Next.getD r'.val 0 + isLast * deltaScaled.getD r'.val 0).getD r.val 0) -
                  s2Cur.getD (g * 3 + r.val) 0
              out ++ Cryptix.CertiFRI.Stark.groupConstraint 3 g3Tbl
                (chunk.map (Cryptix.CertiFRI.Stark.lookupMessage 3 g3Tbl #[b0, b1, b2] #[g0, g1, g2] vals))
                (chunk.map fun lk => vals.getD lk.multiplicity 0) diff) #[]).foldl
              (fun folded v => folded * alpha + v) comp0 ∧
            (m < groups →
              stM = (stM.1, m, k, GoldilocksExt3.one, GoldilocksExt3.zero, GoldilocksExt3.zero,
                GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero)) := by
        intro m
        induction m with
        | zero =>
          intro _ stM hM
          simp only [List.range_zero, List.flatMap_nil, List.foldlM_nil, pure,
            Option.some.injEq] at hM
          subst hM
          exact ⟨rfl, fun _ => rfl⟩
        | succ m ihm =>
          intro hm stM hM
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldlM_append] at hM
          cases hpre : ((List.range m).flatMap fun g =>
              List.range' (g * k) (min k (c.lookups.size - g * k))).foldlM (m := Option) stepFn initSt with
          | none => rw [hpre] at hM; change none = some stM at hM; cases hM
          | some stPrev =>
            rw [hpre] at hM
            dsimp only [bind, Option.bind] at hM
            obtain ⟨hprev_comp, hprev_reset⟩ := ihm (by omega) stPrev hpre
            have hm_lt : m < groups := by omega
            have hst_prev := hprev_reset hm_lt
            rw [hst_prev] at hM
            obtain ⟨hgrp_comp, hgrp_reset⟩ :=
              oodLoop_one_group c vals s2Cur s2Next beta gamma accPrev accNext isLast alpha injNorm
                hlpos m hm_lt stPrev.1 stM hM
            refine ⟨?_, hgrp_reset⟩
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              array_foldl_oodFold_append, ← hprev_comp]
            exact hgrp_comp
      obtain ⟨hfinal, _⟩ := hind groups (Nat.le_refl _) stF hfold_all
      rw [← hcomp_eq, hfinal]

/-- `recombineQuotient?` refines `Cryptix.CertiFRI.Stark.quotientValue`. -/
theorem recombineQuotient?_refines (rawRow : Array EF) (expectedSlices : Nat) (zetaPowN : EF)
    {quot : EF} (h : recombineQuotient? rawRow expectedSlices zetaPowN = some quot) :
    quot = Cryptix.CertiFRI.Stark.quotientValue (F := F) expectedSlices zetaPowN rawRow := by
  unfold recombineQuotient? at h
  by_cases hsz : (rawRow.size != 3 * expectedSlices) = true
  · simp [hsz] at h
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
    rw [forIn_range_eq_list_range] at h
    let unitX : EF := ⟨Goldilocks.zero, Goldilocks.one, Goldilocks.zero⟩
    let unitX2 : EF := ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.one⟩
    let step : (EF × EF) → Nat → Option (EF × EF) := fun (acc, pow) r =>
      Option.bind rawRow[3 * r]? fun c0 =>
      Option.bind rawRow[3 * r + 1]? fun c1 =>
      Option.bind rawRow[3 * r + 2]? fun c2 =>
      let slice := (c0.add (c1.mul unitX)).add (c2.mul unitX2)
      some (acc.add (pow.mul slice), pow.mul zetaPowN)
    have hfor_eq : forIn (m := Option) (List.range expectedSlices) (GoldilocksExt3.zero, GoldilocksExt3.one)
        (fun r st => Option.bind (step st r) fun st' => some (.yield st')) =
        forIn (m := Option) (List.range expectedSlices) (GoldilocksExt3.zero, GoldilocksExt3.one)
          (fun r st =>
            Option.bind rawRow[3 * r]? fun c0 =>
            Option.bind rawRow[3 * r + 1]? fun c1 =>
            Option.bind rawRow[3 * r + 2]? fun c2 =>
            let slice := (c0.add (c1.mul unitX)).add (c2.mul unitX2)
            some (.yield (st.1.add (st.2.mul slice), st.2.mul zetaPowN))) := by
      congr 1; funext r st
      dsimp only [step]
      cases rawRow[3 * r]? <;> try rfl
      dsimp only [Option.bind]; cases rawRow[3 * r + 1]? <;> try rfl
      dsimp only [Option.bind]; cases rawRow[3 * r + 2]? <;> rfl
    have hmap : Option.bind ((List.range expectedSlices).foldlM (m := Option) step
        (GoldilocksExt3.zero, GoldilocksExt3.one)) (fun st => some st.1) = some quot := by
      rw [← forIn_list_yield_eq_foldlM, hfor_eq]; exact h
    cases hf : (List.range expectedSlices).foldlM (m := Option) step
        (GoldilocksExt3.zero, GoldilocksExt3.one) with
    | none => rw [hf] at hmap; cases hmap
    | some stF =>
      rw [hf] at hmap
      simp only [Option.bind_some, Option.some.injEq] at hmap
      have hslice_eq : ∀ (r : Nat) (c0 c1 c2 : EF),
          rawRow[3 * r]? = some c0 → rawRow[3 * r + 1]? = some c1 → rawRow[3 * r + 2]? = some c2 →
          Cryptix.CertiFRI.Stark.fromExtBasis F (rawRow.extract (r * 3) ((r + 1) * 3)) =
            (c0.add (c1.mul unitX)).add (c2.mul unitX2) := by
        intro r c0 c1 c2 h0 h1 h2
        have hlt2 : 3 * r + 2 < rawRow.size := by
          cases hdec : decide (3 * r + 2 < rawRow.size)
          · have hge : rawRow.size ≤ 3 * r + 2 := by simpa using hdec
            rw [Array.getElem?_eq_none hge] at h2; cases h2
          · exact of_decide_eq_true hdec
        have hex_sz : (rawRow.extract (r * 3) ((r + 1) * 3)).size = 3 := by
          rw [Array.size_extract]; omega
        have he0 : (rawRow.extract (r * 3) ((r + 1) * 3)).getD 0 0 = c0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
          have hmul : r * 3 = 3 * r := by omega
          have hlt0 : 0 < min ((r + 1) * 3) rawRow.size - 3 * r := by omega
          simp only [hmul, hlt0, ↓reduceIte, Nat.add_zero, h0, Option.getD_some]
        have he1 : (rawRow.extract (r * 3) ((r + 1) * 3)).getD 1 0 = c1 := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
          have hmul : r * 3 = 3 * r := by omega
          have hlt1 : 1 < min ((r + 1) * 3) rawRow.size - 3 * r := by omega
          simp only [hmul, hlt1, ↓reduceIte, h1, Option.getD_some]
        have he2 : (rawRow.extract (r * 3) ((r + 1) * 3)).getD 2 0 = c2 := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
          have hmul : r * 3 = 3 * r := by omega
          have hlt2' : 2 < min ((r + 1) * 3) rawRow.size - 3 * r := by omega
          simp only [hmul, hlt2', ↓reduceIte, h2, Option.getD_some]
        unfold Cryptix.CertiFRI.Stark.fromExtBasis
        rw [hex_sz]
        simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
          he0, he1, he2, goldilocksExt3_basisElem_0, goldilocksExt3_basisElem_1, goldilocksExt3_basisElem_2]
        apply goldilocksExt3_toModel_injective
        simp only [GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_mul, GoldilocksExt3.toModel_zero,
          toModel_add', toModel_mul']
        have h1m : GoldilocksExt3.toModel ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero⟩ = 1 :=
          GoldilocksExt3.toModel_one
        rw [h1m]
        ring
      have hgo : ∀ (l : List Nat) (init res : EF × EF),
          l.foldlM (m := Option) step init = some res →
          res = l.foldl (fun (acc : EF × EF) i =>
            (acc.1 + acc.2 * Cryptix.CertiFRI.Stark.fromExtBasis F (rawRow.extract (i * 3) ((i + 1) * 3)),
              acc.2 * zetaPowN)) init := by
        intro l
        induction l with
        | nil =>
          intro init res hr
          simp only [List.foldlM_nil, pure, Option.some.injEq] at hr
          exact hr.symm
        | cons r rest ih =>
          intro init res hr
          rw [List.foldlM_cons] at hr
          dsimp only [step] at hr
          cases h0 : rawRow[3 * r]? with | none => rw [h0] at hr; change none = some res at hr; cases hr | some c0 =>
          rw [h0] at hr; dsimp only [Option.bind] at hr
          cases h1 : rawRow[3 * r + 1]? with | none => rw [h1] at hr; change none = some res at hr; cases hr | some c1 =>
          rw [h1] at hr; dsimp only [Option.bind] at hr
          cases h2 : rawRow[3 * r + 2]? with | none => rw [h2] at hr; change none = some res at hr; cases hr | some c2 =>
          rw [h2] at hr; dsimp only [Option.bind] at hr
          rw [List.foldl_cons, hslice_eq r c0 c1 c2 h0 h1 h2]
          exact ih _ res hr
      rw [← hmap, hgo (List.range expectedSlices) (GoldilocksExt3.zero, GoldilocksExt3.one) stF hf]
      rfl

private theorem circuitOk_eval_abstract {F EF : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF]
    (c : Cryptix.CertiFRI.Stark.Circuit F) (logDeg : Nat)
    (beta gamma accPrev accNext alpha zeta : EF)
    (prepArr mainArr s2Arr : Array (Array EF)) (quotRow : Array EF)
    (prepCur prepNext mainCur mainNext s2Cur s2Next vals : Array EF)
    (isFirst isLast isTrans invVan comp quot : EF)
    (hprep0 : prepArr.getD 0 #[] = prepCur) (hprep1 : prepArr.getD 1 #[] = prepNext)
    (hm0 : mainArr.getD 0 #[] = mainCur) (hm1 : mainArr.getD 1 #[] = mainNext)
    (hs0 : s2Arr.getD 0 #[] = s2Cur) (hs1 : s2Arr.getD 1 #[] = s2Next)
    (hsf : (Cryptix.CertiFRI.Stark.selectorsAt (F := F) logDeg zeta).isFirstRow = isFirst)
    (hsl : (Cryptix.CertiFRI.Stark.selectorsAt (F := F) logDeg zeta).isLastRow = isLast)
    (hst : (Cryptix.CertiFRI.Stark.selectorsAt (F := F) logDeg zeta).isTransition = isTrans)
    (hsi : (Cryptix.CertiFRI.Stark.selectorsAt (F := F) logDeg zeta).invVanishing = invVan)
    (hsw : c.graph.sweep
      { preprocessed := prepCur, preprocessedNext := prepNext,
        main := mainCur, mainNext := mainNext, stage2 := s2Cur, stage2Next := s2Next,
        publics := Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext,
        isFirstRow := isFirst, isLastRow := isLast, isTransition := isTrans } = vals)
    (hcomp :
      (c.graph.constraintValues vals ++
        Cryptix.CertiFRI.Stark.logupConstraintValues F c.graph.lookups vals s2Cur s2Next
          (Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext)
          (Array.ofFn (n := ExtensionOps.degree (F := F) (EF := EF)) fun j =>
            ((Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext).getD
                (3 * ExtensionOps.degree (F := F) (EF := EF) + j.val) 0 -
              (Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext).getD
                (2 * ExtensionOps.degree (F := F) (EF := EF) + j.val) 0) *
              ExtensionOps.embed
                (Cryptix.CertiFRI.fieldOfNat (2 ^ logDeg) * TwoAdicOps.twoAdicGenerator (F := F) logDeg)⁻¹)
          isLast c.lookupGroupSize).foldl
        (fun folded v => folded * alpha + v) 0 = comp)
    (hq : Cryptix.CertiFRI.Stark.quotientValue (F := F) c.quotientDegree
      (Cryptix.CertiFRI.fieldPowTwo zeta logDeg) quotRow = quot) :
    Cryptix.CertiFRI.Stark.circuitOk c logDeg beta gamma accPrev accNext alpha zeta
      prepArr mainArr s2Arr quotRow = (comp * invVan == quot) := by
  unfold Cryptix.CertiFRI.Stark.circuitOk
  rw [hprep0, hprep1, hm0, hm1, hs0, hs1]
  dsimp only
  rw [hsf, hsl, hst, hsw, hcomp, hsi, hq]

private theorem checkCircuitOod_true_inv (c : SysCircuit) (logDeg : Nat)
    (prepCur prepNext mainCur mainNext s2Cur s2Next quotRow : Array EF)
    (beta gamma accPrev accNext alpha zeta : EF)
    (h : checkCircuitOod c logDeg prepCur prepNext mainCur mainNext s2Cur s2Next quotRow
      beta gamma accPrev accNext alpha zeta = true) :
    ∃ (isFirst isLast isTrans invVan : EF) (vals : Array EF) (comp quot : EF),
      traceSelectors? zeta logDeg = some (isFirst, isLast, isTrans, invVan) ∧
      sweepGraph? c.nodes prepCur prepNext mainCur mainNext s2Cur s2Next
        #[GoldilocksExt3.embed beta.c0, GoldilocksExt3.embed beta.c1, GoldilocksExt3.embed beta.c2,
          GoldilocksExt3.embed gamma.c0, GoldilocksExt3.embed gamma.c1, GoldilocksExt3.embed gamma.c2,
          GoldilocksExt3.embed accPrev.c0, GoldilocksExt3.embed accPrev.c1, GoldilocksExt3.embed accPrev.c2,
          GoldilocksExt3.embed accNext.c0, GoldilocksExt3.embed accNext.c1, GoldilocksExt3.embed accNext.c2]
        isFirst isLast isTrans = some vals ∧
      oodComposition? c vals s2Cur s2Next beta gamma accPrev accNext isLast alpha
        ((Goldilocks.ofNat (1 <<< logDeg)).mul (TwoAdicOps.twoAdicGenerator logDeg)).inv = some comp ∧
      recombineQuotient? quotRow c.quotientDegree (efPow2 zeta logDeg) = some quot ∧
      (comp.mul invVan == quot) = true := by
  have h_abs : ∀ {p : Prop} [Decidable p] {b : Bool}, (if p then false else b) = true → b = true := by
    intro p _ b hh
    by_cases hp : p
    · rw [ite_eq_left hp] at hh; exact absurd hh Bool.false_ne_true
    · rw [ite_eq_right hp] at hh; exact hh
  have h_opt_all : ∀ (P : EF → EF → EF → Bool) (F_s : Option (EF × EF × EF × EF))
      (F_w : EF → EF → EF → Option (Array EF))
      (F_o : Array EF → EF → Option EF)
      (F_q : Option EF),
      (match F_s with
        | none => false
        | some (isFirst, isLast, isTrans, invVan) =>
          match F_w isFirst isLast isTrans with
          | none => false
          | some vals =>
            match F_o vals isLast with
            | none => false
            | some comp =>
              match F_q with
              | none => false
              | some quot => P comp invVan quot) = true →
      ∃ isFirst isLast isTrans invVan vals comp quot,
        F_s = some (isFirst, isLast, isTrans, invVan) ∧
        F_w isFirst isLast isTrans = some vals ∧
        F_o vals isLast = some comp ∧
        F_q = some quot ∧
        P comp invVan quot = true := by
    intro P F_s F_w F_o F_q hh
    cases F_s with
    | none => exact absurd hh Bool.false_ne_true
    | some s =>
      rcases s with ⟨isFirst, isLast, isTrans, invVan⟩
      cases h1 : F_w isFirst isLast isTrans with
      | none => simp only [h1] at hh; exact absurd hh Bool.false_ne_true
      | some vals =>
        simp only [h1] at hh
        cases h2 : F_o vals isLast with
        | none => simp only [h2] at hh; exact absurd hh Bool.false_ne_true
        | some comp =>
          simp only [h2] at hh
          cases F_q with
          | none => exact absurd hh Bool.false_ne_true
          | some quot =>
            exact ⟨isFirst, isLast, isTrans, invVan, vals, comp, quot, rfl, h1, h2, rfl, hh⟩
  unfold checkCircuitOod at h
  exact h_opt_all (fun a b d => a.mul b == d) _ _ _ _ (h_abs (h_abs (h_abs (h_abs (h_abs h)))))

/-- **`checkCircuitOod` refines `Cryptix.CertiFRI.Stark.circuitOk`** (and certifies `ζ^(2^logDeg) ≠ 1`). -/
theorem checkCircuitOod_refines_circuitOk (c : SysCircuit) (logDeg : Nat)
    (prepCur prepNext mainCur mainNext s2Cur s2Next quotRow : Array EF)
    (beta gamma accPrev accNext alpha zeta : EF)
    (prepArr : Array (Array EF))
    (hprep0 : prepArr.getD 0 #[] = prepCur) (hprep1 : prepArr.getD 1 #[] = prepNext)
    (mainArr s2Arr : Array (Array EF))
    (hm0 : mainArr.getD 0 #[] = mainCur) (hm1 : mainArr.getD 1 #[] = mainNext)
    (hs0 : s2Arr.getD 0 #[] = s2Cur) (hs1 : s2Arr.getD 1 #[] = s2Next)
    (h : checkCircuitOod c logDeg prepCur prepNext mainCur mainNext s2Cur s2Next quotRow
      beta gamma accPrev accNext alpha zeta = true) :
    !(Cryptix.CertiFRI.fieldPowTwo zeta logDeg == 1) = true ∧
      Cryptix.CertiFRI.Stark.circuitOk c.toCertiFri logDeg beta gamma accPrev accNext alpha zeta
        prepArr mainArr s2Arr quotRow = true := by
  have h_inv := checkCircuitOod_true_inv c logDeg prepCur prepNext mainCur mainNext s2Cur s2Next quotRow beta gamma accPrev accNext alpha zeta h
  obtain ⟨isFirst, isLast, isTrans, invVan, vals, comp, quot, hsel, hsw, hood, hq, heq⟩ := h_inv
  obtain ⟨_, hne1, hsf, hsl, hst, hsi⟩ := traceSelectors?_refines hsel
  have hsw_ref := sweepGraph?_refines c.nodes prepCur prepNext mainCur mainNext s2Cur s2Next
    (Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext) isFirst isLast isTrans hsw
  have hpow : (1 <<< logDeg : Nat) = 2 ^ logDeg := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hinj_eq :
      ((Cryptix.CertiFRI.fieldOfNat (2 ^ logDeg) : F) * TwoAdicOps.twoAdicGenerator (F := F) logDeg)⁻¹ =
      ((Goldilocks.ofNat (1 <<< logDeg)).mul (TwoAdicOps.twoAdicGenerator (F := F) logDeg)).inv := by
    rw [hpow, goldilocks_fieldOfNat_eq_ofNat]; rfl
  have hood_ref := oodComposition?_refines c vals s2Cur s2Next beta gamma accPrev accNext
    isLast alpha _ hood
  have hq_ref := recombineQuotient?_refines quotRow c.quotientDegree (efPow2 zeta logDeg) hq
  dsimp only at hsw_ref hood_ref
  have hsw_arg : c.toCertiFri.graph.sweep
      { preprocessed := prepCur, preprocessedNext := prepNext,
        main := mainCur, mainNext := mainNext, stage2 := s2Cur, stage2Next := s2Next,
        publics := Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext,
        isFirstRow := isFirst, isLastRow := isLast, isTransition := isTrans } = vals := by
    unfold Cryptix.CertiFRI.Stark.Graph.sweep SysCircuit.toCertiFri
    dsimp only
    exact hsw_ref.symm
  have hcomp_arg :
      (c.toCertiFri.graph.constraintValues vals ++
        Cryptix.CertiFRI.Stark.logupConstraintValues F c.toCertiFri.graph.lookups vals s2Cur s2Next
          (Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext)
          (Array.ofFn (n := ExtensionOps.degree (F := F) (EF := EF)) fun j =>
            ((Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext).getD
                (3 * ExtensionOps.degree (F := F) (EF := EF) + j.val) 0 -
              (Cryptix.CertiFRI.Stark.lookupPublics (F := F) beta gamma accPrev accNext).getD
                (2 * ExtensionOps.degree (F := F) (EF := EF) + j.val) 0) *
              ExtensionOps.embed
                (Cryptix.CertiFRI.fieldOfNat (2 ^ logDeg) * TwoAdicOps.twoAdicGenerator (F := F) logDeg)⁻¹)
          isLast c.toCertiFri.lookupGroupSize).foldl
        (fun folded v => folded * alpha + v) 0 = comp := by
    rw [hinj_eq]
    exact hood_ref.symm
  have hq_arg :
      Cryptix.CertiFRI.Stark.quotientValue (F := F) c.toCertiFri.quotientDegree
        (Cryptix.CertiFRI.fieldPowTwo zeta logDeg) quotRow = quot := by
    rw [sysCircuit_toCertiFri_quotientDegree, ← efPow2_eq_fieldPowTwo]
    exact hq_ref.symm
  refine ⟨hne1, ?_⟩
  have h0 := circuitOk_eval_abstract (F := F) (EF := EF) c.toCertiFri logDeg
    beta gamma accPrev accNext alpha zeta prepArr mainArr s2Arr quotRow
    prepCur prepNext mainCur mainNext s2Cur s2Next vals isFirst isLast isTrans invVan comp quot
    hprep0 hprep1 hm0 hm1 hs0 hs1 hsf.symm hsl.symm hst.symm hsi.symm
    hsw_arg hcomp_arg hq_arg
  exact h0.trans heq

end CircuitOodRefinement

end Ix.Cert.MultiStark
