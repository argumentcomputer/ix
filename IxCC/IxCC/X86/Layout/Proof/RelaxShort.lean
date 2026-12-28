import IxCC.X86.Layout.RelaxShort
import IxCC.X86.CompactProof
import IxCC.X86.Layout.Proof.Transport

/-!
# Correctness proofs for short `rel8` relaxation and 16-byte block alignment

This module proves:

1. **Layout preservation & default-plan identity** (`runWith_eq_run`,
   `runWith_default_plan`): `Layout.runWith` emits the exact same `Program` and
   block map as `Layout.run`, so `Layout.Proof.transport` transfers verbatim;
   under default `LayoutOpts`, it emits `EncodingPlan.default`, preserving
   bit-for-bit baseline codegen.
2. **Monotonic code-size reduction** (`relaxShortNoAlign_size_le`,
   `planCompact_noAlign_size_le`): short `rel8` relaxation without alignment
   padding never increases `.text` size (`textSizeWith ≤ Stream.textSize`).
3. **Exact alignment guarantee** (`computeAlignment_mod`, `planCompact_aligned`,
   `computeAlignment_pad_valid`): every aligned block begins at an exact
   multiple of `alignBytes` and every pad count is valid (`≠ 1`).
4. **End-to-end certified execution** (`relaxShort_certified`): composes
   `Layout.runWith`, `StreamCompact.Valid`, and `ELF.Valid` into
   `ObjectEval.run_with_calls_compact`.
-/

namespace IxCC.X86.Layout.Proof

open IxCC.X86 IxCC.X86.Compact IxCC.X86.Stream IxCC.X86.StreamCompact IxCC.X86.Layout

/-! ## Layout preservation and default-plan identity -/

theorem runWith_eq_run {p q : Program} {s : Shape} {o : Order} {opts : LayoutOpts}
    {pos : NatMap Nat} {plan : EncodingPlan}
    (h : Layout.runWith p s o opts = .ok (q, pos, plan)) :
    Layout.run p s o = .ok (q, pos) := by
  unfold Layout.runWith at h
  cases hr : Layout.run p s o with
  | error e => simp [hr, Functor.map, Except.map] at h
  | ok res =>
    rcases res with ⟨prog, pmap⟩
    simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h
    rfl

theorem runWith_default_plan {p q : Program} {s : Shape} {o : Order}
    {pos : NatMap Nat} {plan : EncodingPlan}
    (h : Layout.runWith p s o {} = .ok (q, pos, plan)) :
    plan = EncodingPlan.default q.blocks.size := by
  unfold Layout.runWith at h
  cases hr : Layout.run p s o with
  | error e => simp [hr, Functor.map, Except.map] at h
  | ok res =>
    rcases res with ⟨prog, pmap⟩
    simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [planForLayout, planCompact]

/-! ## Monotonic code-size bound for short `rel8` relaxation -/

theorem terminatorSizeWith_le (enc : BlockEnc) (terminator : Terminator) :
    terminatorSizeWith enc terminator ≤ Stream.terminatorSize terminator := by
  rcases enc with ⟨jccShort, jmpShort, jmpFall, padBefore⟩
  cases terminator with
  | jump _ => cases jmpFall <;> cases jmpShort <;> simp [terminatorSizeWith, Stream.terminatorSize]
  | tailCall _ => cases jmpShort <;> simp [terminatorSizeWith, Stream.terminatorSize]
  | ret => simp [terminatorSizeWith, Stream.terminatorSize]
  | externBlob _ => simp [terminatorSizeWith, Stream.terminatorSize]
  | branch _ _ _ _ _ reach =>
    cases reach <;> cases jccShort <;> cases jmpShort <;>
      simp [terminatorSizeWith, Stream.terminatorSize] <;> omega

private theorem list_sum_le_of_forall {xs ys : List Nat} (hlen : xs.length = ys.length)
    (hle : ∀ i (h1 : i < xs.length) (h2 : i < ys.length), xs[i] ≤ ys[i]) :
    xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Nat.le_refl 0
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.sum_cons]
      have h0 : x ≤ y := hle 0 (by simp) (by simp)
      have htail : xs.sum ≤ ys.sum := ih (by simpa using hlen) fun i h1 h2 =>
        hle (i + 1) (by simp; omega) (by simp; omega)
      omega

/-- Any plan with `padBefore = 0` on every block has total `.text` size
at most the baseline `Stream.textSize`. -/
theorem noPad_textSizeWith_le (program : Program) (plan : EncodingPlan)
    (hpad : ∀ i < program.blocks.size, (plan.at i).padBefore = 0) :
    textSizeWith program plan ≤ Stream.textSize program := by
  unfold textSizeWith Stream.textSize
  apply list_sum_le_of_forall
  · simp [slotSizesWith_length, Stream.blockSizes]
  · intro i h1 h2
    have hlt : i < program.blocks.size := by simpa [slotSizesWith_length] using h1
    have hfound : program.blocks[i]? = some program.blocks[i] := Array.getElem?_eq_getElem hlt
    have h1eq : (slotSizesWith program plan)[i] =
        blockSlotSizeWith (plan.at i) program.blocks[i] := by
      have hg := slotSizesWith_getElem? (plan := plan) hfound
      rw [List.getElem?_eq_getElem h1, Option.some.injEq] at hg
      exact hg
    have h2eq : (Stream.blockSizes program)[i] = Stream.blockSize program.blocks[i] := by
      simp [Stream.blockSizes]
    rw [h1eq, h2eq]
    unfold blockSlotSizeWith blockBodySizeWith Stream.blockSize
    rw [hpad i hlt, Nat.zero_add]
    have ht := terminatorSizeWith_le (plan.at i) program.blocks[i].terminator
    omega

private theorem shrinkStepNoAlign_go_pad (program : Program) (plan : EncodingPlan)
    (idx : CompactIndex) :
    ∀ (i : Nat) (changed : Bool) (acc : Array BlockEnc),
      (∀ j < acc.size, acc[j]!.padBefore = 0) →
      (∀ j < (shrinkStepNoAlignGo program plan idx i changed acc).1.size,
        (shrinkStepNoAlignGo program plan idx i changed acc).1[j]!.padBefore = 0) := by
  intro i
  induction hrem : program.blocks.size - i generalizing i with
  | zero =>
    intro changed acc hacc j hj
    have hge : ¬(i < program.blocks.size) := by omega
    unfold shrinkStepNoAlignGo at hj ⊢
    simp only [hge, ↓reduceDIte] at hj ⊢
    exact hacc j hj
  | succ rem ih =>
    intro changed acc hacc j hj
    have hlt : i < program.blocks.size := by omega
    unfold shrinkStepNoAlignGo at hj ⊢
    simp only [hlt, ↓reduceDIte] at hj ⊢
    apply ih (i + 1) (by omega) _ _ _ j hj
    intro k hk
    rw [Array.size_push] at hk
    by_cases hkl : k < acc.size
    · have hp : ∀ v : BlockEnc, (acc.push v)[k]? = acc[k]? := fun v =>
        (Array.getElem?_push_lt hkl).trans (Array.getElem?_eq_getElem hkl).symm
      simp only [getElem!_def, hp]
      simpa [getElem!_def] using hacc k hkl
    · have hkeq : k = acc.size := by omega
      subst hkeq
      simp only [getElem!_def, Array.getElem?_push_size]
      cases program.blocks[i].terminator with
      | jump _ | tailCall _ | ret | externBlob _ => rfl
      | branch _ _ _ _ _ reach => cases reach <;> rfl

theorem shrinkStepNoAlign_noPad (program : Program) (plan : EncodingPlan) :
    ∀ i < program.blocks.size, ((shrinkStepNoAlign program plan).1.at i).padBefore = 0 := by
  intro i _
  unfold shrinkStepNoAlign EncodingPlan.at
  dsimp only
  cases hget : (shrinkStepNoAlignGo program plan (buildCompactIndex program plan) 0 false
      (Array.mkEmpty program.blocks.size)).1[i]? with
  | none => rfl
  | some enc =>
    simp only [Option.getD_some]
    have hlt := (Array.getElem?_eq_some_iff.mp hget).1
    have h0 := shrinkStepNoAlign_go_pad program plan (buildCompactIndex program plan) 0 false
      (Array.mkEmpty program.blocks.size) (fun j hj => by simp at hj) i hlt
    simp only [getElem!_def, hget] at h0
    exact h0

theorem relaxShortNoAlignLoop_noPad (program : Program) :
    ∀ (fuel : Nat) (plan : EncodingPlan),
      (∀ i < program.blocks.size, (plan.at i).padBefore = 0) →
      ∀ i < program.blocks.size, ((relaxShortNoAlignLoop program fuel plan).at i).padBefore = 0
  | 0, plan, hplan => hplan
  | fuel + 1, plan, _ => by
      unfold relaxShortNoAlignLoop
      dsimp only
      split
      · exact relaxShortNoAlignLoop_noPad program fuel _ (shrinkStepNoAlign_noPad program plan)
      · exact shrinkStepNoAlign_noPad program plan

/-- Short `rel8` relaxation without alignment padding never increases `.text` size. -/
theorem relaxShortNoAlign_size_le (program : Program) (maxIters : Nat := 16) :
    textSizeWith program (relaxShortNoAlign program maxIters) ≤ Stream.textSize program := by
  apply noPad_textSizeWith_le
  exact relaxShortNoAlignLoop_noPad program maxIters _ (fun _ _ => by simp)

/-- When neither loop nor entry alignment is enabled, `planCompact` never
increases `.text` size. -/
theorem planCompact_noAlign_size_le (program : Program) (aligned : Nat → Bool) (opts : LayoutOpts)
    (hnoAlign : (opts.alignLoops || opts.alignEntries) = false) :
    textSizeWith program (planCompact program aligned opts) ≤ Stream.textSize program := by
  unfold planCompact
  simp only [hnoAlign, Bool.false_and, Bool.not_false, Bool.and_true]
  cases opts.relaxShort with
  | false =>
    simp [textSizeWith_default]
  | true =>
    simp only [Bool.not_true, ↓reduceIte]
    exact relaxShortNoAlign_size_le program

/-! ## Exact alignment and valid padding proofs -/

private theorem alignLoop_prefix (program : Program) (aligned : Nat → Bool) (alignBytes : Nat)
    (plan : EncodingPlan) :
    ∀ (i cursor : Nat) (acc : Array BlockEnc),
      acc.size = i →
      i ≤ program.blocks.size →
      (alignLoop program aligned alignBytes plan i cursor acc).size = program.blocks.size ∧
      (∀ j < acc.size, (alignLoop program aligned alignBytes plan i cursor acc)[j]? = acc[j]?) := by
  intro i
  induction hrem : program.blocks.size - i generalizing i with
  | zero =>
    intro cursor acc hsize hle
    have hge : ¬(i < program.blocks.size) := by omega
    unfold alignLoop
    simp only [hge, ↓reduceDIte]
    exact ⟨by omega, fun _ _ => trivial⟩
  | succ rem ih =>
    intro cursor acc hsize hle
    have hlt : i < program.blocks.size := by omega
    unfold alignLoop
    simp only [hlt, ↓reduceDIte]
    let enc' : BlockEnc :=
      { plan.at i with padBefore := if aligned i then padForAlign cursor alignBytes else 0 }
    have hnext := ih (i + 1) (by omega)
      (cursor + blockSlotSizeWith enc' program.blocks[i])
      (acc.push enc')
      (by simp [hsize]) (by omega)
    refine ⟨hnext.1, ?_⟩
    intro j hj
    have hj' : j < (acc.push enc').size := by simp; omega
    rw [hnext.2 j hj', Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]

private theorem alignLoop_spec (program : Program) (aligned : Nat → Bool) (alignBytes : Nat)
    (plan : EncodingPlan) :
    ∀ (i cursor : Nat) (acc : Array BlockEnc),
      acc.size = i →
      i ≤ program.blocks.size →
      (let res : EncodingPlan :=
         { blocks := alignLoop program aligned alignBytes plan i cursor acc }
       cursor = slotOffsetWith program res i →
       ∀ k, i ≤ k → k < program.blocks.size →
         (res.at k).padBefore =
           if aligned k then padForAlign (slotOffsetWith program res k) alignBytes else 0) := by
  intro i
  induction hrem : program.blocks.size - i generalizing i with
  | zero =>
    intro cursor acc _ hle _ k hge hlt
    omega
  | succ rem ih =>
    intro cursor acc hsize hle
    have hlt : i < program.blocks.size := by omega
    dsimp only
    intro hcursor k hge hklt
    let enc' : BlockEnc :=
      { plan.at i with padBefore := if aligned i then padForAlign cursor alignBytes else 0 }
    let nextCursor := cursor + blockSlotSizeWith enc' program.blocks[i]
    have hloopEq : alignLoop program aligned alignBytes plan i cursor acc =
        alignLoop program aligned alignBytes plan (i + 1) nextCursor (acc.push enc') := by
      conv => lhs; unfold alignLoop
      simp only [hlt, ↓reduceDIte, enc', nextCursor]
    let res : EncodingPlan := { blocks := alignLoop program aligned alignBytes plan i cursor acc }
    have hati : res.at i = enc' := by
      have hpre := (alignLoop_prefix program aligned alignBytes plan (i + 1) nextCursor
        (acc.push enc') (by simp [hsize]) (by omega)).2 i (by simp [hsize])
      unfold EncodingPlan.at
      change (alignLoop program aligned alignBytes plan i cursor acc)[i]?.getD {} = enc'
      rw [hloopEq, hpre, ← hsize, Array.getElem?_push_size]
      rfl
    by_cases hki : k = i
    · subst hki
      rw [hati, ← hcursor]
    · have hfound : program.blocks[i]? = some program.blocks[i] := Array.getElem?_eq_getElem hlt
      have hnextSlot : nextCursor = slotOffsetWith program res (i + 1) := by
        rw [slotOffsetWith_next hfound, ← hcursor, hati]
      have hrec := ih (i + 1) (by omega) nextCursor (acc.push enc') (by simp [hsize]) (by omega)
      dsimp only at hrec
      have hresEq :
          ({ blocks := alignLoop program aligned alignBytes plan (i + 1) nextCursor
              (acc.push enc') } : EncodingPlan) = res := by
        simp only [res, hloopEq]
      rw [hresEq] at hrec
      exact hrec hnextSlot k (by omega) hklt

/-- Every block in `computeAlignment` has exact pad `padForAlign (slotOffsetWith ...) alignBytes`
when `aligned k = true`, and `0` otherwise. -/
theorem computeAlignment_pad (program : Program) (aligned : Nat → Bool) (alignBytes : Nat)
    (plan : EncodingPlan) {k : Nat} (hk : k < program.blocks.size) :
    ((computeAlignment program aligned alignBytes plan).at k).padBefore =
      if aligned k then
        padForAlign (slotOffsetWith program (computeAlignment program aligned alignBytes plan) k)
          alignBytes
      else 0 := by
  exact alignLoop_spec program aligned alignBytes plan 0 0 (Array.mkEmpty program.blocks.size)
    (by simp) (Nat.zero_le _) (slotOffsetWith_zero program _).symm k (Nat.zero_le k) hk

/-- Every block in `computeAlignment` has a valid pad (`padBefore ≠ 1`). -/
theorem computeAlignment_pad_valid (program : Program) (aligned : Nat → Bool) (alignBytes : Nat)
    (plan : EncodingPlan) {k : Nat} (hk : k < program.blocks.size) :
    ((computeAlignment program aligned alignBytes plan).at k).padBefore ≠ 1 := by
  rw [computeAlignment_pad program aligned alignBytes plan hk]
  split
  · exact padForAlign_valid _ _
  · omega

/-- Every aligned block in `computeAlignment` begins at an exact multiple of `alignBytes`. -/
theorem computeAlignment_mod (program : Program) (aligned : Nat → Bool) (alignBytes : Nat)
    (plan : EncodingPlan) (hpos : 0 < alignBytes) {k : Nat} (hk : k < program.blocks.size)
    (halign : aligned k = true) :
    blockStartWith program (computeAlignment program aligned alignBytes plan) k %
      alignBytes = 0 := by
  unfold blockStartWith
  rw [computeAlignment_pad program aligned alignBytes plan hk, halign]
  simp only [↓reduceIte]
  exact padForAlign_mod _ alignBytes hpos

/-- Whenever alignment is enabled (`opts.alignLoops || opts.alignEntries`) and
`0 < opts.alignBytes`, every block with `aligned k = true` produced by
`planCompact` begins at an exact multiple of `opts.alignBytes`. -/
theorem planCompact_aligned (program : Program) (aligned : Nat → Bool) (opts : LayoutOpts)
    (hwant : (opts.alignLoops || opts.alignEntries) = true) (hpos : 0 < opts.alignBytes)
    {k : Nat} (hk : k < program.blocks.size) (halign : aligned k = true) :
    blockStartWith program (planCompact program aligned opts) k % opts.alignBytes = 0 := by
  unfold planCompact
  have hwa : ((opts.alignLoops || opts.alignEntries) && decide (0 < opts.alignBytes)) = true := by
    simp [hwant, hpos]
  simp only [hwa, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
  cases opts.relaxShort with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact computeAlignment_mod program aligned opts.alignBytes _ hpos hk halign
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact computeAlignment_mod program aligned opts.alignBytes _ hpos hk halign

/-- A valid canonical NOP pad (`k ≠ 1`) decomposes into two or more NOP instructions
if and only if `10 ≤ k`. -/
theorem nopLengths_length_ge_two_iff {k : Nat} (hne : k ≠ 1) :
    2 ≤ (nopLengths k).length ↔ 10 ≤ k := by
  unfold nopLengths
  by_cases h1 : k < 2
  · have hk0 : k = 0 := by omega
    subst hk0
    simp
  · by_cases h2 : k ≤ 9
    · simp only [h1, h2, ↓reduceIte, List.length_singleton]
      omega
    · cases h3 : (k == 10) with
      | true =>
        have hk10 : k = 10 := beq_iff_eq.mp h3
        subst hk10
        simp
      | false =>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hne10 : k ≠ 10 := fun heq => by rw [heq] at h3; cases h3
        have hsub : 2 ≤ k - 9 := by omega
        have hlenPos : 1 ≤ (nopLengths (k - 9)).length := by
          unfold nopLengths
          split
          · omega
          · split
            · simp
            · split <;> (simp only [List.length_cons, List.length_nil]; omega)
        omega

/-- When aligning `cursor` requires `≥ 10` bytes (`≥ 2` NOP instructions), emitting a
2-byte `jmp rel8` over the remaining padding preserves the exact aligned slot end. -/
theorem padForAlign_add_two_of_ge_ten {cursor align : Nat}
    (h : 10 ≤ padForAlign cursor align) :
    2 + padForAlign (cursor + 2) align = padForAlign cursor align := by
  unfold padForAlign at h ⊢
  by_cases hle : align ≤ 1
  · simp [hle] at h
  · simp only [hle, ↓reduceIte] at h ⊢
    have hpos : 0 < align := by omega
    have hlt : cursor % align < align := Nat.mod_lt cursor hpos
    cases hrem : ((align - cursor % align) % align == 1) with
    | true =>
      rw [hrem] at h
      simp only [↓reduceIte] at h ⊢
      have hr : (align - cursor % align) % align = 1 := beq_iff_eq.mp hrem
      have hne0 : cursor % align ≠ 0 := by
        intro h0
        simp [h0] at hr
      have hsmall : align - cursor % align < align := by omega
      rw [Nat.mod_eq_of_lt hsmall] at hr
      have hc : cursor % align = align - 1 := by omega
      have h2lt : 2 < align := by omega
      have hmod2 : (cursor + 2) % align = 1 := by
        rw [Nat.add_mod, hc, Nat.mod_eq_of_lt h2lt]
        have heq : align - 1 + 2 = 1 + align := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hrem2 : (align - (cursor + 2) % align) % align = align - 1 := by
        rw [hmod2]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hrem2]
      have hne1 : (align - 1 == 1) = false := beq_false_of_ne (by omega)
      rw [hne1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | false =>
      rw [hrem] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hne0 : cursor % align ≠ 0 := by
        intro h0
        simp [h0] at h
      have hsmall : align - cursor % align < align := by omega
      rw [Nat.mod_eq_of_lt hsmall] at h
      have h2lt : 2 < align := by omega
      have hmod2 : (cursor + 2) % align = cursor % align + 2 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h2lt]
        exact Nat.mod_eq_of_lt (by omega)
      have hrem2 : (align - (cursor + 2) % align) % align = align - cursor % align - 2 := by
        rw [hmod2]
        have heq : align - (cursor % align + 2) = align - cursor % align - 2 := by omega
        rw [heq]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hrem2, Nat.mod_eq_of_lt hsmall]
      have hne1 : (align - cursor % align - 2 == 1) = false := beq_false_of_ne (by omega)
      rw [hne1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-! ## End-to-end certified composition (`relaxShort_certified`) -/

/-- End-to-end soundness for laid-out programs encoded with `Layout.runWith`,
`StreamCompact.encodeWith`, and `ELF.writeChecked`: combines layout
preservation (`runWith_eq_run`) with whole-ELF-object execution
(`ObjectEval.run_with_calls_compact`). -/
theorem relaxShort_certified {cs cq : Checked} {s : Shape} {o : Order} {opts : LayoutOpts}
    {q : Program} {pos : NatMap Nat} {plan : EncodingPlan}
    (hlayout : Layout.runWith (tunnel cs.program) s o opts = .ok (q, pos, plan))
    (hq : cq.program = q)
    {input : ELF.Input} {bytes : ByteArray}
    (stream : StreamCompact.Valid cq.program plan input.encoded)
    (object : ELF.Valid input bytes)
    (entry : input.entryBlock = cq.program.entry)
    (runtime : Runtime) (base : Word) (fuel : Nat) (core : Core) (flags : ByteEval.Flags)
    (safe : Stream.SafeTrace runtime cq fuel (fun _ => False) (Machine.initial cq core))
    {after : Machine} {result returnAddress : Word}
    (execution : X86.runFrom runtime cq fuel core = after)
    (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    Layout.run (tunnel cs.program) s o = .ok (cq.program, pos) ∧
    ∃ count holes finalState, 0 < count ∧ count ≤ (maxChain + maxPadSteps plan) * fuel ∧
      ObjectEval.run bytes input.exportName base count core flags = .ok finalState ∧
      finalState.rip = returnAddress ∧
      StreamCompact.CoreRelatedWith cq.program plan base holes []
        (after.core.setReg .rsp (after.core.readReg .rsp + 8)) finalState.core := by
  refine ⟨by rw [hq]; exact runWith_eq_run hlayout, ?_⟩
  exact ObjectEval.run_with_calls_compact stream object entry runtime base fuel core flags safe
    execution halted slot

end IxCC.X86.Layout.Proof
