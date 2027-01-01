import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck

/-! # Exact lookup in the active v7 binding table

The emitter uses the first function matching an intrinsic. Coverage and
cardinality prove this is the sole matching ID on the same linked program.
Check the symbol, address and arity interfaces against the driver. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings.V7

open IxCC.Fir (FunId)
open CertifiedBindings23 (CertifiedBindingKind)
open CertifiedBuild (certifiedBindingExpectedArity certifiedBindingCanonicalAddress?
  isCanonicalCertifiedBindingPin_iff)

variable {src : IxCC.Src.Program} {l : Driver.TypedLinked}

theorem symbol_tables :
    ∀ k ∈ shipped29B2M16Bindings,
      shipped29B2M16KindOfSymbol k.symbol = some k ∧
      expectedB2M16BindingArity k.symbol = some (certifiedBindingExpectedArity k) := by
  decide

private theorem present : (shipped29B2M16Symbols.map some).Nodup :=
  List.Nodup.map (fun _ _ h => Option.some.inj h) shipped29B2M16Symbols_nodup

/-- In particular there is no unidentified binding and no second ID for
the same intrinsic, even if the ordered function IDs change. -/
theorem exact_symbols (ok : checkLinkedB2M16_29 src l = true) :
    (shipped29B2M16Symbols.map some).Perm
      (l.boundFunIds.map (boundFunIntrinsic? src l)) := by
  obtain ⟨len, _, _, coverage, _⟩ := checkLinkedB2M16_29_sound ok
  apply List.Subperm.perm_of_length_le
  · apply present.subperm
    intro symbol mem
    obtain ⟨name, hname, rfl⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr (coverage name hname)
  · rw [List.length_map, List.length_map, len, shipped29B2M16Symbols_length]

theorem unique_id (ok : checkLinkedB2M16_29 src l = true)
    {g j : FunId} (hg : g ∈ l.boundFunIds) (hj : j ∈ l.boundFunIds)
    (eq : boundFunIntrinsic? src l g = boundFunIntrinsic? src l j) : g = j := by
  have nd := (exact_symbols ok).nodup_iff.mp present
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ nd)).mp nd _ hg _ hj eq

private theorem entry {g : FunId} {lp : TypedLower.LoweredProgram}
    (ok : checkBoundFunB2M16 src l lp g = true)
    {k : CertifiedBindingKind} (mem : k ∈ shipped29B2M16Bindings)
    (symbol : boundFunIntrinsic? src l g = some k.symbol) :
    ∃ fd addr, l.firWork.fun? g = some fd ∧ Driver.funAddress? src fd = some addr ∧
      certifiedBindingCanonicalAddress? k = some addr ∧
      fd.params.map Prod.fst = List.range (certifiedBindingExpectedArity k) ∧
      ∃ f ∈ lp.program.functions, f.name = Lower.funName g := by
  unfold checkBoundFunB2M16 at ok
  unfold boundFunIntrinsic? at symbol
  cases found : l.firWork.fun? g with
  | none => simp [found] at symbol
  | some fd =>
    simp only [found] at symbol ok
    obtain ⟨kind, arity⟩ := symbol_tables k mem
    rw [symbol] at ok
    cases haddr : Driver.funAddress? src fd with
    | none => simp [haddr, kind, arity] at ok
    | some addr =>
      simp only [haddr, kind, arity, Bool.and_eq_true, isCanonicalCertifiedBindingPin_iff,
        beq_iff_eq, List.any_eq_true] at ok
      exact ⟨fd, addr, rfl, haddr, ok.1.1.1, ok.1.1.2, ok.1.2⟩

/-- The exact `find?` performed for each `check-binding` directive identifies
the sole scheduled ID for that intrinsic, with its canonical address, actual
FIR parameter indices and raw lowered function. -/
theorem catalogue (ok : checkLinkedB2M16_29 src l = true) :
    ∃ lp, l.loweredRaw? = some lp ∧
      ∀ k ∈ shipped29B2M16Bindings,
        ∃ g ∈ l.boundFunIds,
          l.boundFunIds.find? (fun j => boundFunIntrinsic? src l j == some k.symbol) = some g ∧
          (∀ j ∈ l.boundFunIds, boundFunIntrinsic? src l j = some k.symbol ↔ j = g) ∧
          ∃ fd addr, l.firWork.fun? g = some fd ∧ Driver.funAddress? src fd = some addr ∧
            certifiedBindingCanonicalAddress? k = some addr ∧
            fd.params.map Prod.fst = List.range (certifiedBindingExpectedArity k) ∧
            ∃ f ∈ lp.program.functions, f.name = Lower.funName g := by
  have cov := (checkLinkedB2M16_29_sound ok).2.2.2.1
  have whole := ok
  unfold checkLinkedB2M16_29 at whole
  have tail := (Bool.and_eq_true_iff.mp whole).2
  split at tail
  · rename_i lp pre desc hr _ _
    simp only [Bool.and_eq_true, and_assoc] at tail
    refine ⟨lp, hr, ?_⟩
    intro k hk
    have there : k.symbol ∈ shipped29B2M16Symbols :=
      List.mem_map.mpr ⟨k, hk, rfl⟩
    obtain ⟨g, hg, sym⟩ := cov k.symbol there
    have found : (l.boundFunIds.find?
        (fun j => boundFunIntrinsic? src l j == some k.symbol)).isSome = true :=
      List.find?_isSome.mpr ⟨g,hg,beq_iff_eq.mpr sym⟩
    obtain ⟨j, first⟩ := Option.isSome_iff_exists.mp found
    have picked : boundFunIntrinsic? src l j = some k.symbol :=
      by
        have isMatch := List.find?_some first
        exact beq_iff_eq.mp isMatch
    have member := List.mem_of_find?_eq_some first
    refine ⟨j, member, first, ?_, entry (List.all_eq_true.mp tail.1 j member) hk picked⟩
    intro h hh
    exact ⟨fun match' => unique_id ok hh member (match'.trans picked.symm),
      fun eq => eq.symm ▸ picked⟩
  · contradiction

/-- info: 'IxCC.AiurBackend.StreamBindings.V7.symbol_tables' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms symbol_tables

/-- info: 'IxCC.AiurBackend.StreamBindings.V7.exact_symbols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_symbols

/-- info: 'IxCC.AiurBackend.StreamBindings.V7.unique_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unique_id

/-- info: 'IxCC.AiurBackend.StreamBindings.V7.catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms catalogue

end IxCC.AiurBackend.StreamBindings.V7
