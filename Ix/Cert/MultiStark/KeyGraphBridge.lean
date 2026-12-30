import Ix.Cert.MultiStark.FormalKeySem

/-! # AIR satisfaction from a key that refines the lowering

`circuitAirSatisfied_of_not_constraintFail` (`GraphAirBridge`) concludes AIR satisfaction of the
lowered circuits for a system whose circuits are syntactically the tree emission
`compileToCertiFriCircuit` of the lowered circuits. A real key's circuits are hash-consed graphs,
so that hypothesis does not hold for them. `circuitAirSatisfied_of_refines` draws the same
conclusion for the system of any key that refines the lowering (`KeyGraphRefinesLowering`), which
`formalKeyOf_refines_lowerFullSystem` provides for the Lean-computed key.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Circuit Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Polynomial

private theorem selector_vanishing {L : Type} [Field L] {n : ℕ} {g : L}
    (hg : IsPrimitiveRoot g n) (hn0 : (n : L) ≠ 0) {r : ℕ} (hr : r < n) :
    (∑ i ∈ Finset.range n, (g ^ r) ^ i = 0 ↔ r ≠ 0) ∧
    (g * ∑ i ∈ Finset.range n, (g * g ^ r) ^ i = 0 ↔ r + 1 ≠ n) ∧
    (g ^ r - g⁻¹ = 0 ↔ ¬ (r + 1 < n)) := by
  have hgne : g ≠ 0 := hg.ne_zero (by intro h0; subst h0; exact hn0 (by simp))
  refine ⟨?_, ?_, ?_⟩
  · rw [selector_first_pow hg hr]
    split_ifs with h
    · exact ⟨fun hc => absurd hc hn0, fun hne => absurd h hne⟩
    · exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [selector_last_pow hg hr]
    split_ifs with h
    · exact ⟨fun hc => absurd hc (mul_ne_zero hn0 hgne), fun hne => absurd h hne⟩
    · exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [sub_eq_zero]
    constructor
    · intro heq hlt
      have h1 : g ^ (r + 1) = 1 := by
        rw [pow_succ, heq, inv_mul_cancel₀ hgne]
      exact hg.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero r) hlt h1
    · intro hnlt
      have heq : r + 1 = n := by omega
      have h1 : g ^ r * g = 1 := by rw [← pow_succ, heq, hg.pow_eq_one]
      exact eq_inv_of_mul_eq_one_left h1

/-- **Per-circuit AIR satisfaction from `¬ ConstraintFail`, for a key that refines the
lowering**: the system's circuits are the key's (`hsys`), the key refines the well-structured
lowered circuits `compiled` (`href`), and the decoded traces match `traces` (`hext`). -/
theorem circuitAirSatisfied_of_refines
    {EF D L : Type} [FieldOps EF] [ExtensionOps Goldilocks EF]
    [Field L] [DecidableEq L] [Inhabited D] [DecidableEq D]
    (M : StarkModel Goldilocks EF L) (embed : Fp →+* L)
    (hι : ∀ x : Fp, M.base.toModel (toFelt x) = embed x)
    (h2ne : (2 : L) ≠ 0)
    (key : Key) (sys : Cryptix.CertiFRI.Stark.System Goldilocks D) (θ : ℝ) (com : Compiled.Committed L D)
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D}
    {β γ acc0 : L} {accs : Array L}
    (compiled : List (CompiledCircuit Fp)) (traces : List (CircuitTrace Fp))
    (hsys : sys.circuits = key.circuits.map KeyCircuit.toCircuit)
    (href : KeyGraphRefinesLowering key compiled)
    (hws : ∀ c ∈ compiled, c.WellStructured)
    (hext : ExtractedCircuitTraces M sys θ com embed active logDegrees stage1 compiled traces)
    (hnoFail : ¬ ConstraintFail M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs) :
    List.Forall₂ CircuitAirSatisfied compiled traces := by
  rw [List.forall₂_iff_get]
  have hlenK : key.circuits.toList.length = compiled.length := href.length_eq
  refine ⟨hext.len_eq, fun ci hci₁ hci₂ => ?_⟩
  simp only [List.get_eq_getElem]
  by_cases hact : active.getD ci false = false
  · intro r hr
    have h0 := hext.inactive_zero ci hci₁ hact
    omega
  · have hmemAct : ci ∈ activeIndices active := by
      unfold activeIndices
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr (by rw [hext.active_len]; exact hci₁), ?_⟩
      cases hval : active.getD ci false
      · exact absurd hval hact
      · rfl
    obtain ⟨pos, hpos, hciEq⟩ := List.mem_iff_getElem.mp hmemAct
    have hp : (ci, pos) ∈ (activeIndices active).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hpos, hciEq]
    obtain ⟨hp', hht, hldLe, hrows⟩ := hext.active_height (ci, pos) hp
    have hciK : ci < key.circuits.size := by
      rw [← Array.length_toList, hlenK]; exact hci₁
    have hR : CircuitRefines key.circuits[ci] compiled[ci] := by
      have := (List.forall₂_iff_get.mp href).2 ci (by rw [Array.length_toList]; exact hciK) hci₁
      simpa using this
    have hcEq : sys.circuits.getD ci default = key.circuits[ci].toCircuit := by
      rw [hsys, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hciK]
      rfl
    have hpo : (sys.circuits.getD ci default).PlainOk := by
      rw [hcEq]
      exact checkCertiFriPlainOk_sound hR.plainOk
    intro r hr
    rw [hht] at hr
    intro e he
    have hallZeros : ∀ z ∈ key.circuits[ci].graph.zeros,
        (sweep M.base.toModel key.circuits[ci].graph.nodes
          (plainRow M sys θ com active logDegrees stage1 pos ci r)).getD z 0 = 0 := by
      intro z hz
      have hres := zeros_of_not_constraintFail hnoFail hp hpo.zerosPlain hr
        (show z ∈ (sys.circuits.getD ci default).graph.zeros by rw [hcEq]; exact hz)
      simpa [hcEq, KeyCircuit.toCircuit] using hres
    have hmapZero := (hR.zeros M.base.toModel embed hι
      (plainRow M sys θ com active logDegrees stage1 pos ci r)).mp hallZeros e he
    simp only [rowEval] at hmapZero
    have hmainEq : (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).main.getD j 0) =
        embed ∘ traces[ci].mainRow r := funext fun j => (hrows r hr j).1
    have hnextEq : (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).mainNext.getD j 0) =
        embed ∘ traces[ci].nextRow r := funext fun j => (hrows r hr j).2.1
    have hprepEq : (fun j => (plainRow M sys θ com active logDegrees stage1 pos ci r).preprocessed.getD j 0) =
        embed ∘ traces[ci].prepRow r := funext fun j => (hrows r hr j).2.2
    rw [hmainEq, hnextEq, hprepEq] at hmapZero
    have hg : IsPrimitiveRoot (M.gen (logDegrees.getD pos 0)) (2 ^ logDegrees.getD pos 0) :=
      M.generator (logDegrees.getD pos 0) hldLe
    have hn0 : ((2 ^ logDegrees.getD pos 0 : ℕ) : L) ≠ 0 := by
      push_cast; exact pow_ne_zero _ h2ne
    obtain ⟨hsF, hsL, hsT⟩ := selector_vanishing hg hn0 hr
    have hsg : e.SelectorGated := (hws compiled[ci] (List.getElem_mem hci₁)).1 e he
    have htr := (hsg.eval_map_zero_iff embed (traces[ci].mainRow r) (traces[ci].nextRow r)
      (traces[ci].prepRow r) hsF hsL hsT).mp hmapZero
    unfold CircuitTrace.evalExpr
    simpa [hht] using htr

end Ix.Cert.MultiStark.FormalKey
