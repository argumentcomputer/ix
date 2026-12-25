import Ix.Cert.MultiStark.FormalKey
import Ix.Cert.MultiStark.KeyGraphSem
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-! # The key graph refines the Aiur lowering (`KeyGraphRefinesLowering`)

`CircuitRefines kc c` says what a consumer of the key needs about one circuit record `kc` of a
verifying key and the lowered Aiur circuit `c` it stands for, semantically rather than
syntactically (the key graph is a hash-consed DAG, the lowering a list of trees):

* the shapes agree: main width, fixed width and height, lookup group size;
* the graph is plain (`checkCertiFriPlainOk`): every constraint root and every lookup node lies in
  the prefix without lookup-trace columns or public values;
* for every commutative ring `R`, every reading `ι` of the key's `Goldilocks` constants with
  `ι (toFelt x) = embed x` for a ring homomorphism `embed : Fp →+* R`, and every row valuation
  `v`: all constraint roots vanish under `sweep ι` iff all constraints of `c` vanish under `embed`,
  and the lookups of `kc` sweep, in order, to the lookups of `c`.

`KeyGraphRefinesLowering key lowered` is `CircuitRefines` circuit by circuit, in order.

`formalKeyOf_refines`: a key computed by `formalKeyOf params inputs tables` refines
`inputs.map (lowerInput params.logBlowup goldilocksExtDegree)`, which for
`inputs = lowerFullInputs …` is `lowerFullSystem …` (`formalKeyOf_refines_lowerFullSystem`).
`formalKeyOf_checks`: such a key passes `Key.check` and `Key.wireOk`, and, if it commits to fixed
traces, `FixedTables.fixedCheck` on `FixedTables.fixedTrace` of its template system.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.MultiStarkSpec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.KeyGraph

/-- The value of a lowered expression under `embed` on a row valuation. -/
abbrev rowEval {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R) (e : AirExpr Fp) : R :=
  (e.map embed).eval (fun j => v.main.getD j 0) (fun j => v.mainNext.getD j 0)
    (fun j => v.preprocessed.getD j 0) v.isFirstRow v.isLastRow v.isTransition

/-- **One key circuit refines one lowered circuit.** -/
structure CircuitRefines (kc : KeyCircuit) (c : CompiledCircuit Fp) : Prop where
  mainWidth : kc.mainWidth = c.mainWidth
  preprocessedWidth : kc.preprocessedWidth = c.preprocessed.width
  preprocessedHeight : kc.preprocessedHeight = c.preprocessed.height
  lookupGroupSize : kc.lookupGroupSize = c.lookupGroupSize
  plainOk : checkCertiFriPlainOk kc.toCircuit = true
  zeros : ∀ {R : Type} [CommRing R] (ι : Goldilocks → R) (embed : Fp →+* R),
    (∀ x, ι (toFelt x) = embed x) → ∀ v : RowValues R,
      ((∀ z ∈ kc.graph.zeros, (sweep ι kc.graph.nodes v).getD z 0 = 0) ↔
        ∀ e ∈ c.constraints, rowEval embed v e = 0)
  lookups : ∀ {R : Type} [CommRing R] (ι : Goldilocks → R) (embed : Fp →+* R),
    (∀ x, ι (toFelt x) = embed x) → ∀ v : RowValues R,
      kc.graph.lookups.toList.map (fun lk =>
          ((sweep ι kc.graph.nodes v).getD lk.multiplicity 0,
            lk.args.toList.map fun a => (sweep ι kc.graph.nodes v).getD a 0)) =
        c.lookups.map fun l => (rowEval embed v l.multiplicity, l.args.map (rowEval embed v))

/-- **The key graph refines the lowering**: the key's circuits refine the lowered circuits, one
for one, in order. -/
def KeyGraphRefinesLowering (key : Key) (lowered : List (CompiledCircuit Fp)) : Prop :=
  List.Forall₂ CircuitRefines key.circuits.toList lowered

/-- `toFelt` is a section of the abstraction map `Goldilocks.toZMod`. -/
theorem toZMod_toFelt (x : Fp) : Goldilocks.toZMod (toFelt x) = x := by
  unfold toFelt Goldilocks.ofNat
  rw [Goldilocks.toZMod_ofUInt64]
  have hx : x.val < Goldilocks.order := ZMod.val_lt x
  have hord : Goldilocks.order < 2 ^ 64 := by decide
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]
  exact ZMod.natCast_zmod_val x

/-- **One key circuit computed by `keyCircuitOf` refines its lowered circuit.** -/
theorem keyCircuitOf_refines {logBlowup ext : Nat} {inp : CircuitInput Fp} {kc : KeyCircuit}
    (h : keyCircuitOf toFelt inp (lowerInput logBlowup ext inp) = .ok kc) :
    CircuitRefines kc (lowerInput logBlowup ext inp) := by
  simp only [keyCircuitOf, bind, Except.bind] at h
  cases hg : compileGraph inp with
  | error _ => simp only [hg] at h; cases h
  | ok g =>
    simp only [hg] at h
    cases hl : (lowerInput logBlowup ext inp).lookups.mapM (matchLookup inp.lookups g.lookups) with
    | error _ => simp only [hl] at h; cases h
    | ok lks =>
      simp only [hl] at h
      split at h
      · rename_i hplain
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hmatch := mapM_except_forall₂ _ hl
        refine ⟨rfl, rfl, rfl, rfl, hplain, ?_, ?_⟩
        · intro R _ ι embed hι v
          have hcomp : ι ∘ toFelt = ⇑embed := funext hι
          obtain ⟨_, _, _, _, hiff⟩ := compileGraph_sound embed v hg
          have hlow := lowerInput_constraints_iff embed v logBlowup ext inp
          simp only [sweep_map_mapNode, hcomp]
          refine Iff.trans ?_ (hiff.trans hlow.symm)
          exact forall_congr' fun z => by simp only [List.mem_toArray]
        · intro R _ ι embed hι v
          have hcomp : ι ∘ toFelt = ⇑embed := funext hι
          obtain ⟨_, _, hvals, _, _⟩ := compileGraph_sound embed v hg
          simp only [sweep_map_mapNode, hcomp, Array.toList_map,
            List.map_map]
          have hzip := zip_of_map_eq hvals
          clear hl hg hplain
          generalize (lowerInput logBlowup ext inp).lookups = ls at hmatch ⊢
          induction hmatch with
          | nil => rfl
          | cons hx _ ih =>
            rename_i l id _ _
            simp only [List.map_cons, List.cons.injEq]
            refine ⟨?_, ih⟩
            have := hzip _ (matchLookup_mem hx)
            exact this
      · cases h

/-- Each key circuit computed by `keyCircuitsOf` refines its lowered circuit. -/
theorem keyCircuitsOf_refines {logBlowup : Nat} {inputs : List (CircuitInput Fp)}
    {cs : List KeyCircuit}
    (h : keyCircuitsOf toFelt logBlowup goldilocksExtDegree inputs = .ok cs) :
    List.Forall₂ CircuitRefines cs (inputs.map (lowerInput logBlowup goldilocksExtDegree)) := by
  have hf := mapM_except_forall₂ _ h
  rw [List.forall₂_map_right_iff]
  exact (hf.imp fun _ _ hx => keyCircuitOf_refines hx).flip

theorem assembleKey_spec {params : KeyParams} {circuits : Array KeyCircuit}
    {commit : Option (Array Digest)} {k : Key} (h : assembleKey params circuits commit = .ok k) :
    k.circuits = circuits ∧ k.params = params ∧ k.preprocessedCommit = commit ∧
      k.check = true ∧ k.wireOk = true := by
  unfold assembleKey at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hok
      simp only [Except.ok.injEq] at h
      subst h
      rw [Bool.and_eq_true] at hok
      exact ⟨rfl, rfl, rfl, hok.1, hok.2⟩
    · cases h

theorem withFixedRoot_spec {template k : Key} {tables : Array FixedTables.Table}
    (h : withFixedRoot template tables = .ok k) :
    k.circuits = template.circuits ∧ k.params = template.params ∧ k.check = true ∧
      k.wireOk = true ∧ ∃ sys, template.toPinnedSystem = some sys ∧
        FixedTables.fixedCheck k (FixedTables.fixedTrace sys tables) = true ∧
        ∃ r, k = { template with preprocessedCommit := some #[r] } := by
  unfold withFixedRoot at h
  split at h
  · cases h
  · rename_i sys hsys
    dsimp only at h
    split at h
    · rename_i hok
      simp only [Except.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hok
      exact ⟨rfl, rfl, hok.1.1, hok.1.2, sys, hsys, hok.2, _, rfl⟩
    · cases h

/-- **The checks of a key computed by `formalKeyOf`**: it passes `Key.check` and `Key.wireOk`,
carries the given parameters, and either commits to no fixed trace or passes
`FixedTables.fixedCheck` on the fixed traces of `tables` under its template's pinned system. -/
theorem formalKeyOf_checks {params : KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array FixedTables.Table} {k : Key} (h : formalKeyOf params inputs tables = .ok k) :
    k.check = true ∧ k.wireOk = true ∧ k.params = params ∧
      (k.preprocessedCommit = none ∨ ∃ sys, (Pinned.templateKey k).toPinnedSystem = some sys ∧
        FixedTables.fixedCheck k (FixedTables.fixedTrace sys tables) = true) := by
  unfold formalKeyOf at h
  split at h
  · cases h
  · split at h
    · obtain ⟨_, hp, hc, hchk, hw⟩ := assembleKey_spec h
      exact ⟨hchk, hw, hp, Or.inl hc⟩
    · split at h
      · cases h
      · rename_i template ht
        obtain ⟨_, hpt, hct, _, _⟩ := assembleKey_spec ht
        obtain ⟨_, hpk, hchk, hw, sys, hsys, hfix, r, hk⟩ := withFixedRoot_spec h
        refine ⟨hchk, hw, hpk.trans hpt, Or.inr ⟨sys, ?_, hfix⟩⟩
        have htmpl : Pinned.templateKey k = template := by
          subst hk
          cases template
          simp only [Pinned.templateKey] at hct ⊢
          rw [hct]
        rw [htmpl, hsys]

theorem formalKeyOf_circuits {params : KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array FixedTables.Table} {k : Key} (h : formalKeyOf params inputs tables = .ok k) :
    ∃ cs, keyCircuitsOf toFelt params.logBlowup goldilocksExtDegree inputs = .ok cs ∧
      k.circuits = cs.toArray := by
  unfold formalKeyOf at h
  split at h
  · cases h
  · rename_i cs hcs
    refine ⟨cs, hcs, ?_⟩
    split at h
    · exact (assembleKey_spec h).1
    · split at h
      · cases h
      · rename_i template ht
        exact (withFixedRoot_spec h).1.trans (assembleKey_spec ht).1

/-- **A key computed by `formalKeyOf` refines the lowering of its inputs.** -/
theorem formalKeyOf_refines {params : KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array FixedTables.Table} {k : Key} (h : formalKeyOf params inputs tables = .ok k) :
    KeyGraphRefinesLowering k (inputs.map (lowerInput params.logBlowup goldilocksExtDegree)) := by
  obtain ⟨cs, hcs, hk⟩ := formalKeyOf_circuits h
  unfold KeyGraphRefinesLowering
  rw [hk, List.toList_toArray]
  exact keyCircuitsOf_refines hcs

/-- **A key computed by `formalKeyOf` from `lowerFullInputs` refines `lowerFullSystem`.** -/
theorem formalKeyOf_refines_lowerFullSystem {params : KeyParams}
    {source : Circuit.System Fp} {id : String → Except String Nat}
    {callableId : String → Nat} {plan : Optimized.Grouping.Plan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat} {segmented : Bool}
    {romLayout : RomLayout} {tables : Array FixedTables.Table} {k : Key}
    (h : formalKeyOf params
      (lowerFullInputs callableId plan fixedMaps romWidths params.logBlowup segmented romLayout)
      tables = .ok k) :
    KeyGraphRefinesLowering k
      (lowerFullSystem callableId plan fixedMaps romWidths params.logBlowup segmented
        goldilocksExtDegree romLayout) := by
  rw [lowerFullSystem_eq_map_lowerInput]
  exact formalKeyOf_refines h

/-- **A key computed by `formalKeyOf` from `lowerVectorizedFullInputs` refines
`lowerVectorizedFullSystem`.** -/
theorem formalKeyOf_refines_lowerVectorizedFullSystem {params : KeyParams}
    {source : Circuit.System Fp} {id : String → Except String Nat}
    {callableId : String → Nat} {vplan : Optimized.Vectorize.VectorizedPlan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat} {segmented : Bool}
    {romLayout : RomLayout} {tables : Array FixedTables.Table} {k : Key}
    (h : formalKeyOf params
      (lowerVectorizedFullInputs callableId vplan fixedMaps romWidths params.logBlowup segmented
        romLayout)
      tables = .ok k) :
    KeyGraphRefinesLowering k
      (Optimized.Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths
        params.logBlowup segmented goldilocksExtDegree romLayout) := by
  rw [lowerVectorizedFullSystem_eq_map_lowerInput]
  exact formalKeyOf_refines h

/-- A key computed by `formalKeyOf` decodes from its own encoding. -/
theorem formalKeyOf_decode {params : KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array FixedTables.Table} {k : Key} (h : formalKeyOf params inputs tables = .ok k) :
    decodeKey (encodeKey k) = some k := by
  obtain ⟨hc, hw, _⟩ := formalKeyOf_checks h
  exact decodeKey_encodeKey k (Key.wireOk_spec hw) hc

/-- **Key bytes equal to the encoding of the Lean-computed key** decode to that key, which refines
`lowerFullSystem`. The byte equality `hbytes` is the fact established by evaluation (the Lean key is
computed and its encoding compared with the key bytes in use); everything else is proved. -/
theorem keyBytes_refines_lowerFullSystem {params : KeyParams}
    {source : Circuit.System Fp} {id : String → Except String Nat}
    {callableId : String → Nat} {plan : Optimized.Grouping.Plan source id}
    {fixedMaps : List FixedMapMeta} {romWidths : List Nat} {segmented : Bool}
    {romLayout : RomLayout} {tables : Array FixedTables.Table} {k : Key} {bytes : ByteArray}
    (h : formalKeyOf params
      (lowerFullInputs callableId plan fixedMaps romWidths params.logBlowup segmented romLayout)
      tables = .ok k)
    (hbytes : bytes = encodeKey k) :
    decodeKey bytes = some k ∧
      KeyGraphRefinesLowering k
        (lowerFullSystem callableId plan fixedMaps romWidths params.logBlowup segmented
          goldilocksExtDegree romLayout) :=
  ⟨hbytes ▸ formalKeyOf_decode h, formalKeyOf_refines_lowerFullSystem h⟩

end Ix.Cert.MultiStark.FormalKey
