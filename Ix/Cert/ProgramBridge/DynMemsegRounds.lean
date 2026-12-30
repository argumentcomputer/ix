import Ix.Cert.ProgramBridge.DynMemsegTierA

set_option autoImplicit false

/-! # Indexed Round-Batched Derivation Checker for `BoolAnalysis.build` (Tier B/C)

Certifies derived facts of `BoolAnalysis.build` in `O(|facts|)` kernel time (zero linear scans)
and across up to `128` parallel fixpoint rounds (unlimited facts per round):

1. All base and derived facts live in a read-only `Radix16 DFact` (`facts`).
2. Base indices `0 .. nBase - 1` are verified from circuit zero rows via `mulFactorsW` (or
   constants `0`/`1`), proving `DFact.Holds` at `sortPairs (scanOut ... none).1`.
3. Up to `128` rounds of `DerivStep` verify indices `nBase .. totalFacts - 1` using only `O(1)`
   `Radix16` lookups into strictly earlier rounds, proving `DFact.Holds` at the fixpoint output
   `scanFixOut none (scanOut ... none)`.
4. `build_disjAdj_direct` and `build_disjAdj_excl` lift symmetric base-pair and `exclusive_zero`
   `disjAdj` edges for arbitrary (possibly derived) boolean affines `A`, `C` so `build_varsDisjoint_anc`
   fires on `BoolAnalysis.build`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.KeyStructuralCert
open AdmissionSpec
open AdmissionSpec.BoolAnalysis

/-! ## Connecting `scanOut` and `base_facts` -/

theorem scanOut_eq_loop1 (nodes : Array NodeView) (zeros : Array Nat)
    (affs : Array (Option Affine)) :
    scanOut nodes zeros affs none =
      (forIn zeros ((markBoolSt (markBoolSt {} (Affine.constant 0)).2 (Affine.constant 1)).2, #[], #[])
        (BI.loop1 nodes affs none)).run := rfl

theorem scanOut_bsInv (nodes : Array NodeView) (zeros : Array Nat)
    (affs : Array (Option Affine)) :
    BSInv (scanOut nodes zeros affs none).1 := by
  rw [scanOut_eq_loop1]
  exact (loop1_run nodes affs zeros _ bsInv_s1).1

theorem scanOut_sortPairs_facts (nodes : Array NodeView) (zeros : Array Nat)
    (affs : Array (Option Affine)) :
    BSInv (sortPairs (scanOut nodes zeros affs none).1) ∧
    StHasBool (sortPairs (scanOut nodes zeros affs none).1) (Affine.constant 0) ∧
    StHasBool (sortPairs (scanOut nodes zeros affs none).1) (Affine.constant 1) ∧
    ∀ z ∈ zeros.toList, ZeroFact nodes affs z (sortPairs (scanOut nodes zeros affs none).1) := by
  rw [scanOut_eq_loop1]
  have hm0 := markBoolSt_spec {} (Affine.constant 0) bsInv_empty
  have hm1 := markBoolSt_spec (markBoolSt {} (Affine.constant 0)).2 (Affine.constant 1) hm0.1
  have hb0 : StHasBool (markBoolSt (markBoolSt {} (Affine.constant 0)).2 (Affine.constant 1)).2
      (Affine.constant 0) := hm0.2.2.mono hm1.2.1
  have hb1 : StHasBool (markBoolSt (markBoolSt {} (Affine.constant 0)).2 (Affine.constant 1)).2
      (Affine.constant 1) := hm1.2.2
  obtain ⟨hi1, hmono1, hzf1⟩ := loop1_run nodes affs zeros scanInit bsInv_s1
  obtain ⟨hi2, hmono2⟩ := sortPairs_spec _ hi1
  exact ⟨hi2, (hb0.mono hmono1).mono hmono2, (hb1.mono hmono1).mono hmono2,
    fun z hz => (hzf1 z hz).mono hmono2⟩

/-! ## Base-Fact Specifications and Kernel Checker -/

/-- Justification of one base fact stored at index `idx` of `facts : Radix16 DFact`. -/
inductive BaseSpec where
  | constBool
  | boolZero (zi : Nat)
  | pairZero (zi : Nat) (swap : Bool)
  deriving DecidableEq, Repr

/-- Check one base fact at index `idx` of `facts`. -/
def checkBaseSpec (nw : Radix16 NodeView) (aw : Radix16 (Option Affine)) (n : Nat)
    (zeros : Array Nat) (facts : Radix16 DFact) (idx : Nat) : BaseSpec → Bool
  | .constBool =>
    match facts.get idx with
    | some (.bool a) => a == Affine.constant 0 || a == Affine.constant 1
    | _ => false
  | .boolZero zi =>
    match facts.get idx, zeros[zi]? with
    | some (.bool a), some z =>
      match mulFactorsW nw aw n z 0 #[] (n + 1) with
      | some (0, fs) =>
        fs.size == 2 && fs.all Affine.isCurOnly && (recordPairMarkedBools fs[0]! fs[1]!).contains a
      | _ => false
    | _, _ => false
  | .pairZero zi swap =>
    match facts.get idx, zeros[zi]? with
    | some (.pair a b), some z =>
      match mulFactorsW nw aw n z 0 #[] (n + 1) with
      | some (0, fs) =>
        fs.size == 2 && fs.all Affine.isCurOnly &&
          (if swap then fs[1]! == a && fs[0]! == b else fs[0]! == a && fs[1]! == b)
      | _ => false
    | _, _ => false

/-- Check a list of base specs against consecutive indices `base, base + 1, ...` of `facts`. -/
def checkBaseList (nw : Radix16 NodeView) (aw : Radix16 (Option Affine)) (n : Nat)
    (zeros : Array Nat) (facts : Radix16 DFact) : Nat → List BaseSpec → Bool
  | _, [] => true
  | idx, s :: rest =>
    checkBaseSpec nw aw n zeros facts idx s && checkBaseList nw aw n zeros facts (idx + 1) rest

theorem checkBaseSpec_sound {nodes : Array NodeView} {affs : Array (Option Affine)}
    {zeros : Array Nat} {nw : Radix16 NodeView} {aw : Radix16 (Option Affine)} {n : Nat}
    (hn : nodes.size = n) (haffs : ∀ j < n, affs[j]?.join = aw.getD j none)
    (hnodes : ∀ j < n, ∀ v, nw.get j = some v → nodes[j]? = some v)
    (facts : Radix16 DFact) (idx : Nat) (s : BaseSpec)
    (hchk : checkBaseSpec nw aw n zeros facts idx s = true) :
    ∃ f, facts.get idx = some f ∧
      f.Holds (sortPairs (scanOut nodes zeros affs none).1) rawMapEmpty rawMapEmpty := by
  obtain ⟨_, hb0, hb1, hzf⟩ := scanOut_sortPairs_facts nodes zeros affs
  cases s with
  | constBool =>
    unfold checkBaseSpec at hchk
    cases hf : facts.get idx with
    | none => rw [hf] at hchk; cases hchk
    | some f =>
      rw [hf] at hchk
      cases f with
      | bool a =>
        simp only [Bool.or_eq_true, beq_iff_eq] at hchk
        refine ⟨.bool a, rfl, ?_⟩
        rcases hchk with rfl | rfl
        · exact hb0
        · exact hb1
      | _ => cases hchk
  | boolZero zi =>
    unfold checkBaseSpec at hchk
    dsimp only at hchk
    cases hf : facts.get idx with
    | none => rw [hf] at hchk; cases hchk
    | some f =>
      rw [hf] at hchk
      cases f with
      | bool a =>
        cases hz : zeros[zi]? with
        | none => rw [hz] at hchk; cases hchk
        | some z =>
          rw [hz] at hchk
          dsimp only at hchk
          cases hmf : mulFactorsW nw aw n z 0 #[] (n + 1) with
          | none => rw [hmf] at hchk; cases hchk
          | some p =>
            rw [hmf] at hchk
            obtain ⟨tc, fs⟩ := p
            cases tc with
            | zero =>
              simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hchk
              obtain ⟨⟨hsz, hcur⟩, hmem⟩ := hchk
              have hcm : collectMulFactorsExt nodes z affs = some (0, fs) := by
                unfold collectMulFactorsExt; rw [hn]
                exact mulFactorsW_sound nw aw nodes affs n haffs hnodes (n + 1) z 0 #[] (0, fs) hmf
              have hzmem : z ∈ zeros.toList := by
                have hlt : zi < zeros.size := by
                  cases Nat.lt_or_ge zi zeros.size with
                  | inl h => exact h
                  | inr h => rw [Array.getElem?_eq_none h] at hz; cases hz
                have hzeq : zeros[zi] = z := by rw [Array.getElem?_eq_getElem hlt] at hz; exact Option.some.inj hz
                rw [← hzeq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hlt)
              exact ⟨.bool a, rfl, (hzf z hzmem 0 fs hcm rfl hcur hsz).2.2 a hmem⟩
            | succ _ => cases hchk
      | _ => cases hchk
  | pairZero zi swap =>
    unfold checkBaseSpec at hchk
    dsimp only at hchk
    cases hf : facts.get idx with
    | none => rw [hf] at hchk; cases hchk
    | some f =>
      rw [hf] at hchk
      cases f with
      | pair a b =>
        cases hz : zeros[zi]? with
        | none => rw [hz] at hchk; cases hchk
        | some z =>
          rw [hz] at hchk
          dsimp only at hchk
          cases hmf : mulFactorsW nw aw n z 0 #[] (n + 1) with
          | none => rw [hmf] at hchk; cases hchk
          | some p =>
            rw [hmf] at hchk
            obtain ⟨tc, fs⟩ := p
            cases tc with
            | zero =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hchk
              obtain ⟨⟨hsz, hcur⟩, hab⟩ := hchk
              have hcm : collectMulFactorsExt nodes z affs = some (0, fs) := by
                unfold collectMulFactorsExt; rw [hn]
                exact mulFactorsW_sound nw aw nodes affs n haffs hnodes (n + 1) z 0 #[] (0, fs) hmf
              have hzmem : z ∈ zeros.toList := by
                cases Nat.lt_or_ge zi zeros.size with
                | inl hlt =>
                  have hzeq : zeros[zi] = z := by rw [Array.getElem?_eq_getElem hlt] at hz; exact Option.some.inj hz
                  rw [← hzeq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hlt)
                | inr hge => rw [Array.getElem?_eq_none hge] at hz; cases hz
              obtain ⟨hp01, hp10, _⟩ := hzf z hzmem 0 fs hcm rfl hcur hsz
              refine ⟨.pair a b, rfl, ?_⟩
              cases swap with
              | true =>
                simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hab
                rw [← hab.1, ← hab.2]; exact hp10
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hab
                rw [← hab.1, ← hab.2]; exact hp01
            | succ _ => cases hchk
      | _ => cases hchk

theorem checkBaseList_sound {nodes : Array NodeView} {affs : Array (Option Affine)}
    {zeros : Array Nat} {nw : Radix16 NodeView} {aw : Radix16 (Option Affine)} {n : Nat}
    (hn : nodes.size = n) (haffs : ∀ j < n, affs[j]?.join = aw.getD j none)
    (hnodes : ∀ j < n, ∀ v, nw.get j = some v → nodes[j]? = some v)
    (facts : Radix16 DFact) :
    ∀ (base : Nat) (specs : List BaseSpec),
      checkBaseList nw aw n zeros facts base specs = true →
      ∀ idx, base ≤ idx → idx < base + specs.length →
        ∃ f, facts.get idx = some f ∧
          f.Holds (sortPairs (scanOut nodes zeros affs none).1) rawMapEmpty rawMapEmpty
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | base, s :: rest, hchk, idx, hlo, hhi => by
    simp only [checkBaseList, Bool.and_eq_true] at hchk
    by_cases heq : idx = base
    · subst heq
      exact checkBaseSpec_sound hn haffs hnodes facts idx s hchk.1
    · exact checkBaseList_sound hn haffs hnodes facts (base + 1) rest hchk.2 idx (by omega)
        (by simp at hhi; omega)

/-! ## Indexed Round-Batched Derivation Checker -/

/-- One indexed derivation step whose premises are read in `O(1)` from `facts : Radix16 DFact`. -/
inductive DerivStep where
  | r3Bool (pairIdx bpIdx bqIdx : Nat)
  | r3LeL  (pairIdx bpIdx bqIdx : Nat)
  | r3LeR  (pairIdx bpIdx bqIdx : Nat)
  | zwoDir (pairIdx : Nat)
  | zwoTr  (z1Idx z2Idx : Nat)
  deriving DecidableEq, Repr

/-- Verify one indexed step outputting `facts.get cur`, using only premises `< limit`. -/
def checkDerivStep (facts : Radix16 DFact) (limit cur : Nat) : DerivStep → Bool
  | .r3Bool pi bi qi =>
    decide (pi < limit) && decide (bi < limit) && decide (qi < limit) &&
    match facts.get pi, facts.get bi, facts.get qi, facts.get cur with
    | some (.pair p q), some (.bool p'), some (.bool q'), some (.bool s) =>
      p == p' && q == q' && r3ShapeB p q && s == p.add q
    | _, _, _, _ => false
  | .r3LeL pi bi qi =>
    decide (pi < limit) && decide (bi < limit) && decide (qi < limit) &&
    match facts.get pi, facts.get bi, facts.get qi, facts.get cur with
    | some (.pair p q), some (.bool p'), some (.bool q'), some (.le a s) =>
      p == p' && q == q' && a == p && r3ShapeB p q && s == p.add q
    | _, _, _, _ => false
  | .r3LeR pi bi qi =>
    decide (pi < limit) && decide (bi < limit) && decide (qi < limit) &&
    match facts.get pi, facts.get bi, facts.get qi, facts.get cur with
    | some (.pair p q), some (.bool p'), some (.bool q'), some (.le a s) =>
      p == p' && q == q' && a == q && r3ShapeB p q && s == p.add q
    | _, _, _, _ => false
  | .zwoDir pi =>
    decide (pi < limit) &&
    match facts.get pi, facts.get cur with
    | some (.pair a b), some (.zwo s c) =>
      isOneMinusVar? a == some s && isSingleVar? b == some c
    | _, _ => false
  | .zwoTr z1i z2i =>
    decide (z1i < limit) && decide (z2i < limit) &&
    match facts.get z1i, facts.get z2i, facts.get cur with
    | some (.zwo s p), some (.zwo p' c), some (.zwo s' c') =>
      p == p' && s == s' && c == c'
    | _, _, _ => false

/-- Verify one parallel round of steps against indices `cur, cur + 1, ...`, all citing `< limit`. -/
def checkRound (facts : Radix16 DFact) (limit : Nat) : Nat → List DerivStep → Bool
  | _, [] => true
  | cur, s :: rest =>
    checkDerivStep facts limit cur s && checkRound facts limit (cur + 1) rest

/-- Verify all rounds sequentially, advancing `limit` after each round. -/
def checkRounds (facts : Radix16 DFact) : Nat → List (List DerivStep) → Bool
  | _, [] => true
  | limit, r :: rs =>
    checkRound facts limit limit r && checkRounds facts (limit + r.length) rs

/-- Total number of facts covered by `nBase` base specs plus all derivation rounds. -/
def totalRoundFacts (nBase : Nat) (rounds : List (List DerivStep)) : Nat :=
  nBase + (rounds.map List.length).sum

private theorem checkDerivStep_not_pair {facts : Radix16 DFact} {limit cur : Nat} {s : DerivStep}
    (hc : checkDerivStep facts limit cur s = true) :
    ∀ f, facts.get cur = some f → f.isPair = false := by
  intro f hf
  cases s <;> unfold checkDerivStep at hc <;> rw [hf] at hc <;>
    cases f <;> simp at hc <;> rfl

private theorem checkDerivStep_fire {st : BuildState} {le zwo : LeMap} {o : BStepOut}
    (hpost : Post1 st le zwo false o) {facts : Radix16 DFact} {limit cur : Nat}
    (hK : ∀ idx < limit, ∀ f, facts.get idx = some f → f.Holds st le zwo)
    {s : DerivStep} (hc : checkDerivStep facts limit cur s = true) :
    ∃ f, facts.get cur = some f ∧ f.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2 := by
  cases s with
  | r3Bool pi bi qi =>
    unfold checkDerivStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hpi, hbi⟩, hqi⟩, hm⟩ := hc
    cases hfp : facts.get pi with
    | none => rw [hfp] at hm; cases hm
    | some fp =>
      rw [hfp] at hm; cases fp with
      | pair p q =>
        cases hfb : facts.get bi with
        | none => rw [hfb] at hm; cases hm
        | some fb =>
          rw [hfb] at hm; cases fb with
          | bool p' =>
            cases hfq : facts.get qi with
            | none => rw [hfq] at hm; cases hm
            | some fq =>
              rw [hfq] at hm; cases fq with
              | bool q' =>
                cases hfc : facts.get cur with
                | none => rw [hfc] at hm; cases hm
                | some fc =>
                  rw [hfc] at hm; cases fc with
                  | bool s =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hm
                    obtain ⟨⟨⟨rfl, rfl⟩, hsh⟩, rfl⟩ := hm
                    exact ⟨.bool (p.add q), rfl,
                      (hpost.2.2.2.2 p q ⟨hK pi hpi _ hfp, hK bi hbi _ hfb, hK qi hqi _ hfq, r3ShapeB_spec hsh⟩).1⟩
                  | _ => cases hm
              | _ => cases hm
          | _ => cases hm
      | _ => cases hm
  | r3LeL pi bi qi =>
    unfold checkDerivStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hpi, hbi⟩, hqi⟩, hm⟩ := hc
    cases hfp : facts.get pi with
    | none => rw [hfp] at hm; cases hm
    | some fp =>
      rw [hfp] at hm; cases fp with
      | pair p q =>
        cases hfb : facts.get bi with
        | none => rw [hfb] at hm; cases hm
        | some fb =>
          rw [hfb] at hm; cases fb with
          | bool p' =>
            cases hfq : facts.get qi with
            | none => rw [hfq] at hm; cases hm
            | some fq =>
              rw [hfq] at hm; cases fq with
              | bool q' =>
                cases hfc : facts.get cur with
                | none => rw [hfc] at hm; cases hm
                | some fc =>
                  rw [hfc] at hm; cases fc with
                  | le a s =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hm
                    obtain ⟨⟨⟨⟨hp', hq'⟩, ha⟩, hsh⟩, hs⟩ := hm
                    subst hp' hq' ha hs
                    exact ⟨.le a (a.add q), rfl,
                      (hpost.2.2.2.2 a q ⟨hK pi hpi _ hfp, hK bi hbi _ hfb, hK qi hqi _ hfq, r3ShapeB_spec hsh⟩).2.1⟩
                  | _ => cases hm
              | _ => cases hm
          | _ => cases hm
      | _ => cases hm
  | r3LeR pi bi qi =>
    unfold checkDerivStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hpi, hbi⟩, hqi⟩, hm⟩ := hc
    cases hfp : facts.get pi with
    | none => rw [hfp] at hm; cases hm
    | some fp =>
      rw [hfp] at hm; cases fp with
      | pair p q =>
        cases hfb : facts.get bi with
        | none => rw [hfb] at hm; cases hm
        | some fb =>
          rw [hfb] at hm; cases fb with
          | bool p' =>
            cases hfq : facts.get qi with
            | none => rw [hfq] at hm; cases hm
            | some fq =>
              rw [hfq] at hm; cases fq with
              | bool q' =>
                cases hfc : facts.get cur with
                | none => rw [hfc] at hm; cases hm
                | some fc =>
                  rw [hfc] at hm; cases fc with
                  | le a s =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hm
                    obtain ⟨⟨⟨⟨hp', hq'⟩, ha⟩, hsh⟩, hs⟩ := hm
                    subst hp' hq' ha hs
                    exact ⟨.le a (p.add a), rfl,
                      (hpost.2.2.2.2 p a ⟨hK pi hpi _ hfp, hK bi hbi _ hfb, hK qi hqi _ hfq, r3ShapeB_spec hsh⟩).2.2⟩
                  | _ => cases hm
              | _ => cases hm
          | _ => cases hm
      | _ => cases hm
  | zwoDir pi =>
    unfold checkDerivStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hpi, hm⟩ := hc
    cases hfp : facts.get pi with
    | none => rw [hfp] at hm; cases hm
    | some fp =>
      rw [hfp] at hm; cases fp with
      | pair a b =>
        cases hfc : facts.get cur with
        | none => rw [hfc] at hm; cases hm
        | some fc =>
          rw [hfc] at hm; cases fc with
          | zwo s c =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hm
            exact ⟨.zwo s c, rfl, hpost.2.1 a b s c (hK pi hpi _ hfp) hm.1 hm.2⟩
          | _ => cases hm
      | _ => cases hm
  | zwoTr z1i z2i =>
    unfold checkDerivStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hz1, hz2⟩, hm⟩ := hc
    cases hf1 : facts.get z1i with
    | none => rw [hf1] at hm; cases hm
    | some f1 =>
      rw [hf1] at hm; cases f1 with
      | zwo s p =>
        cases hf2 : facts.get z2i with
        | none => rw [hf2] at hm; cases hm
        | some f2 =>
          rw [hf2] at hm; cases f2 with
          | zwo p' c =>
            cases hfc : facts.get cur with
            | none => rw [hfc] at hm; cases hm
            | some fc =>
              rw [hfc] at hm; cases fc with
              | zwo s' c' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hm
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
                exact ⟨.zwo s c, rfl, hpost.2.2.1 s p c (hK z1i hz1 _ hf1) (hK z2i hz2 _ hf2)⟩
              | _ => cases hm
          | _ => cases hm
      | _ => cases hm

private theorem checkDerivStep_closed {st : BuildState} {le zwo : LeMap} {o : BStepOut}
    (hpost : Post1 st le zwo false o) (hch : o.1 = false) {facts : Radix16 DFact} {limit cur : Nat}
    (hK : ∀ idx < limit, ∀ f, facts.get idx = some f → f.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2)
    (hKp : ∀ idx < limit, ∀ f, facts.get idx = some f → f.isPair = true → f.Holds st le zwo)
    {s : DerivStep} (hc : checkDerivStep facts limit cur s = true) :
    ∃ f, facts.get cur = some f ∧ f.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2 := by
  have hnf := (hpost.1.nf hch).2
  have hb : ∀ idx < limit, ∀ a, facts.get idx = some (.bool a) → StHasBool st a :=
    fun idx hlt a ha => hnf.1 a (hK idx hlt _ ha)
  cases s with
  | r3Bool pi bi qi =>
    unfold checkDerivStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hpi, hbi⟩, hqi⟩, hm⟩ := hc
    cases hfp : facts.get pi with
    | none => rw [hfp] at hm; cases hm
    | some fp =>
      rw [hfp] at hm; cases fp with
      | pair p q =>
        cases hfb : facts.get bi with
        | none => rw [hfb] at hm; cases hm
        | some fb =>
          rw [hfb] at hm; cases fb with
          | bool p' =>
            cases hfq : facts.get qi with
            | none => rw [hfq] at hm; cases hm
            | some fq =>
              rw [hfq] at hm; cases fq with
              | bool q' =>
                cases hfc : facts.get cur with
                | none => rw [hfc] at hm; cases hm
                | some fc =>
                  rw [hfc] at hm; cases fc with
                  | bool s =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hm
                    obtain ⟨⟨⟨rfl, rfl⟩, hsh⟩, rfl⟩ := hm
                    exact ⟨.bool (p.add q), rfl,
                      (hpost.2.2.2.2 p q ⟨hKp pi hpi _ hfp rfl, hb bi hbi _ hfb, hb qi hqi _ hfq, r3ShapeB_spec hsh⟩).1⟩
                  | _ => cases hm
              | _ => cases hm
          | _ => cases hm
      | _ => cases hm
  | r3LeL pi bi qi =>
    unfold checkDerivStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hpi, hbi⟩, hqi⟩, hm⟩ := hc
    cases hfp : facts.get pi with
    | none => rw [hfp] at hm; cases hm
    | some fp =>
      rw [hfp] at hm; cases fp with
      | pair p q =>
        cases hfb : facts.get bi with
        | none => rw [hfb] at hm; cases hm
        | some fb =>
          rw [hfb] at hm; cases fb with
          | bool p' =>
            cases hfq : facts.get qi with
            | none => rw [hfq] at hm; cases hm
            | some fq =>
              rw [hfq] at hm; cases fq with
              | bool q' =>
                cases hfc : facts.get cur with
                | none => rw [hfc] at hm; cases hm
                | some fc =>
                  rw [hfc] at hm; cases fc with
                  | le a s =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hm
                    obtain ⟨⟨⟨⟨hp', hq'⟩, ha⟩, hsh⟩, hs⟩ := hm
                    subst hp' hq' ha hs
                    exact ⟨.le a (a.add q), rfl,
                      (hpost.2.2.2.2 a q ⟨hKp pi hpi _ hfp rfl, hb bi hbi _ hfb, hb qi hqi _ hfq, r3ShapeB_spec hsh⟩).2.1⟩
                  | _ => cases hm
              | _ => cases hm
          | _ => cases hm
      | _ => cases hm
  | r3LeR pi bi qi =>
    unfold checkDerivStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hpi, hbi⟩, hqi⟩, hm⟩ := hc
    cases hfp : facts.get pi with
    | none => rw [hfp] at hm; cases hm
    | some fp =>
      rw [hfp] at hm; cases fp with
      | pair p q =>
        cases hfb : facts.get bi with
        | none => rw [hfb] at hm; cases hm
        | some fb =>
          rw [hfb] at hm; cases fb with
          | bool p' =>
            cases hfq : facts.get qi with
            | none => rw [hfq] at hm; cases hm
            | some fq =>
              rw [hfq] at hm; cases fq with
              | bool q' =>
                cases hfc : facts.get cur with
                | none => rw [hfc] at hm; cases hm
                | some fc =>
                  rw [hfc] at hm; cases fc with
                  | le a s =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hm
                    obtain ⟨⟨⟨⟨hp', hq'⟩, ha⟩, hsh⟩, hs⟩ := hm
                    subst hp' hq' ha hs
                    exact ⟨.le a (p.add a), rfl,
                      (hpost.2.2.2.2 p a ⟨hKp pi hpi _ hfp rfl, hb bi hbi _ hfb, hb qi hqi _ hfq, r3ShapeB_spec hsh⟩).2.2⟩
                  | _ => cases hm
              | _ => cases hm
          | _ => cases hm
      | _ => cases hm
  | zwoDir pi =>
    unfold checkDerivStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hpi, hm⟩ := hc
    cases hfp : facts.get pi with
    | none => rw [hfp] at hm; cases hm
    | some fp =>
      rw [hfp] at hm; cases fp with
      | pair a b =>
        cases hfc : facts.get cur with
        | none => rw [hfc] at hm; cases hm
        | some fc =>
          rw [hfc] at hm; cases fc with
          | zwo s c =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hm
            exact ⟨.zwo s c, rfl, hpost.2.1 a b s c (hKp pi hpi _ hfp rfl) hm.1 hm.2⟩
          | _ => cases hm
      | _ => cases hm
  | zwoTr z1i z2i =>
    unfold checkDerivStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hz1, hz2⟩, hm⟩ := hc
    cases hf1 : facts.get z1i with
    | none => rw [hf1] at hm; cases hm
    | some f1 =>
      rw [hf1] at hm; cases f1 with
      | zwo s p =>
        cases hf2 : facts.get z2i with
        | none => rw [hf2] at hm; cases hm
        | some f2 =>
          rw [hf2] at hm; cases f2 with
          | zwo p' c =>
            cases hfc : facts.get cur with
            | none => rw [hfc] at hm; cases hm
            | some fc =>
              rw [hfc] at hm; cases fc with
              | zwo s' c' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hm
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm
                exact ⟨.zwo s c, rfl, hpost.2.2.2.1 hch s p c (hK z1i hz1 _ hf1) (hK z2i hz2 _ hf2)⟩
              | _ => cases hm
          | _ => cases hm
      | _ => cases hm

private theorem checkRound_fire {st : BuildState} {le zwo : LeMap} {o : BStepOut}
    (hpost : Post1 st le zwo false o) {facts : Radix16 DFact} {limit : Nat}
    (hK : ∀ idx < limit, ∀ f, facts.get idx = some f → f.Holds st le zwo) :
    ∀ (cur : Nat) (steps : List DerivStep), checkRound facts limit cur steps = true →
      ∀ idx, cur ≤ idx → idx < cur + steps.length →
        ∃ f, facts.get idx = some f ∧ f.isPair = false ∧ f.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | cur, s :: rest, hc, idx, hlo, hhi => by
    simp only [checkRound, Bool.and_eq_true] at hc
    by_cases heq : idx = cur
    · subst heq
      obtain ⟨f, hf, hholds⟩ := checkDerivStep_fire hpost hK hc.1
      exact ⟨f, hf, checkDerivStep_not_pair hc.1 f hf, hholds⟩
    · exact checkRound_fire hpost hK (cur + 1) rest hc.2 idx (by omega) (by simp at hhi; omega)

private theorem checkRound_closed {st : BuildState} {le zwo : LeMap} {o : BStepOut}
    (hpost : Post1 st le zwo false o) (hch : o.1 = false) {facts : Radix16 DFact} {limit : Nat}
    (hK : ∀ idx < limit, ∀ f, facts.get idx = some f → f.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2)
    (hKp : ∀ idx < limit, ∀ f, facts.get idx = some f → f.isPair = true → f.Holds st le zwo) :
    ∀ (cur : Nat) (steps : List DerivStep), checkRound facts limit cur steps = true →
      ∀ idx, cur ≤ idx → idx < cur + steps.length →
        ∃ f, facts.get idx = some f ∧ f.isPair = false ∧ f.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | cur, s :: rest, hc, idx, hlo, hhi => by
    simp only [checkRound, Bool.and_eq_true] at hc
    by_cases heq : idx = cur
    · subst heq
      obtain ⟨f, hf, hholds⟩ := checkDerivStep_closed hpost hch hK hKp hc.1
      exact ⟨f, hf, checkDerivStep_not_pair hc.1 f hf, hholds⟩
    · exact checkRound_closed hpost hch hK hKp (cur + 1) rest hc.2 idx (by omega) (by simp at hhi; omega)

private theorem closure_rounds {st : BuildState} {le zwo : LeMap} {o : BStepOut}
    (hpost : Post1 st le zwo false o) (hch : o.1 = false) {facts : Radix16 DFact} :
    ∀ (rs : List (List DerivStep)) (limit : Nat),
      (∀ idx < limit, ∀ f, facts.get idx = some f → f.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2) →
      (∀ idx < limit, ∀ f, facts.get idx = some f → f.isPair = true → f.Holds st le zwo) →
      checkRounds facts limit rs = true →
      ∀ idx < totalRoundFacts limit rs,
        ∀ f, facts.get idx = some f → f.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2
  | [], limit, hK, _, _, idx, hlt, f, hf => hK idx (by simpa [totalRoundFacts] using hlt) f hf
  | r :: rs, limit, hK, hKp, hc, idx, hlt, f, hf => by
    simp only [checkRounds, Bool.and_eq_true] at hc
    have hK' : ∀ i < limit + r.length, ∀ g, facts.get i = some g →
        g.Holds o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2 := by
      intro i hi g hg
      by_cases hil : i < limit
      · exact hK i hil g hg
      · obtain ⟨g', hg', _, hholds⟩ := checkRound_closed hpost hch hK hKp limit r hc.1 i (by omega) hi
        rw [hg] at hg'; cases hg'; exact hholds
    have hKp' : ∀ i < limit + r.length, ∀ g, facts.get i = some g →
        g.isPair = true → g.Holds st le zwo := by
      intro i hi g hg hgp
      by_cases hil : i < limit
      · exact hKp i hil g hg hgp
      · obtain ⟨g', hg', hnp, _⟩ := checkRound_closed hpost hch hK hKp limit r hc.1 i (by omega) hi
        rw [hg] at hg'; cases hg'; rw [hnp] at hgp; cases hgp
    have hlt' : idx < totalRoundFacts (limit + r.length) rs := by
      unfold totalRoundFacts at hlt ⊢
      simp only [List.map_cons, List.sum_cons] at hlt
      omega
    exact closure_rounds hpost hch rs (limit + r.length) hK' hKp' hc.2 idx hlt' f hf

private theorem fixpoint_rounds (ao : Option Nat) (bpl bal zf : Nat) (tz : Array (Nat × Nat × Nat))
    (lz : Array Affine) (facts : Radix16 DFact) (nBase : Nat) :
    ∀ (fuel : Nat) (isFirst : Bool) (pzl pbc : Nat) (st : BuildState) (le zwo : LeMap)
      (limit : Nat) (rs : List (List DerivStep)),
      Good st le zwo →
      (∀ idx < nBase, ∀ f, facts.get idx = some f → f.Holds st le zwo) →
      (∀ idx < limit, ∀ f, facts.get idx = some f → f.Holds st le zwo) →
      (∀ idx < limit, ∀ f, facts.get idx = some f → f.isPair = true → idx < nBase) →
      checkRounds facts limit rs = true → rs.length ≤ fuel →
      ∀ o, buildInnerFixpoint ao bpl bal zf tz lz fuel isFirst pzl pbc st le zwo = o →
      ∀ idx < totalRoundFacts limit rs, ∀ f, facts.get idx = some f → f.Holds o.1 o.2.1 o.2.2
  | 0, _, _, _, st, le, zwo, limit, rs, _, _, hK, _, _, hlen, o, ho => by
    intro idx hlt f hf
    have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrs
    rw [← ho]
    exact hK idx (by simpa [totalRoundFacts] using hlt) f hf
  | fuel + 1, isFirst, pzl, pbc, st, le, zwo, limit, rs, hg, hB, hK, hKp, hc, hlen, o, ho => by
    unfold buildInnerFixpoint at ho
    have hpost := buildInnerStep_post ao bpl bal zf tz lz isFirst pzl pbc st le zwo hg
    generalize buildInnerStep ao bpl bal zf tz lz isFirst pzl pbc st le zwo = o' at hpost ho
    obtain ⟨ch, pzl', pbc', st', le', zwo'⟩ := o'
    dsimp only at hpost ho
    have hsr := hpost.1
    have hB' : ∀ idx < nBase, ∀ f, facts.get idx = some f → f.Holds st' le' zwo' :=
      fun idx hlt f hf => (hB idx hlt f hf).mono hsr.mono hsr.leM hsr.zwoM
    have hK' : ∀ idx < limit, ∀ f, facts.get idx = some f → f.Holds st' le' zwo' :=
      fun idx hlt f hf => (hK idx hlt f hf).mono hsr.mono hsr.leM hsr.zwoM
    cases rs with
    | nil =>
      split at ho
      · exact fixpoint_rounds ao bpl bal zf tz lz facts nBase fuel false pzl' pbc' st' le' zwo'
          limit [] hsr.good hB' hK' hKp rfl (Nat.zero_le _) o ho
      · subst ho
        intro idx hlt f hf
        exact hK' idx (by simpa [totalRoundFacts] using hlt) f hf
    | cons r rs =>
      simp only [checkRounds, Bool.and_eq_true] at hc
      have hK2 : ∀ i < limit + r.length, ∀ g, facts.get i = some g → g.Holds st' le' zwo' := by
        intro i hi g hg
        by_cases hil : i < limit
        · exact hK' i hil g hg
        · obtain ⟨g', hg', _, hholds⟩ := checkRound_fire hpost hK limit r hc.1 i (by omega) hi
          rw [hg] at hg'; cases hg'; exact hholds
      have hKp2 : ∀ i < limit + r.length, ∀ g, facts.get i = some g → g.isPair = true → i < nBase := by
        intro i hi g hg hgp
        by_cases hil : i < limit
        · exact hKp i hil g hg hgp
        · obtain ⟨g', hg', hnp, _⟩ := checkRound_fire hpost hK limit r hc.1 i (by omega) hi
          rw [hg] at hg'; cases hg'; rw [hnp] at hgp; cases hgp
      split at ho
      · intro idx hlt f hf
        have hlt' : idx < totalRoundFacts (limit + r.length) rs := by
          unfold totalRoundFacts at hlt ⊢; simp only [List.map_cons, List.sum_cons] at hlt; omega
        exact fixpoint_rounds ao bpl bal zf tz lz facts nBase fuel false pzl' pbc' st' le' zwo'
          (limit + r.length) rs hsr.good hB' hK2 hKp2 hc.2 (by simp at hlen; omega) o ho idx hlt' f hf
      · rename_i hch
        subst ho
        have hch' : ch = false := by simpa using hch
        intro idx hlt f hf
        have hlt' : idx < totalRoundFacts (limit + r.length) rs := by
          unfold totalRoundFacts at hlt ⊢; simp only [List.map_cons, List.sum_cons] at hlt; omega
        exact closure_rounds hpost hch' rs (limit + r.length) hK2
          (fun i hi g hg hgp => hB i (hKp2 i hi g hg hgp) g hg) hc.2 idx hlt' f hf

/-- **Headline round-batched derivation soundness:** every index `< totalRoundFacts baseSpecs.length rounds`
in `facts` holds at `scanFixOut none (scanOut nodes zeros affs none)`. -/
theorem build_facts_of_rounds {nodes : Array NodeView} {affs : Array (Option Affine)}
    {zeros : Array Nat} {nw : Radix16 NodeView} {aw : Radix16 (Option Affine)} {n : Nat}
    (hn : nodes.size = n) (haffs : ∀ j < n, affs[j]?.join = aw.getD j none)
    (hnodes : ∀ j < n, ∀ v, nw.get j = some v → nodes[j]? = some v)
    (facts : Radix16 DFact) (baseSpecs : List BaseSpec) (rounds : List (List DerivStep))
    (hbase : checkBaseList nw aw n zeros facts 0 baseSpecs = true)
    (hrounds : checkRounds facts baseSpecs.length rounds = true)
    (hlen : rounds.length ≤ 128) :
    ∀ idx < totalRoundFacts baseSpecs.length rounds, ∀ f, facts.get idx = some f →
      f.Holds (scanFixOut none (scanOut nodes zeros affs none)).1
        (scanFixOut none (scanOut nodes zeros affs none)).2.1
        (scanFixOut none (scanOut nodes zeros affs none)).2.2 := by
  have hi0 := (scanOut_sortPairs_facts nodes zeros affs).1
  have hB : ∀ idx < baseSpecs.length, ∀ f, facts.get idx = some f →
      f.Holds (sortPairs (scanOut nodes zeros affs none).1) rawMapEmpty rawMapEmpty := by
    intro idx hlt f hf
    obtain ⟨f', hf', hholds⟩ := checkBaseList_sound hn haffs hnodes facts 0 baseSpecs hbase idx (Nat.zero_le _) (by simpa using hlt)
    rw [hf] at hf'; cases hf'; exact hholds
  exact fixpoint_rounds none _ _ _ _ _ facts baseSpecs.length 128 true 0 0 _ rawMapEmpty rawMapEmpty
    baseSpecs.length rounds ⟨hi0, mapSetWF_empty, mapBd_empty _, mapSetWF_empty⟩
    hB hB (fun _ hlt _ _ _ => hlt) hrounds hlen _ rfl

/-! ## Symmetric `disjAdj` Edges for Arbitrary (Possibly Derived) Boolean Affines -/

private theorem disjAdj_sorted_and_mem (st : BuildState) (tg : Std.HashMap.Raw Nat (Array (Nat × Nat)))
    (hi : BSInv st) {d3 : Array (Array Nat)}
    (hd3 : d3 = (forIn tg (forIn st.prodPairs (forIn st.prodPairs (Array.replicate st.affs.size #[]) (BI.loop2 st)).run (BI.loop3 st)).run BI.loop5).run)
    {i j : Nat} (h : AdjHas d3 i j) (hlt : i < st.affs.size) :
    ((d3.map sortedDedup)[i]!).toList.Pairwise (· < ·) ∧ j ∈ ((d3.map sortedDedup)[i]!).toList := by
  have hsz : d3.size = st.affs.size := by rw [hd3]; exact disjAdj_d3_size st tg hi
  have hmap : (d3.map sortedDedup)[i]! = sortedDedup d3[i]! := by
    have hlt1 : i < (d3.map sortedDedup).size := by simp [hsz, hlt]
    have hlt2 : i < d3.size := by omega
    rw [getElem!_pos _ i hlt1, getElem!_pos _ i hlt2, Array.getElem_map]
  rw [hmap]
  exact ⟨(sortedDedup_spec _).1, ((sortedDedup_spec _).2 j).mpr h⟩

/-- Symmetric `disjAdj` edge from a base two-factor zero `p * q = 0` where both `p` and `q` are
boolean in the post-fixpoint state (possibly derived during the fixpoint). -/
theorem build_disjAdj_direct {nodes : Array NodeView} {zeros : Array Nat}
    {affs : Array (Option Affine)} {z : Nat} (hz : z ∈ zeros.toList)
    {fs : Array Affine} (hcm : collectMulFactorsExt nodes z affs = some (0, fs))
    (hcur : fs.all Affine.isCurOnly = true) (hsz : fs.size = 2)
    (swap : Bool)
    (hpc : (if swap then fs[1]! else fs[0]!).c = 0)
    (hqc : (if swap then fs[0]! else fs[1]!).c = 0)
    (hpne : (if swap then fs[1]! else fs[0]!).terms.isEmpty = false)
    (hqne : (if swap then fs[0]! else fs[1]!).terms.isEmpty = false)
    (hbp : StHasBool (scanFixOut none (scanOut nodes zeros affs none)).1 (if swap then fs[1]! else fs[0]!))
    (hbq : StHasBool (scanFixOut none (scanOut nodes zeros affs none)).1 (if swap then fs[0]! else fs[1]!)) :
    let ba := BoolAnalysis.build nodes zeros affs
    let p := if swap then fs[1]! else fs[0]!
    let q := if swap then fs[0]! else fs[1]!
    (∀ sa tc, ba.internMap[p]? = some sa → ba.internMap[q]? = some tc →
      (ba.disjAdj[sa]!).toList.Pairwise (· < ·) ∧ tc ∈ (ba.disjAdj[sa]!).toList) ∧
    (∀ sa tc, ba.internMap[q]? = some sa → ba.internMap[p]? = some tc →
      (ba.disjAdj[sa]!).toList.Pairwise (· < ·) ∧ tc ∈ (ba.disjAdj[sa]!).toList) := by
  have hF := build_final nodes zeros affs (scanOut_bsInv nodes zeros affs)
  let fo := scanFixOut none (scanOut nodes zeros affs none)
  let p := if swap then fs[1]! else fs[0]!
  let q := if swap then fs[0]! else fs[1]!
  have hmain : (BoolAnalysis.build nodes zeros affs).internMap = fo.1.internMap ∧
      (BoolAnalysis.build nodes zeros affs).affs = fo.1.affs ∧
      (BoolAnalysis.build nodes zeros affs).isBool = fo.1.isBool →
      (∀ sa tc, (BoolAnalysis.build nodes zeros affs).internMap[p]? = some sa →
        (BoolAnalysis.build nodes zeros affs).internMap[q]? = some tc →
        ((BoolAnalysis.build nodes zeros affs).disjAdj[sa]!).toList.Pairwise (· < ·) ∧
          tc ∈ ((BoolAnalysis.build nodes zeros affs).disjAdj[sa]!).toList) ∧
      (∀ sa tc, (BoolAnalysis.build nodes zeros affs).internMap[q]? = some sa →
        (BoolAnalysis.build nodes zeros affs).internMap[p]? = some tc →
        ((BoolAnalysis.build nodes zeros affs).disjAdj[sa]!).toList.Pairwise (· < ·) ∧
          tc ∈ ((BoolAnalysis.build nodes zeros affs).disjAdj[sa]!).toList) := by
    refine build_decomp nodes zeros affs (fun ba =>
      ba.internMap = fo.1.internMap ∧ ba.affs = fo.1.affs ∧ ba.isBool = fo.1.isBool →
      (∀ sa tc, ba.internMap[p]? = some sa → ba.internMap[q]? = some tc →
        (ba.disjAdj[sa]!).toList.Pairwise (· < ·) ∧ tc ∈ (ba.disjAdj[sa]!).toList) ∧
      (∀ sa tc, ba.internMap[q]? = some sa → ba.internMap[p]? = some tc →
        (ba.disjAdj[sa]!).toList.Pairwise (· < ·) ∧ tc ∈ (ba.disjAdj[sa]!).toList)) ?_
    intro s1 rz bp bl zf out d1 d2 d3 tagEqs vb vl1 le2 leVec va mb gv vps hs1 hrz hout hd1 hd2 htg
      hd3 _ _ _ _ heq
    subst hs1 hrz hout
    obtain ⟨hiB, hzB⟩ := base_facts nodes affs zeros _ bsInv_s1
    obtain ⟨hiF, hmF⟩ := buildInnerFixpoint_reach_empty none bp bl zf _ _ 128 true 0 0 _ hiB
    generalize hst : (buildInnerFixpoint none bp bl zf _ _ 128 true 0 0 _ rawMapEmpty rawMapEmpty) = out
      at hiF hmF hd1 hd2 htg hd3 heq ⊢
    obtain ⟨hI, _, hB⟩ := heq
    have hpair : StHasPair out.1 p q := by
      obtain ⟨hp01, hp10, _⟩ := hzB z hz 0 fs hcm rfl hcur hsz
      cases swap with
      | false => exact hp01.mono hmF
      | true => exact hp10.mono hmF
    obtain ⟨pi, qi, hpi, hqi, hmem⟩ := hpair
    obtain ⟨hpiLt, hpiA⟩ := hiF.intern_sound _ _ hpi
    obtain ⟨hqiLt, hqiA⟩ := hiF.intern_sound _ _ hqi
    obtain ⟨pi', hpi', hpb⟩ := hbp
    rw [← hI] at hpi'; rw [hpi] at hpi'; cases hpi'; rw [← hB] at hpb
    obtain ⟨qi', hqi', hqb⟩ := hbq
    rw [← hI] at hqi'; rw [hqi] at hqi'; cases hqi'; rw [← hB] at hqb
    have hpa : boolIdOf out.1 pi = some pi := by unfold boolIdOf; simp [hpb]
    have hqa : boolIdOf out.1 qi = some qi := by unfold boolIdOf; simp [hqb]
    have h1 := disjAdj_d1_direct_pair out.1 hiF hmem (by rw [hpiA]; exact hpc)
      (by rw [hqiA]; exact hqc) (by rw [hpiA]; exact hpne) (by rw [hqiA]; exact hqne) hpa hqa
    have h3a := disjAdj_d3_mono out.1 tagEqs hiF (disjAdj_d2_mono out.1 hiF h1.1)
    have h3b := disjAdj_d3_mono out.1 tagEqs hiF (disjAdj_d2_mono out.1 hiF h1.2)
    have hd3eq : d3 = (forIn tagEqs (forIn out.1.prodPairs
        (forIn out.1.prodPairs (Array.replicate out.1.affs.size #[]) (BI.loop2 out.1)).run
        (BI.loop3 out.1)).run BI.loop5).run := by rw [hd3, hd2, hd1]
    rw [← hd3eq] at h3a h3b
    dsimp only
    refine ⟨fun sa tc hsa htc => ?_, fun sa tc hsa htc => ?_⟩
    · rw [hpi] at hsa; cases hsa; rw [hqi] at htc; cases htc
      exact disjAdj_sorted_and_mem out.1 tagEqs hiF hd3eq h3a hpiLt
    · rw [hqi] at hsa; cases hsa; rw [hpi] at htc; cases htc
      exact disjAdj_sorted_and_mem out.1 tagEqs hiF hd3eq h3b hqiLt
  exact hmain ⟨hF.internMap, hF.affs, hF.isBool⟩

/-- Symmetric `disjAdj` edge from a base two-factor zero `p * q = 0` via `exclusive_zero` (`BI.loop3`),
where `p` is any boolean affine in the post-fixpoint state and every term of `q` is a current-row
boolean column with uniform coefficient `±1`. -/
theorem build_disjAdj_excl {nodes : Array NodeView} {zeros : Array Nat}
    {affs : Array (Option Affine)} {z : Nat} (hz : z ∈ zeros.toList)
    {fs : Array Affine} (hcm : collectMulFactorsExt nodes z affs = some (0, fs))
    (hcur : fs.all Affine.isCurOnly = true) (hsz : fs.size = 2)
    (swap : Bool)
    (hpc : (if swap then fs[1]! else fs[0]!).c = 0)
    (hqc : (if swap then fs[0]! else fs[1]!).c = 0)
    (hq2 : 2 ≤ (if swap then fs[0]! else fs[1]!).terms.size)
    (hfc : (if swap then fs[0]! else fs[1]!).terms[0]!.2 = 1 ∨
      (if swap then fs[0]! else fs[1]!).terms[0]!.2 = GOLDILOCKS_P_MINUS_1)
    (hbp : StHasBool (scanFixOut none (scanOut nodes zeros affs none)).1 (if swap then fs[1]! else fs[0]!))
    (hqterms : ∀ t ∈ (if swap then fs[0]! else fs[1]!).terms.toList,
      t.1 % 2 = 0 ∧ t.2 = (if swap then fs[0]! else fs[1]!).terms[0]!.2 ∧
      StHasBool (scanFixOut none (scanOut nodes zeros affs none)).1 (Affine.mainCur (t.1 / 2)))
    {w : Nat} (hw : w ∈ (if swap then fs[0]! else fs[1]!).terms.toList.map (·.1 / 2))
    (hne : Affine.mainCur w ≠ (if swap then fs[1]! else fs[0]!)) :
    let ba := BoolAnalysis.build nodes zeros affs
    let p := if swap then fs[1]! else fs[0]!
    (∀ sa tc, ba.internMap[p]? = some sa → ba.internMap[Affine.mainCur w]? = some tc →
      (ba.disjAdj[sa]!).toList.Pairwise (· < ·) ∧ tc ∈ (ba.disjAdj[sa]!).toList) ∧
    (∀ sa tc, ba.internMap[Affine.mainCur w]? = some sa → ba.internMap[p]? = some tc →
      (ba.disjAdj[sa]!).toList.Pairwise (· < ·) ∧ tc ∈ (ba.disjAdj[sa]!).toList) := by
  have hF := build_final nodes zeros affs (scanOut_bsInv nodes zeros affs)
  let fo := scanFixOut none (scanOut nodes zeros affs none)
  let p := if swap then fs[1]! else fs[0]!
  let q := if swap then fs[0]! else fs[1]!
  have hmain : (BoolAnalysis.build nodes zeros affs).internMap = fo.1.internMap ∧
      (BoolAnalysis.build nodes zeros affs).affs = fo.1.affs ∧
      (BoolAnalysis.build nodes zeros affs).isBool = fo.1.isBool →
      (∀ sa tc, (BoolAnalysis.build nodes zeros affs).internMap[p]? = some sa →
        (BoolAnalysis.build nodes zeros affs).internMap[Affine.mainCur w]? = some tc →
        ((BoolAnalysis.build nodes zeros affs).disjAdj[sa]!).toList.Pairwise (· < ·) ∧
          tc ∈ ((BoolAnalysis.build nodes zeros affs).disjAdj[sa]!).toList) ∧
      (∀ sa tc, (BoolAnalysis.build nodes zeros affs).internMap[Affine.mainCur w]? = some sa →
        (BoolAnalysis.build nodes zeros affs).internMap[p]? = some tc →
        ((BoolAnalysis.build nodes zeros affs).disjAdj[sa]!).toList.Pairwise (· < ·) ∧
          tc ∈ ((BoolAnalysis.build nodes zeros affs).disjAdj[sa]!).toList) := by
    refine build_decomp nodes zeros affs (fun ba =>
      ba.internMap = fo.1.internMap ∧ ba.affs = fo.1.affs ∧ ba.isBool = fo.1.isBool →
      (∀ sa tc, ba.internMap[p]? = some sa → ba.internMap[Affine.mainCur w]? = some tc →
        (ba.disjAdj[sa]!).toList.Pairwise (· < ·) ∧ tc ∈ (ba.disjAdj[sa]!).toList) ∧
      (∀ sa tc, ba.internMap[Affine.mainCur w]? = some sa → ba.internMap[p]? = some tc →
        (ba.disjAdj[sa]!).toList.Pairwise (· < ·) ∧ tc ∈ (ba.disjAdj[sa]!).toList)) ?_
    intro s1 rz bp bl zf out d1 d2 d3 tagEqs vb vl1 le2 leVec va mb gv vps hs1 hrz hout hd1 hd2 htg
      hd3 _ _ _ _ heq
    subst hs1 hrz hout
    obtain ⟨hiB, hzB⟩ := base_facts nodes affs zeros _ bsInv_s1
    obtain ⟨hiF, hmF⟩ := buildInnerFixpoint_reach_empty none bp bl zf _ _ 128 true 0 0 _ hiB
    generalize hst : (buildInnerFixpoint none bp bl zf _ _ 128 true 0 0 _ rawMapEmpty rawMapEmpty) = out
      at hiF hmF hd1 hd2 htg hd3 heq ⊢
    obtain ⟨hI, _, hB⟩ := heq
    have hpair : StHasPair out.1 p q := by
      obtain ⟨hp01, hp10, _⟩ := hzB z hz 0 fs hcm rfl hcur hsz
      cases swap with
      | false => exact hp01.mono hmF
      | true => exact hp10.mono hmF
    obtain ⟨pi, qi, hpi, hqi, hmem⟩ := hpair
    obtain ⟨hpiLt, hpiA⟩ := hiF.intern_sound _ _ hpi
    obtain ⟨_, hqiA⟩ := hiF.intern_sound _ _ hqi
    obtain ⟨pi', hpi', hpb⟩ := hbp
    rw [← hI] at hpi'; rw [hpi] at hpi'; cases hpi'; rw [← hB] at hpb
    have hpa : boolIdOf out.1 pi = some pi := by unfold boolIdOf; simp [hpb]
    have hterms' : ∀ t ∈ out.1.affs[qi]!.terms.toList, t.1 % 2 = 0 ∧
        t.2 = out.1.affs[qi]!.terms[0]!.2 ∧
        ∃ bid, out.1.internMap[Affine.mainCur (t.1 / 2)]? = some bid ∧ out.1.isBool[bid]! = true := by
      intro t ht
      rw [hqiA] at ht ⊢
      obtain ⟨h1, h2, ⟨bid, hbid, hbb⟩⟩ := hqterms t ht
      rw [← hI] at hbid; rw [← hB] at hbb
      exact ⟨h1, h2, bid, hbid, hbb⟩
    obtain ⟨t, ht, htw⟩ := List.mem_map.mp hw
    have hbw : StHasBool out.1 (Affine.mainCur w) := by
      obtain ⟨_, _, ⟨bid, hbid, hbb⟩⟩ := hqterms t ht
      rw [← hI] at hbid; rw [← hB] at hbb; rw [htw] at hbid
      exact ⟨bid, hbid, hbb⟩
    obtain ⟨wid, hwid, _⟩ := hbw
    obtain ⟨hwidLt, hwidA⟩ := hiF.intern_sound _ _ hwid
    have hneId : wid ≠ pi := by
      intro h; subst h; rw [hpiA] at hwidA; exact hne hwidA.symm
    have h2 := disjAdj_d2_exclusive_zero out.1 hiF hmem (by rw [hpiA]; exact hpc)
      (by rw [hqiA]; exact hqc) (by rw [hqiA]; exact hq2) hpa (by rw [hqiA]; exact hfc) hterms'
      t (by rw [hqiA]; exact ht) wid (by rw [htw]; exact hwid) hneId
    have h3a := disjAdj_d3_mono out.1 tagEqs hiF h2.1
    have h3b := disjAdj_d3_mono out.1 tagEqs hiF h2.2
    have hd3eq : d3 = (forIn tagEqs (forIn out.1.prodPairs
        (forIn out.1.prodPairs (Array.replicate out.1.affs.size #[]) (BI.loop2 out.1)).run
        (BI.loop3 out.1)).run BI.loop5).run := by rw [hd3, hd2, hd1]
    rw [← hd3eq] at h3a h3b
    dsimp only
    refine ⟨fun sa tc hsa htc => ?_, fun sa tc hsa htc => ?_⟩
    · rw [hpi] at hsa; cases hsa; rw [hwid] at htc; cases htc
      exact disjAdj_sorted_and_mem out.1 tagEqs hiF hd3eq h3a hpiLt
    · rw [hwid] at hsa; cases hsa; rw [hpi] at htc; cases htc
      exact disjAdj_sorted_and_mem out.1 tagEqs hiF hd3eq h3b hwidLt
  exact hmain ⟨hF.internMap, hF.affs, hF.isBool⟩

/-! ## Axiom Fences -/

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_facts_of_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms build_facts_of_rounds

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_disjAdj_direct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms build_disjAdj_direct

/--
info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_disjAdj_excl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms build_disjAdj_excl

end Ix.Cert.ProgramBridge.DynamicMemsegCert
