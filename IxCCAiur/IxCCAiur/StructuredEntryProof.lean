import IxCCAiur.StructuredEntry
import IxCCAiur.StructuredEntryExports
import IxCCAiur.FirPassComposeDefs
import IxCCAiur.TypedBackward
import IxCCAiur.WitnessIO
import IxCCAiur.WitnessIOProofs

/-! # Backward simulation for structured compiler inputs -/

set_option autoImplicit false

namespace IxCC.AiurBackend.StructuredEntry

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.Fir (Program CtorInfo)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert ValOk ValsOk)
open Lower (natLimit ctorNameOf qualified funName)
open TypedRep (Features scanFeatures repOf dataIsPtr dataFieldNeedsPtr dataQName)
open TypedBackward (TVR TVRs dummyEnc)
open WitnessIO (DataByteListRel)

private theorem ctorFieldsAt?_sound {P : Program} {D : DataDecl CtorKey}
    {idx : Nat} {ctorName : String} {arity : Nat} {fl : List Shape}
    (h : ctorFieldsAt? P D idx ctorName arity = some fl) :
    ∃ entry : Lam.CtorInfo,
      P.ctors[idx]? = some entry ∧
      entry.arity = arity ∧
      ctorNameOf idx entry.key = ctorName ∧
      (entry.key, fl) ∈ D.ctors ∧
      fl.length = arity ∧
      (ctorInfoAt P idx).key = entry.key := by
  unfold ctorFieldsAt? at h
  cases hg : P.ctors[idx]? with
  | none => rw [hg] at h; cases h
  | some entry =>
    rw [hg] at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hf : D.ctors.find? (fun p => p.1 == entry.key) with
      | none => rw [hf] at h; cases h
      | some p =>
        rw [hf] at h
        dsimp only at h
        split at h
        · rename_i hflLen
          simp only [Option.some.injEq] at h
          subst h
          have hmem : p ∈ D.ctors := List.mem_of_find?_eq_some hf
          have hbf := List.find?_some hf
          have hp1 : p.1 = entry.key := beq_iff_eq.mp hbf
          have hpair : (entry.key, p.2) ∈ D.ctors := by
            cases p; simp only at hp1 ⊢; rw [← hp1]; exact hmem
          exact ⟨entry, rfl, hcond.1, hcond.2, hpair, beq_iff_eq.mp hflLen, by
            simp [ctorInfoAt, hg]⟩
        · cases h
    · cases h

variable {F : Type} [Field F]

theorem tvr_valOk_of_byteShapeOk {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {sh : Shape} {owner : Nat} (hok : byteShapeOk P cert feat sh = true)
    (b : UInt8) :
    TVR P cert feat h (repOf P cert feat sh) (.lit (.nat b.toNat)) (.field (b.toNat : F)) ∧
    ValOk cert dummyEnc sh (.lit (.nat b.toNat)) ∧
    dataFieldNeedsPtr P cert feat owner (repOf P cert feat sh) = false := by
  have hlt256 : b.toNat < 256 := b.toNat_lt
  cases sh with
  | word w =>
    cases w with
    | w8 =>
      simp only [byteShapeOk, decide_eq_true_eq] at hok
      rw [hok]
      exact ⟨.w8 hlt256, .word hlt256, rfl⟩
    | w16 | w32 | w64 => simp [byteShapeOk] at hok
  | nat =>
    simp only [byteShapeOk, decide_eq_true_eq] at hok
    rw [hok]
    refine ⟨.nat ?_, .nat _, rfl⟩
    have : 256 ≤ natLimit := by decide
    omega
  | natLt bound =>
    simp only [byteShapeOk, decide_eq_true_eq] at hok
    rw [hok.2]
    have hle : 256 ≤ natLimit := by decide
    refine ⟨.nat (by omega), .natLt (by omega), rfl⟩
  | any | irr | «enum» _ | data _ | «fn» _ _ | inter _ _ | arr _ _ => simp [byteShapeOk] at hok


private theorem dataShapeOk_sound {P : Program} {cert : ShapeCert} {feat : Features}
    {d : Nat} {sh : Shape} (h : dataShapeOk P cert feat d sh = true) :
    sh = .data d ∧ repOf P cert feat sh = .data d := by
  simpa only [dataShapeOk, decide_eq_true_eq] using h

private theorem dataByteListRel_val_type {enumName nilCtor consCtor : String}
    {h : Heap F} {bs : List UInt8} {v : SourceValue F}
    (hr : DataByteListRel enumName nilCtor consCtor h bs v) :
    v.type = .enum enumName := by
  cases hr <;> simp only [Value.type]


theorem dataByteListRel_to_tvr_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {desc : ByteListLayout} (hOk : checkByteListDesc P cert feat desc = true)
    {h : Heap F} :
    ∀ {bs : List UInt8} {v : SourceValue F},
      DataByteListRel (dataQName desc.dataId) desc.nilCtor desc.consCtor h bs v →
      TVR P cert feat h (.data desc.dataId) (encodeBytes P desc bs) v ∧
      ValOk cert dummyEnc (.data desc.dataId) (encodeBytes P desc bs) := by
  unfold checkByteListDesc at hOk
  cases hdata : cert.data? desc.dataId with
  | none => rw [hdata] at hOk; cases hOk
  | some D =>
    rw [hdata] at hOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
    obtain ⟨⟨hNoPtr, hTailPtr⟩, hCtors⟩ := hOk
    cases hNilF : ctorFieldsAt? P D desc.idxNil desc.nilCtor 0 with
    | none => rw [hNilF] at hCtors; cases hCtors
    | some flNil =>
      rw [hNilF] at hCtors
      cases flNil with
      | cons _ _ => cases hCtors
      | nil =>
        cases hConsF : ctorFieldsAt? P D desc.idxCons desc.consCtor 2 with
        | none => rw [hConsF] at hCtors; cases hCtors
        | some flCons =>
          rw [hConsF] at hCtors
          rcases flCons with _ | ⟨shHead, _ | ⟨shTail, _ | _⟩⟩
          · cases hCtors
          · cases hCtors
          · simp only [Bool.and_eq_true] at hCtors
            obtain ⟨hHeadOk, hTailShOk⟩ := hCtors
            obtain ⟨hTailShEq, hTailRepEq⟩ := dataShapeOk_sound hTailShOk
            obtain ⟨nilE, atNil, arNil, nmNil, memNil, _, keyNil⟩ := ctorFieldsAt?_sound hNilF
            obtain ⟨consE, atCons, arCons, nmCons, memCons, _, keyCons⟩ := ctorFieldsAt?_sound hConsF
            intro bs v hr
            induction hr with
            | nil =>
              refine ⟨?_, .data hdata (keyNil.symm ▸ memNil) .nil⟩
              rw [← nmNil, ← keyNil]
              exact .dataVal hNoPtr hdata (keyNil.symm ▸ memNil) atNil keyNil.symm
                (by simp [arNil]) (by simp [arNil]) .nil
            | @cons b bs' addr tailVal atAddr hTail ih =>
              obtain ⟨hHeadTvr, hHeadVal, hHeadNoPtr⟩ :=
                tvr_valOk_of_byteShapeOk (owner := desc.dataId) (h := h) hHeadOk b
              obtain ⟨hTailTvr, hTailVal⟩ := ih
              have hType : tailVal.type = .enum (dataQName desc.dataId) :=
                dataByteListRel_val_type hTail
              refine ⟨?_, .data hdata (keyCons.symm ▸ memCons)
                (.cons hHeadVal (.cons (hTailShEq ▸ hTailVal) .nil))⟩
              rw [← nmCons, ← keyCons, ← hType]
              exact .dataVal hNoPtr hdata (keyCons.symm ▸ memCons) atCons keyCons.symm
                (by simp [arCons]) (by simp [arCons])
                (.consInline hHeadNoPtr hHeadTvr
                  (.consPtr (by rw [hTailRepEq]; exact hTailPtr) atAddr
                    (by rw [hTailRepEq]; exact hTailTvr) .nil))
          · cases hCtors

/-- Relation to the decoded Aiur argument, including the heap cells of a byte-list spine. -/
def Input.represents (h : Heap F) : Input → SourceValue F → Prop
  | .bytes d bs, v => DataByteListRel (dataQName d.dataId) d.nilCtor d.consCtor h bs v
  | .scalar _ n, v => v = .field (n : F)

/-- Compare a caller's typed values, including every byte in each heap-backed list,
with the expected inputs. A byte list needs one step per cons and one for nil. -/
def matchesValue [DecidableEq F] (toNat : F → Nat) (h : Heap F) : Input → SourceValue F → Bool
  | .bytes d bs, v =>
    decide (WitnessIO.dataByteListDecode (dataQName d.dataId) d.nilCtor d.consCtor toNat h
      (bs.length + 1) v = some bs)
  | .scalar _ n, v => decide (v = .field (n : F))

def matchesValues [DecidableEq F] (toNat : F → Nat) (h : Heap F) :
    List Input → List (SourceValue F) → Bool
  | [], [] => true
  | x :: xs, v :: vs => matchesValue toNat h x v && matchesValues toNat h xs vs
  | _, _ => false

theorem matchesValues_sound [DecidableEq F] {toNat : F → Nat}
    (cast : ∀ x : F, toNat x < 256 → ((toNat x : Nat) : F) = x) {h : Heap F} :
    ∀ {xs : List Input} {vs : List (SourceValue F)}, matchesValues toNat h xs vs = true →
      List.Forall₂ (Input.represents h) xs vs
  | [], [], _ => .nil
  | [], _ :: _, hm | _ :: _, [], hm => by cases hm
  | x :: xs, v :: vs, hm => by
    simp only [matchesValues, Bool.and_eq_true] at hm
    refine .cons ?_ (matchesValues_sound cast hm.2)
    cases x with
    | scalar b n =>
      change v = .field (n : F)
      exact of_decide_eq_true hm.1
    | bytes d bs => exact (WitnessIO.dataByteListDecode_sound cast (of_decide_eq_true hm.1)).1

private theorem input_sound {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {x : Input} {v : SourceValue F} (hc : x.check P cert feat = true) (hr : x.represents h v) :
    TVR P cert feat h (repOf P cert feat x.shape) (x.encode P) v ∧
      ValOk cert dummyEnc x.shape (x.encode P) := by
  cases x with
  | bytes d bs =>
    obtain ⟨hd, heq⟩ : checkByteListDesc P cert feat d = true ∧
        repOf P cert feat (.data d.dataId) = .data d.dataId := by
      simpa [Input.check] using hc
    simpa [Input.shape, Input.encode, heq] using dataByteListRel_to_tvr_valOk hd hr
  | scalar b n =>
    obtain ⟨hn, heq⟩ : n < min b natLimit ∧ repOf P cert feat (.natLt b) = .nat b := by
      simpa [Input.check] using hc
    change v = .field (n : F) at hr
    subst v
    simp only [Input.shape, Input.encode, heq]
    exact ⟨.nat hn, .natLt (lt_of_lt_of_le hn (Nat.min_le_left _ _))⟩

private theorem inputs_sound {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    {xs : List Input} {vs : List (SourceValue F)} (hr : List.Forall₂ (Input.represents h) xs vs)
    (hc : xs.all (Input.check P cert feat) = true) :
    TVRs P cert feat h (xs.map fun x => repOf P cert feat x.shape) (xs.map (Input.encode P)) vs ∧
      ValsOk cert dummyEnc (xs.map Input.shape) (xs.map (Input.encode P)) := by
  induction hr with
  | nil => exact ⟨.nil, .nil⟩
  | cons hx _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨hv, hok⟩ := input_sound hc.1 hx
    obtain ⟨hvs, hoks⟩ := ih hc.2
    exact ⟨.cons hv hvs, .cons hok hoks⟩

/-- Accepted layouts reconstruct both input hypotheses of typed backward simulation. -/
theorem checkInputs_sound {P : Program} {cert : ShapeCert} {f : Fir.FunId} {fd : Fir.Fun}
    (hf : P.fun? f = some fd) {h : Heap F} {xs : List Input} {vs : List (SourceValue F)}
    (hc : checkInputs P cert f xs = true) (hr : List.Forall₂ (Input.represents h) xs vs) :
    TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p))
      (xs.map (Input.encode P)) vs ∧
    ValsOk cert dummyEnc (cert.fn f).params (xs.map (Input.encode P)) := by
  simp only [checkInputs, hf, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hp, hv⟩, hall⟩ := hc
  have hreps := congrArg (List.map (repOf P cert (scanFeatures P))) hv
  simp only [List.map_map, Function.comp_def] at hreps ⊢
  rw [hreps, hp]
  exact inputs_sound hr hall

/-- A bounded execution of a lowered root on structured inputs gives a FIR execution
of its source before the four checked FIR passes, on the bytes and scalars the caller supplied. -/
theorem backward_firChain [DecidableEq F] {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (chain : FirPassCompose.FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {source : Generic.Source F} (field : TypedGadgets.FieldCompatible64 F)
    {entry : Nat} {f : Fir.FunId} {fd : Fir.Fun}
    (built : lowerRoot P4 cert entry sched = .ok (f, lp))
    (worldOk : TypedWorld.checkTypedWorld source lp = true)
    (u8 : lp.tier = .u32 → TypedGadgets.checkU8FromFields source = true)
    (core : TypedBackward.coreProgram (functionsOnly P4) cert = true)
    (hf : P4.fun? f = some fd)
    (hplan : plan.get? f = none) (hexp : f ∈ P0.exports)
    {xs : List Input} {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (checked : checkInputs (functionsOnly P4) cert f xs = true)
    {toNat : F → Nat} (cast : ∀ x : F, toNat x < 256 → ((toNat x : Nat) : F) = x)
    (values : matchesValues toNat h xs vs = true)
    {depth extra : Nat} (budget : TypedBackward.PtrEqClockBudget (functionsOnly P4) cert sched h' (some extra))
    (run : Backward.EvalFnN source.world depth (qualified (funName f)) vs h r h')
    (fuel : depth + 1 + extra ≤ minFuel) :
    ∃ k v v0, k ≤ depth + 1 + extra ∧
      Fir.run P4 k f (xs.map (Input.encode (functionsOnly P4))) = .ok v ∧
      TVR (functionsOnly P4) cert (scanFeatures (functionsOnly P4)) h'
        (repOf (functionsOnly P4) cert (scanFeatures (functionsOnly P4)) (cert.fn f).ret) v r ∧
      Fir.evalCall P0 k f (xs.map (Input.encode (functionsOnly P4))) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 := by
  obtain ⟨_, hsize, hlow⟩ := lowerRoot_spec built
  have lowered := TypedBackward.typedLoweredWorld_of_check field hlow source worldOk u8
  obtain ⟨ht, hv⟩ :=
    checkInputs_sound (P := functionsOnly P4) hf checked (matchesValues_sound cast values)
  obtain ⟨k, v, hk, h4, hr⟩ :=
    TypedBackward.typed_backward_sound_bounded field lowered core hf hsize budget ht hv run
  rw [functionsOnly, run_withExports] at h4
  obtain ⟨v0, h0, hrel⟩ := FirPassCompose.evalCall_firChain chain (hk.trans fuel) hplan hexp h4
  exact ⟨k, v, v0, hk, h4, hr, h0, hrel⟩

/-- info: 'IxCC.AiurBackend.StructuredEntry.backward_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms backward_firChain

end IxCC.AiurBackend.StructuredEntry
