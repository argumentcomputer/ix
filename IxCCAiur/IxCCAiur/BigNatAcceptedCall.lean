import IxCCAiur.BigNatWholeProof

/-! # Reading a successful verifier call through BigNat lowering -/

namespace IxCC.AiurBackend.BigNatWholeProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open BigNatLower (FastRepEnv BigNatPlan BigRep)
open TypedRep (Rep)
open TypedGadgets (FieldCompatible64)
open Fir (Program)
open Fir.Shape (ShapeCert ValsOk)
open Lower (natLimit qualified funName)

variable {F : Type} [Field F]

theorem btvr_fieldNat_eq_one {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} (fc : FieldCompatible64 F) {retR : Rep} {v : Fir.Val}
    (hfn : retR.isFieldNat = true)
    (hbtvr : BTVR P cert plan fast h (.base retR) v (.field (1 : F))) :
    v = .lit (.nat 1) := by
  have h1Lt : 1 < natLimit := by decide
  have h1Cast : (1 : F) = ((1 : Nat) : F) := by simp
  cases retR with
  | nat b =>
    generalize hbr : (BigRep.base (.nat b)) = br at hbtvr
    generalize hw : (Aiur.Value.field (1 : F) : SourceValue F) = w at hbtvr
    cases hbtvr with
    | nat hsmall =>
      rename_i b' n
      cases hbr
      injection hw with hF
      have hnLt : n < natLimit := Nat.lt_of_lt_of_le hsmall (Nat.min_le_right b natLimit)
      have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
      subst hn1
      rfl
    | _ => cases hbr
  | w8 =>
    generalize hbr : (BigRep.base .w8) = br at hbtvr
    generalize hw : (Aiur.Value.field (1 : F) : SourceValue F) = w at hbtvr
    cases hbtvr with
    | w8 hsmall =>
      rename_i n
      injection hw with hF
      have hnLt : n < natLimit := Nat.lt_trans hsmall (by decide)
      have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
      subst hn1
      rfl
    | _ => cases hbr
  | w16 =>
    generalize hbr : (BigRep.base .w16) = br at hbtvr
    generalize hw : (Aiur.Value.field (1 : F) : SourceValue F) = w at hbtvr
    cases hbtvr with
    | w16 hsmall =>
      rename_i n
      injection hw with hF
      have hnLt : n < natLimit := Nat.lt_trans hsmall (by decide)
      have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
      subst hn1
      rfl
    | _ => cases hbr
  | _ => cases hfn

/-- A lowered internal function returning a bounded scalar one returns the FIR literal one. -/
theorem run_one_of_call [DecidableEq F] {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {plan : BigNatPlan} {world : World F}
    (fc : FieldCompatible64 F) (lw : BigLoweredWorld P cert sched lp plan world)
    (nonempty : plan.isEmpty = false) (core : bigCoreProgram P cert plan = true)
    {f : Fir.FunId} {fd : Fir.Fun} (hfun : P.fun? f = some fd) (hsize : f < P.size)
    (retOk : (retBigRep cert plan (bigFast P cert) f).isFieldNat = true)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F}
    (reps : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (valid : ValsOk cert TypedBackward.dummyEnc (cert.fn f).params vs)
    (call : EvalFn world (qualified (funName f)) ws h (.field 1) h') :
    ∃ k, Fir.run P k f vs = .ok (.lit (.nat 1)) := by
  obtain ⟨k,v,run,value⟩ := typed_backward_sound_big_nonempty fc lw nonempty core hfun hsize reps valid call
  cases eq : retBigRep cert plan (bigFast P cert) f with
  | bigNat => simp [eq, BigRep.isFieldNat] at retOk
  | base r =>
    rw [eq] at value retOk
    exact ⟨k, btvr_fieldNat_eq_one fc retOk value ▸ run⟩

/-- info: 'IxCC.AiurBackend.BigNatWholeProof.run_one_of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_one_of_call

end IxCC.AiurBackend.BigNatWholeProof
