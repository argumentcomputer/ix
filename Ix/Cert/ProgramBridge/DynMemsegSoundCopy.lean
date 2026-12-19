import Ix.Cert.ProgramBridge.DynMemsegBase
import Lean.Meta.Tactic.Delta

set_option autoImplicit false
set_option linter.unusedVariables false

/-! # Structured Copy of `BoolAnalysis.buildInnerStep`

`stepCopy` is the elaborated body of `AdmissionSpec.BoolAnalysis.buildInnerStep`, re-stated with
every loop body lifted into its own named definition (`zwoScanBody`, `rule1Body`, `rule3Body`, ...).
`buildInnerStep_eq_copy : buildInnerStep = stepCopy` is checked by unfolding both sides to the
same term (`unfold_strip_md`), so every per-loop lemma about a named body is a lemma about the
unmodified `buildInnerStep`. The named bodies keep proof goals small. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert.Copy

open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.AdmissionSpec
open Ix.Cert.MultiStark.AdmissionSpec.BoolAnalysis

open Lean Meta Elab Tactic in
/-- Erase every `mdata` annotation (definitionally transparent). -/
def stripMData (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => match e with
    | .mdata _ b => return .done b
    | _ => return .continue)

open Lean Meta Elab Tactic in
/-- Delta-unfold the listed constants, beta-reduce and erase `mdata` in the goal. The new goal is
definitionally equal to the old one; the kernel re-checks the final proof term. -/
elab "unfold_strip_md " "[" ids:ident,* "]" : tactic => do
  let names ← ids.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  liftMetaTactic1 fun g => do
    let t ← instantiateMVars (← g.getType)
    let t ← deltaExpand t (names.contains ·)
    let t ← Core.betaReduce t
    let t ← stripMData t
    g.replaceTargetDefEq t

local notation "HMr" => Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)
local notation "SLr" => BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool

/-! ## `buildInnerStep` -/

def zwoScanBody (st : BuildState) :
    Nat × Nat → HMr → Id (ForInStep HMr) :=
  fun (x : Nat × Nat) (__s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
    have zwoCols : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := __s;
    instHashableAffine.match_1
      (fun (x : Nat × Nat) => Id (ForInStep (Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)))) x
      fun (pi qi : Nat) =>
      circuitMemsegWidth?.match_1
        (fun (x x_1 : Option Nat) => Id (ForInStep (Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))))
        (isOneMinusVar? (BuildState.affs st)[pi]!) (isSingleVar? (BuildState.affs st)[qi]!)
        (fun (s col : Nat) =>
          have cur : Std.HashSet.Raw Nat := Std.HashMap.Raw.getD zwoCols s rawSetEmpty;
          if (!Std.HashSet.Raw.contains cur col) = true then
            have zwoCols : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) :=
              Std.HashMap.Raw.insert zwoCols s (Std.HashSet.Raw.insert cur col);
            pure (ForInStep.yield zwoCols)
          else pure (ForInStep.yield zwoCols))
        fun (x x_1 : Option Nat) => pure (ForInStep.yield zwoCols)

def zwoGcBody :
    Nat → Std.HashSet.Raw Nat × Bool → Id (ForInStep (Std.HashSet.Raw Nat × Bool)) :=
  fun (gc : Nat) (__s : Std.HashSet.Raw Nat × Bool) =>
    have entry : Std.HashSet.Raw Nat := Prod.fst __s;
    have updated : Bool := Prod.snd __s;
    if (!Std.HashSet.Raw.contains entry gc) = true then
      have entry : Std.HashSet.Raw Nat := Std.HashSet.Raw.insert entry gc;
      have updated : Bool := true;
      pure (ForInStep.yield (entry, updated))
    else pure (ForInStep.yield (entry, updated))

def zwoPBody (zwoCols : HMr) :
    Nat → Std.HashSet.Raw Nat × Bool → Id (ForInStep (Std.HashSet.Raw Nat × Bool)) :=
  fun (p : Nat) (__s : Std.HashSet.Raw Nat × Bool) =>
    have entry : Std.HashSet.Raw Nat := Prod.fst __s;
    have updated : Bool := Prod.snd __s;
    buildInnerStep.match_5
      (fun (x : Option (Std.HashSet.Raw Nat)) => Id (ForInStep (Std.HashSet.Raw Nat × Bool)))
      zwoCols[p]?
      (fun (gcs : Std.HashSet.Raw Nat) => do
        let __s ←
          forIn gcs (entry, updated) (zwoGcBody)
        have entry : Std.HashSet.Raw Nat := Prod.fst __s
        have updated : Bool := Prod.snd __s
        pure (ForInStep.yield (entry, updated)))
      fun (x : Option (Std.HashSet.Raw Nat)) => pure (ForInStep.yield (entry, updated))

def zwoClosureBody :
    Nat × Std.HashSet.Raw Nat → HMr × Bool → Id (ForInStep (HMr × Bool)) :=
  fun (x : Nat × Std.HashSet.Raw Nat) (__s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
    have zwoCols : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    buildInnerStep.match_7
      (fun (x : Nat × Std.HashSet.Raw Nat) =>
        Id (ForInStep (Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
      x fun (s : Nat) (ps : Std.HashSet.Raw Nat) =>
      have entry : Std.HashSet.Raw Nat := Std.HashMap.Raw.getD zwoCols s rawSetEmpty;
      have updated : Bool := false;
      do
      let __s ←
        forIn ps (entry, updated) (zwoPBody zwoCols)
      have entry : Std.HashSet.Raw Nat := Prod.fst __s
      have updated : Bool := Prod.snd __s
      if updated = true then
          have zwoCols : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Std.HashMap.Raw.insert zwoCols s entry;
          have changed : Bool := true;
          pure (ForInStep.yield (zwoCols, changed))
        else pure (ForInStep.yield (zwoCols, changed))

def rule1PermBody (st : BuildState) (zwoCols : HMr) :
    Nat × Nat × Nat → Array (Affine × Affine) → Id (ForInStep (Array (Affine × Affine))) :=
  fun (x : Nat × Nat × Nat) (__s : Array (Affine × Affine)) =>
    have newPairs : Array (Affine × Affine) := __s;
    buildInnerStep.match_9 (fun (x : Nat × Nat × Nat) => Id (ForInStep (Array (Affine × Affine)))) x
      fun (si ai bi : Nat) =>
      circuitMemsegWidth?.match_7 (fun (x : Option Nat) => Id (ForInStep (Array (Affine × Affine))))
        (isSingleVar? (BuildState.affs st)[si]!)
        (fun (s : Nat) =>
          have sOk : Bool :=
            internSt.match_1 (fun (x : Option Nat) => Bool)
              (BuildState.internMap st)[Affine.mainCur s]?
              (fun (sid : Nat) => (BuildState.isBool st)[sid]!) fun (_ : Unit) => false;
          if (sOk && !Std.HashSet.Raw.contains (BuildState.prodSet st) (ai, bi)) = true then
            have zset : Std.HashSet.Raw Nat := Std.HashMap.Raw.getD zwoCols s rawSetEmpty;
            have zwo : Affine → Bool := fun (e : Affine) =>
              Affine.c e == 0 &&
                Array.all (Affine.terms e) fun (x : Nat × Nat) =>
                  instHashableAffine.match_1 (fun (x : Nat × Nat) => Bool) x fun (k snd : Nat) =>
                    k % 2 == 0 &&
                      have col : Nat := k / 2;
                      col == s || Std.HashSet.Raw.contains (BuildState.zeroVars st) col ||
                        Std.HashSet.Raw.contains zset col;
            if (zwo (BuildState.affs st)[ai]! || zwo (BuildState.affs st)[bi]!) = true then
              have newPairs : Array (Affine × Affine) :=
                Array.push newPairs ((BuildState.affs st)[ai]!, (BuildState.affs st)[bi]!);
              pure (ForInStep.yield newPairs)
            else pure (ForInStep.yield newPairs)
          else pure (ForInStep.yield newPairs))
        fun (x : Option Nat) => pure (ForInStep.yield newPairs)

def rule1Body (st : BuildState) (zwoCols : HMr) :
    Nat × Nat × Nat → Array (Affine × Affine) → Id (ForInStep (Array (Affine × Affine))) :=
  fun (x : Nat × Nat × Nat) (__s : Array (Affine × Affine)) =>
    have newPairs : Array (Affine × Affine) := __s;
    buildInnerStep.match_9 (fun (x : Nat × Nat × Nat) => Id (ForInStep (Array (Affine × Affine)))) x
      fun (i0 i1 i2 : Nat) =>
      have perms : Array (Nat × Nat × Nat) := #[(i0, i1, i2), (i1, i0, i2), (i2, i0, i1)];
      do
      let __s ←
        forIn perms newPairs (rule1PermBody st zwoCols)
      have newPairs : Array (Affine × Affine) := __s
      pure (ForInStep.yield newPairs)

def posSingleBody :
    Nat × Nat → Option Nat × Array Nat × Bool → Id (ForInStep (Option Nat × Array Nat × Bool)) :=
  fun (x : Nat × Nat) (__s : Option Nat × Array Nat × Bool) =>
    have posSingle : Option Nat := Prod.fst __s;
    have __s : Array Nat × Bool := Prod.snd __s;
    have negCols : Array Nat := Prod.fst __s;
    have ok : Bool := Prod.snd __s;
    instHashableAffine.match_1
      (fun (x : Nat × Nat) => Id (ForInStep (Option Nat × Array Nat × Bool))) x
      fun (k coeff : Nat) =>
      if (k % 2 != 0) = true then
        have ok : Bool := false;
        pure (ForInStep.done (posSingle, negCols, ok))
      else
        have col : Nat := k / 2;
        if (coeff == 1) = true then
          if Option.isSome posSingle = true then
            have ok : Bool := false;
            pure (ForInStep.done (posSingle, negCols, ok))
          else
            have posSingle : Option Nat := some col;
            pure (ForInStep.yield (posSingle, negCols, ok))
        else
          if (coeff == GOLDILOCKS_P_MINUS_1) = true then
            have negCols : Array Nat := Array.push negCols col;
            pure (ForInStep.yield (posSingle, negCols, ok))
          else
            have ok : Bool := false;
            pure (ForInStep.done (posSingle, negCols, ok))

def negColsBody (st : BuildState) (sid : Nat) :
    Nat → HMr × Bool → Id (ForInStep (HMr × Bool)) :=
  fun (c : Nat)
      (__s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) :=
      Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    circuitMemsegWidth?.match_7
      (fun (x : Option Nat) =>
        Id (ForInStep (Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
      (BuildState.internMap st)[Affine.mainCur c]?
      (fun (cid : Nat) =>
        have curC : Std.HashSet.Raw Nat :=
          Std.HashMap.Raw.getD leEdges cid rawSetEmpty;
        if (!Std.HashSet.Raw.contains curC sid) = true then
          have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) :=
            Std.HashMap.Raw.insert leEdges cid
              (Std.HashSet.Raw.insert curC sid);
          have changed : Bool := true;
          pure (ForInStep.yield (leEdges, changed))
        else pure (ForInStep.yield (leEdges, changed)))
      fun (x : Option Nat) => pure (ForInStep.yield (leEdges, changed))

def candJp (leEdges : HMr) (bid sid : Nat) (negCols : Array Nat) :
    Unit → BuildState → Bool → Id (ForInStep SLr) :=
  fun (__r : Unit) (st : BuildState) (changed : Bool) =>
    have curB : Std.HashSet.Raw Nat := Std.HashMap.Raw.getD leEdges bid rawSetEmpty;
    have __do_jp :
      Unit →
        Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) →
          Bool →
            Id
              (ForInStep
                (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
      fun (__r : Unit) (leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
        (changed : Bool) =>
      do
      let __s ←
        forIn negCols (leEdges, changed)
            (negColsBody st sid)
      have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s
      have changed : Bool := Prod.snd __s
      pure (ForInStep.yield (st, leEdges, changed));
    if (!Std.HashSet.Raw.contains curB sid) = true then
      have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) :=
        Std.HashMap.Raw.insert leEdges bid (Std.HashSet.Raw.insert curB sid);
      have changed : Bool := true;
      __do_jp () leEdges changed
    else __do_jp () leEdges changed

def candBody (one : Affine) :
    Affine → SLr → Id (ForInStep SLr) :=
  fun (cand : Affine) (__s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
    have st : BuildState := Prod.fst __s;
    have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s;
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    if
        (Affine.c cand == 1 && decide (Array.size (Affine.terms cand) ≥ 2) &&
            Array.all (Affine.terms cand) fun (x : Nat × Nat) =>
              instHashableAffine.match_1 (fun (x : Nat × Nat) => Bool) x fun (k coeff : Nat) =>
                k % 2 == 0 && coeff == GOLDILOCKS_P_MINUS_1 &&
                  internSt.match_1 (fun (x : Option Nat) => Bool)
                    (BuildState.internMap st)[Affine.mainCur (k / 2)]?
                    (fun (id : Nat) => (BuildState.isBool st)[id]!) fun (_ : Unit) => false) =
          true then
      have b : Affine := Affine.sub one cand;
      markBoolSt.match_1
        (fun (x : Nat × BuildState) =>
          Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
        (internSt st b) fun (bid : Nat) (st1 : BuildState) =>
        have st : BuildState := st1;
        if (!(BuildState.isBool st)[bid]!) = true then
          have st : BuildState :=
            { internMap := BuildState.internMap st, affs := BuildState.affs st,
              isBool := Array.set! (BuildState.isBool st) bid true, zeroVars := BuildState.zeroVars st,
              prodPairs := BuildState.prodPairs st, prodSet := BuildState.prodSet st };
          have changed : Bool := true;
          pure (ForInStep.yield (st, leEdges, changed))
        else pure (ForInStep.yield (st, leEdges, changed))
    else
      if (Affine.c cand == 0 && decide (Array.size (Affine.terms cand) ≥ 2)) = true then
        have posSingle : Option Nat := none;
        have negCols : Array Nat := #[];
        have ok : Bool := true;
        do
        let __s ←
          forIn (Affine.terms cand) (posSingle, negCols, ok)
              (posSingleBody)
        have posSingle : Option Nat := Prod.fst __s
        have __s : Array Nat × Bool := Prod.snd __s
        have negCols : Array Nat := Prod.fst __s
        have ok : Bool := Prod.snd __s
        if (ok && !Array.isEmpty negCols) = true then
            circuitMemsegWidth?.match_7
              (fun (posSingle : Option Nat) =>
                Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
              posSingle
              (fun (s : Nat) =>
                have sidOpt : Option Nat :=
                  internSt.match_1 (fun (x : Option Nat) => Option Nat)
                    (BuildState.internMap st)[Affine.mainCur s]?
                    (fun (id : Nat) => if (BuildState.isBool st)[id]! = true then some id else none)
                    fun (_ : Unit) => none;
                have allNegBool : Bool :=
                  Array.all negCols fun (c : Nat) =>
                    internSt.match_1 (fun (x : Option Nat) => Bool)
                      (BuildState.internMap st)[Affine.mainCur c]?
                      (fun (id : Nat) => (BuildState.isBool st)[id]!) fun (_ : Unit) => false;
                buildInnerStep.match_11
                  (fun (x : Option Nat × Bool) =>
                    Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                  (sidOpt, allNegBool)
                  (fun (sid : Nat) =>
                    have b : Affine := Affine.sub (Affine.mainCur s) cand;
                    markBoolSt.match_1
                      (fun (x : Nat × BuildState) =>
                        Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                      (internSt st b) fun (bid : Nat) (st1 : BuildState) =>
                      have st : BuildState := st1;
                      have __do_jp :
                        Unit →
                          BuildState →
                            Bool →
                              Id
                                (ForInStep
                                  (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
                        (candJp leEdges bid sid negCols);
                      if (!(BuildState.isBool st)[bid]!) = true then
                        have st : BuildState :=
                          { internMap := BuildState.internMap st, affs := BuildState.affs st,
                            isBool := Array.set! (BuildState.isBool st) bid true,
                            zeroVars := BuildState.zeroVars st, prodPairs := BuildState.prodPairs st,
                            prodSet := BuildState.prodSet st };
                        have changed : Bool := true;
                        __do_jp () st changed
                      else __do_jp () st changed)
                  fun (x : Option Nat × Bool) => pure (ForInStep.yield (st, leEdges, changed)))
              fun (x : Option Nat) => pure (ForInStep.yield (st, leEdges, changed))
          else pure (ForInStep.yield (st, leEdges, changed))
      else pure (ForInStep.yield (st, leEdges, changed))

def rule1bBody (one : Affine) :
    Affine → SLr → Id (ForInStep SLr) :=
  fun (lz : Affine) (__s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
    have st : BuildState := Prod.fst __s;
    have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s;
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    have dlz : Affine := Option.getD (dropZeroVarsOpt lz (BuildState.zeroVars st)) lz;
    do
    let __s ←
      forIn #[dlz, Affine.neg dlz] (st, leEdges, changed)
          (candBody one)
    have st : BuildState := Prod.fst __s
    have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s
    have changed : Bool := Prod.snd __s
    pure (ForInStep.yield (st, leEdges, changed))

def rule2Body (one : Affine) (st : BuildState) :
    Nat × Nat → Array (Affine × Affine) → Id (ForInStep (Array (Affine × Affine))) :=
  fun (x : Nat × Nat) (__s : Array (Affine × Affine)) =>
    have newPairs : Array (Affine × Affine) := __s;
    instHashableAffine.match_1 (fun (x : Nat × Nat) => Id (ForInStep (Array (Affine × Affine)))) x
      fun (pi qi : Nat) =>
      have qAff : Affine := (BuildState.affs st)[qi]!;
      have qc : Nat := Affine.c qAff;
      if (qc != 1 && qc != GOLDILOCKS_P_MINUS_1) = true then pure (ForInStep.yield newPairs)
      else
        have pAff : Affine := (BuildState.affs st)[pi]!;
        if (Affine.c pAff != 0 || Array.isEmpty (Affine.terms pAff)) = true then
          pure (ForInStep.yield newPairs)
        else
          have pPos : Option Affine :=
            if (BuildState.isBool st)[pi]! = true then some pAff
            else
              have np : Affine := Affine.neg pAff;
              internSt.match_1 (fun (x : Option Nat) => Option Affine) (BuildState.internMap st)[np]?
                (fun (id : Nat) => if (BuildState.isBool st)[id]! = true then some np else none)
                fun (_ : Unit) => none;
          buildInnerStep.match_3 (fun (pPos : Option Affine) => Id (ForInStep (Array (Affine × Affine)))) pPos
            (fun (pa : Affine) =>
              have r : Affine :=
                if (qc == 1) = true then Affine.sub (Affine.sub one pa) qAff
                else Affine.add (Affine.sub one pa) qAff;
              if
                  (Affine.c r == 0 && !Array.isEmpty (Affine.terms r) &&
                      decide (Array.size (Affine.terms r) < Array.size (Affine.terms qAff))) =
                    true then
                have already : Bool :=
                  circuitMemsegWidth?.match_1 (fun (x x_1 : Option Nat) => Bool)
                    (BuildState.internMap st)[pa]? (BuildState.internMap st)[r]?
                    (fun (aId rId : Nat) => Std.HashSet.Raw.contains (BuildState.prodSet st) (aId, rId))
                    fun (x x_1 : Option Nat) => false;
                if (!already) = true then
                  have newPairs : Array (Affine × Affine) := Array.push newPairs (pa, r);
                  pure (ForInStep.yield newPairs)
                else pure (ForInStep.yield newPairs)
              else pure (ForInStep.yield newPairs))
            fun (x : Option Affine) => pure (ForInStep.yield newPairs)

def zwvBody (st : BuildState) :
    Nat × Nat → HMr → Id (ForInStep HMr) :=
  fun (x : Nat × Nat) (__s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
    have zeroWithVars : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := __s;
    instHashableAffine.match_1
      (fun (x : Nat × Nat) => Id (ForInStep (Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)))) x
      fun (pi qi : Nat) =>
      circuitMemsegWidth?.match_7
        (fun (x : Option Nat) => Id (ForInStep (Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))))
        (isSingleVar? (BuildState.affs st)[qi]!)
        (fun (col : Nat) =>
          have cur : Std.HashSet.Raw Nat := Std.HashMap.Raw.getD zeroWithVars pi rawSetEmpty;
          have zeroWithVars : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) :=
            Std.HashMap.Raw.insert zeroWithVars pi (Std.HashSet.Raw.insert cur col);
          pure (ForInStep.yield zeroWithVars))
        fun (x : Option Nat) => pure (ForInStep.yield zeroWithVars)

def rule2bBody (st : BuildState) (zeroWithVars : HMr) :
    Nat × Nat → Array (Affine × Affine) → Id (ForInStep (Array (Affine × Affine))) :=
  fun (x : Nat × Nat) (__s : Array (Affine × Affine)) =>
    have newPairs : Array (Affine × Affine) := __s;
    instHashableAffine.match_1 (fun (x : Nat × Nat) => Id (ForInStep (Array (Affine × Affine)))) x
      fun (pi qi : Nat) =>
      buildInnerStep.match_5
        (fun (x : Option (Std.HashSet.Raw Nat)) => Id (ForInStep (Array (Affine × Affine)))) zeroWithVars[pi]?
        (fun (zcols : Std.HashSet.Raw Nat) =>
          have qAff : Affine := (BuildState.affs st)[qi]!;
          have hasDrop : Bool :=
            Array.any (Affine.terms qAff) fun (x : Nat × Nat) =>
              instHashableAffine.match_1 (fun (x : Nat × Nat) => Bool) x fun (k snd : Nat) =>
                k % 2 == 0 && Std.HashSet.Raw.contains zcols (k / 2);
          if hasDrop = true then
            have terms : Array (Nat × Nat) :=
              Array.filter
                (fun (x : Nat × Nat) =>
                  instHashableAffine.match_1 (fun (x : Nat × Nat) => Bool) x fun (k snd : Nat) =>
                    !(k % 2 == 0 && Std.HashSet.Raw.contains zcols (k / 2)))
                (Affine.terms qAff);
            if (!Array.isEmpty terms) = true then
              have qRed : Affine := { c := Affine.c qAff, terms := terms };
              have already : Bool :=
                internSt.match_1 (fun (x : Option Nat) => Bool) (BuildState.internMap st)[qRed]?
                  (fun (rid : Nat) => Std.HashSet.Raw.contains (BuildState.prodSet st) (pi, rid))
                  fun (_ : Unit) => false;
              if (!already) = true then
                have newPairs : Array (Affine × Affine) :=
                  Array.push newPairs ((BuildState.affs st)[pi]!, qRed);
                pure (ForInStep.yield newPairs)
              else pure (ForInStep.yield newPairs)
            else pure (ForInStep.yield newPairs)
          else pure (ForInStep.yield newPairs))
        fun (x : Option (Std.HashSet.Raw Nat)) => pure (ForInStep.yield newPairs)

def candSumsBody (st : BuildState) :
    Nat × Nat → Std.HashSet.Raw Nat → Id (ForInStep (Std.HashSet.Raw Nat)) :=
  fun (x : Nat × Nat) (__s : Std.HashSet.Raw Nat) =>
    have candSums : Std.HashSet.Raw Nat := __s;
    instHashableAffine.match_1 (fun (x : Nat × Nat) => Id (ForInStep (Std.HashSet.Raw Nat))) x
      fun (pi qi : Nat) =>
      have qAff : Affine := (BuildState.affs st)[qi]!;
      if
          (Option.isSome (isSingleVar? (BuildState.affs st)[pi]!) &&
                (Affine.c qAff == 1 || Affine.c qAff == GOLDILOCKS_P_MINUS_1) &&
              decide (Array.size (Affine.terms qAff) ≥ 2)) =
            true then
        have candSums : Std.HashSet.Raw Nat := Std.HashSet.Raw.insert candSums qi;
        pure (ForInStep.yield candSums)
      else pure (ForInStep.yield candSums)

def r2cLeBody (st : BuildState) (bid : Nat) :
    Nat × Nat → HMr × Bool → Id (ForInStep (HMr × Bool)) :=
  fun (x : Nat × Nat) (__s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    instHashableAffine.match_1
      (fun (x : Nat × Nat) =>
        Id (ForInStep (Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
      x fun (k snd : Nat) =>
      circuitMemsegWidth?.match_7
        (fun (x : Option Nat) =>
          Id (ForInStep (Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
        (BuildState.internMap st)[Affine.mainCur (k / 2)]?
        (fun (vid : Nat) =>
          buildInnerStep.match_14
            (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
              Id (ForInStep (Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
            (insertLeEdge leEdges vid bid)
            fun (f : Bool) (le' : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
            have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := le';
            have changed : Bool := changed || f;
            pure (ForInStep.yield (leEdges, changed)))
        fun (x : Option Nat) => pure (ForInStep.yield (leEdges, changed))

def r2cJp (leEdges : HMr) (bAff : Affine) (bid : Nat) :
    Unit → BuildState → Bool → Id (ForInStep SLr) :=
  fun (__r : Unit) (st : BuildState) (changed : Bool) => do
    let __s ←
      forIn (Affine.terms bAff) (leEdges, changed)
          (r2cLeBody st bid)
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s
    have changed : Bool := Prod.snd __s
    pure (ForInStep.yield (st, leEdges, changed))

def rule2cBody (one : Affine) :
    Nat → SLr → Id (ForInStep SLr) :=
  fun (qi : Nat) (__s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
    have st : BuildState := Prod.fst __s;
    have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s;
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    have qAff : Affine := (BuildState.affs st)[qi]!;
    have bAff : Affine :=
      if (Affine.c qAff == GOLDILOCKS_P_MINUS_1) = true then Affine.add one qAff else Affine.sub one qAff;
    if
        (Affine.c bAff != 0 || decide (Array.size (Affine.terms bAff) < 2) ||
            !Array.all (Affine.terms bAff) fun (x : Nat × Nat) =>
                instHashableAffine.match_1 (fun (x : Nat × Nat) => Bool) x fun (k coeff : Nat) =>
                  k % 2 == 0 && coeff == 1) =
          true then
      pure (ForInStep.yield (st, leEdges, changed))
    else
      have alreadyBool : Bool :=
        internSt.match_1 (fun (x : Option Nat) => Bool) (BuildState.internMap st)[bAff]?
          (fun (bid : Nat) => (BuildState.isBool st)[bid]!) fun (_ : Unit) => false;
      if alreadyBool = true then pure (ForInStep.yield (st, leEdges, changed))
      else
        (fun (__r : Unit) =>
            have allOk : Bool :=
              Array.all (Affine.terms bAff) fun (x : Nat × Nat) =>
                instHashableAffine.match_1 (fun (x : Nat × Nat) => Bool) x fun (k snd : Nat) =>
                  have col : Nat := k / 2;
                  have vAff : Affine := Affine.mainCur col;
                  have nvAff : Affine := Affine.neg vAff;
                  have vBool : Bool :=
                    internSt.match_1 (fun (x : Option Nat) => Bool) (BuildState.internMap st)[vAff]?
                      (fun (vid : Nat) => (BuildState.isBool st)[vid]!) fun (_ : Unit) => false;
                  have hitsQ : Bool :=
                    (internSt.match_1 (fun (x : Option Nat) => Bool) (BuildState.internMap st)[vAff]?
                        (fun (vid : Nat) => Std.HashSet.Raw.contains (BuildState.prodSet st) (vid, qi))
                        fun (_ : Unit) => false) ||
                      internSt.match_1 (fun (x : Option Nat) => Bool) (BuildState.internMap st)[nvAff]?
                        (fun (vid : Nat) => Std.HashSet.Raw.contains (BuildState.prodSet st) (vid, qi))
                        fun (_ : Unit) => false;
                  vBool && hitsQ;
            if allOk = true then
              markBoolSt.match_1
                (fun (x : Nat × BuildState) =>
                  Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                (internSt st bAff) fun (bid : Nat) (st1 : BuildState) =>
                have st : BuildState := st1;
                have __do_jp :
                  Unit →
                    BuildState →
                      Bool → Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
                  (r2cJp leEdges bAff bid);
                if (!(BuildState.isBool st)[bid]!) = true then
                  have st : BuildState :=
                    { internMap := BuildState.internMap st, affs := BuildState.affs st,
                      isBool := Array.set! (BuildState.isBool st) bid true,
                      zeroVars := BuildState.zeroVars st, prodPairs := BuildState.prodPairs st,
                      prodSet := BuildState.prodSet st };
                  have changed : Bool := true;
                  __do_jp () st changed
                else __do_jp () st changed
            else pure (ForInStep.yield (st, leEdges, changed)))
          ()

def rule3QJp (a qCand : Affine) (aid : Nat) :
    Unit → BuildState → HMr → Bool → Id (ForInStep SLr) :=
  fun (__r : Unit) (st : BuildState)
      (leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) (changed : Bool) =>
    circuitMemsegWidth?.match_7
      (fun (x : Option Nat) =>
        Id
          (ForInStep
            (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
      (BuildState.internMap st)[qCand]?
      (fun (qid : Nat) =>
        if (BuildState.isBool st)[qid]! = true then
          have d : Affine := Affine.sub a qCand;
          if (Affine.c d == 0 && !Array.isEmpty (Affine.terms d)) = true then
            markBoolSt.match_1
              (fun (x : Nat × BuildState) =>
                Id
                  (ForInStep
                    (BuildState ×
                      Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
              (internSt st d) fun (did : Nat) (st1 : BuildState) =>
              have st : BuildState := st1;
              have __do_jp :
                Unit →
                  BuildState →
                    Bool →
                      Id
                        (ForInStep
                          (BuildState ×
                            Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
                fun (__r : Unit) (st : BuildState) (changed : Bool) =>
                buildInnerStep.match_14
                  (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                    Id
                      (ForInStep
                        (BuildState ×
                          Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                  (insertLeEdge leEdges qid aid)
                  fun (f1 : Bool)
                    (le1 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                  buildInnerStep.match_14
                    (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                      Id
                        (ForInStep
                          (BuildState ×
                            Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                    (insertLeEdge le1 did aid)
                    fun (f2 : Bool)
                      (le2 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := le2;
                    have changed : Bool := changed || f1 || f2;
                    have __do_jp :
                      Unit →
                        BuildState →
                          Bool →
                            Id
                              (ForInStep
                                (BuildState ×
                                  Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) ×
                                    Bool)) :=
                      fun (__r : Unit) (st : BuildState) (changed : Bool) =>
                      if
                          (!Std.HashSet.Raw.contains (BuildState.prodSet st)
                                (did, qid)) =
                            true then
                        have st : BuildState :=
                          { internMap := BuildState.internMap st,
                            affs := BuildState.affs st,
                            isBool := BuildState.isBool st,
                            zeroVars := BuildState.zeroVars st,
                            prodPairs :=
                              Array.push (BuildState.prodPairs st) (did, qid),
                            prodSet :=
                              Std.HashSet.Raw.insert (BuildState.prodSet st)
                                (did, qid) };
                        have changed : Bool := true;
                        pure (ForInStep.yield (st, leEdges, changed))
                      else pure (ForInStep.yield (st, leEdges, changed));
                    if
                        (!Std.HashSet.Raw.contains (BuildState.prodSet st)
                              (qid, did)) =
                          true then
                      have st : BuildState :=
                        { internMap := BuildState.internMap st,
                          affs := BuildState.affs st,
                          isBool := BuildState.isBool st,
                          zeroVars := BuildState.zeroVars st,
                          prodPairs :=
                            Array.push (BuildState.prodPairs st) (qid, did),
                          prodSet :=
                            Std.HashSet.Raw.insert (BuildState.prodSet st)
                              (qid, did) };
                      have changed : Bool := true;
                      __do_jp () st changed
                    else __do_jp () st changed;
              if (!(BuildState.isBool st)[did]!) = true then
                have st : BuildState :=
                  { internMap := BuildState.internMap st,
                    affs := BuildState.affs st,
                    isBool := Array.set! (BuildState.isBool st) did true,
                    zeroVars := BuildState.zeroVars st,
                    prodPairs := BuildState.prodPairs st,
                    prodSet := BuildState.prodSet st };
                have changed : Bool := true;
                __do_jp () st changed
              else __do_jp () st changed
          else pure (ForInStep.yield (st, leEdges, changed))
        else pure (ForInStep.yield (st, leEdges, changed)))
      fun (x : Option Nat) => pure (ForInStep.yield (st, leEdges, changed))

def rule3QBody (a : Affine) (aid : Nat) :
    Affine → SLr → Id (ForInStep SLr) :=
  fun (qCand : Affine)
      (__s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
    have st : BuildState := Prod.fst __s;
    have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s;
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    if
        (Array.all (Affine.terms qCand) fun (x : Nat × Nat) =>
            instHashableAffine.match_1 (fun (x : Nat × Nat) => Bool) x
              fun (fst c : Nat) => c == GOLDILOCKS_P_MINUS_1) =
          true then
      pure (ForInStep.yield (st, leEdges, changed))
    else
      have b : Affine := Affine.sub a qCand;
      have __do_jp :
        Unit →
          BuildState →
            Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) →
              Bool →
                Id
                  (ForInStep
                    (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
        (rule3QJp a qCand aid);
      if (Affine.c b == 0) = true then
        circuitMemsegWidth?.match_7
          (fun (x : Option Nat) =>
            Id
              (ForInStep
                (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
          (BuildState.internMap st)[b]?
          (fun (bid : Nat) =>
            if (BuildState.isBool st)[bid]! = true then
              markBoolSt.match_1
                (fun (x : Nat × BuildState) =>
                  Id
                    (ForInStep
                      (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                (internSt st qCand) fun (qid : Nat) (st1 : BuildState) =>
                have st : BuildState := st1;
                have __do_jp :
                  Unit →
                    BuildState →
                      Bool →
                        Id
                          (ForInStep
                            (BuildState ×
                              Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
                  fun (__r : Unit) (st : BuildState) (changed : Bool) =>
                  buildInnerStep.match_14
                    (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                      Id
                        (ForInStep
                          (BuildState ×
                            Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                    (insertLeEdge leEdges qid aid)
                    fun (f1 : Bool) (le1 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                    buildInnerStep.match_14
                      (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                        Id
                          (ForInStep
                            (BuildState ×
                              Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                      (insertLeEdge le1 bid aid)
                      fun (f2 : Bool)
                        (le2 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                      have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := le2;
                      have changed : Bool := changed || f1 || f2;
                      if
                          (!Array.isEmpty (Affine.terms (BuildState.affs st)[bid]!)) =
                            true then
                        have __do_jp :
                          Unit →
                            BuildState →
                              Bool →
                                Id
                                  (ForInStep
                                    (BuildState ×
                                      Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) ×
                                        Bool)) :=
                          fun (__r : Unit) (st : BuildState) (changed : Bool) =>
                          if
                              (!Std.HashSet.Raw.contains (BuildState.prodSet st)
                                    (bid, qid)) =
                                true then
                            have st : BuildState :=
                              { internMap := BuildState.internMap st,
                                affs := BuildState.affs st,
                                isBool := BuildState.isBool st,
                                zeroVars := BuildState.zeroVars st,
                                prodPairs :=
                                  Array.push (BuildState.prodPairs st) (bid, qid),
                                prodSet :=
                                  Std.HashSet.Raw.insert (BuildState.prodSet st)
                                    (bid, qid) };
                            have changed : Bool := true;
                            __do_jp () st leEdges changed
                          else __do_jp () st leEdges changed;
                        if
                            (!Std.HashSet.Raw.contains (BuildState.prodSet st)
                                  (qid, bid)) =
                              true then
                          have st : BuildState :=
                            { internMap := BuildState.internMap st,
                              affs := BuildState.affs st,
                              isBool := BuildState.isBool st,
                              zeroVars := BuildState.zeroVars st,
                              prodPairs :=
                                Array.push (BuildState.prodPairs st) (qid, bid),
                              prodSet :=
                                Std.HashSet.Raw.insert (BuildState.prodSet st)
                                  (qid, bid) };
                          have changed : Bool := true;
                          __do_jp () st changed
                        else __do_jp () st changed
                      else __do_jp () st leEdges changed;
                if (!(BuildState.isBool st)[qid]!) = true then
                  have st : BuildState :=
                    { internMap := BuildState.internMap st, affs := BuildState.affs st,
                      isBool := Array.set! (BuildState.isBool st) qid true,
                      zeroVars := BuildState.zeroVars st,
                      prodPairs := BuildState.prodPairs st,
                      prodSet := BuildState.prodSet st };
                  have changed : Bool := true;
                  __do_jp () st changed
                else __do_jp () st changed
            else __do_jp () st leEdges changed)
          fun (x : Option Nat) => __do_jp () st leEdges changed
      else __do_jp () st leEdges changed

def rule3Act (one pAff qAff : Affine) (pc qc : Nat) :
    Unit → BuildState → HMr → Bool → Id (ForInStep SLr) :=
  fun (__r : Unit) (st : BuildState) (leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
      (changed : Bool) =>
    if
        ((pc == 1 || pc == GOLDILOCKS_P_MINUS_1) && qc == 0 && !Array.isEmpty (Affine.terms qAff)) =
          true then
      have a : Affine := if (pc == 1) = true then Affine.sub one pAff else Affine.add one pAff;
      if (Affine.c a == 0 && !Array.isEmpty (Affine.terms a)) = true then
        circuitMemsegWidth?.match_7
          (fun (x : Option Nat) =>
            Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
          (BuildState.internMap st)[a]?
          (fun (aid : Nat) =>
            if (BuildState.isBool st)[aid]! = true then do
              let __s ←
                forIn #[qAff, Affine.neg qAff] (st, leEdges, changed)
                    (rule3QBody a aid)
              have st : BuildState := Prod.fst __s
              have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s
              have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s
              have changed : Bool := Prod.snd __s
              pure (ForInStep.yield (st, leEdges, changed))
            else pure (ForInStep.yield (st, leEdges, changed)))
          fun (x : Option Nat) => pure (ForInStep.yield (st, leEdges, changed))
      else pure (ForInStep.yield (st, leEdges, changed))
    else pure (ForInStep.yield (st, leEdges, changed))

def rule3Diff (pAff qAff : Affine) (pi : Nat) (__do_jp : Unit → BuildState → HMr → Bool → Id (ForInStep SLr)) :
    Unit → BuildState → HMr → Bool → Id (ForInStep SLr) :=
  fun (__r : Unit) (st : BuildState) (leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
      (changed : Bool) =>
    have diffAB : Affine := Affine.sub pAff qAff;
    if (Affine.c diffAB == 0 && !Array.isEmpty (Affine.terms diffAB)) = true then
      circuitMemsegWidth?.match_7
        (fun (x : Option Nat) =>
          Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
        (BuildState.internMap st)[diffAB]?
        (fun (sid : Nat) =>
          if (BuildState.isBool st)[sid]! = true then
            markBoolSt.match_1
              (fun (x : Nat × BuildState) =>
                Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
              (internSt st (Affine.neg qAff)) fun (nqid : Nat) (st1 : BuildState) =>
              have st : BuildState := st1;
              have __do_jp :
                Unit →
                  BuildState →
                    Bool →
                      Id
                        (ForInStep
                          (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
                fun (__r : Unit) (st : BuildState) (changed : Bool) =>
                have __do_jp :
                  Unit →
                    BuildState →
                      Bool →
                        Id
                          (ForInStep
                            (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
                  fun (__r : Unit) (st : BuildState) (changed : Bool) =>
                  buildInnerStep.match_14
                    (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                      Id
                        (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                    (insertLeEdge leEdges pi sid)
                    fun (f1 : Bool) (le1 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                    buildInnerStep.match_14
                      (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                        Id
                          (ForInStep
                            (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                      (insertLeEdge le1 nqid sid)
                      fun (f2 : Bool) (le2 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                      have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := le2;
                      have changed : Bool := changed || f1 || f2;
                      __do_jp () st leEdges changed;
                if (!(BuildState.isBool st)[nqid]!) = true then
                  have st : BuildState :=
                    { internMap := BuildState.internMap st, affs := BuildState.affs st,
                      isBool := Array.set! (BuildState.isBool st) nqid true,
                      zeroVars := BuildState.zeroVars st, prodPairs := BuildState.prodPairs st,
                      prodSet := BuildState.prodSet st };
                  have changed : Bool := true;
                  __do_jp () st changed
                else __do_jp () st changed;
              if (!(BuildState.isBool st)[pi]!) = true then
                have st : BuildState :=
                  { internMap := BuildState.internMap st, affs := BuildState.affs st,
                    isBool := Array.set! (BuildState.isBool st) pi true,
                    zeroVars := BuildState.zeroVars st, prodPairs := BuildState.prodPairs st,
                    prodSet := BuildState.prodSet st };
                have changed : Bool := true;
                __do_jp () st changed
              else __do_jp () st changed
          else __do_jp () st leEdges changed)
        fun (x : Option Nat) => __do_jp () st leEdges changed
    else __do_jp () st leEdges changed

def rule3Sum (pAff qAff : Affine) (pi qi : Nat) (__do_jp : Unit → BuildState → HMr → Bool → Id (ForInStep SLr)) :
    Unit → BuildState → HMr → Bool → Id (ForInStep SLr) :=
  fun (__r : Unit) (st : BuildState) (leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
      (changed : Bool) =>
    have sumAB : Affine := Affine.add pAff qAff;
    have __do_jp :
      Unit →
        BuildState →
          Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) →
            Bool → Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
      (rule3Diff pAff qAff pi __do_jp);
    if (Affine.c sumAB == 0 && !Array.isEmpty (Affine.terms sumAB)) = true then
      circuitMemsegWidth?.match_7
        (fun (x : Option Nat) =>
          Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
        (BuildState.internMap st)[sumAB]?
        (fun (sid : Nat) =>
          if (BuildState.isBool st)[sid]! = true then
            have __do_jp :
              Unit →
                BuildState →
                  Bool →
                    Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
              fun (__r : Unit) (st : BuildState) (changed : Bool) =>
              have __do_jp :
                Unit →
                  BuildState →
                    Bool →
                      Id
                        (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
                fun (__r : Unit) (st : BuildState) (changed : Bool) =>
                buildInnerStep.match_14
                  (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                    Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                  (insertLeEdge leEdges pi sid)
                  fun (f1 : Bool) (le1 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                  buildInnerStep.match_14
                    (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                      Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                    (insertLeEdge le1 qi sid)
                    fun (f2 : Bool) (le2 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := le2;
                    have changed : Bool := changed || f1 || f2;
                    __do_jp () st leEdges changed;
              if (!(BuildState.isBool st)[qi]!) = true then
                have st : BuildState :=
                  { internMap := BuildState.internMap st, affs := BuildState.affs st,
                    isBool := Array.set! (BuildState.isBool st) qi true,
                    zeroVars := BuildState.zeroVars st, prodPairs := BuildState.prodPairs st,
                    prodSet := BuildState.prodSet st };
                have changed : Bool := true;
                __do_jp () st changed
              else __do_jp () st changed;
            if (!(BuildState.isBool st)[pi]!) = true then
              have st : BuildState :=
                { internMap := BuildState.internMap st, affs := BuildState.affs st,
                  isBool := Array.set! (BuildState.isBool st) pi true,
                  zeroVars := BuildState.zeroVars st, prodPairs := BuildState.prodPairs st,
                  prodSet := BuildState.prodSet st };
              have changed : Bool := true;
              __do_jp () st changed
            else __do_jp () st changed
          else __do_jp () st leEdges changed)
        fun (x : Option Nat) => __do_jp () st leEdges changed
    else __do_jp () st leEdges changed

def rule3Body (one : Affine) :
    Nat → SLr → Id (ForInStep SLr) :=
  fun (idx : Nat) (__s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
    have st : BuildState := Prod.fst __s;
    have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s;
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    instHashableAffine.match_1
      (fun (x : Nat × Nat) =>
        Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
      (BuildState.prodPairs st)[idx]! fun (pi qi : Nat) =>
      have pAff : Affine := (BuildState.affs st)[pi]!;
      have qAff : Affine := (BuildState.affs st)[qi]!;
      have pc : Nat := Affine.c pAff;
      have qc : Nat := Affine.c qAff;
      have __do_jp :
        Unit →
          BuildState →
            Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) →
              Bool → Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
        (rule3Act one pAff qAff pc qc);
      if
          (pc == 0 && qc == 0 && !Array.isEmpty (Affine.terms pAff) && !Array.isEmpty (Affine.terms qAff)) =
            true then
        have paId : Option Nat :=
          if (BuildState.isBool st)[pi]! = true then some pi
          else
            internSt.match_1 (fun (x : Option Nat) => Option Nat)
              (BuildState.internMap st)[Affine.neg pAff]?
              (fun (id : Nat) => if (BuildState.isBool st)[id]! = true then some id else none)
              fun (_ : Unit) => none;
        have qaId : Option Nat :=
          if (BuildState.isBool st)[qi]! = true then some qi
          else
            internSt.match_1 (fun (x : Option Nat) => Option Nat)
              (BuildState.internMap st)[Affine.neg qAff]?
              (fun (id : Nat) => if (BuildState.isBool st)[id]! = true then some id else none)
              fun (_ : Unit) => none;
        have __do_jp :
          Unit →
            BuildState →
              Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) →
                Bool → Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
          (rule3Sum pAff qAff pi qi __do_jp);
        circuitMemsegWidth?.match_1
          (fun (paId qaId : Option Nat) =>
            Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
          paId qaId
          (fun (pai qai : Nat) =>
            have s : Affine := Affine.add (BuildState.affs st)[pai]! (BuildState.affs st)[qai]!;
            if (Affine.c s == 0 && !Array.isEmpty (Affine.terms s)) = true then
              markBoolSt.match_1
                (fun (x : Nat × BuildState) =>
                  Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                (internSt st s) fun (sid : Nat) (st1 : BuildState) =>
                have st : BuildState := st1;
                have __do_jp :
                  Unit →
                    BuildState →
                      Bool →
                        Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
                  fun (__r : Unit) (st : BuildState) (changed : Bool) =>
                  buildInnerStep.match_14
                    (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                      Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                    (insertLeEdge leEdges pai sid)
                    fun (f1 : Bool) (le1 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                    buildInnerStep.match_14
                      (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                        Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                      (insertLeEdge le1 qai sid)
                      fun (f2 : Bool) (le2 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                      have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := le2;
                      have changed : Bool := changed || f1 || f2;
                      __do_jp () st leEdges changed;
                if (!(BuildState.isBool st)[sid]!) = true then
                  have st : BuildState :=
                    { internMap := BuildState.internMap st, affs := BuildState.affs st,
                      isBool := Array.set! (BuildState.isBool st) sid true,
                      zeroVars := BuildState.zeroVars st, prodPairs := BuildState.prodPairs st,
                      prodSet := BuildState.prodSet st };
                  have changed : Bool := true;
                  __do_jp () st changed
                else __do_jp () st changed
            else __do_jp () st leEdges changed)
          fun (x x_1 : Option Nat) => __do_jp () st leEdges changed
      else __do_jp () st leEdges changed

def zwoBidBody (st : BuildState) (s : Nat) (zset : Std.HashSet.Raw Nat) (sid : Nat) :
    Nat → Array (Nat × Nat) → Id (ForInStep (Array (Nat × Nat))) :=
  fun (bid : Nat) (__s : Array (Nat × Nat)) =>
    have zwoBools : Array (Nat × Nat) := __s;
    if ((BuildState.isBool st)[bid]! && bid != sid) = true then
      have bAff : Affine := (BuildState.affs st)[bid]!;
      if (Affine.c bAff == 0 && decide (Array.size (Affine.terms bAff) ≥ 2)) = true then
        have allZwo : Bool :=
          Array.all (Affine.terms bAff) fun (x : Nat × Nat) =>
            instHashableAffine.match_1 (fun (x : Nat × Nat) => Bool) x fun (k snd : Nat) =>
              k % 2 == 0 &&
                have col : Nat := k / 2;
                col == s || Std.HashSet.Raw.contains zset col;
        if allZwo = true then
          have zwoBools : Array (Nat × Nat) := Array.push zwoBools (sid, bid);
          pure (ForInStep.yield zwoBools)
        else pure (ForInStep.yield zwoBools)
      else pure (ForInStep.yield zwoBools)
    else pure (ForInStep.yield zwoBools)

def zwoBoolsBody (st : BuildState) (curLen : Nat) :
    Nat × Std.HashSet.Raw Nat → Array (Nat × Nat) → Id (ForInStep (Array (Nat × Nat))) :=
  fun (x : Nat × Std.HashSet.Raw Nat) (__s : Array (Nat × Nat)) =>
    have zwoBools : Array (Nat × Nat) := __s;
    buildInnerStep.match_7 (fun (x : Nat × Std.HashSet.Raw Nat) => Id (ForInStep (Array (Nat × Nat)))) x
      fun (s : Nat) (zset : Std.HashSet.Raw Nat) =>
      circuitMemsegWidth?.match_7 (fun (x : Option Nat) => Id (ForInStep (Array (Nat × Nat))))
        (BuildState.internMap st)[Affine.mainCur s]?
        (fun (sid : Nat) =>
          if (BuildState.isBool st)[sid]! = true then do
            let __s ←
              forIn [:curLen] zwoBools (zwoBidBody st s zset sid)
            have zwoBools : Array (Nat × Nat) := __s
            pure (ForInStep.yield zwoBools)
          else pure (ForInStep.yield zwoBools))
        fun (x : Option Nat) => pure (ForInStep.yield zwoBools)

def zwoBoolsRecBody :
    Nat × Nat → SLr → Id (ForInStep SLr) :=
  fun (x : Nat × Nat) (__s : BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool) =>
    have st : BuildState := Prod.fst __s;
    have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s;
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    instHashableAffine.match_1
      (fun (x : Nat × Nat) =>
        Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
      x fun (sid bid : Nat) =>
      have d : Affine := Affine.sub (BuildState.affs st)[sid]! (BuildState.affs st)[bid]!;
      if (Affine.c d == 0 && !Array.isEmpty (Affine.terms d)) = true then
        markBoolSt.match_1
          (fun (x : Nat × BuildState) =>
            Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
          (internSt st d) fun (did : Nat) (st1 : BuildState) =>
          have st : BuildState := st1;
          have __do_jp :
            Unit →
              BuildState →
                Bool → Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
            fun (__r : Unit) (st : BuildState) (changed : Bool) =>
            buildInnerStep.match_14
              (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
              (insertLeEdge leEdges bid sid)
              fun (f1 : Bool) (le1 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
              buildInnerStep.match_14
                (fun (x : Bool × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                  Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)))
                (insertLeEdge le1 did sid)
                fun (f2 : Bool) (le2 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
                have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := le2;
                have changed : Bool := changed || f1 || f2;
                have __do_jp :
                  Unit →
                    BuildState →
                      Bool →
                        Id (ForInStep (BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool)) :=
                  fun (__r : Unit) (st : BuildState) (changed : Bool) =>
                  if (!Std.HashSet.Raw.contains (BuildState.prodSet st) (did, bid)) = true then
                    have st : BuildState :=
                      { internMap := BuildState.internMap st, affs := BuildState.affs st,
                        isBool := BuildState.isBool st, zeroVars := BuildState.zeroVars st,
                        prodPairs := Array.push (BuildState.prodPairs st) (did, bid),
                        prodSet := Std.HashSet.Raw.insert (BuildState.prodSet st) (did, bid) };
                    have changed : Bool := true;
                    pure (ForInStep.yield (st, leEdges, changed))
                  else pure (ForInStep.yield (st, leEdges, changed));
                if (!Std.HashSet.Raw.contains (BuildState.prodSet st) (bid, did)) = true then
                  have st : BuildState :=
                    { internMap := BuildState.internMap st, affs := BuildState.affs st,
                      isBool := BuildState.isBool st, zeroVars := BuildState.zeroVars st,
                      prodPairs := Array.push (BuildState.prodPairs st) (bid, did),
                      prodSet := Std.HashSet.Raw.insert (BuildState.prodSet st) (bid, did) };
                  have changed : Bool := true;
                  __do_jp () st changed
                else __do_jp () st changed;
          if (!(BuildState.isBool st)[did]!) = true then
            have st : BuildState :=
              { internMap := BuildState.internMap st, affs := BuildState.affs st,
                isBool := Array.set! (BuildState.isBool st) did true, zeroVars := BuildState.zeroVars st,
                prodPairs := BuildState.prodPairs st, prodSet := BuildState.prodSet st };
            have changed : Bool := true;
            __do_jp () st changed
          else __do_jp () st changed
      else pure (ForInStep.yield (st, leEdges, changed))

def recBody :
    Affine × Affine → BuildState × Bool → Id (ForInStep (BuildState × Bool)) :=
  fun (x : Affine × Affine) (__s : BuildState × Bool) =>
    have st : BuildState := Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    buildInnerStep.match_1 (fun (x : Affine × Affine) => Id (ForInStep (BuildState × Bool))) x
      fun (a b : Affine) =>
      recordPairSt.match_1 (fun (x : Bool × BuildState) => Id (ForInStep (BuildState × Bool)))
        (recordPairSt st a b) fun (f : Bool) (st' : BuildState) =>
        have st : BuildState := st';
        have changed : Bool := changed || f;
        pure (ForInStep.yield (st, changed))

def droppedPairsBody (st : BuildState) :
    Nat → Array (Affine × Affine) → Id (ForInStep (Array (Affine × Affine))) :=
  fun (idx : Nat) (__s : Array (Affine × Affine)) =>
    have droppedPairs : Array (Affine × Affine) := __s;
    instHashableAffine.match_1 (fun (x : Nat × Nat) => Id (ForInStep (Array (Affine × Affine))))
      (BuildState.prodPairs st)[idx]! fun (pi qi : Nat) =>
      if pi > qi then pure (ForInStep.yield droppedPairs)
      else
        have daOpt : Option Affine := dropZeroVarsOpt (BuildState.affs st)[pi]! (BuildState.zeroVars st);
        have dbOpt : Option Affine := dropZeroVarsOpt (BuildState.affs st)[qi]! (BuildState.zeroVars st);
        if (Option.isNone daOpt && Option.isNone dbOpt) = true then pure (ForInStep.yield droppedPairs)
        else
          have da : Affine := Option.getD daOpt (BuildState.affs st)[pi]!;
          have db : Affine := Option.getD dbOpt (BuildState.affs st)[qi]!;
          if (Array.isEmpty (Affine.terms da) || Array.isEmpty (Affine.terms db)) = true then
            pure (ForInStep.yield droppedPairs)
          else
            have already : Bool :=
              circuitMemsegWidth?.match_1 (fun (x x_1 : Option Nat) => Bool) (BuildState.internMap st)[da]?
                (BuildState.internMap st)[db]?
                (fun (aid bid : Nat) => Std.HashSet.Raw.contains (BuildState.prodSet st) (aid, bid))
                fun (x x_1 : Option Nat) => false;
            if (!already) = true then
              have droppedPairs : Array (Affine × Affine) := Array.push droppedPairs (da, db);
              pure (ForInStep.yield droppedPairs)
            else pure (ForInStep.yield droppedPairs)

def droppedBoolsBody (st : BuildState) :
    Nat → Array Affine → Id (ForInStep (Array Affine)) :=
  fun (id : Nat) (__s : Array Affine) =>
    have droppedBools : Array Affine := __s;
    if (!(BuildState.isBool st)[id]!) = true then pure (ForInStep.yield droppedBools)
    else
      buildInnerStep.match_3 (fun (x : Option Affine) => Id (ForInStep (Array Affine)))
        (dropZeroVarsOpt (BuildState.affs st)[id]! (BuildState.zeroVars st))
        (fun (da : Affine) =>
          have alreadyBool : Bool :=
            internSt.match_1 (fun (x : Option Nat) => Bool) (BuildState.internMap st)[da]?
              (fun (did : Nat) => (BuildState.isBool st)[did]!) fun (_ : Unit) => false;
          if (!alreadyBool) = true then
            have droppedBools : Array Affine := Array.push droppedBools da;
            pure (ForInStep.yield droppedBools)
          else pure (ForInStep.yield droppedBools))
        fun (x : Option Affine) => pure (ForInStep.yield droppedBools)

def droppedBoolsRecBody :
    Affine → BuildState × Bool → Id (ForInStep (BuildState × Bool)) :=
  fun (da : Affine) (__s : BuildState × Bool) =>
    have st : BuildState := Prod.fst __s;
    have changed : Bool := Prod.snd __s;
    markBoolSt.match_1 (fun (x : Nat × BuildState) => Id (ForInStep (BuildState × Bool))) (internSt st da)
      fun (did : Nat) (st1 : BuildState) =>
      have st : BuildState := st1;
      if (!(BuildState.isBool st)[did]!) = true then
        have st : BuildState :=
          { internMap := BuildState.internMap st, affs := BuildState.affs st,
            isBool := Array.set! (BuildState.isBool st) did true, zeroVars := BuildState.zeroVars st,
            prodPairs := BuildState.prodPairs st, prodSet := BuildState.prodSet st };
        have changed : Bool := true;
        pure (ForInStep.yield (st, changed))
      else pure (ForInStep.yield (st, changed))

def stepCopy : Option Nat →
  Nat →
    Nat →
      Nat →
        Array (Nat × Nat × Nat) →
          Array Affine →
            Bool →
              Nat →
                Nat →
                  BuildState →
                    Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) →
                      Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) →
                        Bool ×
                          Nat ×
                            Nat ×
                              BuildState ×
                                Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) :=
fun (assumedOne : Option Nat) (baseProdLen baseAffLen zFuel : Nat) (tripleZeros : Array (Nat × Nat × Nat))
    (linearZeros : Array Affine) (isFirstIter : Bool) (prevZeroLen0 prevBoolCount0 : Nat) (st0 : BuildState)
    (leEdges0 zwoCols0 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) =>
  Id.run
    (have one : Affine := Affine.constant 1;
    have st : BuildState := st0;
    have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := leEdges0;
    have zwoCols : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := zwoCols0;
    have prevZeroLen : Nat := prevZeroLen0;
    have prevBoolCount : Nat := prevBoolCount0;
    have changed : Bool := false;
    have curBoolCount : Nat :=
      Array.foldl (fun (acc : Nat) (b : Bool) => if b = true then acc + 1 else acc) 0 (BuildState.isBool st);
    have __do_jp :
      Unit →
        BuildState →
          Nat →
            Bool →
              Id
                (Bool ×
                  Nat ×
                    Nat ×
                      BuildState ×
                        Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) :=
      fun (__r : Unit) (st : BuildState) (prevBoolCount : Nat) (changed : Bool) =>
      have __do_jp :
        Unit →
          BuildState →
            Nat →
              Bool →
                Id
                  (Bool ×
                    Nat ×
                      Nat ×
                        BuildState ×
                          Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) :=
        fun (__r : Unit) (st : BuildState) (prevZeroLen : Nat) (changed : Bool) => do
        let __s ←
          forIn (BuildState.prodPairs st) zwoCols
              (zwoScanBody st)
        have zwoCols : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := __s
        have zwoSnap : Array (Nat × Std.HashSet.Raw Nat) := Std.HashMap.Raw.toArray zwoCols
        let __s ←
          forIn zwoSnap (zwoCols, changed)
              (zwoClosureBody)
        have zwoCols : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s
        have changed : Bool := Prod.snd __s
        have newPairs : Array (Affine × Affine) := #[]
        let __s ←
          forIn tripleZeros newPairs (rule1Body st zwoCols)
        have newPairs : Array (Affine × Affine) := __s
        let __s ←
          forIn linearZeros (st, leEdges, changed)
              (rule1bBody one)
        have st : BuildState := Prod.fst __s
        have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s
        have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s
        have changed : Bool := Prod.snd __s
        let __s ←
          forIn (BuildState.prodPairs st) newPairs (rule2Body one st)
        have newPairs : Array (Affine × Affine) := __s
        have zeroWithVars : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := rawMapEmpty
        let __s ←
          forIn (BuildState.prodPairs st) zeroWithVars
              (zwvBody st)
        have zeroWithVars : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := __s
        let __s ←
          forIn (BuildState.prodPairs st) newPairs (rule2bBody st zeroWithVars)
        have newPairs : Array (Affine × Affine) := __s
        have candSums : Std.HashSet.Raw Nat := rawSetEmpty
        let __s ←
          forIn (BuildState.prodPairs st) candSums (candSumsBody st)
        have candSums : Std.HashSet.Raw Nat := __s
        let __s ←
          forIn candSums (st, leEdges, changed)
              (rule2cBody one)
        have st : BuildState := Prod.fst __s
        have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s
        have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s
        have changed : Bool := Prod.snd __s
        have __do_jp :
          Unit →
            BuildState →
              Bool →
                Id
                  (Bool ×
                    Nat ×
                      Nat ×
                        BuildState ×
                          Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) :=
          fun (__r : Unit) (st : BuildState) (changed : Bool) =>
          have snapLen : Nat := Array.size (BuildState.prodPairs st);
          do
          let __s ←
            forIn [:snapLen] (st, leEdges, changed)
                (rule3Body one)
          have st : BuildState := Prod.fst __s
          have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s
          have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s
          have changed : Bool := Prod.snd __s
          have curLen : Nat := Array.size (BuildState.affs st)
          have zwoBools : Array (Nat × Nat) := #[]
          let __s ←
            forIn zwoCols zwoBools (zwoBoolsBody st curLen)
          have zwoBools : Array (Nat × Nat) := __s
          let __s ←
            forIn zwoBools (st, leEdges, changed)
                (zwoBoolsRecBody)
          have st : BuildState := Prod.fst __s
          have __s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Bool := Prod.snd __s
          have leEdges : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) := Prod.fst __s
          have changed : Bool := Prod.snd __s
          pure (changed, prevZeroLen, prevBoolCount, st, leEdges, zwoCols)
        if (!Array.isEmpty newPairs) = true then do
            let __s ←
              forIn newPairs (st, changed) (recBody)
            have st : BuildState := Prod.fst __s
            have changed : Bool := Prod.snd __s
            have st : BuildState := sortPairs st
            __do_jp () st changed
          else __do_jp () st changed;
      if (Option.isNone assumedOne && decide (Std.HashSet.Raw.size (BuildState.zeroVars st) > prevZeroLen)) = true then
        have prevZeroLen : Nat := Std.HashSet.Raw.size (BuildState.zeroVars st);
        have droppedPairs : Array (Affine × Affine) := #[];
        do
        let __s ←
          forIn [:baseProdLen] droppedPairs (droppedPairsBody st)
        have droppedPairs : Array (Affine × Affine) := __s
        have __do_jp :
          Unit →
            BuildState →
              Bool →
                Id
                  (Bool ×
                    Nat ×
                      Nat ×
                        BuildState ×
                          Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) :=
          fun (__r : Unit) (st : BuildState) (changed : Bool) =>
          have droppedBools : Array Affine := #[];
          do
          let __s ←
            forIn [:baseAffLen] droppedBools (droppedBoolsBody st)
          have droppedBools : Array Affine := __s
          let __s ←
            forIn droppedBools (st, changed) (droppedBoolsRecBody)
          have st : BuildState := Prod.fst __s
          have changed : Bool := Prod.snd __s
          __do_jp () st prevZeroLen changed
        if (!Array.isEmpty droppedPairs) = true then do
            let __s ←
              forIn droppedPairs (st, changed) (recBody)
            have st : BuildState := Prod.fst __s
            have changed : Bool := Prod.snd __s
            __do_jp () st changed
          else __do_jp () st changed
      else __do_jp () st prevZeroLen changed;
    if
        (Option.isNone assumedOne &&
            (isFirstIter || decide (curBoolCount > prevBoolCount) ||
              decide (Std.HashSet.Raw.size (BuildState.zeroVars st) > prevZeroLen))) =
          true then
      have prevBoolCount : Nat := curBoolCount;
      recordPairSt.match_1
        (fun (x : Bool × BuildState) =>
          Id
            (Bool ×
              Nat ×
                Nat ×
                  BuildState × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)))
        (discoverZeroVarsFixpoint baseProdLen linearZeros zFuel st false) fun (zAdded : Bool) (st' : BuildState) =>
        have st : BuildState := st';
        if zAdded = true then
          have changed : Bool := true;
          __do_jp () st prevBoolCount changed
        else __do_jp () st prevBoolCount changed
    else __do_jp () st prevBoolCount changed)

theorem buildInnerStep_eq_copy : buildInnerStep = stepCopy := by
  unfold_strip_md [buildInnerStep, stepCopy, candBody, candJp, candSumsBody, droppedBoolsBody, droppedBoolsRecBody, droppedPairsBody, negColsBody, posSingleBody, r2cJp, r2cLeBody, recBody, rule1bBody, rule1Body, rule1PermBody, rule2bBody, rule2Body, rule2cBody, rule3Act, rule3Body, rule3Diff, rule3QBody, rule3QJp, rule3Sum, zwoBidBody, zwoBoolsBody, zwoBoolsRecBody, zwoClosureBody, zwoGcBody, zwoPBody, zwoScanBody, zwvBody]
  rfl

/-! ## Loop bodies of the initial zero scan of `buildInner`

These are the zero-scan loop body of `buildInner` and its helpers, printed verbatim; proofs about
`buildInner` convert the inline body to `scanBody` by definitional unfolding. -/

def scanTriJp (fs : Array Affine) (tripleZeros : Array (Nat × Nat × Nat)) (linearZeros : Array Affine) :
    Unit → BuildState → Bool → Id (ForInStep (BuildState × Array (Nat × Nat × Nat) × Array Affine)) :=
  fun (__r : Unit) (st : BuildState) (lifted : Bool) =>
    if (!lifted) = true then
      markBoolSt.match_1
        (fun (x : Nat × BuildState) =>
          Id (ForInStep (BuildState × Array (Nat × Nat × Nat) × Array Affine)))
        (internSt st fs[0]!) fun (i0 : Nat) (t0 : BuildState) =>
        markBoolSt.match_1
          (fun (x : Nat × BuildState) =>
            Id (ForInStep (BuildState × Array (Nat × Nat × Nat) × Array Affine)))
          (internSt t0 fs[1]!) fun (i1 : Nat) (t1 : BuildState) =>
          markBoolSt.match_1
            (fun (x : Nat × BuildState) =>
              Id (ForInStep (BuildState × Array (Nat × Nat × Nat) × Array Affine)))
            (internSt t1 fs[2]!) fun (i2 : Nat) (t2 : BuildState) =>
            have st : BuildState := t2;
            have tripleZeros : Array (Nat × Nat × Nat) := Array.push tripleZeros (i0, i1, i2);
            pure (ForInStep.yield (st, tripleZeros, linearZeros))
    else pure (ForInStep.yield (st, tripleZeros, linearZeros))

def scanPermBody (s : Nat) :
    Affine × Affine × Affine → BuildState × Bool → Id (ForInStep (BuildState × Bool)) :=
  fun (x : Affine × Affine × Affine) (__s : BuildState × Bool) =>
    have st : BuildState := Prod.fst __s;
    have lifted : Bool := Prod.snd __s;
    buildInner.match_1
      (fun (x : Affine × Affine × Affine) => Id (ForInStep (BuildState × Bool))) x
      fun (sf af bf : Affine) =>
      if (isSingleVar? sf == some s) = true then
        recordPairSt.match_1
          (fun (x : Bool × BuildState) => Id (ForInStep (BuildState × Bool)))
          (recordPairSt st af bf) fun (fst : Bool) (st' : BuildState) =>
          have st : BuildState := st';
          have lifted : Bool := true;
          pure (ForInStep.done (st, lifted))
      else pure (ForInStep.yield (st, lifted))

def scanBody (nodes : Array NodeView) (nodeAffs : Array (Option Affine)) (assumedOne : Option Nat) :
    Nat → BuildState × Array (Nat × Nat × Nat) × Array Affine → Id (ForInStep (BuildState × Array (Nat × Nat × Nat) × Array Affine)) :=
  fun (z : Nat) (__s : BuildState × Array (Nat × Nat × Nat) × Array Affine) =>
    have st : BuildState := Prod.fst __s;
    have __s : Array (Nat × Nat × Nat) × Array Affine := Prod.snd __s;
    have tripleZeros : Array (Nat × Nat × Nat) := Prod.fst __s;
    have linearZeros : Array Affine := Prod.snd __s;
    circuitMemsegWidth?.match_3
      (fun (x : Option (Nat × Array Affine)) =>
        Id (ForInStep (BuildState × Array (Nat × Nat × Nat) × Array Affine)))
      (collectMulFactorsExt nodes z nodeAffs)
      (fun (tc : Nat) (fs : Array Affine) =>
        if (tc == 0 && Array.all fs Affine.isCurOnly) = true then
          if (Array.size fs == 1) = true then
            circuitMemsegWidth?.match_7
              (fun (x : Option Nat) => Id (ForInStep (BuildState × Array (Nat × Nat × Nat) × Array Affine)))
              (isSingleVar? fs[0]!)
              (fun (v : Nat) =>
                have st : BuildState :=
                  { internMap := BuildState.internMap st, affs := BuildState.affs st,
                    isBool := BuildState.isBool st,
                    zeroVars := Std.HashSet.Raw.insert (BuildState.zeroVars st) v,
                    prodPairs := BuildState.prodPairs st, prodSet := BuildState.prodSet st };
                pure (ForInStep.yield (st, tripleZeros, linearZeros)))
              fun (x : Option Nat) =>
              if (!Array.isEmpty (Affine.terms fs[0]!)) = true then
                have linearZeros : Array Affine := Array.push linearZeros fs[0]!;
                pure (ForInStep.yield (st, tripleZeros, linearZeros))
              else pure (ForInStep.yield (st, tripleZeros, linearZeros))
          else
            if (Array.size fs == 2) = true then
              recordPairSt.match_1
                (fun (x : Bool × BuildState) =>
                  Id (ForInStep (BuildState × Array (Nat × Nat × Nat) × Array Affine)))
                (recordPairSt st fs[0]! fs[1]!) fun (fst : Bool) (st' : BuildState) =>
                have st : BuildState := st';
                pure (ForInStep.yield (st, tripleZeros, linearZeros))
            else
              if (Array.size fs == 3) = true then
                have lifted : Bool := false;
                have __do_jp :
                  Unit →
                    BuildState →
                      Bool → Id (ForInStep (BuildState × Array (Nat × Nat × Nat) × Array Affine)) :=
                  (scanTriJp fs tripleZeros linearZeros);
                circuitMemsegWidth?.match_7
                  (fun (assumedOne : Option Nat) =>
                    Id (ForInStep (BuildState × Array (Nat × Nat × Nat) × Array Affine)))
                  assumedOne
                  (fun (s : Nat) =>
                    have perms : Array (Affine × Affine × Affine) :=
                      #[(fs[0]!, fs[1]!, fs[2]!), (fs[1]!, fs[0]!, fs[2]!), (fs[2]!, fs[0]!, fs[1]!)];
                    do
                    let __s ←
                      forIn perms (st, lifted) (scanPermBody s)
                    have st : BuildState := Prod.fst __s
                    have lifted : Bool := Prod.snd __s
                    __do_jp () st lifted)
                  fun (x : Option Nat) => __do_jp () st lifted
              else pure (ForInStep.yield (st, tripleZeros, linearZeros))
        else pure (ForInStep.yield (st, tripleZeros, linearZeros)))
      fun (x : Option (Nat × Array Affine)) => pure (ForInStep.yield (st, tripleZeros, linearZeros))

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.Copy.buildInnerStep_eq_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildInnerStep_eq_copy

end Ix.Cert.ProgramBridge.DynamicMemsegCert.Copy
