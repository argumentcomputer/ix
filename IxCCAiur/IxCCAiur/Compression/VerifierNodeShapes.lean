import IxCCAiur.Compression.CompressWrapPure

open scoped Ix.Circuit
open StarkWire CompressWrapPure

namespace VerifierNodeShapes

/-- Nodes with two inputs share the same stage-2 dependency calculation. Keeping the
lookup after classification gives it a single case selector in the recursive circuit. -/
inductive Stage2Inputs where
  | constant (flag : Nat)
  | one (index : Nat)
  | two (left right : Nat)

@[circuit_noinline]
def stage2Inputs : SysNode → Stage2Inputs
  | .var s _ _ => .constant (if s == 2 then 1 else 0)
  | .neg x => .one x
  | .add x y | .sub x y | .mul x y => .two x y
  | _ => .constant 0

@[circuit_noinline]
def stage2Flag (nd : SysNode) (flags : NatList) (index : Nat) : Nat :=
  match stage2Inputs nd with
  | .constant flag => flag
  | .one i => vkPrior flags index i
  | .two i j =>
    let left := if vkPrior flags index i == 1 then 1 else 0
    let right := if vkPrior flags index j == 1 then 1 else 0
    if left + right == 0 then 0 else 1

theorem sysNodeHasS2_eq_stage2Flag (nd : SysNode) (flags : NatList) (index : Nat) :
    sysNodeHasS2 nd flags index = stage2Flag nd flags index := by
  cases nd <;> simp only [sysNodeHasS2, stage2Flag, stage2Inputs]
  all_goals repeat' split <;> simp_all <;> omega

@[circuit_noinline]
def buildAffsNeg (acc : OptAffList) (idx a : Nat) : OptAff :=
  match priorAff acc idx a with
  | .some ca ta => .some (glNeg ca) (affTermsScale ta (glNeg 1))
  | .none => .none

@[circuit_noinline]
def buildAffsAdd (acc : OptAffList) (idx a b : Nat) : OptAff :=
  match priorAff acc idx a, priorAff acc idx b with
  | .some ca ta, .some cb tb =>
    let r := affTermsAdd ta tb 1024
    if r.ok == 1 then .some (glAdd ca cb) r.terms else .none
  | _, _ => .none

@[circuit_noinline]
def buildAffsSub (acc : OptAffList) (idx a b : Nat) : OptAff :=
  match priorAff acc idx a, priorAff acc idx b with
  | .some ca ta, .some cb tb =>
    let r := affTermsAdd ta (affTermsScale tb (glNeg 1)) 1024
    if r.ok == 1 then .some (glSub ca cb) r.terms else .none
  | _, _ => .none

@[circuit_noinline]
def buildAffsMulLeft (cb : Nat) (tb : AffTermList) (ca : Nat) : OptAff :=
  .some (glMul ca cb) (affTermsScale tb ca)

@[circuit_noinline]
def buildAffsMulRight (ca : Nat) (ta : AffTermList) (cb : Nat) : OptAff :=
  .some (glMul ca cb) (affTermsScale ta cb)

@[circuit_noinline]
def buildAffsMul (acc : OptAffList) (idx a b : Nat) : OptAff :=
  let oa := priorAff acc idx a
  let ob := priorAff acc idx b
  let ca := affAsConst oa
  if ca.fst == 1 then
    match ob with
    | .some cb tb => buildAffsMulLeft cb tb ca.snd
    | .none => .none
  else
    let cb := affAsConst ob
    if cb.fst == 1 then
      match oa with
      | .some ca2 ta => buildAffsMulRight ca2 ta cb.snd
      | .none => .none
    else .none

@[circuit_noinline]
def buildAffsNode (acc : OptAffList) (idx : Nat) : SysNode → OptAff
  | .const c => .some c .nil
  | .var src off col =>
    if src == 1 && off == 0 then .some 0 (.cons { col := col, coeff := 1 } .nil) else .none
  | .neg a => buildAffsNeg acc idx a
  | .add a b => buildAffsAdd acc idx a b
  | .sub a b => buildAffsSub acc idx a b
  | .mul a b => buildAffsMul acc idx a b
  | _ => .none

@[circuit_noinline]
def buildAffsStep (nodes : SysNodeList) (acc : OptAffList) (idx : Nat) : OptAffList :=
  match nodes with
  | .nil => acc
  | .cons nd rest => buildAffsStep rest (.cons (buildAffsNode acc idx nd) acc) (idx + 1)
termination_by structural nodes

theorem buildAffs_eq_step (nodes : SysNodeList) (acc : OptAffList) (idx : Nat) :
    buildAffs nodes acc idx = buildAffsStep nodes acc idx := by
  induction nodes generalizing acc idx with
  | nil => rfl
  | cons nd rest ih =>
    simp only [buildAffs, buildAffsStep]
    rw [ih]
    cases nd <;> rfl

end VerifierNodeShapes
