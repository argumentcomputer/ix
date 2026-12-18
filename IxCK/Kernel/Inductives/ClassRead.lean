module

public import IxCK.Kernel.Inductives.BlockParts

@[expose] public section

/-!
# The recursor pre-pass (`ClassRead`)

Ported from `con-leche` `7efab4142:ConLeche/Kernel/Inductives/ClassRead.lean`
for IxCK's `Mode`-indexed `Key md`. Reads the motive classes, prefix slot
layout, minor-premise inductive hypotheses, and recursor target classes off
the stream's raw recursor types; every datum read here is re-verified by
`checkBlockClasses` (Gate G3 & G7) and `genRecCheck` (Gate G4 & G6).
-/

namespace Ix.Kernel

/-- A class key read from a recursor motive: `ind.{lvls} ds` over parameter fvars. -/
structure ClassKey (md : Mode) where
  ind : Key md
  lvls : List Level
  ds : List (Expr md)
  deriving Inhabited

/-- One binder of the recursors' shared prefix after the parameters. -/
inductive ClassSlot (md : Mode) where
  | motive (key : ClassKey md)
  | minor (cls : Nat) (ctor : Key md) (ihs : List (Nat × Nat))
  deriving Inhabited

/-- Output of the recursor pre-pass. -/
structure ClassRead (md : Mode) where
  slots : List (ClassSlot md)
  recCls : List Nat
  deriving Inhabited

namespace ClassRead

def classes (r : ClassRead md) : List (ClassKey md) :=
  r.slots.filterMap fun | .motive k => some k | _ => none

def motiveSlot (r : ClassRead md) (c : Nat) : Option Nat :=
  let ms := (List.range r.slots.length).filter fun s =>
    match r.slots[s]? with | some (.motive _) => true | _ => false
  ms[c]?

end ClassRead

def classOfMotiveVar (nP : Nat) (motPos : List Nat) (p : Nat) : Option Nat :=
  if nP ≤ p then motPos.findIdx? (· == p - nP) else none

def classReadMinor (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr md) :
    Option (ClassSlot md) := do
  let n := dom.piBinders.1.length
  let (fvs, concl) ← openPisAtFvars n dom d
  let .fvar p _ := concl.getAppFn | none
  let c ← classOfMotiveVar nP motPos p
  let .const C _ := (← concl.getAppArgs.getLast?).getAppFn | none
  let ihs := (List.range fvs.length).filterMap fun q =>
    match (fvs.getD q default).fvarTypeD.piResult.getAppFn with
    | .fvar p' _ =>
      match classOfMotiveVar nP motPos p' with
      | some t =>
        match (fvs.getD q default).fvarTypeD.piResult.getAppArgs.getLast? with
        | some a =>
          match a.getAppFn with
          | .fvar f _ => if d ≤ f then some (f - d, t) else none
          | _ => none
        | none => none
      | none => none
    | _ => none
  pure (.minor c C ihs)

def classReadSlots (nPc : Key md → Nat) (nP : Nat) :
    Nat → List Nat → Nat → Expr md → Option (List (ClassSlot md))
  | 0, _, _, _ => some []
  | n + 1, motPos, d, .forallE dom body _ => do
    let slot ← match dom.piResult with
      | .sort _ => do
        let (bs, _) := dom.piBinders
        let (mdom, _) ← bs.getLast?
        let .const I us := mdom.getAppFn | none
        pure (ClassSlot.motive ⟨I, us, mdom.getAppArgs.take (nPc I)⟩)
      | _ => classReadMinor nP motPos d dom
    let motPos' := match slot with
      | .motive _ => motPos ++ [d - nP]
      | .minor .. => motPos
    let rest ← classReadSlots nPc nP n motPos' (d + 1) (body.instantiate1 (.fvar d dom))
    pure (slot :: rest)
  | _ + 1, _, _, _ => none

def classReadRecCls (nP : Nat) (motPos : List Nat) (rc : RecShape md) : Option Nat := do
  let (_, concl) ← openPisAtFvars (rc.mI + 1) rc.cvR.type 0
  let .fvar p _ := concl.getAppFn | none
  classOfMotiveVar nP motPos p

def classRead (nP : Nat) (nPc : Key md → Nat) (recs : List (RecShape md)) :
    Option (ClassRead md) := do
  let rc0 ← recs.head?
  if rc0.rP < nP then none
  let (_, body) ← openPisAtFvars nP rc0.cvR.type 0
  let slots ← classReadSlots nPc nP (rc0.rP - nP) [] nP body
  let motPos := (List.range slots.length).filter fun s =>
    match slots[s]? with | some (.motive _) => true | _ => false
  let recCls ← recs.mapM (classReadRecCls nP motPos)
  pure ⟨slots, recCls⟩

end Ix.Kernel
