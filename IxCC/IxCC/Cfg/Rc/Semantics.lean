import IxCC.Cfg.Rc.Syntax
import IxCC.Cfg.Semantics
import IxCC.Own.Plain.Semantics

set_option autoImplicit false
namespace IxCC.Cfg.Rc
open IxCC.Own (RVal Heap)

/-- An `Own.Plain` action on the frame's heap. The mode is the first pattern, so that in the default
mode the body and its `match` are today's, at `Heap`; the two modes' bodies are the same text. -/
def actionStep (fr : Frame) (stk : List (Frame × Fir.Var)) :
    {nc : Bool} → Heap nc → List Instr → Action → Sem.Step (State nc) (RVal × Heap nc)
  | false, H, rest, a =>
    match Own.Plain.evalAction fr.env H a with
    | .ok H' => .next (.run { fr with rest } stk H') false
    | .resource r => .fail r
    | .trap => .trap
    | .timeout | .stuck => .stuck
  | true, H, rest, a =>
    match Own.Plain.evalAction fr.env H a with
    | .ok H' => .next (.run { fr with rest } stk H') false
    | .resource r => .fail r
    | .trap => .trap
    | .timeout | .stuck => .stuck

def heapCtorAt (ctors : List Lam.CtorInfo) (idx : Nat) : Option Fir.CtorInfo := do
  let c ← (ctors.filter (fun c => c.arity > 0))[idx]?
  Fir.CtorInfo.ofKey ctors c.key

def isArrInstr : Instr → Bool
  | .bind _ (.fir (.prim (.arr _) _)) => true
  | _ => false

/-- One step. The mode is the first pattern, so that in the default mode the body and its `match`es
are today's, at `Heap`. In the big-`Nat` mode (`Heap true`) a scalar primitive is `Own.Plain.evalPrim`
(a `Nat` result at or above `Own.natCellMin` is a fresh leaf cell) and the field of a `Nat.succ` is the
natural's predecessor placed by `placeNat`, as at the ownership level (`Own.Plain.evalRhs`); every
other instruction is the default mode's, with the same text. -/
def step (P : Program) : {nc : Bool} → State nc → Sem.Step (State nc) (RVal × Heap nc)
  | false, s =>
    match s with
    | .run fr stk H =>
      match fr.rest with
      | i :: rest =>
        if reserved P.base.size i then
          match decode P.base.size i, P.actions.get? fr.fn with
          | some (slot, a), some table =>
            match table.get? slot with
            | some stored => if stored = a then actionStep fr stk H rest a else .stuck
            | none => .stuck
          | _, _ => .stuck
        else if isReuseOp P.base.size i then
          match decodeReset P.base.size i, decodeReuse P.base.size i with
          | some (slotReg, x, ci, mask, uniq), none =>
            match heapCtorAt P.base.ctors ci with
            | some ctor =>
              match Own.Plain.evalResetMask fr.env H x ctor mask uniq with
              | .ok (sv, H') => .next (.run { fr with rest, env := fr.env.insert slotReg sv } stk H') false
              | .resource r => .fail r
              | .trap => .trap
              | .timeout | .stuck => .stuck
            | none => .stuck
          | none, some (dst, slotReg, ci, uniq, args) =>
            match heapCtorAt P.base.ctors ci, fr.env.get? slotReg with
            | some ctor, some sv =>
              match Own.Plain.evalReuseVal fr.env H sv ctor args uniq with
              | .ok (v, H') => .next (.run { fr with rest, env := fr.env.insert dst v } stk H') false
              | .resource r => .fail r
              | .trap => .trap
              | .timeout | .stuck => .stuck
            | _, _ => .stuck
          | _, _ => .stuck
        else if isEnsureUniqOp P.base.size i then
          match decodeEnsureUniq P.base.size i with
          | some (dst, src) =>
            match Own.Plain.evalEnsureUnique fr.env H src with
            | .ok (v, H') => .next (.run { fr with rest, env := fr.env.insert dst v } stk H') false
            | .resource r => .fail r
            | .trap => .trap
            | .timeout | .stuck => .stuck
          | none => .stuck
        else match i with
        | .bind x (.fir (.prim (.arr op) args)) =>
          match Own.evalArgs fr.env args with
          | some vs =>
            match Own.Plain.evalArr H op vs (Fir.listCtors P.base.ctors P.base.known) with
            | .ok (v, H') => .next (.run { fr with rest, env := fr.env.insert x v } stk H') false
            | .resource r => .fail r
            | .trap => .trap
            | .timeout | .stuck => .stuck
          | none => .stuck
        | _ => Cfg.step .rc P.base s
      | [] => Cfg.step .rc P.base s
    | _ => Cfg.step .rc P.base s
  | true, s =>
    match s with
    | .run fr stk H =>
      match fr.rest with
      | i :: rest =>
        if reserved P.base.size i then
          match decode P.base.size i, P.actions.get? fr.fn with
          | some (slot, a), some table =>
            match table.get? slot with
            | some stored => if stored = a then actionStep fr stk H rest a else .stuck
            | none => .stuck
          | _, _ => .stuck
        else if isReuseOp P.base.size i then
          match decodeReset P.base.size i, decodeReuse P.base.size i with
          | some (slotReg, x, ci, mask, uniq), none =>
            match heapCtorAt P.base.ctors ci with
            | some ctor =>
              match Own.Plain.evalResetMask fr.env H x ctor mask uniq with
              | .ok (sv, H') => .next (.run { fr with rest, env := fr.env.insert slotReg sv } stk H') false
              | .resource r => .fail r
              | .trap => .trap
              | .timeout | .stuck => .stuck
            | none => .stuck
          | none, some (dst, slotReg, ci, uniq, args) =>
            match heapCtorAt P.base.ctors ci, fr.env.get? slotReg with
            | some ctor, some sv =>
              match Own.Plain.evalReuseVal fr.env H sv ctor args uniq with
              | .ok (v, H') => .next (.run { fr with rest, env := fr.env.insert dst v } stk H') false
              | .resource r => .fail r
              | .trap => .trap
              | .timeout | .stuck => .stuck
            | _, _ => .stuck
          | _, _ => .stuck
        else if isEnsureUniqOp P.base.size i then
          match decodeEnsureUniq P.base.size i with
          | some (dst, src) =>
            match Own.Plain.evalEnsureUnique fr.env H src with
            | .ok (v, H') => .next (.run { fr with rest, env := fr.env.insert dst v } stk H') false
            | .resource r => .fail r
            | .trap => .trap
            | .timeout | .stuck => .stuck
          | none => .stuck
        else match i with
        | .bind x (.fir (.prim (.arr op) args)) =>
          match Own.evalArgs fr.env args with
          | some vs =>
            match Own.Plain.evalArr H op vs (Fir.listCtors P.base.ctors P.base.known) with
            | .ok (v, H') => .next (.run { fr with rest, env := fr.env.insert x v } stk H') false
            | .resource r => .fail r
            | .trap => .trap
            | .timeout | .stuck => .stuck
          | none => .stuck
        | .bind x (.fir (.prim op args)) =>
          match Own.evalArgs fr.env args with
          | some vs =>
            match Own.Plain.evalPrim P.base.tables H op vs with
            | .ok (v, H') => .next (.run { fr with rest, env := fr.env.insert x v } stk H') false
            | .resource r => .fail r
            | .trap => .trap
            | .timeout | .stuck => .stuck
          | none => .stuck
        | .bind x (.proj y c idx) =>
          if P.base.known.natSucc == some c && idx == 0 then
            match Own.Plain.evalRhs P.base.tables fr.env H (.proj y c idx) with
            | .ok (v, H') => .next (.run { fr with rest, env := fr.env.insert x v } stk H') false
            | .resource r => .fail r
            | .trap => .trap
            | .timeout | .stuck => .stuck
          else Cfg.step .rc P.base s
        | _ => Cfg.step .rc P.base s
      | [] => Cfg.step .rc P.base s
    | _ => Cfg.step .rc P.base s

end IxCC.Cfg.Rc
