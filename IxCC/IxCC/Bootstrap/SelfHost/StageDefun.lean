import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.AnfCodec
import IxCC.Anf.Entry
import IxCC.Anf.Defun
import IxCC.Anf.WellFormed

/-!
# Self-Hosted Compiler Stage: ANF Closure Defunctionalization (`AnfOut` → `AnfOut`)

Runs ONLY `IxCC.Anf.Entry.run` + `IxCC.Anf.defun` (P8).
Zero `Anf.Walk`, zero `Anf.Shrink`, zero `Anf.Inline`, zero `Anf.Specialize`,
zero `Defun.Flow`/`Narrow`, zero `Fir.Lower`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageDefun

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.AnfCodec

private def rootsAgreeClean (decl : List Nat) (P : IxCC.Anf.Program) : Bool :=
  P.roots.length == decl.length && (P.roots.zip decl).all fun (r, n) => P.arity? r == some n

private def defunWorkStep (e : IxCC.Anf.Exp) (Γ : Nat) (todo : List (IxCC.Anf.Exp × Nat)) :
    List (IxCC.Anf.Exp × Nat) × Nat :=
  match e with
  | .bind _ b body =>
    match b with
    | .fn ps fb => ((fb, Γ + ps.length) :: (body, Γ + 1) :: todo, 2 + Γ)
    | .con _ as | .prim _ as | .call _ as | .app _ as => ((body, Γ + 1) :: todo, as.length + 2)
    | .atom _ | .glob _ | .proj .. => ((body, Γ + 1) :: todo, 2)
  | .join n _ b body => ((b, Γ + n) :: (body, Γ) :: todo, 1)
  | .jump _ as => (todo, as.length + 1)
  | .case _ as d =>
    ((as.map fun a => (a.body, Γ + a.arity)) ++ (d.toList.map (·, Γ)) ++ todo, 1)
  | .ret _ | .trap => (todo, 1)
  | .tick body => ((body, Γ) :: todo, 1)

private def defunWorkGoClean (cap : Nat) : Nat → List (IxCC.Anf.Exp × Nat) → Nat → Nat
  | 0, _, _ => cap + 1
  | _, [], acc => acc
  | fuel + 1, (e, Γ) :: todo, acc =>
    if acc > cap then acc
    else
      let (todo', delta) := defunWorkStep e Γ todo
      defunWorkGoClean cap fuel todo' (acc + delta)

private def programWorkClean (cap : Nat) :
    List (IxCC.Anf.GlobalId × IxCC.Anf.GDef) → Nat → Nat
  | [], used => used
  | (_, gd) :: rest, used =>
    let used := defunWorkGoClean cap (cap + 2) [(gd.body, gd.ps.length)] used
    if used > cap then used else programWorkClean cap rest used

private def defunClean (P : IxCC.Anf.Program) (cap : Nat) : Except String IxCC.Anf.Program :=
  let res : Except IxCC.Anf.Defun.Error IxCC.Anf.Program :=
    match P.globalList.find? (fun (_, gd) => IxCC.Anf.Defun.reservedKey gd.key) with
    | some (g, _) => .error (.input g "a global already keyed as a lifted local function or a dispatcher")
    | none =>
      if P.ctors.any (fun r => IxCC.Anf.Defun.closureKey r.key) ||
          IxCC.Anf.Defun.knownClosure P.known then
        .error .table
      else if programWorkClean IxCC.Anf.maxStepWork P.globalList 0 > IxCC.Anf.maxStepWork then
        .error (.budget "the walk's work exceeds the step work budget")
      else
        match IxCC.Anf.Defun.globalsGo P P.globalList {} [] [] with
        | .error e => .error e
        | .ok (gs, acc, parents) =>
          match IxCC.Anf.Defun.checkSources P acc parents cap with
          | .error e => .error e
          | .ok () => .ok (IxCC.Anf.Defun.assemble P gs acc)
  res.mapError IxCC.Anf.Defun.Error.render

private def handleDefun (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeAnfOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let wantCells := (inp.flags &&& 0x08) == 0
    let cap := if wantCells then cellsBackCap else IxCC.Anf.maxBackWork
    if IxCC.Anf.firstOrder inp.anf && rootsAgreeClean inp.decl inp.anf then
      let payload := encodeAnfOut inp
      .ok (s!"defun: already-fo globals={inp.anf.size} wire={payload.size}B", payload)
    else
      match IxCC.Anf.Entry.run inp.decl inp.anf with
      | .error e => .error (1, s!"anf.entry: {e}")
      | .ok E =>
        match defunClean E cap with
        | .error e => .error (1, e)
        | .ok Q8 =>
          let payload := encodeAnfOut { inp with anf := Q8 }
          .ok (s!"defun: globals={Q8.size} ctors={Q8.ctors.length} wire={payload.size}B", payload)

def stageDefunRun (req : ByteArray) : ByteArray :=
  match handleDefun req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxCC.Bootstrap.SelfHost.StageDefun
