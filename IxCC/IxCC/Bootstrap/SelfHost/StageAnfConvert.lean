import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.LamCodec
import IxCC.Bootstrap.SelfHost.AnfCodec
import IxCC.Anf.Convert
import IxCC.Anf.Prune

/-!
# Self-Hosted Compiler Stage: ANF Conversion (`FrontOut` → `AnfOut`)

Runs ONLY `Lam → Anf` conversion + strict-safe budget checks + `Anf.Prune`.
Zero `Anf.Walk`, zero `Anf.Shrink`, zero `Anf.Inline`, zero `Anf.Specialize`, zero `Anf.Defun`.

Note on strict `casesOn`: `IxCC.Lam.Term` is a nested inductive (`nmot > 1`), so
`Term.casesOn` stays on `δ` and evaluates 0-arity arms (`.box`, `.trap`) eagerly before
dispatching. All `Lam.Term` worklist loops and `convClean` / `spineClean` keep recursive calls
and continuation invocations strictly OUTSIDE `match t` so `.box`/`.trap` never explode.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageAnfConvert

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.LamCodec
open IxCC.Bootstrap.SelfHost.AnfCodec
open IxCC.Anf
open IxCC.Anf.Convert (VarInfo Cx M Kont Arities emit pass telescope pushParams pureArg fuelFor arities)

private def lamCountStep (t : IxCC.Lam.Term) (todo : List IxCC.Lam.Term) : List IxCC.Lam.Term :=
  match t with
  | .var _ | .glob _ | .lit _ | .box | .trap => todo
  | .lam _ _ b | .tick b | .proj _ _ b => b :: todo
  | .app f a _ | .letE _ f a => f :: a :: todo
  | .con _ fs | .prim _ fs => fs ++ todo
  | .case s alts d =>
    s :: (alts.map fun | .mk _ _ b => b) ++ d.toList ++ todo

private def lamCountUpToLoop (cap : Nat) : Nat → List IxCC.Lam.Term → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, t :: todo, acc =>
    if acc > cap then acc
    else lamCountUpToLoop cap fuel (lamCountStep t todo) (acc + 1)

private def lamNodesUpToClean (cap : Nat) (t : IxCC.Lam.Term) : Nat :=
  min (lamCountUpToLoop cap (cap + 2) [t] 0) (cap + 1)

private def lamDepthStep (t : IxCC.Lam.Term) (d : Nat)
    (todo : List (IxCC.Lam.Term × Nat)) : List (IxCC.Lam.Term × Nat) :=
  match t with
  | .var _ | .glob _ | .lit _ | .box | .trap => todo
  | .lam _ _ b | .tick b | .proj _ _ b => (b, d + 1) :: todo
  | .app f a _ | .letE _ f a => (f, d + 1) :: (a, d + 1) :: todo
  | .con _ fs | .prim _ fs => (fs.map (·, d + 1)) ++ todo
  | .case s alts dflt =>
    (s, d + 1) :: (alts.map fun | .mk _ _ b => (b, d + 1)) ++
      (dflt.toList.map (·, d + 1)) ++ todo

private def lamDepthGoLoop (cap : Nat) : Nat → List (IxCC.Lam.Term × Nat) → Nat → Nat
  | 0, _, _ => cap + 1
  | _, [], acc => acc
  | fuel + 1, (t, d) :: todo, acc =>
    if acc > cap then acc
    else lamDepthGoLoop cap fuel (lamDepthStep t d todo) (max acc d)

private def lamDepthUpToClean (cap nodes : Nat) (t : IxCC.Lam.Term) : Nat :=
  min (lamDepthGoLoop cap (nodes + 1) [(t, 1)] 0) (cap + 1)

private def checkLamNodesClean (L : IxCC.Lam.Program) : Except String IxCC.Lam.Program :=
  if L.globalList.all fun (_, gl) =>
      lamNodesUpToClean IxCC.Anf.maxLamNodes gl.body ≤ IxCC.Anf.maxLamNodes then
    if L.globalList.all fun (_, gl) =>
        lamDepthUpToClean IxCC.Anf.maxLamDepth IxCC.Anf.maxLamNodes gl.body ≤ IxCC.Anf.maxLamDepth then
      .ok L
    else .error "middle end: a Lam global exceeds the depth budget"
  else .error "middle end: a Lam global exceeds the node budget"

private def lamRootStrict (P : IxCC.Lam.Program) (r : IxCC.Lam.GlobalId) : Bool :=
  match P.global? r with
  | some gl => decide (r < P.size) && !((telescope gl.body).1.any (·.1 == .name))
  | none => true

private def lamIsBox : IxCC.Lam.Term → Bool
  | .box => true
  | _ => false

private inductive SpineHead where
  | glob (g : IxCC.Lam.GlobalId)
  | var (i : Nat)
  | other

private def classifySpineHead : IxCC.Lam.Term → SpineHead
  | .glob g => .glob g
  | .var i => .var i
  | _ => .other

mutual

private def convClean (A : Arities) : Nat → Cx → IxCC.Lam.Term → Kont → M Exp
  | 0, _, _, _ => throw "convert: fuel"
  | fuel + 1, cx, t, k =>
    if lamIsBox t then pass cx .box k
    else
      match t with
      | .var i =>
        match cx.vars[i]? with
        | some vi =>
          if vi.thunk then emit cx (.app (vi.opd.atom cx.d) [.box]) k else pass cx vi.opd k
        | none => throw s!"convert: variable #{i} out of scope"
      | .glob g =>
        match A.get? g with
        | some 0 => emit cx (.glob g) k
        | some _ => return .tick (← emit cx (.glob g) k)
        | none => throw s!"convert: global {g} out of range"
      | .lam .. =>
        let (ps, body) := telescope t
        let n := ps.length
        do
          let vars := pushParams cx.vars cx.d (ps.map (·.1 == .name))
          let b ← convClean A fuel { vars, d := cx.d + n, dj := 0 } body .ret
          emit cx (.fn (ps.map (·.2)) b) k
      | .app .. => spineClean A fuel cx t k
      | .letE c v b =>
        convClean A fuel cx v (.bind c fun d dj o =>
          convClean A fuel { vars := { opd := o } :: cx.vars, d, dj } b k)
      | .con c fs =>
        convListClean A fuel cx fs fun d dj os =>
          emit { cx with d, dj } (.con c (os.map (·.atom d))) k
      | .case s alts dflt =>
        convClean A fuel cx s (.bind freshLet fun d dj o =>
          caseOnClean A fuel { cx with d, dj } o alts dflt k)
      | .proj c i s =>
        convClean A fuel cx s (.bind freshLet fun d dj o =>
          emit { cx with d, dj } (.proj c i (o.atom d)) k)
      | .lit l => pass cx (.lit l) k
      | .prim p args =>
        convListClean A fuel cx args fun d dj os =>
          emit { cx with d, dj } (.prim p (os.map (·.atom d))) k
      | .tick b => return .tick (← convClean A fuel cx b k)
      | .box => pure .trap
      | .trap => pure .trap

private def caseOnClean (A : Arities) :
    Nat → Cx → Opd → List IxCC.Lam.Alt → Option IxCC.Lam.Term → Kont → M Exp
  | 0, _, _, _, _, _ => throw "convert: fuel"
  | fuel + 1, cx, o, alts, dflt, k =>
    let branches := alts.length + (if dflt.isSome then 1 else 0)
    match k with
    | .bind _ f =>
      if branches ≤ 1 then caseBodyClean A fuel cx o alts dflt k
      else do
        let jb ← f (cx.d + 1) cx.dj (.lvl cx.d)
        let body ← caseBodyClean A fuel { cx with dj := cx.dj + 1 } o alts dflt (.jump cx.dj)
        return .join 1 false jb body
    | k => caseBodyClean A fuel cx o alts dflt k

private def caseBodyClean (A : Arities) :
    Nat → Cx → Opd → List IxCC.Lam.Alt → Option IxCC.Lam.Term → Kont → M Exp
  | 0, _, _, _, _, _ => throw "convert: fuel"
  | fuel + 1, cx, o, alts, dflt, k => do
    let alts' ← convAltsClean A fuel cx alts k
    let dflt' ← match dflt with
      | some t => some <$> convClean A fuel cx t k
      | none => pure none
    return .case (o.atom cx.d) alts' dflt'

private def convAltsClean (A : Arities) : Nat → Cx → List IxCC.Lam.Alt → Kont → M (List Alt)
  | 0, _, _, _ => throw "convert: fuel"
  | _, _, [], _ => pure []
  | fuel + 1, cx, .mk key n body :: rest, k => do
    let vars := pushParams cx.vars cx.d (List.replicate n false)
    let b ← convClean A fuel { cx with vars, d := cx.d + n } body k
    return .mk key n b :: (← convAltsClean A fuel cx rest k)

private def convListClean (A : Arities) :
    Nat → Cx → List IxCC.Lam.Term → (Nat → Nat → List Opd → M Exp) → M Exp
  | 0, _, _, _ => throw "convert: fuel"
  | _, cx, [], f => f cx.d cx.dj []
  | fuel + 1, cx, t :: ts, f =>
    convClean A fuel cx t (.bind freshLet fun d dj o =>
      convListClean A fuel { cx with d, dj } ts fun d' dj' os => f d' dj' (o :: os))

private def convArgsClean (A : Arities) :
    Nat → Cx → List (IxCC.Lam.Term × IxCC.Lam.Mode) → (Nat → Nat → List Opd → M Exp) → M Exp
  | 0, _, _, _ => throw "convert: fuel"
  | _, cx, [], f => f cx.d cx.dj []
  | fuel + 1, cx, (a, .strict) :: rest, f =>
    convClean A fuel cx a (.bind freshLet fun d dj o =>
      convArgsClean A fuel { cx with d, dj } rest fun d' dj' os => f d' dj' (o :: os))
  | fuel + 1, cx, (a, .name) :: rest, f => do
    let body ← convClean A fuel { vars := cx.vars, d := cx.d + 1, dj := 0 } a .ret
    emit cx (.fn [.many] body) (.bind freshLet fun d dj o =>
      convArgsClean A fuel { cx with d, dj } rest fun d' dj' os => f d' dj' (o :: os))

private def groupsClean (A : Arities) :
    Nat → Cx → Opd → List (IxCC.Lam.Term × IxCC.Lam.Mode) → Kont → M Exp
  | 0, _, _, _, _ => throw "convert: fuel"
  | _, cx, fo, [], k => pass cx fo k
  | fuel + 1, cx, fo, a :: rest, k =>
    let run := rest.takeWhile (pureArg cx.vars)
    let rest' := rest.drop run.length
    convArgsClean A fuel cx (a :: run) fun d dj os =>
      let cx' := { cx with d, dj }
      let b := Bind.app (fo.atom d) (os.map (·.atom d))
      match rest' with
      | [] => emit cx' b k
      | _ => emit cx' b (.bind freshLet fun d dj o =>
          groupsClean A fuel { cx with d, dj } o rest' k)

private def spineClean (A : Arities) : Nat → Cx → IxCC.Lam.Term → Kont → M Exp
  | 0, _, _, _ => throw "convert: fuel"
  | fuel + 1, cx, t, k =>
    let (h, args) := IxCC.Lam.Term.spine t
    let tickIf := fun (b : Bool) (e : Exp) => if b then Exp.tick e else e
    match classifySpineHead h with
    | .glob g =>
      match A.get? g with
      | some 0 =>
        emit cx (.glob g) (.bind freshLet fun d dj o =>
          groupsClean A fuel { cx with d, dj } o args k)
      | some n =>
        if n ≤ args.length then
          let callArgs := args.take n
          let rest := args.drop n
          let impure := !(callArgs.all (pureArg cx.vars))
          tickIf impure <$> convArgsClean A fuel cx callArgs fun d dj os =>
            let cx' := { cx with d, dj }
            let b := Bind.call g (os.map (·.atom d))
            match rest with
            | [] => emit cx' b k
            | _ => emit cx' b (.bind freshLet fun d dj o =>
                groupsClean A fuel { cx with d, dj } o rest k)
        else
          let impure := match args with
            | a :: _ => !pureArg cx.vars a
            | [] => false
          tickIf impure <$> emit cx (.glob g)
            (.bind freshLet fun d dj o => groupsClean A fuel { cx with d, dj } o args k)
      | none => throw s!"convert: global {g} out of range"
    | .var i =>
      match cx.vars[i]? with
      | some vi =>
        if vi.thunk then
          emit cx (.app (vi.opd.atom cx.d) [.box])
            (.bind freshLet fun d dj o => groupsClean A fuel { cx with d, dj } o args k)
        else groupsClean A fuel cx vi.opd args k
      | none => throw s!"convert: variable #{i} out of scope"
    | .other =>
      convClean A fuel cx h (.bind freshLet fun d dj o =>
        groupsClean A fuel { cx with d, dj } o args k)

end

private def globalClean (A : Arities) (gl : IxCC.Lam.Global) : M GDef := do
  let (ps, body) := telescope gl.body
  let vars := pushParams [] 0 (ps.map (·.1 == .name))
  let b ← convClean A (fuelFor gl.body) { vars, d := ps.length, dj := 0 } body .ret
  return { key := gl.key, ps := ps.map (·.2), result := gl.result, body := b }

private def convertGlobalsLoop (A : Arities) :
    List (IxCC.Lam.GlobalId × IxCC.Lam.Global) → List (IxCC.Anf.GlobalId × IxCC.Anf.GDef) →
    Except String (List (IxCC.Anf.GlobalId × IxCC.Anf.GDef))
  | [], acc => .ok acc.reverse
  | (g, gl) :: rest, acc =>
    match globalClean A gl with
    | .error e => .error s!"global {g}: {e}"
    | .ok gd => convertGlobalsLoop A rest ((g, gd) :: acc)

private def convertLamClean (L : IxCC.Lam.Program) : Except String IxCC.Anf.Program :=
  match checkLamNodesClean L with
  | .error e => .error e
  | .ok L =>
    if !L.roots.all (lamRootStrict L) then
      .error "convert-root-name: a root has by-name parameters"
    else if !(List.range L.size).all (fun g => (L.global? g).isSome) then
      .error "convert-dense: a global id below the size has no global"
    else
      let A := arities L
      match convertGlobalsLoop A L.globalList [] with
      | .error e => .error e
      | .ok gs =>
        .ok { globals := IxCC.Src.NatMap.ofList gs, size := L.size, roots := L.roots,
              ctors := L.ctors, known := L.known }

private def handleAnfConvert (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeFrontOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let wantCells := (inp.flags &&& 0x08) == 0
    let cap := if wantCells then cellsBackCap else IxCC.Anf.maxBackWork
    match convertLamClean inp.lam with
    | .error e => .error (1, e)
    | .ok p0 =>
      match checkGlobalNodesClean p0 cap with
      | .error e => .error (1, e)
      | .ok p1 =>
        let p2 := IxCC.Anf.Prune.run p1
        let out : AnfOut :=
          { cmd := inp.cmd
            flags := inp.flags
            packTail := inp.packTail
            rootAddr := inp.rootAddr
            reachedCount := inp.reachedCount
            names := inp.names
            nUser := inp.nUser
            decl := inp.decl
            natEntries := inp.natEntries
            natDiags := inp.natDiags
            anf := p2 }
        let payload := encodeAnfOut out
        .ok (s!"anfConvert: globals={p2.size} wire={payload.size}B", payload)

def stageAnfConvertRun (req : ByteArray) : ByteArray :=
  match handleAnfConvert req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxCC.Bootstrap.SelfHost.StageAnfConvert
