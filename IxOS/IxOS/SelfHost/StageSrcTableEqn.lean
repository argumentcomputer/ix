import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.SrcCodec
import IxOS.SelfHost.SrcEqnClean
import IxCC.Src.Table.Check
import IxCC.Src.Table.Guess
import IxCC.Src.AddrMap

/-!
# Self-Hosted Compiler Stage: Source Table Equations/Cases/Lazy/Guess (`IngressOut` → `IngressOut`)

100% `for`-loop-free second half of `IxCC.Src.Table.build`:
- `csimp` + acyclicity, `eqn` + acyclicity
- `case` candidates & explicit hints, `lazy` pinned/hinted/sparse
- `opaqueByValue`, `inline`, `recKind`, `guess`
- `natRepMissingClean` gate

Zero `checkWord`, zero `checkArrayPrim`, zero `checkArrayThm`, zero `checkLimb`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageSrcTableEqn

open IxCC.Src
open IxCC.Src.Table
open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.SrcCodec

private def addrIndexLoop (p : Program) : Nat → AddrMap CId → AddrMap CId
  | 0, m => m
  | n + 1, m =>
    let c := p.size - 1 - n
    addrIndexLoop p n (m.insert (p.addr c) c)

private def csimpLoop (p : Program) (index : AddrMap CId) :
    List Proposal → NatMap Resolve → RefsCache → NatMap Resolve × RefsCache
  | [], res, cache => (res, cache)
  | prop :: rest, res, cache =>
    if prop.kind != .csimp then csimpLoop p index rest res cache
    else match index.get? prop.subject, prop.target?.bind index.get?, prop.theorem?.bind index.get? with
      | some f, some g, some thm =>
        let (r, cache') := checkCsimpC p cache f g thm
        let res' := match r with
          | .ok entry => if (res.get? f).isNone then res.insert f entry else res
          | .error _ => res
        csimpLoop p index rest res' cache'
      | _, _, _ => csimpLoop p index rest res cache

private def csimpAcyclicLoop (p : Program) : Nat → NatMap Resolve → NatMap Resolve
  | 0, res => res
  | n + 1, res =>
    let f := p.size - 1 - n
    let res' := match res.get? f with
      | some (.csimp g _ _) =>
        let targetOk := (safeDefn? p g).isSome || (res.get? g).isSome
        if targetOk && csimpAcyclic res p.size f then res else res.erase f
      | _ => res
    csimpAcyclicLoop p n res'

private def eqnLoop (p : Program) (index : AddrMap CId) :
    List Proposal → NatMap Resolve → RefsCache → NatMap Resolve × RefsCache
  | [], res, cache => (res, cache)
  | prop :: rest, res, cache =>
    if prop.kind != .eqn then eqnLoop p index rest res cache
    else match index.get? prop.subject, prop.theorem?.bind index.get? with
      | some f, some thm =>
        let (r, cache') := IxOS.SelfHost.SrcEqnClean.checkEqnCClean p cache f thm
        let res' := match r with
          | .ok entry => if (res.get? f).isNone then res.insert f entry else res
          | .error _ => res
        eqnLoop p index rest res' cache'
      | _, _ => eqnLoop p index rest res cache

private def eqnAcyclicLoop (p : Program) : Nat → NatMap Resolve → NatMap Resolve
  | 0, res => res
  | n + 1, res =>
    let f := p.size - 1 - n
    let res' := match res.get? f with
      | some (.eqn ..) => if eqnAcyclic p res f then res else res.erase f
      | _ => res
    eqnAcyclicLoop p n res'

private def caseCandsLoop (p : Program) : Nat → List CId → List CId
  | 0, acc => acc.reverse
  | n + 1, acc =>
    let c := p.size - 1 - n
    let keep := match p.decl? c with
      | some (.defn .defn .safe _ _ value) =>
        match value.lams.2.spine with
        | (.const r _, _) =>
          match p.decl? r with
          | some (.recr _ _ _ _ 1 _ _ _ _ _) => true
          | _ => false
        | _ => false
      | _ => false
    caseCandsLoop p n (if keep then c :: acc else acc)

private def caseLoop (p : Program) : List CId → NatMap Resolve → NatMap Resolve
  | [], res => res
  | c :: rest, res =>
    let res' :=
      if (res.get? c).isSome then res
      else match checkCase p c with
        | .ok entry => res.insert c entry
        | .error _ => res
    caseLoop p rest res'

private def lazyEntriesLoop (p : Program) (res : NatMap Resolve) :
    List (CId × Nat) → NatMap Nat → NatMap Nat
  | [], lz => lz
  | (c, arity) :: rest, lz =>
    let lz' :=
      if (lz.get? c).isSome then lz
      else
        let paired := !Table.pinnedLazy p c arity && (res.get? c).isSome
        if paired then lz
        else match checkLazy p c arity with
          | .ok () => lz.insert c arity
          | .error _ => lz
    lazyEntriesLoop p res rest lz'

private def sparseLazyLoop (p : Program) (res : NatMap Resolve) :
    List CId → NatMap Nat → NatMap Nat
  | [], lz => lz
  | c :: rest, lz =>
    let lz' :=
      if (lz.get? c).isSome || (res.get? c).isSome then lz
      else match checkSparseCases p c with
        | .ok arity =>
          match checkLazy p c arity with
          | .ok () => lz.insert c arity
          | .error _ => lz
        | .error _ => lz
    sparseLazyLoop p res rest lz'

private def opaqueLoop (p : Program) (index : AddrMap CId) :
    List Nat → NatSet → NatSet
  | [], s => s
  | n :: rest, s =>
    let s' := match index.get? (Pinned.addrOfNat n) with
      | some c =>
        match p.decl? c with
        | some (.defn _ .safe _ _ _) => s.insert c
        | _ => s
      | none => s
    opaqueLoop p index rest s'

private def inlineLoop (cfg : Config) (p : Program) (index : AddrMap CId) :
    List Proposal → NatSet → NatSet
  | [], s => s
  | prop :: rest, s =>
    let s' :=
      if prop.kind != .inline then s
      else match index.get? prop.subject with
        | some c =>
          match checkInline p c cfg.inlineCap with
          | .ok () => s.insert c
          | .error _ => s
        | none => s
    inlineLoop cfg p index rest s'

private def guessLoop (p : Program) (index : AddrMap CId) :
    List Proposal → NatMap GuessEntry → NatMap GuessEntry
  | [], gm => gm
  | prop :: rest, gm =>
    let gm' :=
      if prop.kind != .guess then gm
      else match index.get? prop.subject, prop.checker?.bind index.get?, prop.theorem?.bind index.get? with
        | some f, some c, some thm =>
          if (gm.get? f).isSome then gm
          else
            let compRes : Option (Option CId) := match prop.comp? with
              | none => some none
              | some cpa => (index.get? cpa).map some
            match compRes with
            | none => gm
            | some comp? =>
              match Guess.checkGuess p f c thm comp? with
              | .ok entry => gm.insert f entry
              | .error _ => gm
        | _, _, _ => gm
    guessLoop p index rest gm'

private def natRepBindingsClean (p : Program) : List (ArrayOp × Bool) :=
  p.table.resolve.toList.filterMap fun (_, r) =>
    match r with
    | .array op thm =>
      if op.isNatRep then some (op, p.byStatement.contains thm) else none
    | _ => none

private def natRepMissingClean (p : Program) (es : List (ArrayOp × Nat)) : List String :=
  let bs := natRepBindingsClean p
  if bs.isEmpty then []
  else
    let unbound (op : ArrayOp) (name : String) : List String :=
      if bs.any fun b => b.1 == op && b.2 then [name] else []
    let absent (op : ArrayOp) (name : String) : List String :=
      if es.contains (op, 0) then [] else [name]
    unbound .toLimbs "IxCC.NatRep.toLimbs_succ_eqn" ++
      unbound .ofLimbs "IxCC.NatRep.ofLimbs_cons_eqn" ++
      absent .toLimbs "IxCC.NatRep.toLimbs_zero_eqn" ++
      absent .ofLimbs "IxCC.NatRep.ofLimbs_nil_eqn"

private def handleSrcTableEqn (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeIngressOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let cfg : Config := { autoArrays := true, nativeArrays := true }
    let p := inp.program
    let index := addrIndexLoop p p.size AddrMap.empty
    let props := inp.proposals.toList
    let cache0 := RefsCache.empty p
    let (r1, cache1) := csimpLoop p index props p.table.resolve cache0
    let r2 := csimpAcyclicLoop p p.size r1
    let (r3, _) := eqnLoop p index props r2 cache1
    let r4 := eqnAcyclicLoop p p.size r3
    let explicitCases := props.filterMap fun prop =>
      if prop.kind == .case then index.get? prop.subject else none
    let candidates := caseCandsLoop p p.size []
    let r5 := caseLoop p (candidates ++ explicitCases) r4
    let pinnedLazy := Pinned.allLazyPins.filterMap fun (n, arity) =>
      (index.get? (Pinned.addrOfNat n)).map (·, arity)
    let hintedLazy := props.filterMap fun prop =>
      if prop.kind == .lazy then
        match index.get? prop.subject, prop.arity? with
        | some c, some a => some (c, a)
        | _, _ => none
      else none
    let lz1 := lazyEntriesLoop p r5 (pinnedLazy ++ hintedLazy) .leaf
    let lz2 := sparseLazyLoop p r5 candidates lz1
    let opq := opaqueLoop p index (p.known.pins.opaqueByValue ++ Pinned.dr4OpaqueByValuePins) .leaf
    let inl := inlineLoop cfg p index props .leaf
    let recKind := NatMap.ofOptions ((List.range p.size).map (deriveRecKind p))
    let guess := guessLoop p index props .leaf
    let table : Table := { resolve := r5, recKind, lazy := lz2, inline := inl,
                           opaqueByValue := opq, guess }
    let p' := { p with table }
    let missingRep :=
      if inp.natEntries.isEmpty then []
      else natRepMissingClean p' inp.natRepEqns
    if !missingRep.isEmpty then
      .error (1, s!"natlib.rep: missing {", ".intercalate missingRep}")
    else
      let out : IngressOut := { inp with proposals := #[], natRepEqns := [], program := p' }
      let payload := encodeIngressOut out
      .ok (s!"srcTableEqn: resolved={r5.toList.length} wire={payload.size}B", payload)

def stageSrcTableEqnRun (req : ByteArray) : ByteArray :=
  match handleSrcTableEqn req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageSrcTableEqn
