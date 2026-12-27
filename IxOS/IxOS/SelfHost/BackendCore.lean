import IxOS.SelfHost.StackingClean
import IxOS.SelfHost.IxonIngress
import IxOS.SelfHost.EraseClean
import IxOS.SelfHost.RtLowerClean
import IxOS.SelfHost.SelectClean
import IxOS.SelfHost.AllSlotsClean
import IxOS.ElfPack
import IxCC.Src.Table.Build
import IxCC.Src.Lazify
import IxCC.Src.Admit
import IxCC.Anf.Convert
import IxCC.Anf.Shrink
import IxCC.Anf.Inline
import IxCC.Anf.Specialize
import IxCC.Anf.Prune
import IxCC.Anf.Defun
import IxCC.Anf.Pipeline.Closures
import IxCC.Recheck.Declared
import IxCC.Fir.Lower
import IxCC.Fir.Descent
import IxCC.Own.Plain.Live
import IxCC.Own.Plain.Certificate
import IxCC.Cfg.Rc.Lower
import IxCC.Cfg.Rc.Scoped
import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.DropUniq
import IxCC.Cfg.Rc.Public
import IxCC.Cfg.Rc.NatCells
import IxCC.Cfg.Rc.NatCells.Box
import IxCC.Cfg.Rc.WordDefs
import IxCC.Lir.Gc
import IxCC.X86.Layout.Tunnel
import IxCC.X86.Layout.Order
import IxCC.X86.Layout.Linearize
import IxCC.X86.FuelSafepoint
import IxCC.X86.ELFWriteK
import Std.Data.HashSet

/-!
# Self-Hosted `IxCC` Compiler Backend Core (`IxOS.SelfHost.BackendCore`)

100% pure, self-hostable `Ixon v5 (.ixe) → x86-64 ELF64 (.o) / .ixsip` compiler backend
reusing unmodified `IxCC` passes alongside `StackingClean` and `IxonIngress`, with ZERO
`Std.Format`/`repr`, ZERO `while` loops, ZERO `KernelFront`/`IxCK` typechecker, ZERO
`Vec16`/SIMD bloat, and ZERO `Lir.Opt` bloat so its entire runtime closure fits cleanly
under both `AdmitConfig.maxConsts` (`16,384`) and `Anf.maxProgramNodes` (`1,048,576`) and
compiles itself into a 100% static zero-libc native binary (`ixcc-native`).

Supports:
- **Full Counted-Cells (`natCells := true`) + Native Arrays**: arbitrary-precision `Nat`
  (auto-discovering `IxCC.NatEntry.*` + `IxCC.NatRep.*` when present), `ByteArray`, `String`,
  `Array`, `UInt8/16/32/64`, ADTs, closures, and BOTH `cx_<name>` and `cx_<name>.placed`
  exports (with automatic Plain-RC native-array fallback if a closure omits `NatLib`).
- **IxOS Cooperative Fuel & Multi-Slab Instrumentation**: `--ixos-fuel` (`ixos_yield`),
  `--ixos-slab` (`ixos_slab_alloc`), and `--ixos` (both) via `IxCC.X86.FuelSafepoint`.
- **Direct `.ixe → .ixsip` Packaging**: via `IxOS.ElfPack` (`cmd = 1`).
- **Single-`ByteArray` RPC ABI (`nativeIxccRun : ByteArray → ByteArray`)**: invoked directly
  by freestanding zero-libc `IxOS/tender/native_ixcc_cli.c`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.BackendCore

open IxOS.SelfHost.IxonIngress
open IxOS.SelfHost.StackingClean

/-! ## 1. Clean `repr`-free Error Renderers -/

private def renderEncodeError : IxCC.X86.Encode.Error → String
  | .malformedControl => "x86 encode: malformed control"
  | .missingBlock b => s!"x86 encode: missing block {b.toNat}"
  | .displacementOutOfRange src dst => s!"x86 encode: displacement out of range ({src} -> {dst})"
  | .invalidPatch off sz => s!"x86 encode: invalid patch at {off} (size {sz})"

private def renderElfError : IxCC.X86.ELF.CheckedError → String
  | .writer _ => "ELF writer error"
  | .invalidObject => "ELF object failed validation"

/-! ## 2. Clean ANF Conversion, Adaptive Optimization & Root-Group Separation -/

private def lamRootStrict (P : IxCC.Lam.Program) (r : IxCC.Lam.GlobalId) : Bool :=
  match P.global? r with
  | some gl => decide (r < P.size) && !((IxCC.Anf.Convert.telescope gl.body).1.any (·.1 == .name))
  | none => true

/-- Clean P1 conversion (`Lam → Anf`) without calling `Lam.modesOk` (`Std.Format`-free). -/
def convertLamClean (L : IxCC.Lam.Program) : Except String IxCC.Anf.Program := do
  let L ← IxCC.Anf.Pipeline.checkLamNodes L
  unless L.roots.all (lamRootStrict L) do
    throw "convert-root-name: a root has by-name parameters"
  unless (List.range L.size).all (fun g => (L.global? g).isSome) do
    throw "convert-dense: a global id below the size has no global"
  let A := IxCC.Anf.Convert.arities L
  let gs ← L.globalList.mapM fun (g, gl) => do
    let gd ← (IxCC.Anf.Convert.global A gl).mapError (s!"global {g}: " ++ ·)
    return (g, gd)
  return { globals := IxCC.Src.NatMap.ofList gs, size := L.size, roots := L.roots,
           ctors := L.ctors, known := L.known }

private def cellsBackCap : Nat := 1 <<< 31

private def shrinkOneGlobal (P : IxCC.Anf.Program) (p : IxCC.Anf.Shrink.Params)
    (gd : IxCC.Anf.GDef) : Nat → Bool → IxCC.Anf.GDef × Bool
  | 0, changed => (gd, changed)
  | budget + 1, changed =>
    match IxCC.Anf.Shrink.round P p gd with
    | .error _ => (gd, changed)
    | .ok (gd', f) =>
      if f.total == 0 then (gd, changed)
      else if gd'.body.nodesLe IxCC.Anf.maxGlobalNodes &&
          gd'.body.depthUpTo IxCC.Anf.maxDepth IxCC.Anf.maxGlobalNodes ≤ IxCC.Anf.maxDepth then
        shrinkOneGlobal P p gd' budget true
      else (gd, changed)

private def shrinkFixpointClean (B : IxCC.Anf.Shrink.Budgets) (cap : Nat) :
    Nat → IxCC.Anf.Program → IxCC.Anf.Program
  | 0, P => P
  | fuel + 1, P =>
    let (gsRev, any) := P.globalList.foldl (init := ([], false)) fun (acc, any) (g, gd) =>
      let (gd', ch) := shrinkOneGlobal P B.params gd 32 false
      ((g, gd') :: acc, any || ch)
    if !any then P
    else
      let P' := { P with globals := IxCC.Src.NatMap.ofList gsRev.reverse }
      match IxCC.Anf.Pipeline.checkGlobalNodes P' cap with
      | .ok Q => shrinkFixpointClean B cap fuel Q
      | .error _ => P

private def isRawRecStar : IxCC.Key.GKey → Bool
  | .recStar .. => true
  | _ => false

/-- Build a one-level `.recStar` inlining round (inlining raw `.recStar` recursors into
non-`recStar` callers) so recursive-inductive `casesOn` wrappers collapse to flat `case`s. -/
private def mkRecStarInlineRound (B : IxCC.Anf.Inline.Budgets) (P : IxCC.Anf.Program)
    (maxCalleeNodes : Nat := 8192) : IxCC.Anf.Inline.Round :=
  let recStars : IxCC.Src.NatSet :=
    P.globalList.foldl (init := .leaf) fun s (g, gd) =>
      if isRawRecStar gd.key && gd.body.nodesLe maxCalleeNodes then s.insert g else s
  if recStars.size == 0 then []
  else
    P.globalList.filterMap fun (f, gd) =>
      if isRawRecStar gd.key then none
      else
        let cs := gd.body.sites.eraseDups.filter fun g =>
          g != f && recStars.contains g &&
            match P.global? g with
            | some gd' => IxCC.Anf.Inline.inlineAllowedFor B gd.key gd'.key
            | none => false
        if cs.isEmpty then none else some (f, cs.take IxCC.Anf.Inline.maxCertCallees)

private def tryInlineRoundClean (P : IxCC.Anf.Program) (r : IxCC.Anf.Inline.Round)
    (cap : Nat) : Option IxCC.Anf.Program :=
  if r.isEmpty || !IxCC.Anf.Inline.checkCert r then none
  else match IxCC.Anf.Inline.round P r with
    | .ok (P1, _) => (IxCC.Anf.Pipeline.checkReachable P1 cap).toOption
    | .error _ => none

private def reachAnfFrom (P : IxCC.Anf.Program) (roots : List IxCC.Anf.GlobalId) :
    IxCC.Src.NatMap Unit :=
  let total := P.globalList.foldl (fun n (_, gd) => n + gd.body.refs.length) 0
  IxCC.Anf.Prune.reach P (P.size + total + roots.length + 1) roots .leaf

private def mkSepRound (B : IxCC.Anf.Inline.Budgets) (P : IxCC.Anf.Program)
    (pickCaller pickCallee : IxCC.Anf.GlobalId → Bool) : IxCC.Anf.Inline.Round :=
  P.globalList.filterMap fun (f, gd) =>
    if !pickCaller f then none
    else
      let sites : Std.HashSet IxCC.Anf.GlobalId := gd.body.sites.foldl (·.insert ·) {}
      let refs := gd.body.refs.eraseDups
      let cs := refs.filter fun g =>
        g != f && pickCallee g &&
          match P.global? g with
          | some gd' =>
            IxCC.Anf.Inline.inlineAllowedFor B gd.key gd'.key &&
            (gd'.ps.isEmpty || sites.contains g)
          | none => false
      if cs.isEmpty then none else some (f, cs.take IxCC.Anf.Inline.maxCertCallees)

/-- Compact self-contained separator for counted-cells `NatLib` roots: separates shared
non-recursive helpers between `P.roots.take nUser` and `P.roots.drop nUser`, and inlines
tiny library wrappers (`≤ 64` nodes) so `succBle` and constant folding complete before
`libraryWordRefusal`. -/
private def separateRootGroupsClean (B : IxCC.Anf.Pipeline.Budgets) (nUser : Nat) (cap : Nat)
    (P0 : IxCC.Anf.Program) : IxCC.Anf.Program := Id.run do
  if nUser == 0 || nUser ≥ P0.roots.length then return P0
  let mut P := P0
  -- 1. Separate shared non-recursive helpers one smallest callee at a time.
  for _ in [0:16] do
    let userReach := reachAnfFrom P (P.roots.take nUser)
    let libReach := reachAnfFrom P (P.roots.drop nUser)
    let recs := IxCC.Anf.Inline.recursive P
    let cands : List (IxCC.Anf.GlobalId × Nat) :=
      P.globalList.filterMap fun (g, gd) =>
        if userReach.contains g && libReach.contains g && !recs.contains g &&
            !P.roots.contains g && !IxCC.Anf.Inline.isNoInlineKey B.inline.noInline gd.key &&
            gd.body.nodesLe 1024 then
          some (g, gd.body.nodesUpTo 1025)
        else none
    if cands.isEmpty then break
    let ordered := (cands.toArray.qsort fun a b =>
      if a.2 != b.2 then a.2 < b.2 else a.1 < b.1).toList
    let mut next? : Option IxCC.Anf.Program := none
    for (g, _) in ordered do
      let rLib := mkSepRound B.inline P (fun f => libReach.contains f && !userReach.contains f) (· == g)
      let rUser := mkSepRound B.inline P (fun f => userReach.contains f && !libReach.contains f) (· == g)
      next? := (tryInlineRoundClean P rLib cap).orElse fun _ => tryInlineRoundClean P rUser cap
      if next?.isSome then break
    let some P3 := next? | break
    P := shrinkFixpointClean B.shrink cap 3 P3
  -- 2. Inline tiny library-only wrappers (`≤ 64` nodes) to fold `Nat.decLe`/`UInt64.decLt`/`2^64`.
  for _ in [0:4] do
    let libReach := reachAnfFrom P (P.roots.drop nUser)
    let recs := IxCC.Anf.Inline.recursive P
    let tiny : IxCC.Src.NatSet :=
      P.globalList.foldl (init := .leaf) fun s (g, gd) =>
        if libReach.contains g && !recs.contains g && !P.roots.contains g &&
            !IxCC.Anf.Inline.isNoInlineKey B.inline.noInline gd.key && gd.body.nodesLe 64 then
          s.insert g
        else s
    if tiny.size == 0 then break
    let rWrap := mkSepRound B.inline P libReach.contains tiny.contains
    let some P3 := tryInlineRoundClean P rWrap cap | break
    P := shrinkFixpointClean B.shrink cap 3 P3
  P := shrinkFixpointClean B.shrink cap 3 P
  return IxCC.Anf.Prune.run P

/-- Clean adaptive ANF optimization + defunctionalization + optional `NatLib` root-group
separation. Handles both simple scalar/SIP programs and large recursive-inductive /
dictionary-polymorphic programs (including `IxOS.SelfHost.BackendCore` itself). -/
def optimizeAnfClean (src : SrcProg) (L : IxCC.Lam.Program) (nUser : Nat)
    (natCells : Bool) : Except String IxCC.Anf.Program := do
  let cap := if natCells then cellsBackCap else IxCC.Anf.maxBackWork
  let shrinkParams : IxCC.Anf.Shrink.Params := { caseOfCase := 8, smallJoin := 2 }
  let B : IxCC.Anf.Pipeline.Budgets :=
    { shrink := { params := shrinkParams } }
  let p0 ← convertLamClean L
  let mut P ← IxCC.Anf.Pipeline.checkGlobalNodes p0 cap
  P := shrinkFixpointClean B.shrink cap 4 P
  P := IxCC.Anf.Prune.run P

  -- One-level `.recStar` expansion when higher-order closures exist (recursive inductives)
  if !IxCC.Anf.firstOrder P then
    let rr := mkRecStarInlineRound B.inline P 8192
    if let some P3 := tryInlineRoundClean P rr cap then
      P := shrinkFixpointClean B.shrink cap 3 P3

  -- Interleaved specialization + inlining + shrinking until first-order or convergence
  for phase in [0:16] do
    if IxCC.Anf.firstOrder P then break
    let mut progressed := false
    let sc := IxCC.Anf.Specialize.produce B.spec phase P
    if !sc.decisions.isEmpty then
      if let .ok P4 := IxCC.Anf.Specialize.run sc P >>= fun Q =>
          IxCC.Anf.Pipeline.checkReachable Q cap then
        P := P4
        progressed := true
    if !IxCC.Anf.firstOrder P then
      let rr := mkRecStarInlineRound B.inline P 8192
      if let some P3 := tryInlineRoundClean P rr cap then
        P := P3
        progressed := true
    if !IxCC.Anf.firstOrder P then
      let rStd := IxCC.Anf.Inline.produce B.inline P
      let rClo := IxCC.Anf.Inline.produceClosureRound B.inline P
      let next? :=
        (tryInlineRoundClean P rStd cap).orElse fun _ =>
          tryInlineRoundClean P rClo cap
      if let some P3 := next? then
        P := P3
        progressed := true
    if progressed then
      P := shrinkFixpointClean B.shrink cap 3 P
    else
      break

  -- Light first-order inlining pass (up to 3 rounds) + specialization
  if IxCC.Anf.firstOrder P then
    for _ in [0:3] do
      let rStd := IxCC.Anf.Inline.produce B.inline P
      if rStd.isEmpty then break
      match tryInlineRoundClean P rStd cap with
      | some P3 => P := shrinkFixpointClean B.shrink cap 3 P3
      | none => break
    let sc := IxCC.Anf.Specialize.produce B.spec 0 P
    if !sc.decisions.isEmpty then
      if let .ok P4 := IxCC.Anf.Specialize.run sc P >>= fun Q =>
          IxCC.Anf.Pipeline.checkReachable Q cap then
        P := shrinkFixpointClean B.shrink cap 3 P4

  P := shrinkFixpointClean B.shrink cap 4 P
  P := IxCC.Anf.Prune.run P

  if natCells && IxCC.Anf.firstOrder P && nUser > 0 && nUser < P.roots.length then
    P := separateRootGroupsClean B nUser cap P

  let decl := src.roots.map fun (_, c) => (IxCC.Recheck.declaredParams src c).getD 0
  let mut Q ← IxCC.Anf.Pipeline.closures decl P none cap
  if natCells && nUser > 0 && nUser < Q.roots.length then
    Q := separateRootGroupsClean B nUser cap Q
  return Q

/-! ## 3. Clean Counted-Cells Lowering (Zero `Cfg.Rc.NatCells.funLabel` / `reprStr`) -/

private def libraryRefusalClean (F : IxCC.Fir.Program) (arrL : IxCC.Cfg.Rc.Raw.ArrLayout)
    (W : IxCC.Cfg.Rc.WordDefs.WordDefs) (slow : IxCC.Rt.NatCells.NatSlow) : Option String :=
  let entries := IxCC.Rt.NatCells.natPrims.filterMap slow.entry
  if entries.isEmpty then none
  else
    let lib := IxCC.Cfg.Rc.NatCells.reachFrom F entries
    let libList := lib.toList.map (·.1)
    let users := IxCC.Cfg.Rc.NatCells.reachFrom F (F.exports.filter fun f => !entries.contains f)
    match (users.toList.map (·.1)).find? lib.contains with
    | some f => some s!"natRep.librarySharing: f{f} is shared between program and Nat library"
    | none =>
      let t := IxCC.Cfg.Rc.NatCells.libraryTaint F libList
      match libList.findSome? fun f => (F.fun? f).bind fun fd =>
          (IxCC.Cfg.Rc.NatCells.wordRefusedCode (arrL.cert.fn f) t f fd.body).map (f, ·) with
      | some (f, (x, op)) =>
        some s!"natRep.libraryOverflow: f{f} x{x} ({op.name}) not bounded below 2^64"
      | none =>
        let cL := IxCC.Cfg.Rc.NatCells.cellsLayout W arrL
        match libList.findSome? fun f => (F.fun? f).bind fun fd =>
            (IxCC.Cfg.Rc.NatCells.cellRefusedCode cL (IxCC.Cfg.Rc.NatCells.regShapes cL f fd) f fd.body).map (f, ·) with
        | some (f, (x, op)) =>
          some s!"natRep.libraryOverflow: f{f} x{x} ({op.name}) may meet a limb cell"
        | none =>
          match libList.findSome? fun f => (F.fun? f).bind fun fd =>
              (IxCC.Cfg.Rc.NatCells.primRefusedCode fd.body).map (f, ·) with
          | some (f, (x, op)) =>
            some s!"natRep.libraryPrim: f{f} x{x} ({op.name}) in a library function"
          | none => none

private def lowerNatCellsFunctionsClean (F : IxCC.Fir.Program) (l : IxCC.Cfg.Rc.Native.Layout)
    (arrL : IxCC.Cfg.Rc.Raw.ArrLayout) (W : IxCC.Cfg.Rc.WordDefs.WordDefs)
    (consumed : IxCC.Cfg.Program) (slow : IxCC.Rt.NatCells.NatSlow) (n : Nat) :
    Except String (List IxCC.Lir.Func) := do
  unless IxCC.Cfg.Rc.WordDefs.programDefsNodup consumed do
    throw "natCells: duplicate register definition in consumed program"
  unless IxCC.Cfg.Rc.WordDefs.checkWordDefs consumed l arrL W do
    throw "natCells: word-defined registers fail check on consumed program"
  if let some (f, x) := IxCC.Cfg.Rc.WordDefs.packedStoreRefusal F arrL W then
    throw s!"natRep.packedStore: f{f} x{x}"
  if let some (f, x) := IxCC.Cfg.Rc.ArrayNative.packedToListRefusal F arrL then
    throw s!"natRep.packedToList: f{f} x{x}"
  let libList := IxCC.Cfg.Rc.NatCells.descentLib F slow
  let descentCert := IxCC.Fir.Descent.produce F libList
  unless IxCC.Fir.Descent.check F libList descentCert do
    throw "natRep.libraryDescent: library function has no descent certificate"
  let slow := { slow with
    library := (IxCC.Cfg.Rc.NatCells.reachFrom F (IxCC.Rt.NatCells.natPrims.filterMap slow.entry)).contains
    inc := some l.incWrapper
    dec := some l.decWrapper
    freeLeaf := some (IxCC.Cfg.Rc.ArrayNative.freeLeafId l)
    unique := some (IxCC.Cfg.Rc.ArrayUniq.ensureUniqId l (.packed .w64)) }
  let cL := IxCC.Cfg.Rc.NatCells.cellsLayout W arrL
  let RG := IxCC.Cfg.Rc.NatCells.cellTables l cL consumed slow
    (IxCC.Cfg.Rc.NatCells.boundedRegs arrL F) (IxCC.Cfg.Rc.NatCells.boundedRegs63 arrL F)
  for f in List.range n do
    match consumed.fun? f, F.fun? f with
    | some fd, some ffd =>
      let shapes := IxCC.Cfg.Rc.NatCells.regShapes cL f ffd
      for b in fd.blocks do
        for ins in b.body do
          if let some why := IxCC.Cfg.Rc.NatCells.boxingRefusedInstr RG.toRawTables cL shapes W f ins then
            throw s!"f{f}: {why}"
          if let some why := IxCC.Cfg.Rc.NatCells.bigLitRefusedInstr RG f ins then
            throw s!"f{f}: {why}"
        if let some why := IxCC.Cfg.Rc.NatCells.boxingRefusedTerm RG.toRawTables W f fd b.term then
          throw s!"f{f}: {why}"
        if let some why := IxCC.Cfg.Rc.NatCells.bigLitRefusedTerm RG f b.term then
          throw s!"f{f}: {why}"
    | _, _ => pure ()
  for (f, fd) in consumed.funs.toList do
    for b in fd.blocks do
      for ins in b.body do
        if let some why := IxCC.Cfg.Rc.NatCells.rawResultRefusedInstr RG.toRawTables arrL f ins then
          throw s!"f{f}: {why}"
        if !RG.slow.library f then
          if let some why := IxCC.Cfg.Rc.NatCells.missingEntryRefusedInstr RG f ins then
            throw s!"f{f}: {why}"
  unless IxCC.Src.NatMap.invB F.funs && IxCC.Src.NatMap.invNestedB arrL.vars do
    throw "natRep.mapInv: invalid trie invariant"
  for (f, fd) in F.funs.toList do
    unless (arrL.vars.getD f .leaf).toList.all fun e => decide (e.1 < fd.vars) do
      throw s!"natRep.layoutKeys: f{f}"
    unless (IxCC.Cfg.Rc.NatCells.regShapes arrL f fd).toList.all fun (y, σ) =>
        !σ.le (.natLt (2 ^ 64)) || ((arrL.cert.fn f).var y).le (.natLt (2 ^ 64)) do
      throw s!"natRep.regBound: f{f}"
  for op in IxCC.Rt.NatCells.natPrims do
    if let some g := slow.entry op then
      unless (RG.paramWidths g 0).all (·.isNone) && (RG.retWidth g).isNone do
        throw s!"library entry f{g} of Nat primitive has raw parameter or result"
  IxOS.SelfHost.RtLowerClean.functionsCells RG consumed (List.range n)

private def cellsUserRootsClean (slow : IxCC.Rt.NatCells.NatSlow)
    (roots : List (IxCC.Fir.FunId × String)) : List (IxCC.Fir.FunId × String) :=
  roots.filter fun (f, _) => !IxCC.Rt.NatCells.natPrims.any fun op => slow.entry op == some f

/-- Clean RC + native array lowering supporting BOTH `natCells := true` and `natCells := false`
without `Cfg.Rc.NatCells.funLabel` or `ArrayInline.finishProgram` (keeping the closure compact). -/
def lowerPublicClean (names : List String) (F : IxCC.Fir.Program)
    (bodies : IxCC.Src.NatMap IxCC.Own.Plain.Code) (P : IxCC.Cfg.Rc.Program)
    (borrows : IxCC.Own.Plain.BorrowSigs := .leaf)
    (uniqs : IxCC.Own.Plain.UniqSigs := .leaf)
    (natCells : Bool := true) (slow : IxCC.Rt.NatCells.NatSlow := {}) :
    Except String IxCC.Cfg.Rc.Public.Lowered := do
  let ll : IxCC.Rt.Rc.Array.ListLayout := {}
  unless IxCC.Cfg.Rc.checkScopedProgramN natCells F bodies P borrows uniqs do
    throw "unchecked RC Cfg candidate"
  unless !P.base.ctors.any (·.key == .arr) do
    throw "constructor table must not contain reserved array key"
  unless P.base.known.natZero != some .arr && P.base.known.natSucc != some .arr do
    throw "known Nat constructors must not use reserved array key"
  unless ll.ok do
    throw "list layout tags exceed physical header"
  unless (!F.hasToList && (IxCC.Fir.listCtors P.base.ctors P.base.known).isNone) ||
      IxCC.Cfg.Rc.ArrayNative.listLayoutMatches P.base.ctors P.base.known ll do
    throw "list constructor pins must match list layout"
  (IxCC.Rt.checkSwitches P.base).mapError (·.render)
  let some main := P.base.exports.head? | throw "no exports"
  let l : IxCC.Cfg.Rc.Native.Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  unless l.ctors.all (fun c => (IxCC.Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) do
    throw "constructor table has layout counted heap does not allocate"
  let arrL :=
    if natCells then IxCC.Cfg.Rc.ArrayNative.verifiedArrLayoutCells F
    else IxCC.Cfg.Rc.ArrayNative.verifiedArrLayout F
  unless IxCC.Cfg.Rc.Raw.arrLayoutOk F arrL do
    throw (IxCC.Cfg.Rc.Raw.arrLayoutRefusal F arrL)
  let W := if natCells then IxCC.Cfg.Rc.WordDefs.checkedWordDefs P.base l arrL else {}
  if natCells then
    if let some why := libraryRefusalClean F arrL W slow then throw why
  let effL := if natCells then IxCC.Cfg.Rc.NatCells.cellsLayout W arrL else arrL
  let uniqSets := IxCC.Cfg.Rc.DropUniq.collectAll F bodies borrows uniqs
    (IxCC.Own.Plain.ownSigs F bodies borrows uniqs natCells)
  let pairs ← IxCC.Cfg.Rc.ArrayNative.consumeAll P effL uniqSets true natCells
  let consumed : IxCC.Cfg.Program := { P.base with funs := IxCC.Src.NatMap.ofList pairs }
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, IxCC.Rt.Lower.symbolOf ((names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let rawFuncs ←
    if natCells then
      lowerNatCellsFunctionsClean F l arrL W consumed slow P.base.size
    else
      let rtables := IxCC.Cfg.Rc.ArrayNative.rawTables l arrL consumed
      IxOS.SelfHost.RtLowerClean.functions rtables consumed roots (List.range P.base.size)
  let base : IxCC.Lir.Program :=
    (IxCC.Cfg.Rc.ArrayNative.rawProgram l rawFuncs main ll).splitCriticalEdges
  let userRoots := cellsUserRootsClean slow roots
  let program0 :=
    if natCells then IxCC.Cfg.Rc.NatCells.wrapRoots l consumed userRoots base else base
  let rootsFinal :=
    if natCells then IxCC.Cfg.Rc.NatCells.wrappedRoots base.funcs.size userRoots else roots
  program0.check
  let drop := program0.funcs.size
  let program : IxCC.Lir.Program :=
    { program0 with funcs := program0.funcs.push (IxCC.Cfg.Rc.Public.dropWrapper l.decProc) }
  program.check
  return {
    runtime := {
      program
      init := l.init
      natPow := l.init + 1
      natGcd := l.init + 2
      roots := rootsFinal }
    drop }

private def cellsRepsClean (lowered : IxCC.Cfg.Rc.Public.Lowered) (natCells : Bool)
    (f : IxCC.Lir.FunId) : Option (List IxCC.Xv.Stacking.ArgRep) :=
  if natCells && lowered.runtime.roots.any (·.1 ≤ f) then
    lowered.runtime.program.funcs[f]?.map fun fn => fn.params.map fun _ => .word
  else
    lowered.reps f

private def remapXlEnvClean (gcMap : Array (Option IxCC.Lir.FunId)) (env : IxCC.Xv.Xl.Env) :
    IxCC.Xv.Xl.Env :=
  { clobbers := IxCC.Lir.Gc.remapEnv gcMap IxCC.X86.SysV.callerSaved.toList env.clobbers
    allowRbp := env.allowRbp }

/-- Portable `x86_64-base` scalar selection via zero-closure `SelectClean`. -/
private def selectBaseClean (p : IxCC.Lir.Program) : Except String IxCC.Xv.VProgram :=
  IxOS.SelfHost.SelectClean.selectBase p

/-! ## 4. Full End-to-End `.ixe → ELF64 .o` Compiler -/

structure CompileOptions where
  roots       : List String := []
  enableFuel  : Bool := false
  enableSlab  : Bool := false
  emitStats   : Bool := false
  plainRcOnly : Bool := false
  deriving Inhabited

structure CompileOutput where
  object : ByteArray
  stats  : String
  deriving Inhabited

/-- Compile an Ixon v5 `.ixe` closure directly to a validated x86-64 ELF64 relocatable object
(`.o`), optionally instrumented with `--ixos-fuel` (`ixos_yield`) and/or `--ixos-slab`
(`ixos_slab_alloc`). -/
def compileIxonToObject (ixeBytes : ByteArray) (opts : CompileOptions) :
    Except String CompileOutput := do
  -- 1. Ingress (`.ixe` decode, role-binding pins, auto-hints, optional `NatLib`)
  let ing ← ingressClosure ixeBytes opts.roots (!opts.plainRcOnly)
  -- 2. Table build
  let tcfg : IxCC.Src.Table.Config := { autoArrays := true, nativeArrays := true }
  let (table, _, _) := IxCC.Src.Table.build tcfg ing.program ing.proposals
  let p0 := { ing.program with table }
  -- 3. Syntactic relevance annotation + Tier-S / Tier-C check
  let (pAnn, ann) := annotateProgram p0
  let checked ← match IxCC.Src.Relevance.check pAnn ann with
    | .ok ch => pure ch
    | .error errs =>
      throw s!"relevance: {"; ".intercalate (errs.toList.take 6 |>.map (·.render pAnn))}"
  -- 4. Lazify & admit (generous self-hosting budget)
  let pLazy := IxCC.Src.Lazify.run pAnn checked.keys
  let adm ← match IxCC.Src.admit pLazy (fun _ => none)
      { maxConsts := 1 <<< 16, maxNodes := 1 <<< 24 } with
    | .ok a => pure a
    | .error diags =>
      throw s!"admit: {"; ".intercalate (diags.toList.take 6 |>.map (·.render))}"
  if !ing.natEntries.isEmpty then
    let missingRep := IxCC.Recheck.NatLib.natRepMissing pLazy fun _ =>
      IxCC.Src.AutoHints.discoverNatRepEqns ing.env ing.pins
    unless missingRep.isEmpty do
      throw s!"natlib.rep: missing {", ".intercalate missingRep}"
  -- 5. Erasure (`Src → Lam`, clean first-order via `EraseClean`)
  let lam ← IxOS.SelfHost.EraseClean.eraseClean pLazy checked
  -- 6. Clean ANF conversion & adaptive optimization
  let wantCells := !opts.plainRcOnly
  let anf ← optimizeAnfClean pLazy lam ing.nUser wantCells
  -- 7. FIR lowering
  let rawFir ← (IxCC.Fir.lowerArr anf).mapError fun e =>
    match e with
    | .closures fns apps globs =>
      s!"fir: residual closures (fns={fns.length}, apps={apps.length}, globs={globs.length})"
    | .malformed g what => s!"fir: global {g}: {what}"
    | .missing g => s!"fir: missing global {g}"
    | .pins => "fir: missing pinned Nat/Bool constructors"
    | .arrays what => s!"fir: arrays: {what}"
  -- 8. Decide Counted-Cells vs Plain-RC fallback (when user code uses Nat ops with no NatLib)
  let (useCells, fir, slow) ←
    if wantCells then
      let boxed := IxCC.Cfg.Rc.NatCells.Box.run rawFir
      let firC := IxCC.Own.Plain.plainLowerFir boxed
      match IxCC.Recheck.NatLib.slowChecked firC ing.natEntries ing.nUser ing.natDiags with
      | .ok s => pure (true, firC, s)
      | .error e =>
        if e.code == "natlib.missing" && ing.natEntries.isEmpty then
          pure (false, IxCC.Own.Plain.plainLowerFir rawFir, ({} : IxCC.Rt.NatCells.NatSlow))
        else
          throw s!"natlib ({e.code}): {e.message}"
    else
      pure (false, IxCC.Own.Plain.plainLowerFir rawFir, ({} : IxCC.Rt.NatCells.NatSlow))
  -- 9. Ownership analysis, CFG RC generation & lowering
  IxCC.Own.Plain.Certificate.checkParamTotal IxCC.Anf.maxParamTotal fir
  let bodies := IxCC.Own.Plain.Live.liveMap fir useCells
  let admittedOwn ←
    if useCells then
      let ownP := IxCC.Own.Plain.Certificate.proposalNatCells fir bodies .leaf .leaf
      IxCC.Own.Plain.Certificate.admitNatCells fir ownP
    else
      let ownP := IxCC.Own.Plain.Certificate.proposal bodies
      IxCC.Own.Plain.Certificate.admit fir ownP
  let some candidate := IxCC.Cfg.Rc.generate fir admittedOwn.bodies
    | throw "rc.cfg: ownership candidate lowering declined"
  let lowered ← lowerPublicClean ing.names fir admittedOwn.bodies candidate
    admittedOwn.borrows admittedOwn.uniqs useCells slow
  -- 10. LIR compaction, portable scalar x86-64 selection, AllSlots allocation, stacking, layout
  let (compactLir, gcMap) := IxCC.Lir.Gc.compactExports lowered.runtime.program
  let rcLayout : IxCC.Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let env := remapXlEnvClean gcMap (rcLayout.arrEnv {})
  let xv ← selectBaseClean compactLir
  let xl ← IxOS.SelfHost.AllSlotsClean.allocProgram xv
  let frames := IxCC.Xv.Stacking.produce xl
  let reps := IxCC.Lir.Gc.remapReps gcMap (cellsRepsClean lowered useCells)
  let stacked ← StackingClean.runStr xl frames reps env
  let tunnelled := IxCC.X86.Layout.tunnel stacked.program
  let order := IxCC.X86.Layout.Order.produce tunnelled stacked.shape
  let (program, pos) ← IxCC.X86.Layout.run tunnelled stacked.shape order
  let exports := stacked.exports.map fun e =>
    (e.symbol, UInt32.ofNat ((pos.get? e.block).getD e.block))
  let some entryExport := stacked.exports.find? (·.fn == xl.main)
    | throw "stacking: main is not a SysV export"
  -- 11. Encoding (with optional `--ixos-fuel` / `--ixos-slab`) & validated ELF64 emission
  let mask :=
    if opts.enableFuel then
      IxCC.X86.FuelSafepoint.meteredMask program entryExport.symbol exports
    else
      Array.replicate program.blocks.size false
  let costs :=
    if opts.enableFuel then
      IxCC.X86.FuelSafepoint.regionCosts program mask
    else
      Array.replicate program.blocks.size 1
  let (failHeap?, sites, directSites) :=
    if opts.enableSlab then
      match IxCC.X86.FuelSafepoint.findSlabRefillSites program with
      | some (fh, ss) =>
        (some fh, ss, IxCC.X86.FuelSafepoint.findDirectSlabRefillSites program fh ss exports)
      | none => (none, [], [])
    else
      (none, [], [])
  let (encoded, fstats) ←
    (IxCC.X86.FuelSafepoint.encodeWithOptions program mask costs failHeap? sites directSites).mapError
      renderEncodeError
  let rootAddr := (pLazy.roots.head?.map (·.1)).getD default
  let provenance : IxCC.X86.ELF.Provenance := .ixir1Policy rootAddr 3 1
  let elf ← (IxCC.X86.ELF.writeCheckedK
    { encoded
      entryBlock := program.entry
      exportName := entryExport.symbol
      exports := exports.filter (·.1 != entryExport.symbol)
      provenance }).mapError renderElfError
  let modeStr := if useCells then "counted-cells" else "plain-rc"
  let mut lines : List String :=
    [s!"ixcc-native ({modeStr}): reached={adm.reached.size} funcs={compactLir.funcs.size} blocks={program.blocks.size} obj={elf.bytes.size}B"]
  if opts.enableFuel then
    lines := lines ++
      [s!"ixos-fuel: instrumented {fstats.safepoints} safepoints (ixos_yield, cost min={fstats.minCost} max={fstats.maxCost})"]
  if opts.enableSlab then
    lines := lines ++
      [s!"ixos-slab: instrumented {fstats.slabSites} multi-slab refill sites (ixos_slab_alloc)"]
  return { object := elf.bytes, stats := "\n".intercalate lines }

/-! ## 5. Framed Single-`ByteArray` RPC Protocol for Freestanding Zero-Libc CLI -/

private def readU16LE (b : ByteArray) (off : Nat) : Option Nat :=
  if off + 2 ≤ b.size then
    some ((b.get! off).toNat ||| ((b.get! (off + 1)).toNat <<< 8))
  else none

private def readU32LE (b : ByteArray) (off : Nat) : Option Nat :=
  if off + 4 ≤ b.size then
    some ((b.get! off).toNat |||
          ((b.get! (off + 1)).toNat <<< 8) |||
          ((b.get! (off + 2)).toNat <<< 16) |||
          ((b.get! (off + 3)).toNat <<< 24))
  else none

private def readU64LE (b : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 ≤ b.size then
    some ((b.get! off).toUInt64 |||
          ((b.get! (off + 1)).toUInt64 <<< 8) |||
          ((b.get! (off + 2)).toUInt64 <<< 16) |||
          ((b.get! (off + 3)).toUInt64 <<< 24) |||
          ((b.get! (off + 4)).toUInt64 <<< 32) |||
          ((b.get! (off + 5)).toUInt64 <<< 40) |||
          ((b.get! (off + 6)).toUInt64 <<< 48) |||
          ((b.get! (off + 7)).toUInt64 <<< 56))
  else none

private def readDigestLE (b : ByteArray) (off : Nat) : Option IxOS.Digest := do
  let w0 ← readU64LE b off
  let w1 ← readU64LE b (off + 8)
  let w2 ← readU64LE b (off + 16)
  let w3 ← readU64LE b (off + 24)
  pure { w0, w1, w2, w3 }

private def pushU32LE (out : ByteArray) (v : Nat) : ByteArray :=
  let out := out.push (UInt8.ofNat (v &&& 0xFF))
  let out := out.push (UInt8.ofNat ((v >>> 8) &&& 0xFF))
  let out := out.push (UInt8.ofNat ((v >>> 16) &&& 0xFF))
  out.push (UInt8.ofNat ((v >>> 24) &&& 0xFF))

private def encodeResponse (status : UInt8) (msg : String) (payload : ByteArray) : ByteArray :=
  let msgBytes := msg.toUTF8
  let hdr := pushU32LE (ByteArray.emptyWithCapacity (5 + msgBytes.size + payload.size) |>.push status)
    msgBytes.size
  hdr ++ msgBytes ++ payload

private def parseStringsLoop (b : ByteArray) :
    Nat → Nat → List String → Except String (List String × Nat)
  | 0, off, acc => pure (acc.reverse, off)
  | n + 1, off, acc => do
    let some len := readU16LE b off | throw "truncated root string length"
    let off1 := off + 2
    if off1 + len > b.size then throw "truncated root string bytes"
    let some s := String.fromUTF8? (b.extract off1 (off1 + len))
      | throw "invalid UTF-8 in root string"
    parseStringsLoop b n (off1 + len) (s :: acc)

private def parsePackEntriesLoop (b : ByteArray) :
    Nat → Nat → List IxOS.ElfPack.ExportRequest →
      Except String (List IxOS.ElfPack.ExportRequest × Nat)
  | 0, off, acc => pure (acc.reverse, off)
  | n + 1, off, acc => do
    let some symLen := readU16LE b off | throw "truncated pack entry symbol length"
    let off1 := off + 2
    if off1 + symLen + 33 > b.size then throw "truncated pack entry"
    let some sym := String.fromUTF8? (b.extract off1 (off1 + symLen))
      | throw "invalid UTF-8 in pack entry symbol"
    let off2 := off1 + symLen
    let some digest := readDigestLE b off2 | throw "truncated pack entry digest"
    let kindByte := b.get! (off2 + 32)
    let kind : IxOS.EntryKind := match kindByte with
      | 0 => .pure
      | 1 => .monadic
      | 2 => .monadicStep
      | 3 => .actor
      | _ => .monadic
    let req : IxOS.ElfPack.ExportRequest := { symbol := sym, targetAddr := digest, kind }
    parsePackEntriesLoop b n (off2 + 33) (req :: acc)

private def handleRequest (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) := do
  if req.size < 8 then
    throw (2, "request too short")
  let cmd := req.get! 0
  let flags := req.get! 1
  let some numRoots := readU16LE req 2 | throw (2, "truncated root count")
  let (roots, off1) ← (parseStringsLoop req numRoots 4 []).mapError (2, ·)
  let some ixeLen := readU32LE req off1 | throw (2, "truncated .ixe length")
  let off2 := off1 + 4
  if off2 + ixeLen > req.size then
    throw (2, "truncated .ixe payload")
  let ixeBytes := req.extract off2 (off2 + ixeLen)
  let opts : CompileOptions :=
    { roots
      enableFuel := (flags &&& 0x01) != 0
      enableSlab := (flags &&& 0x02) != 0
      emitStats := (flags &&& 0x04) != 0
      plainRcOnly := (flags &&& 0x08) != 0 }
  let out ← (compileIxonToObject ixeBytes opts).mapError (1, ·)
  if cmd == 0 then
    return (out.stats, out.object)
  else if cmd == 1 then
    let off3 := off2 + ixeLen
    let packOpts ←
      if off3 ≥ req.size then
        pure ({} : IxOS.ElfPack.PackOptions)
      else do
        let some numEntries := readU16LE req off3 | throw (2, "truncated pack entry count")
        let (entries, off4) ← (parsePackEntriesLoop req numEntries (off3 + 2) []).mapError (2, ·)
        let (initSym?, off5) ←
          match readU16LE req off4 with
          | none => pure (some "cx_init", off4)
          | some ilen =>
            if ilen == 0 then pure (none, off4 + 2)
            else if off4 + 2 + ilen > req.size then throw (2, "truncated init symbol")
            else
              let some s := String.fromUTF8? (req.extract (off4 + 2) (off4 + 2 + ilen))
                | throw (2, "invalid UTF-8 init symbol")
              pure (some s, off4 + 2 + ilen)
        let minStack := (readU32LE req off5).getD 65536
        pure {
          initSymbol? := initSym?
          minStackBytes := UInt32.ofNat minStack
          exports := entries : IxOS.ElfPack.PackOptions }
    let (img, _) ← (IxOS.ElfPack.packElfObject out.object packOpts).mapError (1, ·)
    let sipBytes := IxOS.ElfPack.encodeImageBytes img
    let stats := out.stats ++ s!"\nixsip: packed {sipBytes.size}B ({img.entries.length} entries, {img.relocs.length} relocs)"
    return (stats, sipBytes)
  else
    throw (2, s!"unknown command id {cmd}")

/-- Top-level exported native entrypoint for freestanding zero-libc `ixcc-native`.
Exported by IxCC as `cx_IxOS_SelfHost_BackendCore_nativeIxccRun.placed`. -/
def nativeIxccRun (req : ByteArray) : ByteArray :=
  match handleRequest req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.BackendCore
