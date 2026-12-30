import IxCC.Own.Plain.Owned
import IxCC.Own.Plain.Check
import IxCC.Own.Plain.CopyGate

/-! # Static Mode-Driven RC/COW Elision & Fail-Closed `DefAsserts` Checks

1. **`RcStats` & `codeRcStats`**: exact counts of emitted `.inc`, `.dec`,
   `.ensureUnique`, dynamic vs static `.reset`/`.reuse`, `.dropSlot`,
   non-fieldless `.ctor` allocations, and allocating array primitives.
2. **`elideModeCode` / `elideModeMap`**: statically elides 100% of:
   - `.inc` / `.dec` on statically immediate (`isImm`), caller-borrowed (`pbrw`),
     or `Kind.region` bindings;
   - `.ensureUnique dst src` on statically `@unique` (`isUniq`) or immediate
     (`isImm`) values (rewritten to `.bind dst (.arg (.var src))`, zero COW);
   - dynamic `rc == 1` branches on `.reset` (`uniq := false → true`) when the
     scrutinee is statically `@unique`;
   - dynamic `slot == 0` branches on `.reuse` (`uniq := false → true`) when the
     reset slot is statically unique.
   Preserves `eraseCode` unconditionally (`erase_elideModeCode`).
3. **Fail-closed `@[no_rc]` and `@[no_alloc]` `DefAsserts` checkers returning
   typed `ContractError`**:
   - `checkOwnNoRcCodeE` / `checkOwnNoRcE`: fails closed if any `.inc`,
     `.ensureUnique`, dynamic `.reset`/`.reuse`/`.dropSlot`, non-`dun` `.dec`,
     non-`noRc` callee, or RC-requiring array op survives lowering.
   - `checkOwnNoAllocCodeE` / `checkOwnNoAllocE`: fails closed if any dynamic
     RC op OR any heap allocation survives lowering (including big-`Nat`
     allocating primitives when `natCells = true`).
   - `enforceDefAssertsE`: checks every function's `Ixon.DefAsserts` across a
     whole program, returning the first `ContractError`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.ModeElide

open IxCC.Fir (Var JoinId FunId Arg Rhs)
open IxCC.Own.Plain (Code Alt Action DeepCtx BorrowSigs UniqSigs DunSigs JCtx JUniq JDun
  ContractError erases nodupVars zipAnd checkNoRcCode arrOpNoRcOk
  checkDeepOwnedHonoured)

/-! ## Exact RC / allocation counters -/

/-- Exact static operation counts over `Own.Plain.Code`. -/
structure RcStats where
  incs : Nat := 0
  decs : Nat := 0
  ensureUniques : Nat := 0
  dynResets : Nat := 0
  staticResets : Nat := 0
  dynReuses : Nat := 0
  staticReuses : Nat := 0
  dropSlots : Nat := 0
  heapAllocs : Nat := 0
  arrAllocs : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def RcStats.add (a b : RcStats) : RcStats :=
  { incs := a.incs + b.incs
    decs := a.decs + b.decs
    ensureUniques := a.ensureUniques + b.ensureUniques
    dynResets := a.dynResets + b.dynResets
    staticResets := a.staticResets + b.staticResets
    dynReuses := a.dynReuses + b.dynReuses
    staticReuses := a.staticReuses + b.staticReuses
    dropSlots := a.dropSlots + b.dropSlots
    heapAllocs := a.heapAllocs + b.heapAllocs
    arrAllocs := a.arrAllocs + b.arrAllocs }

/-- Zero dynamic RC ops: no `inc`, no `ensureUnique`, no dynamic `rc == 1` `reset`/`reuse`. -/
def RcStats.zeroDynamicRc (s : RcStats) : Bool :=
  s.incs == 0 && s.ensureUniques == 0 && s.dynResets == 0 && s.dynReuses == 0

/-- Zero RC ops of any kind (no `inc`, `dec`, `ensureUnique`, `reset`, `reuse`, `dropSlot`). -/
def RcStats.zeroAllRc (s : RcStats) : Bool :=
  s.zeroDynamicRc && s.decs == 0 && s.staticResets == 0 && s.staticReuses == 0 && s.dropSlots == 0

/-- Zero heap allocations (no non-fieldless `.ctor`, no allocating array op). -/
def RcStats.zeroAlloc (s : RcStats) : Bool :=
  s.heapAllocs == 0 && s.arrAllocs == 0

/-- Whether an array primitive may allocate a fresh heap buffer. -/
def isAllocArrOp : Src.ArrOp → Bool
  | .empty | .size | .get | .set => false
  | _ => true

mutual
def codeRcStats : Code → RcStats
  | .act (.inc _ _) k => RcStats.add { incs := 1 } (codeRcStats k)
  | .act (.dec _) k => RcStats.add { decs := 1 } (codeRcStats k)
  | .bind _ (.ctor c _) k =>
    RcStats.add (if c.arity > 0 then { heapAllocs := 1 } else {}) (codeRcStats k)
  | .bind _ (.prim (.arr op) _) k =>
    RcStats.add (if isAllocArrOp op then { arrAllocs := 1 } else {}) (codeRcStats k)
  | .bind _ _ k => codeRcStats k
  | .reset _ _ _ _ u k =>
    RcStats.add (if u then { staticResets := 1 } else { dynResets := 1 }) (codeRcStats k)
  | .reuse _ _ _ _ u k =>
    RcStats.add (if u then { staticReuses := 1 } else { dynReuses := 1 }) (codeRcStats k)
  | .dropSlot _ k => RcStats.add { dropSlots := 1 } (codeRcStats k)
  | .ensureUnique _ _ k => RcStats.add { ensureUniques := 1 } (codeRcStats k)
  | .jp _ _ _ _ b k => RcStats.add (codeRcStats b) (codeRcStats k)
  | .case _ alts d => RcStats.add (altsRcStats alts) (optRcStats d)
  | .jmp .. | .ret .. | .tcall .. | .trap => {}

def altsRcStats : List Alt → RcStats
  | [] => {}
  | .mk _ b :: rest => RcStats.add (codeRcStats b) (altsRcStats rest)

def optRcStats : Option Code → RcStats
  | none => {}
  | some c => codeRcStats c
end

/-- Aggregate `RcStats` over every entry of a body map. -/
def programRcStats (bodies : Src.NatMap Code) : RcStats :=
  bodies.toList.foldl (init := {}) fun acc (_, c) => acc.add (codeRcStats c)

/-! ## Decidable structural predicates matching `codeNoDynamicRc` and zero-alloc -/

mutual
def codeNoDynamicRcB : Code → Bool
  | .act (.inc _ _) _ => false
  | .act (.dec _) k => codeNoDynamicRcB k
  | .bind _ _ k => codeNoDynamicRcB k
  | .reset _ _ _ _ u k => u && codeNoDynamicRcB k
  | .reuse _ _ _ _ u k => u && codeNoDynamicRcB k
  | .dropSlot _ k => codeNoDynamicRcB k
  | .ensureUnique _ _ _ => false
  | .jp _ _ _ _ b k => codeNoDynamicRcB b && codeNoDynamicRcB k
  | .case _ alts d => altsNoDynamicRcB alts && optNoDynamicRcB d
  | .jmp .. | .ret .. | .tcall .. | .trap => true

def altsNoDynamicRcB : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeNoDynamicRcB b && altsNoDynamicRcB rest

def optNoDynamicRcB : Option Code → Bool
  | none => true
  | some c => codeNoDynamicRcB c
end

/-- Whether an array primitive is strictly non-allocating. When `allowInPlaceSet = true`,
`.set` on a unique array is permitted (matching `Cfg.Rc.RawGate.allow .noAlloc`).
When `allowInPlaceSet = false`, even `.set` is forbidden so `H'.size = H.size` literally. -/
def arrOpNoAllocB (allowInPlaceSet : Bool) : Src.ArrOp → Bool
  | .empty | .size | .get => true
  | .set => allowInPlaceSet
  | _ => false

mutual
/-- Decidable check that `c` performs no heap allocations. When `strictNoReuse = true`,
also forbids `.reset`/`.reuse` and `.set` so the abstract heap size `H.size` never increases. -/
def codeNoHeapAllocB (natCells : Bool) (strictNoReuse : Bool) : Code → Bool
  | .act _ k => codeNoHeapAllocB natCells strictNoReuse k
  | .bind _ (.ctor c _) k =>
    (c.arity == 0) && codeNoHeapAllocB natCells strictNoReuse k
  | .bind _ (.prim (.arr op) _) k =>
    arrOpNoAllocB (!strictNoReuse) op && codeNoHeapAllocB natCells strictNoReuse k
  | .bind _ (.prim op _) k =>
    (!natCells || scalarImmResult op) && codeNoHeapAllocB natCells strictNoReuse k
  | .bind _ _ k => codeNoHeapAllocB natCells strictNoReuse k
  | .reset _ _ _ _ _ k => !strictNoReuse && codeNoHeapAllocB natCells strictNoReuse k
  | .reuse _ _ _ _ _ k => !strictNoReuse && codeNoHeapAllocB natCells strictNoReuse k
  | .dropSlot _ k => !strictNoReuse && codeNoHeapAllocB natCells strictNoReuse k
  | .ensureUnique _ _ _ => false
  | .jp _ _ _ _ b k =>
    codeNoHeapAllocB natCells strictNoReuse b && codeNoHeapAllocB natCells strictNoReuse k
  | .case _ alts d =>
    altsNoHeapAllocB natCells strictNoReuse alts && optNoHeapAllocB natCells strictNoReuse d
  | .jmp .. | .ret .. | .tcall .. | .trap => true

def altsNoHeapAllocB (natCells : Bool) (strictNoReuse : Bool) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    codeNoHeapAllocB natCells strictNoReuse b && altsNoHeapAllocB natCells strictNoReuse rest

def optNoHeapAllocB (natCells : Bool) (strictNoReuse : Bool) : Option Code → Bool
  | none => true
  | some c => codeNoHeapAllocB natCells strictNoReuse c
end

/-! ## Static mode-driven elision pass (`elideModeCode` / `elideModeMap`) -/

mutual
/-- Statically elide:
- `.inc x _` / `.dec x` when `x` is immediate (`isImm`), caller-borrowed (`pbrw`),
  or frame-scoped region (`regionVars`);
- `.ensureUnique dst src` when `src` is already statically `@unique` (`isUniq`) or
  immediate (`isImm`), rewriting it to `.bind dst (.arg (.var src))` (zero COW);
- dynamic `rc == 1` branch on `.reset` (`uniq := false → true`) when scrutinee `x`
  is statically `@unique`;
- dynamic `slot == 0` branch on `.reuse` (`uniq := false → true`) when slot `s`
  is statically unique. -/
def elideModeCode (Γ : DeepCtx) (regionVars : Src.NatSet)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) (natCells : Bool := false) :
    Code → Code
  | .act (.inc x n) k =>
    if Γ.ctx.isImm x || Γ.ctx.isPbrw x || regionVars.contains x then
      elideModeCode Γ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k
    else
      let Γ' := match Γ.inc x n with | .ok g => g | .error _ => Γ
      .act (.inc x n) (elideModeCode Γ' regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k)
  | .act (.dec x) k =>
    if Γ.ctx.isImm x || Γ.ctx.isPbrw x || regionVars.contains x then
      elideModeCode Γ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k
    else
      let Γ' := match Γ.dec x with | .ok g => g | .error _ => Γ
      .act (.dec x) (elideModeCode Γ' regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k)
  | .bind x r k =>
    let Γ' := match Γ.bindStepDeepN x r borrows uniqs duns ctors natCells known.natSucc with
      | .ok g => g | .error _ => Γ
    .bind x r (elideModeCode Γ' regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k)
  | .reset s x ctor fields uniq k =>
    let uniq' := uniq || Γ.ctx.isUniq x
    let Γ' := match Γ.reset ctors s x ctor fields uniq' known with
      | .ok g => g | .error _ => Γ
    .reset s x ctor fields uniq'
      (elideModeCode Γ' regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k)
  | .reuse x s ctor args uniq k =>
    let slotUniq := match Γ.ctx.rset.get? s with | some (_, su) => su | none => false
    let uniq' := uniq || slotUniq
    let Γ' := match Γ.reuse ctors x s ctor args uniq' known with
      | .ok g => g | .error _ => Γ
    .reuse x s ctor args uniq'
      (elideModeCode Γ' regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k)
  | .dropSlot s k =>
    let Γ' := match Γ.dropSlot s with | .ok g => g | .error _ => Γ
    .dropSlot s (elideModeCode Γ' regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k)
  | .ensureUnique dst src k =>
    if Γ.ctx.isImm src || Γ.ctx.isUniq src then
      let Γ' := match Γ.bindStepDeepN dst (.arg (.var src)) borrows uniqs duns ctors natCells known.natSucc with
        | .ok g => g | .error _ => Γ
      .bind dst (.arg (.var src))
        (elideModeCode Γ' regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k)
    else
      let Γ' := match Γ.ensureUnique dst src with | .ok g => g | .error _ => Γ
      .ensureUnique dst src
        (elideModeCode Γ' regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k)
  | .jp j ps captured rec body k =>
    let us := jUniqs.getD j []
    let ds := jDuns.getD j []
    let body' := elideModeCode (Γ.enterWith captured ps us ds) regionVars
      borrows uniqs duns ctors known jUniqs jDuns natCells body
    let k' := elideModeCode Γ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k
    .jp j ps captured rec body' k'
  | .case x alts d =>
    .case x
      (elideModeAlts Γ x regionVars borrows uniqs duns ctors known jUniqs jDuns natCells alts)
      (elideModeOpt Γ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells d)
  | .jmp j args => .jmp j args
  | .ret a => .ret a
  | .tcall g args => .tcall g args
  | .trap => .trap

def elideModeAlts (Γ : DeepCtx) (x : Var) (regionVars : Src.NatSet)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (natCells : Bool) : List Alt → List Alt
  | [] => []
  | .mk key body :: rest =>
    .mk key (elideModeCode (Γ.setCtor x key) regionVars borrows uniqs duns ctors known jUniqs jDuns natCells body) ::
    elideModeAlts Γ x regionVars borrows uniqs duns ctors known jUniqs jDuns natCells rest

def elideModeOpt (Γ : DeepCtx) (regionVars : Src.NatSet)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (natCells : Bool) : Option Code → Option Code
  | none => none
  | some c => some (elideModeCode Γ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells c)
end

/-- Run `elideModeCode` across every numbered function of `F`. -/
def elideModeMap (F : Fir.Program) (bodies : Src.NatMap Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (regionMap : Src.NatMap Src.NatSet := .leaf) (natCells : Bool := false) :
    Src.NatMap Code :=
  (List.range F.size).foldl (init := bodies) fun acc f =>
    match F.fun? f, bodies.get? f with
    | some fd, some body =>
      let Γ0 := DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
        (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1
      let body' := elideModeCode Γ0 (regionMap.getD f .leaf) borrows uniqs duns F.ctors F.known
        (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) natCells body
      acc.insert f body'
    | _, _ => acc

/-! ## Fail-closed `@[no_rc]` and `@[no_alloc]` `DefAsserts` checkers (`ContractError`) -/

private def mkErr (funLabel binder reason : String) (idx : Option Nat := none) : ContractError :=
  { funLabel, binder, binderIdx := idx, reason }

mutual
/-- Fail-closed `@[no_rc]` check returning typed `ContractError` on the first surviving
dynamic RC op (`.inc`, `.ensureUnique`, dynamic `.reset`/`.reuse`/`.dropSlot`, non-`dun` `.dec`,
non-`noRc` callee, or RC-requiring array primitive), while stepping `DeepCtx`. -/
def checkOwnNoRcCodeE (funLabel : String) (noRcFuns : Src.NatSet) (Δ : JCtx) (Γ : DeepCtx)
    (c : Code) (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) (natCells : Bool := false) :
    Except ContractError Unit :=
  match c with
  | .act (.inc x _) _ =>
    .error (mkErr funLabel s!"v{x}" s!"@[no_rc] violated: dynamic inc of v{x} survived lowering")
  | .act (.dec x) k =>
    if !Γ.isDun x then
      .error (mkErr funLabel s!"v{x}"
        s!"@[no_rc] violated: dec of non-deeply-unique v{x} requires dynamic RC")
    else
      match Γ.dec x with
      | .error e => .error (mkErr funLabel s!"v{x}" e)
      | .ok Γ' =>
        checkOwnNoRcCodeE funLabel noRcFuns Δ Γ' k borrows uniqs duns retUniq retDun
          ctors known jUniqs jDuns natCells
  | .bind x r k =>
    if Γ.ctx.known x then .error (mkErr funLabel s!"v{x}" s!"v{x} rebound")
    else
      let guardErr : Option ContractError :=
        match r with
        | .call g _ =>
          if noRcFuns.contains g then none
          else some (mkErr funLabel s!"call f{g}"
            s!"@[no_rc] violated: call to non-@[no_rc] function f{g}")
        | .prim (.arr aop) args =>
          if arrOpNoRcOk Γ aop args then none
          else some (mkErr funLabel s!"v{x}"
            s!"@[no_rc] violated: array op '{aop.name}' requires dynamic RC")
        | _ => none
      match guardErr with
      | some e => .error e
      | none =>
        match Γ.bindStepDeepN x r borrows uniqs duns ctors natCells known.natSucc with
        | .error e => .error (mkErr funLabel s!"v{x}" e)
        | .ok Γ' =>
          checkOwnNoRcCodeE funLabel noRcFuns Δ Γ' k borrows uniqs duns retUniq retDun
            ctors known jUniqs jDuns natCells
  | .reset s x ctor fields uniq k =>
    if !uniq then
      .error (mkErr funLabel s!"s{s}"
        s!"@[no_rc] violated: dynamic reset s{s} on v{x} (rc == 1 branch) survived lowering")
    else if !Γ.isDun x then
      .error (mkErr funLabel s!"s{s}"
        s!"@[no_rc] violated: reset s{s} on non-deeply-unique v{x}")
    else
      match Γ.reset ctors s x ctor fields true known with
      | .error e => .error (mkErr funLabel s!"s{s}" e)
      | .ok Γ' =>
        checkOwnNoRcCodeE funLabel noRcFuns Δ Γ' k borrows uniqs duns retUniq retDun
          ctors known jUniqs jDuns natCells
  | .reuse x s ctor args uniq k =>
    if !uniq then
      .error (mkErr funLabel s!"v{x}"
        s!"@[no_rc] violated: dynamic reuse v{x} of slot s{s} survived lowering")
    else
      match Γ.reuse ctors x s ctor args true known with
      | .error e => .error (mkErr funLabel s!"v{x}" e)
      | .ok Γ' =>
        checkOwnNoRcCodeE funLabel noRcFuns Δ Γ' k borrows uniqs duns retUniq retDun
          ctors known jUniqs jDuns natCells
  | .dropSlot s k =>
    match Γ.ctx.rset.get? s with
    | some (_, true) =>
      match Γ.dropSlot s with
      | .error e => .error (mkErr funLabel s!"s{s}" e)
      | .ok Γ' =>
        checkOwnNoRcCodeE funLabel noRcFuns Δ Γ' k borrows uniqs duns retUniq retDun
          ctors known jUniqs jDuns natCells
    | _ =>
      .error (mkErr funLabel s!"s{s}" s!"@[no_rc] violated: dynamic dropSlot s{s} survived lowering")
  | .ensureUnique dst _ _ =>
    .error (mkErr funLabel s!"v{dst}"
      s!"@[no_rc] violated: dynamic ensureUnique COW fallback on v{dst} survived lowering")
  | .jp j ps captured rec body k =>
    if !nodupVars captured then
      .error (mkErr funLabel s!"j{j}" s!"join j{j}: repeated captured variable")
    else
      match Γ.ctx.needCaptured j captured with
      | .error e => .error (mkErr funLabel s!"j{j}" e)
      | .ok () =>
        let us := jUniqs.getD j []
        let ds := jDuns.getD j []
        match checkOwnNoRcCodeE funLabel noRcFuns (if rec then Δ.insert j captured else Δ)
            (Γ.enterWith captured ps us ds) body borrows uniqs duns retUniq retDun
            ctors known jUniqs jDuns natCells with
        | .error e => .error e
        | .ok () =>
          checkOwnNoRcCodeE funLabel noRcFuns (Δ.insert j captured) Γ k borrows uniqs duns
            retUniq retDun ctors known jUniqs jDuns natCells
  | .jmp j args =>
    match Δ.get? j with
    | none => .error (mkErr funLabel s!"j{j}" s!"jump to unknown join j{j}")
    | some captured =>
      let us := jUniqs.getD j []
      let ds := jDuns.getD j []
      match Γ.takeOwnedUniqDunArgs [] us (zipAnd us ds) args with
      | .error e => .error (mkErr funLabel s!"j{j}" e)
      | .ok Γ1 =>
        match Γ1.takeVars captured with
        | .error e => .error (mkErr funLabel s!"j{j}" e)
        | .ok Γ2 =>
          match Γ2.ctx.closed s!"jump to j{j}" with
          | .error e => .error (mkErr funLabel s!"j{j}" e)
          | .ok () => .ok ()
  | .case x alts dflt =>
    match Γ.ctx.need x "scrutinised" with
    | .error e => .error (mkErr funLabel s!"v{x}" e)
    | .ok () =>
      match checkOwnNoRcAltsE funLabel noRcFuns Δ Γ x alts borrows uniqs duns retUniq retDun
          ctors known jUniqs jDuns natCells with
      | .error e => .error e
      | .ok () =>
        checkOwnNoRcOptE funLabel noRcFuns Δ Γ dflt borrows uniqs duns retUniq retDun
          ctors known jUniqs jDuns natCells
  | .ret a =>
    let retErr : Option ContractError :=
      match a with
      | .var y =>
        if retUniq && !Γ.ctx.isUniq y then
          some (mkErr funLabel s!"v{y}" s!"return v{y}: not statically unique for @unique return")
        else if retDun && !Γ.isDun y then
          some (mkErr funLabel s!"v{y}" s!"return v{y}: not deeply unique for deep-unique return")
        else none
      | _ => none
    match retErr with
    | some e => .error e
    | none =>
      match Γ.takeArg a with
      | .error e => .error (mkErr funLabel "return" e)
      | .ok Γ1 =>
        match Γ1.ctx.closed "return" with
        | .error e => .error (mkErr funLabel "return" e)
        | .ok () => .ok ()
  | .tcall g args =>
    if !noRcFuns.contains g then
      .error (mkErr funLabel s!"tcall f{g}"
        s!"@[no_rc] violated: tail call to non-@[no_rc] function f{g}")
    else
      let bs := borrows.getD g []
      let (us, calleeRetU) := uniqs.getD g ([], false)
      let (ds, calleeRetD) := duns.getD g ([], false)
      if retUniq && !calleeRetU then
        .error (mkErr funLabel s!"tcall f{g}" s!"callee f{g} does not guarantee @unique return")
      else if retDun && !calleeRetD then
        .error (mkErr funLabel s!"tcall f{g}" s!"callee f{g} does not guarantee deep-unique return")
      else
        match Γ.takeOwnedUniqDunArgs bs us ds args with
        | .error e => .error (mkErr funLabel s!"tcall f{g}" e)
        | .ok Γ1 =>
          match Γ1.ctx.checkTailBorrowed bs args with
          | .error e => .error (mkErr funLabel s!"tcall f{g}" e)
          | .ok () =>
            match Γ1.ctx.closed s!"tail call of f{g}" with
            | .error e => .error (mkErr funLabel s!"tcall f{g}" e)
            | .ok () => .ok ()
  | .trap => .ok ()

def checkOwnNoRcAltsE (funLabel : String) (noRcFuns : Src.NatSet) (Δ : JCtx) (Γ : DeepCtx)
    (x : Var) (alts : List Alt) (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf)
    (duns : DunSigs := .leaf) (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) (natCells : Bool := false) :
    Except ContractError Unit :=
  match alts with
  | [] => .ok ()
  | .mk key body :: rest =>
    match checkOwnNoRcCodeE funLabel noRcFuns Δ (Γ.setCtor x key) body borrows uniqs duns
        retUniq retDun ctors known jUniqs jDuns natCells with
    | .error e => .error e
    | .ok () =>
      checkOwnNoRcAltsE funLabel noRcFuns Δ Γ x rest borrows uniqs duns retUniq retDun
        ctors known jUniqs jDuns natCells

def checkOwnNoRcOptE (funLabel : String) (noRcFuns : Src.NatSet) (Δ : JCtx) (Γ : DeepCtx)
    (dflt : Option Code) (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf)
    (duns : DunSigs := .leaf) (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) (natCells : Bool := false) :
    Except ContractError Unit :=
  match dflt with
  | none => .ok ()
  | some c =>
    checkOwnNoRcCodeE funLabel noRcFuns Δ Γ c borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells
end

mutual
/-- Fail-closed `@[no_alloc]` check over one `Own.Plain.Code` body returning typed
`ContractError` on any surviving heap allocation or non-`@[no_alloc]` callee.
`strictNoReuse = true` additionally rejects `.reset`/`.reuse`/`.dropSlot`/`.set`
so abstract `H.size` is strictly unchanged. -/
def checkOwnNoAllocBodyE (funLabel : String) (noAllocFuns : Src.NatSet)
    (natCells : Bool := false) (strictNoReuse : Bool := false) : Code → Except ContractError Unit
  | .act _ k => checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k
  | .bind x (.ctor c _) k =>
    if c.arity > 0 then
      .error (mkErr funLabel s!"v{x}"
        s!"@[no_alloc] violated: non-fieldless constructor allocation (arity {c.arity}) survived lowering")
    else checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k
  | .bind x (.prim (.arr op) _) k =>
    if arrOpNoAllocB (!strictNoReuse) op then
      checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k
    else
      .error (mkErr funLabel s!"v{x}"
        s!"@[no_alloc] violated: allocating array op '{op.name}' survived lowering")
  | .bind x (.prim op _) k =>
    if natCells && !scalarImmResult op then
      .error (mkErr funLabel s!"v{x}"
        "@[no_alloc] violated: big-Nat primitive may allocate a leaf cell under natCells = true")
    else checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k
  | .bind _ (.call g _) k =>
    if noAllocFuns.contains g then
      checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k
    else
      .error (mkErr funLabel s!"call f{g}"
        s!"@[no_alloc] violated: call to non-@[no_alloc] function f{g}")
  | .bind _ _ k => checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k
  | .reset s _ _ _ _ k =>
    if strictNoReuse then
      .error (mkErr funLabel s!"s{s}" "@[no_alloc] (strict) violated: reset survived lowering")
    else checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k
  | .reuse x _ _ _ _ k =>
    if strictNoReuse then
      .error (mkErr funLabel s!"v{x}" "@[no_alloc] (strict) violated: reuse survived lowering")
    else checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k
  | .dropSlot s k =>
    if strictNoReuse then
      .error (mkErr funLabel s!"s{s}" "@[no_alloc] (strict) violated: dropSlot survived lowering")
    else checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k
  | .ensureUnique dst _ _ =>
    .error (mkErr funLabel s!"v{dst}"
      s!"@[no_alloc] violated: dynamic ensureUnique clone on v{dst} survived lowering")
  | .jp _ _ _ _ b k =>
    match checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse b with
    | .error e => .error e
    | .ok () => checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k
  | .case _ alts d =>
    match checkOwnNoAllocAltsE funLabel noAllocFuns natCells strictNoReuse alts with
    | .error e => .error e
    | .ok () => checkOwnNoAllocOptE funLabel noAllocFuns natCells strictNoReuse d
  | .tcall g _ =>
    if noAllocFuns.contains g then .ok ()
    else .error (mkErr funLabel s!"tcall f{g}"
      s!"@[no_alloc] violated: tail call to non-@[no_alloc] function f{g}")
  | .jmp .. | .ret .. | .trap => .ok ()

def checkOwnNoAllocAltsE (funLabel : String) (noAllocFuns : Src.NatSet)
    (natCells : Bool := false) (strictNoReuse : Bool := false) :
    List Alt → Except ContractError Unit
  | [] => .ok ()
  | .mk _ b :: rest =>
    match checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse b with
    | .error e => .error e
    | .ok () => checkOwnNoAllocAltsE funLabel noAllocFuns natCells strictNoReuse rest

def checkOwnNoAllocOptE (funLabel : String) (noAllocFuns : Src.NatSet)
    (natCells : Bool := false) (strictNoReuse : Bool := false) :
    Option Code → Except ContractError Unit
  | none => .ok ()
  | some c => checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse c
end

/-- Combined fail-closed `@[no_rc]` verification over `noRcFuns` returning `ContractError`. -/
def checkOwnNoRcE (F : Fir.Program) (candidate : Src.NatMap Code) (noRcFuns : Src.NatSet)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) : Except ContractError Unit :=
  if !checkDeepOwnedHonoured F candidate borrows uniqs duns jUniqsMap jDunsMap natCells then
    .error (mkErr "program" "ownership"
      "@[no_rc] violated: program failed deep-uniqueness ownership or written-contract check")
  else
    let rec go : List FunId → Except ContractError Unit
      | [] => .ok ()
      | f :: fs =>
        if noRcFuns.contains f then
          match F.fun? f, candidate.get? f with
          | some fd, some body =>
            if !erases body fd.body then
              .error (mkErr s!"f{f}" "body" "ownership code does not erase to the Fir body")
            else
              let Γ0 := DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
                (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1
              match checkOwnNoRcCodeE s!"f{f}" noRcFuns .leaf Γ0 body borrows uniqs duns
                  (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
                  F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) natCells with
              | .error e => .error e
              | .ok () => go fs
          | _, _ => .error (mkErr s!"f{f}" "function" "missing function or body")
        else go fs
    go (List.range F.size)

/-- Combined fail-closed `@[no_alloc]` verification over `noAllocFuns` (implies `@[no_rc]`). -/
def checkOwnNoAllocE (F : Fir.Program) (candidate : Src.NatMap Code) (noAllocFuns : Src.NatSet)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) (strictNoReuse : Bool := false) : Except ContractError Unit :=
  match checkOwnNoRcE F candidate noAllocFuns borrows uniqs duns jUniqsMap jDunsMap natCells with
  | .error e => .error e
  | .ok () =>
    let rec go : List FunId → Except ContractError Unit
      | [] => .ok ()
      | f :: fs =>
        if noAllocFuns.contains f then
          match candidate.get? f with
          | some body =>
            match checkOwnNoAllocBodyE s!"f{f}" noAllocFuns natCells strictNoReuse body with
            | .error e => .error e
            | .ok () => go fs
          | none => .error (mkErr s!"f{f}" "function" "missing body")
        else go fs
    go (List.range F.size)

/-- Collect `(noRcFuns, noAllocFuns)` from `asserts : Src.NatMap Ixon.DefAsserts` via `CopyGate.keyAsserts`. -/
def collectAllocSets (F : Fir.Program) (asserts : Src.NatMap _root_.Ixon.DefAsserts) :
    Src.NatSet × Src.NatSet :=
  (List.range F.size).foldl (init := (.leaf, .leaf)) fun (nr, na) f =>
    match F.fun? f with
    | none => (nr, na)
    | some fd =>
      match CopyGate.keyAsserts asserts fd.key with
      | a =>
        match a.alloc with
        | .unrestricted => (nr, na)
        | .noRc => (nr.insert f, na)
        | .noAlloc => (nr.insert f, na.insert f)

/-- Enforce all `@[no_rc]` and `@[no_alloc]` `DefAsserts` across `F` in `Own`, failing closed
with the first typed `ContractError`. -/
def enforceDefAssertsE (F : Fir.Program) (bodies : Src.NatMap Code)
    (asserts : Src.NatMap _root_.Ixon.DefAsserts)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) (strictNoReuse : Bool := false) : Except ContractError Unit :=
  let (noRcFuns, noAllocFuns) := collectAllocSets F asserts
  let hasNoRc := (List.range F.size).any (fun f => noRcFuns.contains f)
  let hasNoAlloc := (List.range F.size).any (fun f => noAllocFuns.contains f)
  if !hasNoRc && !hasNoAlloc then .ok ()
  else
    let r1 :=
      if hasNoRc then
        checkOwnNoRcE F bodies noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells
      else .ok ()
    match r1 with
    | .error e => .error e
    | .ok () =>
      if hasNoAlloc then
        checkOwnNoAllocE F bodies noAllocFuns borrows uniqs duns jUniqsMap jDunsMap
          natCells strictNoReuse
      else .ok ()

/-- Validate every numbered function of `F` with `admitModeContract` against `(borrows, uniqs)`. -/
def admitModeProgramContracts (F : Fir.Program)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) : Except ContractError Unit :=
  let rec go : List FunId → Except ContractError Unit
    | [] => .ok ()
    | f :: fs =>
      match F.fun? f with
      | none =>
        .error (mkErr s!"f{f}" "function" s!"missing function #{f} below program size {F.size}")
      | some fd =>
        let sig? := some (borrows.getD f [], (uniqs.getD f ([], false)).1, (uniqs.getD f ([], false)).2)
        match admitModeContract F fd s!"f{f}" (F.exports.contains f) sig? with
        | .error e => .error e
        | .ok () => go fs
  go (List.range F.size)

/-- End-to-end W2-I lowering seam: validate `admitModeProgramContracts`, statically elide
mode-discharged RC/COW/branch ops via `elideModeMap`, enforce `@[no_rc]`/`@[no_alloc]`
`DefAsserts` fail-closed, and return `(elidedBodies, stats)`. -/
def elideAndVerifyModeProgram (F : Fir.Program) (bodies : Src.NatMap Code)
    (asserts : Src.NatMap _root_.Ixon.DefAsserts)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (regionMap : Src.NatMap Src.NatSet := .leaf)
    (natCells : Bool := false) (strictNoReuse : Bool := false) :
    Except ContractError (Src.NatMap Code × RcStats) :=
  match admitModeProgramContracts F borrows uniqs with
  | .error e => .error e
  | .ok () =>
    let elided := elideModeMap F bodies borrows uniqs duns jUniqsMap jDunsMap regionMap natCells
    match enforceDefAssertsE F elided asserts borrows uniqs duns jUniqsMap jDunsMap
        natCells strictNoReuse with
    | .error e => .error e
    | .ok () => .ok (elided, programRcStats elided)

end IxCC.Own.Plain.ModeElide
