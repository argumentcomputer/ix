import IxCC.Cfg.Rc.Proof.Deep.Auto
import IxCC.Cfg.Rc.Proof.Native.CodeRecursion
import IxCC.Cfg.Rc.Proof.Native.ReturnActivation
import IxCC.Cfg.Rc.Proof.Native.TrapCursor
import IxCC.Own.Plain.Proof.Owned.DeepSimulation
import IxCC.Fir.Proof.Unfold

/-! # Deep-Uniqueness Physical Activation, Outcome & Terminal Steps (O2 Live Wiring)

Mirrors `Native/Activation.lean`, `Native/Outcome.lean`, `Native/CodeContract.lean`,
`Native/ReturnActivation.lean`, and `Native/SimpleOutcomes.lean` for `DeepOwnedState` +
`checkDeepCode` on `nc = false` (array-free programs). `DeepReturned.toReturned` and
`DeepResultAt.toResultAt` project top-level results directly to the unchanged `Returned` /
`ResultAt` types used by `ResultEval` and `UnifiedSound`. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

open IxCC.Rt.Rc
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Rt.Rc.Procs IxCC.Own.Rc
open IxCC.Own.Plain (DeepCtx JCtx checkDeepCode)

/-- Two root lists balanced against the exact same heap and external counts have identical
location multiplicities (`SameRefs`). -/
theorem balance_sameRefs {H : Own.Heap} {external : Nat → Nat} {a b : List Own.RVal}
    (ha : Balance H external a) (hb : Balance H external b) :
    Own.Plain.SameRefs a b := fun l => by
  have h1 := ha l
  have h2 := hb l
  omega

/-- Static admission contract for the deep-uniqueness physical simulation (`nc = false`). -/
structure DeepCodeAdmission (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (config : Rt.Config) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (duns : Own.Plain.DunSigs := .leaf)
    (jUniqsMap : Src.NatMap Own.Plain.JUniq := .leaf)
    (jDunsMap : Src.NatMap Own.Plain.JDun := .leaf) : Prop where
  gate : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true
  consuming : consumeAll P = .ok pairs
  lowering : Rt.Lower.functions (tablesOf P pairs) (consumed P pairs) (rootsOf config P)
    (List.range P.base.size) = .ok functions
  switches : Rt.checkSwitches P.base = .ok ()
  rawOk : Raw.rawOk P.raw (consumed P pairs) = true

theorem DeepCodeAdmission.of_publicAuto {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered) :
    ∃ main pairs functions,
      DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns jUniqsMap jDunsMap ∧
      P.base.exports.head? = some main := by
  obtain ⟨original, native, _, _⟩ := Public.Spec.lowerAuto_parts accepted
  obtain ⟨main, pairs, functions, _, switches, entry, _, consuming, rawOk, lowering, _⟩ :=
    lowerAuto_parts native
  exact ⟨main, pairs, functions, ⟨checked, consuming, lowering, switches, rawOk⟩, entry⟩

/-- Combined source/native activation invariant for `DeepOwnedState` + `checkDeepCode`. -/
structure DeepActivation (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (live : List Fir.Var) (Γ : DeepCtx) (Δ : JCtx) (sourceEnv : Fir.Env) (ownedEnv : Own.Env)
    (roots : List Own.RVal) (lex : Own.Plain.Joins) (sourceJoins : List Fir.JEntry)
    (ownedJoins : List Own.Plain.JEntry) (code : Own.Plain.Code) (bound : Nat)
    (function : Cfg.Fun) (source : Cfg.Frame) (target : Lir.Frame)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (duns : Own.Plain.DunSigs := .leaf)
    (retUniq retDun : Bool := false)
    (iso : Nat → Prop := fun _ => False)
    (rslots : Src.NatMap Own.RVal := .leaf)
    (slotVals : List Own.RVal := [])
    (jUniqs : Own.Plain.JUniq := .leaf)
    (jDuns : Own.Plain.JDun := .leaf)
    (strictCtor0 : Bool := true) : Prop where
  owned : Own.Plain.DeepOwnedState (Own.Plain.signatures F) H external live Γ sourceEnv ownedEnv
    roots lex Δ sourceJoins ownedJoins borrows uniqs duns retUniq retDun F.ctors F.known iso
    rslots slotVals jUniqs jDuns strictCtor0
  typed : checkDeepCode Δ Γ code borrows uniqs duns retUniq retDun F.ctors F.known
    jUniqs jDuns strictCtor0 false = .ok ()
  layout : At F P source ownedEnv ownedJoins code rslots
  frame : FrameState P pairs lp addresses H.size bound function source target
  scope : Own.Plain.scopeOk (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
    (Own.Plain.eraseCode code) = true
  running : target.dsts = []
  fused : ∀ block, function.blocks[source.blk]? = some block →
    Rt.Proof.FusedDone (tablesOf P pairs) function block source

theorem DeepActivation.lexical {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {live : List Fir.Var} {Γ : DeepCtx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun}
    {strictCtor0 : Bool}
    (before : DeepActivation F P pairs lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins code bound function source target borrows uniqs duns retUniq retDun
      iso rslots slotVals jUniqs jDuns strictCtor0) :
    EnvSub ownedEnv source.env ∧
    FusedWords addresses (Omit (tablesOf P pairs) source.fn function) bound ownedEnv target.env ∧
    Own.Plain.EnvBounded H.size ownedEnv ∧
    FusedCtorOk (tablesOf P pairs) (Rt.Proof.Fused (tablesOf P pairs) function) ownedEnv ∧
    RawWords ((tablesOf P pairs).rawVar source.fn) ownedEnv target.env := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  exact ⟨sub, before.frame.lexical sub⟩

/-- Physical return witness carrying `IsoPreserved`, `IsoClosed`, and `DeepUniqVal` return
guarantees alongside the full `Returned` physical heap witness. -/
structure DeepReturned (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes : Nat) (logical : Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq retDun : Bool := false)
    (iso : Nat → Prop := fun _ => False) (strictCtor0 : Bool := true) where
  heap : Own.Heap
  addresses : AddressMap
  memory : X86.Memory
  bump : Lir.Word
  slots : List Slot
  lists : Nat → List Lir.Word
  frame : Lir.Frame
  value : Own.RVal
  word : Lir.Word
  den : Own.Proof.Den heap value logical
  balance : Balance heap external [value]
  state : HeapState P pairs heap addresses memory external [value]
    context base bump limit regionBytes slots lists
  terminator : Rt.Proof.RetAt lp frame word
  represented : valueWord addresses value = some word
  bounded : Own.Plain.Bounded heap.size value
  compatible : ValueCtorOk (tablesOf P pairs) value
  preserved : Own.Plain.ExternalPreserved origin heap external
  reachable : Own.Plain.ReachablePreserved origin heap external
  history : HeapHistory origin.size originAddresses heap.size addresses
  isoPreserved : Own.Plain.IsoPreserved origin heap iso
  isoClosed : Own.Plain.IsoClosed heap iso
  retNoIso : ∀ k, iso k → value ≠ .loc k
  uniqRet : retUniq = true → Own.Plain.UniqVal ctors heap external [value] value strictCtor0
  dunRet : retDun = true → Own.Plain.DeepUniqVal ctors heap external [value] value strictCtor0

section DeepReturnedHelpers
variable {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
  {H₀ H₁ : Own.Heap} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
  {context base limit : Lir.Word} {regionBytes : Nat}
  {ctors ctors' : List Lam.CtorInfo} {retUniq retUniq' retDun retDun' : Bool}
  {iso iso' : Nat → Prop} {strictCtor0 strictCtor0' : Bool}

def DeepReturned.preheap {logical : Fir.Val}
    (after : DeepReturned P pairs lp H₁ addresses₁ external context base limit regionBytes logical
      ctors retUniq retDun iso strictCtor0)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hiso : Own.Plain.IsoPreserved H₀ H₁ iso)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁) :
    DeepReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq retDun iso strictCtor0 := {
  heap := after.heap
  addresses := after.addresses
  memory := after.memory
  bump := after.bump
  slots := after.slots
  lists := after.lists
  frame := after.frame
  value := after.value
  word := after.word
  den := after.den
  balance := after.balance
  state := after.state
  terminator := after.terminator
  represented := after.represented
  bounded := after.bounded
  compatible := after.compatible
  preserved := (reachable.trans after.reachable).externalPreserved
  reachable := reachable.trans after.reachable
  history := history.trans after.history
  isoPreserved := hiso.trans after.isoPreserved
  isoClosed := after.isoClosed
  retNoIso := after.retNoIso
  uniqRet := after.uniqRet
  dunRet := after.dunRet }

def DeepReturned.weaken {logical : Fir.Val}
    (after : DeepReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq retDun iso strictCtor0)
    (hretU : retUniq' = true → retUniq = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hretD : retDun' = true → retDun = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hiso : ∀ l, iso' l → iso l)
    (hclosed' : Own.Plain.IsoClosed after.heap iso') :
    DeepReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors' retUniq' retDun' iso' strictCtor0' := {
  heap := after.heap
  addresses := after.addresses
  memory := after.memory
  bump := after.bump
  slots := after.slots
  lists := after.lists
  frame := after.frame
  value := after.value
  word := after.word
  den := after.den
  balance := after.balance
  state := after.state
  terminator := after.terminator
  represented := after.represented
  bounded := after.bounded
  compatible := after.compatible
  preserved := after.preserved
  reachable := after.reachable
  history := after.history
  isoPreserved := after.isoPreserved.mono hiso
  isoClosed := hclosed'
  retNoIso := fun k hk => after.retNoIso k (hiso k hk)
  uniqRet := fun hr => by
    obtain ⟨hr1, hc, hs⟩ := hretU hr; subst hc; subst hs; exact after.uniqRet hr1
  dunRet := fun hr => by
    obtain ⟨hr1, hc, hs⟩ := hretD hr; subst hc; subst hs; exact after.dunRet hr1 }

/-- Project a top-level `DeepReturned` (`iso = False`, `retUniq = false`, `retDun = false`)
to the standard `Returned` witness used by `ResultEval` and `UnifiedSound`. -/
def DeepReturned.toReturned {logical : Fir.Val}
    (after : DeepReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors false false (fun _ => False) strictCtor0) :
    Returned P pairs lp H₀ addresses₀ external context base limit regionBytes logical := {
  heap := after.heap
  addresses := after.addresses
  memory := after.memory
  bump := after.bump
  slots := after.slots
  lists := after.lists
  frame := after.frame
  value := after.value
  word := after.word
  den := after.den
  balance := after.balance
  state := after.state
  terminator := after.terminator
  represented := after.represented
  bounded := after.bounded
  compatible := after.compatible
  preserved := after.preserved
  reachable := after.reachable
  history := after.history
  privPreserved := fun _ h => False.elim h
  retNoPriv := fun _ h => False.elim h
  uniqRet := fun h => by cases h }

def DeepResultAt (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes clock : Nat)
    (initial : Lir.State) (callers : List Lir.Frame) (result : Sem.Result Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq retDun : Bool := false)
    (iso : Nat → Prop := fun _ => False) (strictCtor0 : Bool := true) : Prop :=
  match result with
  | .ok logical =>
      (∃ after : DeepReturned P pairs lp origin originAddresses external context base limit
          regionBytes logical ctors retUniq retDun iso strictCtor0,
        ∃ cost, Sem.Star (Lir.semStep lp) initial cost
          {mem := after.memory, ctx := context, stack := after.frame :: callers}) ∨
      Sem.Fails (Lir.semStep lp) initial
  | .trap =>
      (∃ cost final, Sem.Star (Lir.semStep lp) initial cost final ∧ Lir.step lp final = .trap) ∨
      Sem.Fails (Lir.semStep lp) initial
  | .timeout => Sem.Forward.TimeoutOrFail (Lir.semStep lp) initial clock
  | .resource _ => Sem.Fails (Lir.semStep lp) initial
  | .stuck => True

theorem DeepResultAt.of_fails {clock : Nat} {initial : Lir.State} {callers : List Lir.Frame}
    {result : Sem.Result Fir.Val} (failed : Sem.Fails (Lir.semStep lp) initial) :
    DeepResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors retUniq retDun iso strictCtor0 := by
  cases result with
  | ok _ | trap => exact .inr failed
  | timeout => exact Sem.Forward.TimeoutOrFail.of_fails failed clock
  | resource _ => exact failed
  | stuck => trivial

theorem DeepResultAt.weaken {clock : Nat} {initial : Lir.State} {callers : List Lir.Frame}
    {result : Sem.Result Fir.Val}
    (hretU : retUniq' = true → retUniq = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hretD : retDun' = true → retDun = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hiso : ∀ l, iso' l → iso l)
    (hiso_eq : iso' = iso)
    (execution : DeepResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock
      initial callers result ctors retUniq retDun iso strictCtor0) :
    DeepResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors' retUniq' retDun' iso' strictCtor0' := by
  subst hiso_eq
  cases result with
  | ok logical =>
    rcases execution with ⟨after, cost, trace⟩ | failed
    · exact .inl ⟨after.weaken hretU hretD hiso after.isoClosed, cost, trace⟩
    · exact .inr failed
  | trap | timeout | resource _ | stuck => exact execution

theorem DeepResultAt.prefix {clock₀ clock₁ cost : Nat} {initial middle : Lir.State}
    {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hiso : Own.Plain.IsoPreserved H₀ H₁ iso)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (clockBound : clock₀ ≤ clock₁ + cost)
    (execution : DeepResultAt P pairs lp H₁ addresses₁ external context base limit regionBytes
      clock₁ middle callers result ctors retUniq retDun iso strictCtor0) :
    DeepResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock₀ initial
      callers result ctors retUniq retDun iso strictCtor0 := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, more, rest⟩ | failed
    · exact .inl ⟨after.preheap reachable hiso history, cost + more, trace.trans rest⟩
    · exact .inr (fails_prefix trace failed)
  | trap =>
    rcases execution with ⟨more, final, rest, trapped⟩ | failed
    · exact .inl ⟨cost + more, final, trace.trans rest, trapped⟩
    · exact .inr (fails_prefix trace failed)
  | timeout =>
    exact Sem.Forward.TimeoutOrFail.star trace fun enough => execution.down (by omega)
  | resource _ => exact fails_prefix trace execution
  | stuck => trivial

theorem DeepResultAt.charge {clock cost : Nat} {initial middle : Lir.State}
    {callers : List Lir.Frame} {body : Nat → Sem.Result Fir.Val}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle) (charged : 1 ≤ cost)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hiso : Own.Plain.IsoPreserved H₀ H₁ iso)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (next : ∀ smaller, clock = smaller + 1 →
      DeepResultAt P pairs lp H₁ addresses₁ external context base limit regionBytes smaller middle
        callers (body smaller) ctors retUniq retDun iso strictCtor0) :
    DeepResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers (Sem.later clock body) ctors retUniq retDun iso strictCtor0 := by
  cases clock with
  | zero => exact .inl (Sem.Reaches.timeout_of_star trace (by omega))
  | succ smaller =>
    exact DeepResultAt.prefix trace reachable hiso history (by omega) (next smaller rfl)

/-- Project top-level `DeepResultAt` (`iso = False`, `retUniq = false`, `retDun = false`)
to standard `ResultAt`. -/
theorem DeepResultAt.toResultAt {clock : Nat} {initial : Lir.State} {callers : List Lir.Frame}
    {result : Sem.Result Fir.Val}
    (h : DeepResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock
      initial callers result ctors false false (fun _ => False) strictCtor0) :
    ResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock
      initial callers result := by
  cases result with
  | ok logical =>
    rcases h with ⟨after, cost, trace⟩ | failed
    · exact .inl ⟨after.toReturned, cost, trace⟩
    · exact .inr failed
  | trap | timeout | resource _ | stuck => exact h

end DeepReturnedHelpers

/-- Recursive deep-uniqueness physical code claim at one source clock and join stack. -/
def DeepPhysicalCode (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat) (sourceJoins : List Fir.JEntry)
    (code : Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (duns : Own.Plain.DunSigs := .leaf) : Prop :=
  ∀ (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq retDun : Bool) (iso : Nat → Prop)
    (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (jUniqs : Own.Plain.JUniq) (jDuns : Own.Plain.JDun)
    (live : List Fir.Var) (Γ : DeepCtx) (Δ : JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    DeepActivation F P pairs (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
      H addresses external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins
      code (funcFirst bodies source.fn sourceFunction) function source target
      borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
      (!Own.Plain.mapHasEnsureUnique bodies) →
    HeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    DeepResultAt P pairs (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
      H addresses external context base limit regionBytes clock
      {mem := memory, ctx := context, stack := target :: callers} callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)

/-- Recursive deep-uniqueness physical simulation at one source clock, over all join stacks and code. -/
def DeepPhysicalAtClock (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (duns : Own.Plain.DunSigs := .leaf) : Prop :=
  ∀ (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code),
    DeepPhysicalCode F P config pairs main clock sourceJoins code borrows bodies uniqs duns

theorem DeepActivation.declare {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {live : List Fir.Var} {Γ : DeepCtx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {j : Fir.JoinId} {params captured : List Fir.Var}
    {rec : Bool} {body cont : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun}
    {strictCtor0 : Bool}
    (before : DeepActivation F P pairs lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins (.jp j params captured rec body cont) bound function source target
      borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns strictCtor0) :
    DeepActivation F P pairs lp H addresses external live Γ (Δ.insert j captured) sourceEnv
      ownedEnv roots ((j, live) :: lex)
      ({id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
        isRec := rec} :: sourceJoins)
      ({id := j, charged := false, env := ownedEnv, params, body, isRec := rec} :: ownedJoins)
      cont bound function source target borrows uniqs duns retUniq retDun iso rslots slotVals
      jUniqs jDuns strictCtor0 := by
  obtain ⟨hnd, hneed, htyped, hcont⟩ := Own.Plain.checkDeepCode_jp before.typed
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at scopeFacts
  obtain ⟨hnone, fresh, bodyScope, contScope⟩ := scopeFacts
  refine ⟨before.owned.declare hnd hneed htyped hnone fresh bodyScope, hcont, before.layout.join,
    before.frame, ?_, before.running, before.fused⟩
  simpa only [Own.Plain.stackArities, List.map_cons] using contScope

theorem DeepActivation.return_value
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {pairs : List (Nat × Cfg.Fun)} (consuming : consumeAll P = .ok pairs)
    (rawChecked : Raw.rawOk P.raw (consumed P pairs) = true)
    (functions : Nat → Lir.Func) (main : Nat)
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat} {roots : List Own.RVal}
    {retUniq retDun : Bool} {iso : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun}
    {strictCtor0 : Bool}
    {live : List Fir.Var} {Γ : DeepCtx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {arg : Fir.Arg} {bound : Nat} {sourceFunction : Fir.Fun} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (before : DeepActivation F P pairs (Public.Spec.sourceStage P functions main) H addresses
      external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins (.ret arg)
      bound function source target borrows uniqs duns retUniq retDun iso rslots slotVals
      jUniqs jDuns strictCtor0)
    (_sourceLookup : F.fun? source.fn = some sourceFunction)
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : HeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ value logical word,
      Own.evalArg ownedEnv arg = some value ∧ Fir.Arg.eval sourceEnv arg = some logical ∧
      Own.Proof.Den H value logical ∧ Balance H external [value] ∧
      HeapState P pairs H addresses memory external [value]
        context base bump limit regionBytes slots lists ∧
      Rt.Proof.RetAt (Public.Spec.sourceStage P functions main) target word ∧
      valueWord addresses value = some word ∧ Own.Plain.Bounded H.size value ∧
      ValueCtorOk (tablesOf P pairs) value ∧
      (∀ k, iso k → value ≠ .loc k) ∧
      (retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value strictCtor0) ∧
      (retDun = true → Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0)) ∨
    Sem.Fails (Lir.semStep (Public.Spec.sourceStage P functions main))
      {mem := memory, ctx := context, stack := target :: callers} := by
  obtain ⟨hretU, hretD, Γ', ht, hcl⟩ := Own.Plain.checkDeepCode_ret before.typed
  obtain ⟨htC, _⟩ := Own.Plain.DeepCtx.takeArg_ctx ht
  obtain ⟨value, logical, owned₁, ownValue, sourceValue, den, inv₁, refs, hwk⟩ :=
    Own.Plain.takeArg_sem before.owned.takeInv htC
  obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
  have hnil := Own.Plain.closed_nil htok₁ hcl
  subst hnil
  have ho := Own.Plain.EnvRoots.nil_inv hr₁
  subst ho
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.flat.slotRoots
  have hsnil := (hsk.same hwk.rset).closed_nil (Own.Plain.closed_rset hcl)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have balance : Balance H external [value] := refs.balance (by simpa using before.owned.flat.counts)
  have retNoIso : ∀ k, iso k → value ≠ .loc k := by
    intro k hk hEq; subst hEq
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue
    | var y =>
      have havy : Γ.ctx.avail y = true := by
        rcases Own.Plain.Ctx.take_ok htC with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
        · simp [Own.Plain.Ctx.avail_eq, hi]
        · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
      exact before.owned.isoNoVar k hk y havy ownValue
  have uniqRet : retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value strictCtor0 := by
    intro hru
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue; subst ownValue; trivial
    | var y =>
      obtain ⟨_, u', hu', hvu⟩ := before.owned.flat.uniqOk y (hretU hru y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact hvu.sameRefs (fun k => by simpa using refs k)
  have dunRet : retDun = true → Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0 := by
    intro hrd
    cases arg with
    | lit _ | erased =>
      simp only [Own.evalArg, Option.some.injEq] at ownValue; subst ownValue
      exact ⟨trivial, fun _ hr => False.elim (Own.Plain.ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
    | var y =>
      obtain ⟨u', hu', hdu⟩ := before.owned.dunOk y (hretD hrd y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact ⟨hdu.1.sameRefs (fun k => by simpa using refs k), hdu.2⟩
  have lexical := before.lexical.1
  have frameValue := Cfg.Proof.evalArg_sub lexical ownValue
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := {params, body := acc.reverse, term := .ret arg}
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramDeep_generate checked)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
    consumed_entry consuming nativeRange
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have actualEqual : actual = function :=
    Option.some.inj (consumedLookup.symm.trans before.frame.lookup)
  subst actual
  obtain ⟨consumedBody, consumedBodyEq, consumedBlock⟩ :=
    (consumeFunction_parts receipt).2.2.2.2.2 blockLookup
  have argLive : Rt.Proof.LiveArg (Rt.Proof.Fused (tablesOf P pairs) function) arg :=
    fused_term_live consumedBlock (args := [arg]) (fun x member => by
      simp only [Rt.Proof.otherUses, List.mem_append]
      exact .inr (by simpa [Cfg.Check.termVars] using Rt.Proof.argVars_of_mem member)) arg (by simp)
  have compatible := before.frame.compatible.arg argLive frameValue
  have heap' : HeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists :=
    ⟨by rw [← holdRoots_sameRefs refs]; simpa using heap.ready, heap.ordered, heap.compatible,
      heap.extent⟩
  have fits : Raw.argFits ((tablesOf P pairs).rawVar source.fn) false arg = true := by
    have flows := termOk_source consuming rawChecked nativeRange lookup blockLookup
    simp only [Raw.termOk, block] at flows
    rw [rawOk_retRaw rawChecked source.fn] at flows
    exact flows
  rcases before.frame.cursor.ret consuming nativeRange lookup before.frame.lookup blockLookup
      finished rfl before.frame.words fits rawChecked frameValue before.running memory context
      callers with returned | failure
  · obtain ⟨word, represented, ret⟩ := returned
    exact .inl ⟨value, logical, word, ownValue, sourceValue, den, balance, heap', ret, represented,
      Own.Plain.den_bounded den, compatible, retNoIso, uniqRet, dunRet⟩
  · exact .inr failure

section Terminals
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
  {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}

theorem deep_physical_return
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (arg : Fir.Arg) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.ret arg) borrows bodies uniqs duns := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  rcases before.return_value admission.gate admission.consuming admission.rawOk
      (Public.Spec.rawSource config P pairs) main sourceLookup heap callers with success | failure
  · obtain ⟨value, logical, word, _, sourceValue, den, balance, afterState, ret, represented,
      bounded, compatible, retNoIso, uniqRet, dunRet⟩ := success
    show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.ret arg))
      F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
    simp only [Fir.eval_ret, sourceValue, Sem.Result.ofOption]
    let returned : DeepReturned P pairs
        (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
        external context base limit regionBytes logical F.ctors retUniq retDun iso
        (!Own.Plain.mapHasEnsureUnique bodies) := {
      heap := H, addresses, memory, bump, slots, lists, frame := target, value, word, den, balance,
      state := afterState, terminator := ret, represented, bounded, compatible,
      preserved := fun _ _ _ h => h,
      reachable := Own.Plain.ReachablePreserved.refl H external,
      history := ⟨Nat.le_refl _, fun _ _ => rfl⟩,
      isoPreserved := Own.Plain.IsoPreserved.refl H iso,
      isoClosed := before.owned.isoClosed,
      retNoIso, uniqRet, dunRet }
    exact .inl ⟨returned, 0, .refl _⟩
  · exact DeepResultAt.of_fails failure

theorem deep_physical_trap
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap) :
    DeepPhysicalCode F P config pairs main clock sourceJoins .trap borrows bodies uniqs duns := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins .trap)
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_trap]
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := {params, body := acc.reverse, term := .trap}
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramDeep_generate admission.gate)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  exact .inl ⟨0, _, .refl _, before.frame.cursor.trap admission.consuming nativeRange lookup
    blockLookup finished rfl before.running memory context callers⟩

theorem deep_physical_declare
    {j : Fir.JoinId} {params captured : List Fir.Var} {rec : Bool}
    {body cont : Own.Plain.Code}
    (next : ∀ sourceEnv : Fir.Env,
      DeepPhysicalCode F P config pairs main clock
        ({id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
          isRec := rec} :: sourceJoins) cont borrows bodies uniqs duns) :
    DeepPhysicalCode F P config pairs main clock sourceJoins
      (.jp j params captured rec body cont) borrows bodies uniqs duns := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins
      (.jp j params rec (Own.Plain.eraseCode body) (Own.Plain.eraseCode cont)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_jp]
  exact next sourceEnv H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ
    (Δ.insert j captured) sourceEnv ownedEnv roots ((j, live) :: lex) _ sourceFunction function
    source target memory context base bump limit regionBytes slots lists callers sourceLookup
    before.declare heap

end Terminals

end IxCC.Cfg.Rc.Native.Spec
