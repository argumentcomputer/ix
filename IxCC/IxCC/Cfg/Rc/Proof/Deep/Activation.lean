import IxCC.Cfg.Rc.Proof.Deep.Auto
import IxCC.Cfg.Rc.Proof.Deep.Transport
import IxCC.Cfg.Rc.Proof.Deep.SitesStack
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

/-- Every function entry satisfies `DropDeep.DeepSitesOk` for the given `ProgramSites`. -/
def DeepSitesProgramOk (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs)
    (jUniqsMap : Src.NatMap Own.Plain.JUniq) (jDunsMap : Src.NatMap Own.Plain.JDun)
    (sites : DropDeep.ProgramSites) : Prop :=
  ∀ {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code},
    f < F.size → F.fun? f = some fd → bodies.get? f = some body →
    DropDeep.DeepSitesOk fd.vars borrows uniqs duns F.ctors F.known
      (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
      (sites.getD f {})
      (DeepCtx.entryWith (fd.params.map Prod.fst) (borrows.getD f [])
        (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) body

mutual
theorem deepSitesOk_empty (slotBase : Nat) (borrows : Own.Plain.BorrowSigs)
    (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : Own.Plain.JUniq) (jDuns : Own.Plain.JDun)
    (Γ : DeepCtx) (code : Own.Plain.Code) :
    DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns {} Γ code := by
  match code with
  | .act (.inc _ _) k => intro Γ' _; exact deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ' k
  | .act (.dec _) k =>
    refine ⟨fun h => by simp [Src.NatMap.get?] at h, fun h => by simp [Src.NatMap.get?] at h,
      fun Γ' _ => deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ' k⟩
  | .bind _ _ k => intro Γ' _; exact deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ' k
  | .reset _ _ _ _ _ k =>
    refine ⟨fun h => by simp [Src.NatMap.get?] at h,
      fun Γ' _ => deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ' k⟩
  | .reuse _ _ _ _ _ k => intro Γ' _; exact deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ' k
  | .dropSlot _ k =>
    refine ⟨fun h => by simp [Src.NatMap.get?] at h,
      fun Γ' _ => deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ' k⟩
  | .ensureUnique _ _ k => intro Γ' _; exact deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ' k
  | .jp j ps captured _ body k =>
    exact ⟨deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns
        (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body,
      deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ k⟩
  | .case x alts d =>
    exact ⟨deepSitesOkAlts_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ x alts,
      deepSitesOkOpt_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ d⟩
  | .jmp .. | .ret .. | .tcall .. | .trap => trivial

theorem deepSitesOkAlts_empty (slotBase : Nat) (borrows : Own.Plain.BorrowSigs)
    (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : Own.Plain.JUniq) (jDuns : Own.Plain.JDun)
    (Γ : DeepCtx) (x : Fir.Var) (alts : List Own.Plain.Alt) :
    DropDeep.DeepSitesOkAlts slotBase borrows uniqs duns ctors known jUniqs jDuns {} Γ x alts := by
  match alts with
  | [] => trivial
  | .mk key body :: rest =>
    exact ⟨deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns (Γ.setCtor x key) body,
      deepSitesOkAlts_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ x rest⟩

theorem deepSitesOkOpt_empty (slotBase : Nat) (borrows : Own.Plain.BorrowSigs)
    (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : Own.Plain.JUniq) (jDuns : Own.Plain.JDun)
    (Γ : DeepCtx) (d : Option Own.Plain.Code) :
    DropDeep.DeepSitesOkOpt slotBase borrows uniqs duns ctors known jUniqs jDuns {} Γ d := by
  match d with
  | none => trivial
  | some c => exact deepSitesOk_empty slotBase borrows uniqs duns ctors known jUniqs jDuns Γ c
end

theorem deepSitesProgramOk_empty (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs)
    (jUniqsMap : Src.NatMap Own.Plain.JUniq) (jDunsMap : Src.NatMap Own.Plain.JDun) :
    DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap .leaf := by
  intro f fd body _ _ _
  have hget : (Src.NatMap.leaf : DropDeep.ProgramSites).getD f {} = {} := rfl
  rw [hget]
  exact deepSitesOk_empty ..

theorem deepSitesProgramOk_collect (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs)
    (jUniqsMap : Src.NatMap Own.Plain.JUniq) (jDunsMap : Src.NatMap Own.Plain.JDun) :
    DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap
      (DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap) :=
  fun hf hfd hbody => DropDeep.collectProgram_sound F bodies borrows uniqs duns jUniqsMap jDunsMap hf hfd hbody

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
  hauto : useDeepStaticFree F bodies borrows uniqs = true →
    (duns, jUniqsMap, jDunsMap) = Own.Plain.inferDeepAuto F bodies borrows uniqs

theorem DeepCodeAdmission.of_publicAuto {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered)
    (hauto : useDeepStaticFree F bodies borrows uniqs = true →
      (duns, jUniqsMap, jDunsMap) = Own.Plain.inferDeepAuto F bodies borrows uniqs := by intro _; rfl) :
    ∃ main pairs functions,
      DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns jUniqsMap jDunsMap ∧
      P.base.exports.head? = some main := by
  obtain ⟨original, native, _, _⟩ := Public.Spec.lowerAuto_parts accepted
  obtain ⟨main, pairs, functions, _, switches, entry, _, consuming, rawOk, lowering, _⟩ :=
    lowerAuto_parts native
  exact ⟨main, pairs, functions, ⟨checked, consuming, lowering, switches, rawOk, hauto⟩, entry⟩

/-- `At` with an explicit `slotBase` parameter so static-free site lookups (`slotBase + s`) match
`DropDeep.DeepSitesOk slotBase ...` directly without existential unpacking. -/
def AtSlot (slotBase : Nat) (F : Fir.Program) (P : Program) (fr : Cfg.Frame) (ρ : Own.Env)
    (saved : List Own.Plain.JEntry) (code : Own.Plain.Code)
    (slots : Src.NatMap Own.RVal := .leaf) : Prop :=
  ∃ (fd : Cfg.Fun) (scope : Cfg.Lower.JScope) (params : List (Fir.Var × Own.PSig))
    (acc : List Cfg.Instr) (next first lo : Nat),
    P.base.fun? fr.fn = some fd ∧ fr.fn < F.size ∧
    Cfg.Proof.Impl fd.block? fr.fn scope fr.blk params acc next
      (skeleton P.base.size first code F.ctors slotBase) ∧
    fr.rest = Cfg.Proof.spine (skeleton P.base.size first code F.ctors slotBase) ∧
    EnvSub ρ fr.env ∧ Cfg.Proof.Below lo ρ ∧ lo ≤ slotBase ∧
    SlotSub slotBase slots fr.env ∧
    names lo code = true ∧ varsBelow slotBase code = true ∧ reuseCtorsOk F.ctors code = true ∧
    Joins P.base.size F.ctors slotBase fd.block? fr.fn fr.env lo scope saved

theorem AtSlot.toAt {slotBase : Nat} {F : Fir.Program} {P : Program} {fr : Cfg.Frame} {ρ : Own.Env}
    {saved : List Own.Plain.JEntry} {code : Own.Plain.Code} {slots : Src.NatMap Own.RVal}
    (h : AtSlot slotBase F P fr ρ saved code slots) : At F P fr ρ saved code slots := by
  obtain ⟨fd, scope, params, acc, next, first, lo, hrest⟩ := h
  exact ⟨fd, scope, params, acc, next, first, lo, slotBase, hrest⟩

theorem AtSlot.extend {slotBase : Nat} {F : Fir.Program} {P : Program} {fr : Cfg.Frame}
    {ρ target : Own.Env} {saved : List Own.Plain.JEntry} {code : Own.Plain.Code}
    {slots : Src.NatMap Own.RVal}
    (h : AtSlot slotBase F P fr ρ saved code slots) (sub : EnvSub fr.env target) :
    AtSlot slotBase F P { fr with env := target } ρ saved code slots := by
  obtain ⟨fd, scope, params, acc, next, first, lo, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := h
  exact ⟨fd, scope, params, acc, next, first, lo, lookup, range, layout, cursor,
    env.trans sub, below, loSlot, fun s v hs => sub _ _ (slotSub s v hs),
    scopedNames, vb, rc, joins.extend sub⟩

theorem AtSlot.bind_continuation {slotBase : Nat} {F : Fir.Program} {P : Program} {fr : Cfg.Frame}
    {ρ : Own.Env} {saved : List Own.Plain.JEntry} {x : Fir.Var} {rhs : Fir.Rhs}
    {k : Own.Plain.Code} {slots : Src.NatMap Own.RVal}
    (stateRel : AtSlot slotBase F P fr ρ saved (.bind x rhs k) slots) :
    ∃ rest, fr.rest = .bind x (Own.immRhs rhs) :: rest ∧
      ∀ v, AtSlot slotBase F P { fr with rest, env := fr.env.insert x v } (ρ.insert x v) saved k slots := by
  obtain ⟨fd, scope, params, acc, next, first, lo, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [names, Bool.and_eq_true, decide_eq_true_eq] at scopedNames
  simp only [varsBelow, Bool.and_eq_true, decide_eq_true_eq] at vb
  change reuseCtorsOk F.ctors k = true at rc
  change Cfg.Proof.Impl fd.block? fr.fn scope fr.blk params (.bind x (Own.immRhs rhs) :: acc) next
    (skeleton P.base.size first k F.ctors slotBase) at layout
  change fr.rest = .bind x (Own.immRhs rhs) :: Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase) at cursor
  refine ⟨_, cursor, fun v => ?_⟩
  refine ⟨fd, scope, params, .bind x (Own.immRhs rhs) :: acc, next, first, x + 1,
    lookup, range, layout, rfl, Cfg.Proof.Sub.insert env x v, ?_, vb.1,
    slotSub.insert_var vb.1 v, scopedNames.2, vb.2, rc, ?_⟩
  · intro y value hy
    by_cases eq : y = x
    · subst y; exact Nat.lt_succ_self x
    · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
      exact Nat.lt_of_lt_of_le (below y value hy) (by omega)
  · apply (joins.agree ?_).mono (show lo ≤ x + 1 by omega)
    intro y hy
    exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ x)

theorem AtSlot.join {slotBase : Nat} {F : Fir.Program} {P : Program} {fr : Cfg.Frame} {ρ : Own.Env}
    {saved : List Own.Plain.JEntry} {j : Fir.JoinId} {ps captured : List Fir.Var}
    {rec : Bool} {body k : Own.Plain.Code} {slots : Src.NatMap Own.RVal}
    (stateRel : AtSlot slotBase F P fr ρ saved (.jp j ps captured rec body k) slots) :
    AtSlot slotBase F P fr ρ
      ({ id := j, charged := false, env := ρ, params := ps, body, isRec := rec } :: saved) k slots := by
  obtain ⟨fd, scope, params, acc, next, first, lo, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [skeleton, Cfg.Proof.Impl] at layout
  simp only [skeleton, Cfg.Proof.spine] at cursor
  simp only [names, Bool.and_eq_true] at scopedNames
  simp only [varsBelow, Bool.and_eq_true] at vb
  simp only [reuseCtorsOk, Bool.and_eq_true] at rc
  refine ⟨fd, _, params, acc, next, first, lo, lookup, range, layout.1, cursor,
    env, below, loSlot, slotSub, scopedNames.2, vb.2, rc.2, ?_⟩
  apply Joins.cons
    (e := { id := j, charged := false, env := ρ, params := ps, body, isRec := rec })
    (bj := next + Cfg.Lower.count (skeleton P.base.size first k F.ctors slotBase))
    (first := first + actionCount k) (loBody := paramBound lo ps)
    (ps := ps.map (·, Own.PSig.plain .tobj)) joins (Nat.le_refl lo)
  · simp [Function.comp_def]
  · intro h; cases h
  · exact layout.2
  · exact env
  · exact below
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact of_decide_eq_true ((List.all_eq_true.mp scopedNames.1.1) x hx)
  · exact paramBound_base lo ps
  · exact paramBound_le loSlot (fun x hx => of_decide_eq_true ((List.all_eq_true.mp vb.1.1) x hx))
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact paramBound_mem lo hx
  · exact scopedNames.1.2
  · exact vb.1.2
  · exact rc.1

theorem checked_entry_at_deep_slot {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} (range : f < F.size) {source : Fir.Fun} {body : Own.Plain.Code}
    (sourceLookup : F.fun? f = some source) (bodyLookup : bodies.get? f = some body)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? f = some fd)
    (blockLookup : fd.blocks[0]? = some block)
    (values : List Own.RVal) :
    AtSlot source.vars F P
      { fn := f, blk := 0, rest := block.body, env := Own.bindAll .leaf (source.params.map Prod.fst) values }
      (Own.bindAll .leaf (source.params.map Prod.fst) values) [] body .leaf := by
  obtain ⟨fd', _, targetLookup, _, source', body', sourceLookup', bodyLookup', lowering, _, _⟩ :=
    generate_entry (checkScopedProgramDeep_generate checked) range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have hc : body' = body := Option.some.inj (bodyLookup'.symm.trans bodyLookup)
  have hf : fd' = fd := Option.some.inj (targetLookup.symm.trans lookup)
  subst source'; subst body'; subst fd'
  let first := source.vars + Own.Plain.slotBound body
  let ownFd : Own.Fun := { Own.immFun source with
    body := skeleton F.size first body F.ctors source.vars
    vars := first + actionCount body }
  obtain ⟨term, entry⟩ := Cfg.Proof.block_zero f ownFd
  have entry' : fd.blocks[0]? = some {
      params := ownFd.params.zip ownFd.sig.params
      body := Cfg.Proof.spine ownFd.body
      term } := by
    simpa only [lowering, lowerFunction, Cfg.Fun.block?, ownFd, first] using entry
  have hblkEq : block = {
      params := ownFd.params.zip ownFd.sig.params
      body := Cfg.Proof.spine ownFd.body
      term } := Option.some.inj (blockLookup.symm.trans entry')
  have size := generate_size (checkScopedProgramDeep_generate checked)
  obtain ⟨lo, paramsBound, loSlot, scopedNames, vb, rc⟩ :=
    checked_names_full_deep checked range sourceLookup bodyLookup
  refine ⟨fd, [], ownFd.params.zip ownFd.sig.params, [], 1, first, lo,
    lookup, range, ?_, ?_, fun _ _ h => h,
    Cfg.Proof.below_bindAll (Cfg.Proof.below_leaf lo) paramsBound values, loSlot,
    SlotSub.leaf source.vars _, scopedNames, vb, rc, .nil⟩
  · rw [lowering, size]; exact Cfg.Proof.function_impl f ownFd
  · rw [hblkEq]; simp only [ownFd, size]

/-- Combined source/native activation invariant for `DeepOwnedState` + `checkDeepCode` + `DeepSitesOk`. -/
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
    (strictCtor0 : Bool := true)
    (slotBase : Nat := 0)
    (sf : DropDeep.FunSites := {}) : Prop where
  owned : Own.Plain.DeepOwnedState (Own.Plain.signatures F) H external live Γ sourceEnv ownedEnv
    roots lex Δ sourceJoins ownedJoins borrows uniqs duns retUniq retDun F.ctors F.known iso
    rslots slotVals jUniqs jDuns strictCtor0
  typed : checkDeepCode Δ Γ code borrows uniqs duns retUniq retDun F.ctors F.known
    jUniqs jDuns strictCtor0 false = .ok ()
  layout : AtSlot slotBase F P source ownedEnv ownedJoins code rslots
  frame : FrameState P pairs lp addresses H.size bound function source target
  scope : Own.Plain.scopeOk (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
    (Own.Plain.eraseCode code) = true
  running : target.dsts = []
  fused : ∀ block, function.blocks[source.blk]? = some block →
    Rt.Proof.FusedDone (tablesOf P pairs) function block source
  sitesOk : DropDeep.DeepSitesOk slotBase borrows uniqs duns F.ctors F.known jUniqs jDuns sf Γ code
  sitesStack : DeepSitesStack slotBase borrows uniqs duns retUniq retDun F.ctors F.known Δ
    jUniqs jDuns strictCtor0 sf Γ.ctx.pbrw sourceEnv ownedEnv live lex sourceJoins ownedJoins

theorem DeepActivation.lexical {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {live : List Fir.Var} {Γ : DeepCtx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun}
    {strictCtor0 : Bool} {slotBase : Nat} {sf : DropDeep.FunSites}
    (before : DeepActivation F P pairs lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins code bound function source target borrows uniqs duns retUniq retDun
      iso rslots slotVals jUniqs jDuns strictCtor0 slotBase sf) :
    EnvSub ownedEnv source.env ∧
    FusedWords addresses (Omit (tablesOf P pairs) source.fn function) bound ownedEnv target.env ∧
    Own.Plain.EnvBounded H.size ownedEnv ∧
    FusedCtorOk (tablesOf P pairs) (Rt.Proof.Fused (tablesOf P pairs) function) ownedEnv ∧
    RawWords ((tablesOf P pairs).rawVar source.fn) ownedEnv target.env := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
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
  fnLt : frame.fn < P.base.size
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
  fnLt := after.fnLt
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
  fnLt := after.fnLt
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

/-- Project a top-level `DeepReturned` on `deepStage` to the standard `Returned` witness
on `sourceStage` (used by `ResultEval` and `UnifiedSound`). -/
def DeepReturned.toSourceStageReturned {sites : DropDeep.ProgramSites}
    {sourceFn : Nat → Lir.Func} {main : Nat} {logical : Fir.Val}
    (after : DeepReturned P pairs (Public.Spec.deepStage P sites sourceFn main)
      H₀ addresses₀ external context base limit regionBytes logical
      ctors false false (fun _ => False) strictCtor0) :
    Returned P pairs (Public.Spec.sourceStage P sourceFn main)
      H₀ addresses₀ external context base limit regionBytes logical := {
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
  terminator := (Public.Spec.deepStage_retAt_iff after.fnLt).mp after.terminator
  represented := after.represented
  bounded := after.bounded
  compatible := after.compatible
  preserved := after.preserved
  reachable := after.reachable
  history := after.history
  privPreserved := fun _ h => False.elim h
  retNoPriv := fun _ h => False.elim h
  uniqRet := fun h => by cases h }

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

/-- Recursive deep-uniqueness physical code claim at one source clock and join stack,
executing on `Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main`. -/
def DeepPhysicalCode (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat) (sourceJoins : List Fir.JEntry)
    (code : Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (duns : Own.Plain.DunSigs := .leaf)
    (sites : DropDeep.ProgramSites := .leaf) : Prop :=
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
      (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) →
    HeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    DeepResultAt P pairs (Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main)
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
    (duns : Own.Plain.DunSigs := .leaf)
    (sites : DropDeep.ProgramSites := .leaf) : Prop :=
  ∀ (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code),
    DeepPhysicalCode F P config pairs main clock sourceJoins code borrows bodies uniqs duns sites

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
    {strictCtor0 : Bool} {slotBase : Nat} {sf : DropDeep.FunSites}
    (before : DeepActivation F P pairs lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins (.jp j params captured rec body cont) bound function source target
      borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns strictCtor0 slotBase sf) :
    DeepActivation F P pairs lp H addresses external live Γ (Δ.insert j captured) sourceEnv
      ownedEnv roots ((j, live) :: lex)
      ({id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
        isRec := rec} :: sourceJoins)
      ({id := j, charged := false, env := ownedEnv, params, body, isRec := rec} :: ownedJoins)
      cont bound function source target borrows uniqs duns retUniq retDun iso rslots slotVals
      jUniqs jDuns strictCtor0 slotBase sf := by
  obtain ⟨hnd, hneed, htyped, hcont⟩ := Own.Plain.checkDeepCode_jp before.typed
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at scopeFacts
  obtain ⟨hnone, fresh, bodyScope, contScope⟩ := scopeFacts
  refine ⟨before.owned.declare hnd hneed htyped hnone fresh bodyScope, hcont, before.layout.join,
    before.frame, ?_, before.running, before.fused, before.sitesOk.2,
    before.sitesStack.declare before.owned hnd hneed htyped hnone before.sitesOk.1⟩
  simpa only [Own.Plain.stackArities, List.map_cons] using contScope

theorem DeepActivation.return_value
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {pairs : List (Nat × Cfg.Fun)} (consuming : consumeAll P = .ok pairs)
    (rawChecked : Raw.rawOk P.raw (consumed P pairs) = true)
    (sites : DropDeep.ProgramSites) (functions : Nat → Lir.Func) (main : Nat)
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat} {roots : List Own.RVal}
    {retUniq retDun : Bool} {iso : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun}
    {strictCtor0 : Bool} {slotBase : Nat} {sf : DropDeep.FunSites}
    {live : List Fir.Var} {Γ : DeepCtx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {arg : Fir.Arg} {bound : Nat} {sourceFunction : Fir.Fun} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (before : DeepActivation F P pairs (Public.Spec.sourceStage P functions main) H addresses
      external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins (.ret arg)
      bound function source target borrows uniqs duns retUniq retDun iso rslots slotVals
      jUniqs jDuns strictCtor0 slotBase sf)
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
      Rt.Proof.RetAt (Public.Spec.deepStage P sites functions main) target word ∧
      target.fn < P.base.size ∧
      valueWord addresses value = some word ∧ Own.Plain.Bounded H.size value ∧
      ValueCtorOk (tablesOf P pairs) value ∧
      (∀ k, iso k → value ≠ .loc k) ∧
      (retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value strictCtor0) ∧
      (retDun = true → Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0)) ∨
    Sem.Fails (Lir.semStep (Public.Spec.deepStage P sites functions main))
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
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, lookup, range, layout, cursor,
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
  have htfn : target.fn = source.fn := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htfn, _, _⟩ := before.frame.cursor
    exact htfn
  have htfnLt : target.fn < P.base.size := htfn ▸ nativeRange
  have frameMask := Public.Spec.frameState_toMasked consuming before.frame
  rcases frameMask.cursor.ret consuming nativeRange lookup frameMask.lookup blockLookup
      finished rfl frameMask.words fits rawChecked frameValue before.running memory context
      callers with returned | failure
  · obtain ⟨word, represented, retMask⟩ := returned
    have retSrc : Rt.Proof.RetAt (Public.Spec.sourceStage P functions main) target word := by
      obtain ⟨hdst, F', B', la, hF', hB', hpos, hterm, heval⟩ := retMask
      rw [Public.Spec.maskedStage_get_lt P functions main htfnLt] at hF'
      exact ⟨hdst, F', B', la, hF', hB', hpos, hterm, heval⟩
    exact .inl ⟨value, logical, word, ownValue, sourceValue, den, balance, heap',
      (Public.Spec.deepStage_retAt_iff htfnLt).mpr retSrc, htfnLt, represented,
      Own.Plain.den_bounded den, compatible, retNoIso, uniqRet, dunRet⟩
  · exact .inr (Public.Spec.masked_fails_to_deep (sites := sites) failure)

section Terminals
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
  {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
  {sites : DropDeep.ProgramSites}

theorem deep_physical_return
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (arg : Fir.Arg) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.ret arg) borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  rcases before.return_value admission.gate admission.consuming admission.rawOk
      sites (Public.Spec.rawSource config P pairs) main sourceLookup heap callers with success | failure
  · obtain ⟨value, logical, word, _, sourceValue, den, balance, afterState, ret, fnLt, represented,
      bounded, compatible, retNoIso, uniqRet, dunRet⟩ := success
    show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.ret arg))
      F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
    simp only [Fir.eval_ret, sourceValue, Sem.Result.ofOption]
    let returned : DeepReturned P pairs
        (Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main) H addresses
        external context base limit regionBytes logical F.ctors retUniq retDun iso
        (!Own.Plain.mapHasEnsureUnique bodies) := {
      heap := H, addresses, memory, bump, slots, lists, frame := target, value, word, den, balance,
      state := afterState, terminator := ret, fnLt, represented, bounded, compatible,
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
    DeepPhysicalCode F P config pairs main clock sourceJoins .trap borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins .trap)
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_trap]
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := {params, body := acc.reverse, term := .trap}
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramDeep_generate admission.gate)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  have frameMask := Public.Spec.frameState_toMasked admission.consuming before.frame
  have htrapMask := frameMask.cursor.trap admission.consuming nativeRange lookup
    blockLookup finished rfl before.running memory context callers
  exact .inl ⟨0, _, .refl _, Public.Spec.masked_trap_to_deep (sites := sites) htrapMask⟩

theorem deep_physical_declare
    {j : Fir.JoinId} {params captured : List Fir.Var} {rec : Bool}
    {body cont : Own.Plain.Code}
    (next : ∀ sourceEnv : Fir.Env,
      DeepPhysicalCode F P config pairs main clock
        ({id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
          isRec := rec} :: sourceJoins) cont borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins
      (.jp j params captured rec body cont) borrows bodies uniqs duns sites := by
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
