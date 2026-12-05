import IxCC.Cfg.Rc.ArrayUniq

/-! # Static drops: the releases of statically unique values (`IxCC.Cfg.Rc.DropUniq`)

The release sites a static drop may take (lane D, D2; `notes/drop.md`). The ownership checker
(`Own.Plain.checkCode`) tracks the statically unique variables (`Ctx.uniq`): a variable whose value,
when it is a heap cell, is the cell's only reference (`OwnedState.uniqOk`, `UniqVal`: the cell is
`live 1 .dyn`, nothing else points into it). A `dec x` of such a variable is the last reference
going away, so its run-time count test can only take the free branch: it is where a free that reads
no count may go.

`collectCode` replays the lightweight unique set `U` of `ArrayUniq.collectCode` (the same updates,
`ArrayUniq.stepUniqBind`, `funEntryUniq`, `joinEntryUniq`) and records, for each `dec x`, whether
`U.contains x`. The map is keyed by the released variable and only ever lowers an entry to `false`
(`ArrayUniq.recordBind`), so `x ↦ true` means every `dec x` of the body releases `x` while `U` holds
it. A slot release (`dropSlot s`, whose marker is a `dec` of the slot register `slotBase + s`,
`Cfg.Rc.skeleton`) records `false` for that register, so no slot release is ever classified.

`collectFun_sound` is the counterpart of `ArrayUniq.collectFun_sound`: the classification satisfies
`UniqDecsOk` from the function's entry set, unconditionally. With `ArrayUniq.UOk Γ U` (every member
of `U` is an immediate or in `Γ.uniq`), a classified `dec x` releases an immediate or a statically
unique value. Nothing here changes code; the lowering and its specification come next (D2). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.DropUniq

open IxCC.Own.Plain (UniqSigs JUniq BorrowSigs effectiveJUniq)
open IxCC.Cfg.Rc.ArrayUniq (UniqSetMap recordBind recordBind_preserves_false recordBind_self_false
  stepUniqBind eraseArgs funEntryUniq joinEntryUniq)

/-- Per-function map `x ↦ true` iff every release `dec x` in the body releases `x` while the
replayed unique set holds it. -/
abbrev UniqDecMap := Src.NatMap Bool

/-- Program-wide map from `FunId` to its `UniqDecMap`. -/
abbrev ProgramUniqDecs := Src.NatMap UniqDecMap

/-- Whether `dec x` in function `f` is a classified unique release. -/
def ProgramUniqDecs.isUniqDec (D : ProgramUniqDecs) (f : Nat) (x : Fir.Var) : Bool :=
  (D.getD f .leaf).get? x == some true

mutual
/-- Replay the unique set over `c` (as `ArrayUniq.collectCode`), recording each release. -/
def collectCode (slotBase : Nat) (U : Src.NatSet) (c : Own.Plain.Code) (uniqs : UniqSigs)
    (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqDecMap) : UniqDecMap :=
  match c with
  | .act (.inc x _) k => collectCode slotBase (U.erase x) k uniqs ctors jUniqs m
  | .act (.dec x) k =>
    collectCode slotBase (U.erase x) k uniqs ctors jUniqs (recordBind m x (U.contains x))
  | .bind x r k => collectCode slotBase (stepUniqBind U x r uniqs ctors) k uniqs ctors jUniqs m
  | .ensureUnique dst src k =>
    collectCode slotBase (Src.NatSet.insert (U.erase src) dst) k uniqs ctors jUniqs m
  | .reset _ x _ _ _ k => collectCode slotBase (U.erase x) k uniqs ctors jUniqs m
  | .reuse x _ _ args _ k =>
    collectCode slotBase ((eraseArgs U args).insert x) k uniqs ctors jUniqs m
  | .dropSlot s k => collectCode slotBase U k uniqs ctors jUniqs (recordBind m (slotBase + s) false)
  | .jp j ps _ _ body k =>
    let m1 := collectCode slotBase (joinEntryUniq ps (jUniqs.getD j [])) body uniqs ctors jUniqs m
    collectCode slotBase U k uniqs ctors jUniqs m1
  | .case _ alts d =>
    let m1 := collectAlts slotBase U alts uniqs ctors jUniqs m
    collectOpt slotBase U d uniqs ctors jUniqs m1
  | .jmp .. | .ret .. | .tcall .. | .trap => m

def collectAlts (slotBase : Nat) (U : Src.NatSet) (alts : List Own.Plain.Alt)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqDecMap) :
    UniqDecMap :=
  match alts with
  | [] => m
  | .mk _ body :: rest =>
    let m1 := collectCode slotBase U body uniqs ctors jUniqs m
    collectAlts slotBase U rest uniqs ctors jUniqs m1

def collectOpt (slotBase : Nat) (U : Src.NatSet) (d : Option Own.Plain.Code)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqDecMap) :
    UniqDecMap :=
  match d with
  | none => m
  | some c => collectCode slotBase U c uniqs ctors jUniqs m
end

/-- The classification of one function body, with the join-point masks the checker uses
(`effectiveJUniq`, as `ArrayUniq.collectFun`) and the function's slot base (`fd.vars`, the
`slotBase` of `Cfg.Rc.lowerFunction`). -/
def collectFun (fd : Fir.Fun) (body : Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (selfBorrows : List Bool := [])
    (uniqs : UniqSigs := .leaf) (selfUniq : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (allowUniqReset : Bool := true) : UniqDecMap :=
  let U0 := funEntryUniq (fd.params.map (·.1)) selfBorrows selfUniq.1
  let jUniqs := effectiveJUniq fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset
  collectCode fd.vars U0 body uniqs ctors jUniqs .leaf

/-- The classification of every function of `F` (as `ArrayUniq.collectProgram`). -/
def collectProgram (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) : ProgramUniqDecs :=
  let allowUniqReset := !Own.Plain.mapHasEnsureUnique bodies
  (List.range F.size).foldl (init := .leaf) fun acc f =>
    match F.fun? f, bodies.get? f with
    | some fd, some body =>
      acc.insert f (collectFun fd body borrows (borrows.getD f [])
        uniqs (uniqs.getD f ([], false)) F.ctors F.known allowUniqReset)
    | _, _ => acc

/-! ## Soundness -/

mutual
theorem collectCode_preserves_false (slotBase : Nat) (U : Src.NatSet) (c : Own.Plain.Code)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqDecMap)
    {y : Fir.Var} (h : m.get? y = some false) :
    (collectCode slotBase U c uniqs ctors jUniqs m).get? y = some false := by
  match c with
  | .act (.inc x _) k =>
    exact collectCode_preserves_false slotBase (U.erase x) k uniqs ctors jUniqs m h
  | .act (.dec x) k =>
    exact collectCode_preserves_false slotBase (U.erase x) k uniqs ctors jUniqs _
      (recordBind_preserves_false m x y (U.contains x) h)
  | .bind x r k =>
    exact collectCode_preserves_false slotBase (stepUniqBind U x r uniqs ctors) k uniqs ctors jUniqs m h
  | .ensureUnique dst src k =>
    exact collectCode_preserves_false slotBase (Src.NatSet.insert (U.erase src) dst) k uniqs ctors
      jUniqs m h
  | .reset _ x _ _ _ k =>
    exact collectCode_preserves_false slotBase (U.erase x) k uniqs ctors jUniqs m h
  | .reuse x _ _ args _ k =>
    exact collectCode_preserves_false slotBase ((eraseArgs U args).insert x) k uniqs ctors jUniqs m h
  | .dropSlot s k =>
    exact collectCode_preserves_false slotBase U k uniqs ctors jUniqs _
      (recordBind_preserves_false m (slotBase + s) y false h)
  | .jp j ps _ _ body k =>
    have h1 := collectCode_preserves_false slotBase (joinEntryUniq ps (jUniqs.getD j [])) body uniqs
      ctors jUniqs m h
    exact collectCode_preserves_false slotBase U k uniqs ctors jUniqs _ h1
  | .case _ alts d =>
    have h1 := collectAlts_preserves_false slotBase U alts uniqs ctors jUniqs m h
    exact collectOpt_preserves_false slotBase U d uniqs ctors jUniqs _ h1
  | .jmp .. | .ret .. | .tcall .. | .trap => exact h

theorem collectAlts_preserves_false (slotBase : Nat) (U : Src.NatSet) (alts : List Own.Plain.Alt)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqDecMap)
    {y : Fir.Var} (h : m.get? y = some false) :
    (collectAlts slotBase U alts uniqs ctors jUniqs m).get? y = some false := by
  match alts with
  | [] => exact h
  | .mk _ body :: rest =>
    have h1 := collectCode_preserves_false slotBase U body uniqs ctors jUniqs m h
    exact collectAlts_preserves_false slotBase U rest uniqs ctors jUniqs _ h1

theorem collectOpt_preserves_false (slotBase : Nat) (U : Src.NatSet) (d : Option Own.Plain.Code)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqDecMap)
    {y : Fir.Var} (h : m.get? y = some false) :
    (collectOpt slotBase U d uniqs ctors jUniqs m).get? y = some false := by
  match d with
  | none => exact h
  | some c => exact collectCode_preserves_false slotBase U c uniqs ctors jUniqs m h
end

mutual
/-- The invariant the simulation carries beside `ArrayUniq.UniqSetsOk`: along `code`, from the
replayed unique set `U`, every release `dec x` that `umap` classifies (`x ↦ true`) has
`U.contains x = true` at that point, every slot release is unclassified, and every join body
satisfies it from its entry set. -/
def UniqDecsOk (slotBase : Nat) (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq)
    (umap : UniqDecMap) (U : Src.NatSet) : Own.Plain.Code → Prop
  | .act (.inc x _) k => UniqDecsOk slotBase uniqs ctors jUniqs umap (U.erase x) k
  | .act (.dec x) k =>
    (umap.get? x = some true → U.contains x = true) ∧
    UniqDecsOk slotBase uniqs ctors jUniqs umap (U.erase x) k
  | .bind x r k => UniqDecsOk slotBase uniqs ctors jUniqs umap (stepUniqBind U x r uniqs ctors) k
  | .ensureUnique dst src k =>
    UniqDecsOk slotBase uniqs ctors jUniqs umap (Src.NatSet.insert (U.erase src) dst) k
  | .reset _ x _ _ _ k => UniqDecsOk slotBase uniqs ctors jUniqs umap (U.erase x) k
  | .reuse x _ _ args _ k =>
    UniqDecsOk slotBase uniqs ctors jUniqs umap ((eraseArgs U args).insert x) k
  | .dropSlot s k =>
    umap.get? (slotBase + s) ≠ some true ∧ UniqDecsOk slotBase uniqs ctors jUniqs umap U k
  | .jp j ps _ _ body k =>
    UniqDecsOk slotBase uniqs ctors jUniqs umap (joinEntryUniq ps (jUniqs.getD j [])) body ∧
    UniqDecsOk slotBase uniqs ctors jUniqs umap U k
  | .case _ alts d =>
    UniqDecsOkAlts slotBase uniqs ctors jUniqs umap U alts ∧
    UniqDecsOkOpt slotBase uniqs ctors jUniqs umap U d
  | .jmp .. | .ret .. | .tcall .. | .trap => True

def UniqDecsOkAlts (slotBase : Nat) (uniqs : UniqSigs) (ctors : List Lam.CtorInfo)
    (jUniqs : JUniq) (umap : UniqDecMap) (U : Src.NatSet) : List Own.Plain.Alt → Prop
  | [] => True
  | .mk _ body :: rest =>
    UniqDecsOk slotBase uniqs ctors jUniqs umap U body ∧
    UniqDecsOkAlts slotBase uniqs ctors jUniqs umap U rest

def UniqDecsOkOpt (slotBase : Nat) (uniqs : UniqSigs) (ctors : List Lam.CtorInfo)
    (jUniqs : JUniq) (umap : UniqDecMap) (U : Src.NatSet) : Option Own.Plain.Code → Prop
  | none => True
  | some c => UniqDecsOk slotBase uniqs ctors jUniqs umap U c
end

mutual
theorem collectCode_sound (slotBase : Nat) (U : Src.NatSet) (c : Own.Plain.Code)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m mFinal : UniqDecMap)
    (hExt : ∀ y, (collectCode slotBase U c uniqs ctors jUniqs m).get? y = some false →
      mFinal.get? y = some false) :
    UniqDecsOk slotBase uniqs ctors jUniqs mFinal U c := by
  match c with
  | .act (.inc x _) k =>
    exact collectCode_sound slotBase (U.erase x) k uniqs ctors jUniqs m mFinal hExt
  | .act (.dec x) k =>
    constructor
    · intro htrue
      cases hu : U.contains x with
      | true => rfl
      | false =>
        exfalso
        have h1 : (recordBind m x (U.contains x)).get? x = some false := by
          rw [hu]; exact recordBind_self_false m x
        have hcol := collectCode_preserves_false slotBase (U.erase x) k uniqs ctors jUniqs _ h1
        have hfalse := hExt x hcol
        rw [htrue] at hfalse; cases hfalse
    · exact collectCode_sound slotBase (U.erase x) k uniqs ctors jUniqs
        (recordBind m x (U.contains x)) mFinal hExt
  | .bind x r k =>
    exact collectCode_sound slotBase (stepUniqBind U x r uniqs ctors) k uniqs ctors jUniqs m mFinal hExt
  | .ensureUnique dst src k =>
    exact collectCode_sound slotBase (Src.NatSet.insert (U.erase src) dst) k uniqs ctors jUniqs m
      mFinal hExt
  | .reset _ x _ _ _ k =>
    exact collectCode_sound slotBase (U.erase x) k uniqs ctors jUniqs m mFinal hExt
  | .reuse x _ _ args _ k =>
    exact collectCode_sound slotBase ((eraseArgs U args).insert x) k uniqs ctors jUniqs m mFinal hExt
  | .dropSlot s k =>
    constructor
    · intro htrue
      have h1 : (recordBind m (slotBase + s) false).get? (slotBase + s) = some false :=
        recordBind_self_false m (slotBase + s)
      have hcol := collectCode_preserves_false slotBase U k uniqs ctors jUniqs _ h1
      have hfalse := hExt (slotBase + s) hcol
      rw [htrue] at hfalse; cases hfalse
    · exact collectCode_sound slotBase U k uniqs ctors jUniqs
        (recordBind m (slotBase + s) false) mFinal hExt
  | .jp j ps _ _ body k =>
    constructor
    · apply collectCode_sound slotBase (joinEntryUniq ps (jUniqs.getD j [])) body uniqs ctors jUniqs
        m mFinal
      intro y hy
      exact hExt y (collectCode_preserves_false slotBase U k uniqs ctors jUniqs _ hy)
    · exact collectCode_sound slotBase U k uniqs ctors jUniqs
        (collectCode slotBase (joinEntryUniq ps (jUniqs.getD j [])) body uniqs ctors jUniqs m)
        mFinal hExt
  | .case _ alts d =>
    constructor
    · apply collectAlts_sound slotBase U alts uniqs ctors jUniqs m mFinal
      intro y hy
      exact hExt y (collectOpt_preserves_false slotBase U d uniqs ctors jUniqs _ hy)
    · exact collectOpt_sound slotBase U d uniqs ctors jUniqs
        (collectAlts slotBase U alts uniqs ctors jUniqs m) mFinal hExt
  | .jmp .. | .ret .. | .tcall .. | .trap => trivial

theorem collectAlts_sound (slotBase : Nat) (U : Src.NatSet) (alts : List Own.Plain.Alt)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m mFinal : UniqDecMap)
    (hExt : ∀ y, (collectAlts slotBase U alts uniqs ctors jUniqs m).get? y = some false →
      mFinal.get? y = some false) :
    UniqDecsOkAlts slotBase uniqs ctors jUniqs mFinal U alts := by
  match alts with
  | [] => trivial
  | .mk _ body :: rest =>
    constructor
    · apply collectCode_sound slotBase U body uniqs ctors jUniqs m mFinal
      intro y hy
      exact hExt y (collectAlts_preserves_false slotBase U rest uniqs ctors jUniqs _ hy)
    · exact collectAlts_sound slotBase U rest uniqs ctors jUniqs
        (collectCode slotBase U body uniqs ctors jUniqs m) mFinal hExt

theorem collectOpt_sound (slotBase : Nat) (U : Src.NatSet) (d : Option Own.Plain.Code)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m mFinal : UniqDecMap)
    (hExt : ∀ y, (collectOpt slotBase U d uniqs ctors jUniqs m).get? y = some false →
      mFinal.get? y = some false) :
    UniqDecsOkOpt slotBase uniqs ctors jUniqs mFinal U d := by
  match d with
  | none => trivial
  | some c => exact collectCode_sound slotBase U c uniqs ctors jUniqs m mFinal hExt
end

/-- **Soundness of the classification** (the counterpart of `ArrayUniq.collectFun_sound`): the
classification of a body satisfies `UniqDecsOk` from the function's entry set, unconditionally. -/
theorem collectFun_sound (fd : Fir.Fun) (body : Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (selfBorrows : List Bool := [])
    (uniqs : UniqSigs := .leaf) (selfUniq : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (allowUniqReset : Bool := true) :
    let U0 := funEntryUniq (fd.params.map (·.1)) selfBorrows selfUniq.1
    let jUniqs := effectiveJUniq fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset
    UniqDecsOk fd.vars uniqs ctors jUniqs
      (collectFun fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset) U0 body := by
  dsimp only [collectFun]
  exact collectCode_sound _ _ body uniqs ctors _ .leaf _ (fun _ h => h)

/-- At a classified release, the released variable is an immediate or statically unique: the
fact the lowering's specification consumes, from `UniqDecsOk` at a `dec x` and `ArrayUniq.UOk`. -/
theorem classified_dec_uniq {slotBase : Nat} {uniqs : UniqSigs} {ctors : List Lam.CtorInfo}
    {jUniqs : JUniq} {umap : UniqDecMap} {U : Src.NatSet} {Γ : Own.Plain.Ctx} {x : Fir.Var}
    {k : Own.Plain.Code}
    (hok : UniqDecsOk slotBase uniqs ctors jUniqs umap U (.act (.dec x) k))
    (huok : ArrayUniq.UOk Γ U) (hcls : umap.get? x = some true) :
    Γ.isImm x = true ∨ Γ.isUniq x = true := by
  simp only [UniqDecsOk] at hok
  exact huok x (hok.1 hcls)

end IxCC.Cfg.Rc.DropUniq
