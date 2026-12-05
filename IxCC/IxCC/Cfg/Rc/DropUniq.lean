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

D3 (the statically unique `push`): a binding `push`ing onto a variable `arr` records, under the key
`arr`, whether `U.contains arr`. So `arr ↦ true` means every release of `arr` and every `push` onto
`arr` happens while `U` holds `arr`; a `push` onto such a variable is lowered to the count-free
`push` (`ArrayNative.staticPush`), as a release of it is to the static drop.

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

/-- The array a binding `push`es onto, when it is a variable (lane D, D3): the consuming use of a
variable that the lowering specializes when it is unique, besides its release. -/
def pushedVar? : Fir.Rhs → Option Fir.Var
  | .prim (.arr .push) (.var arr :: _) => some arr
  | _ => none

/-- Record a binding: a `push` onto a variable `arr` records whether `U` holds `arr` (keyed by
`arr`, as a release of `arr` is); any other binding records nothing. -/
def recordPush (U : Src.NatSet) (m : UniqDecMap) (r : Fir.Rhs) : UniqDecMap :=
  match pushedVar? r with
  | some arr => recordBind m arr (U.contains arr)
  | none => m

theorem recordPush_preserves_false (U : Src.NatSet) (m : UniqDecMap) (r : Fir.Rhs) {y : Fir.Var}
    (h : m.get? y = some false) : (recordPush U m r).get? y = some false := by
  unfold recordPush
  cases pushedVar? r with
  | none => exact h
  | some arr => exact recordBind_preserves_false m arr y _ h

theorem recordPush_self {U : Src.NatSet} {m : UniqDecMap} {r : Fir.Rhs} {arr : Fir.Var}
    (hr : pushedVar? r = some arr) (hu : U.contains arr = false) :
    (recordPush U m r).get? arr = some false := by
  unfold recordPush; rw [hr]; dsimp only; rw [hu]; exact recordBind_self_false m arr

mutual
/-- Replay the unique set over `c` (as `ArrayUniq.collectCode`), recording each release and each
`push` onto a variable (both keyed by the variable consumed). -/
def collectCode (slotBase : Nat) (U : Src.NatSet) (c : Own.Plain.Code) (uniqs : UniqSigs)
    (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqDecMap) : UniqDecMap :=
  match c with
  | .act (.inc x _) k => collectCode slotBase (U.erase x) k uniqs ctors jUniqs m
  | .act (.dec x) k =>
    collectCode slotBase (U.erase x) k uniqs ctors jUniqs (recordBind m x (U.contains x))
  | .bind x r k =>
    collectCode slotBase (stepUniqBind U x r uniqs ctors) k uniqs ctors jUniqs (recordPush U m r)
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
    exact collectCode_preserves_false slotBase (stepUniqBind U x r uniqs ctors) k uniqs ctors jUniqs _
      (recordPush_preserves_false U m r h)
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
`U.contains x = true` at that point, so has every `push` onto a classified variable (lane D, D3),
every slot release is unclassified, and every join body satisfies it from its entry set. -/
def UniqDecsOk (slotBase : Nat) (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq)
    (umap : UniqDecMap) (U : Src.NatSet) : Own.Plain.Code → Prop
  | .act (.inc x _) k => UniqDecsOk slotBase uniqs ctors jUniqs umap (U.erase x) k
  | .act (.dec x) k =>
    (umap.get? x = some true → U.contains x = true) ∧
    UniqDecsOk slotBase uniqs ctors jUniqs umap (U.erase x) k
  | .bind x r k =>
    (∀ arr, pushedVar? r = some arr → umap.get? arr = some true → U.contains arr = true) ∧
    UniqDecsOk slotBase uniqs ctors jUniqs umap (stepUniqBind U x r uniqs ctors) k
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
    constructor
    · intro arr hr htrue
      cases hu : U.contains arr with
      | true => rfl
      | false =>
        exfalso
        have hcol := collectCode_preserves_false slotBase (stepUniqBind U x r uniqs ctors) k uniqs
          ctors jUniqs _ (recordPush_self (m := m) hr hu)
        have hfalse := hExt arr hcol
        rw [htrue] at hfalse; cases hfalse
    · exact collectCode_sound slotBase (stepUniqBind U x r uniqs ctors) k uniqs ctors jUniqs
        (recordPush U m r) mFinal hExt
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

private theorem foldl_collectProgram_get?_not_mem (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (allowUniqReset : Bool) (fs : List Nat) (acc : ProgramUniqDecs) {f : Nat} (hnot : f ∉ fs) :
    (fs.foldl (init := acc) fun m g =>
      match F.fun? g, bodies.get? g with
      | some fd, some body =>
        m.insert g (collectFun fd body borrows (borrows.getD g [])
          uniqs (uniqs.getD g ([], false)) F.ctors F.known allowUniqReset)
      | _, _ => m).get? f = acc.get? f := by
  induction fs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    have hne : f ≠ g := fun he => hnot (by simp [he])
    have hnot' : f ∉ rest := fun hm => hnot (List.mem_cons_of_mem g hm)
    simp only [List.foldl_cons]
    rw [ih _ hnot']
    cases F.fun? g <;> cases bodies.get? g <;> try rfl
    exact Src.NatMap.get?_insert_ne _ _ hne

private theorem foldl_collectProgram_get? (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (allowUniqReset : Bool) (fs : List Nat) (hnodup : fs.Nodup) (acc : ProgramUniqDecs)
    {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    (hmem : f ∈ fs) (hfd : F.fun? f = some fd) (hbody : bodies.get? f = some body) :
    (fs.foldl (init := acc) fun m g =>
      match F.fun? g, bodies.get? g with
      | some fd', some body' =>
        m.insert g (collectFun fd' body' borrows (borrows.getD g [])
          uniqs (uniqs.getD g ([], false)) F.ctors F.known allowUniqReset)
      | _, _ => m).get? f =
      some (collectFun fd body borrows (borrows.getD f [])
        uniqs (uniqs.getD f ([], false)) F.ctors F.known allowUniqReset) := by
  induction fs generalizing acc with
  | nil => cases hmem
  | cons g rest ih =>
    obtain ⟨hgNot, hrestNd⟩ := List.nodup_cons.mp hnodup
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [foldl_collectProgram_get?_not_mem F bodies borrows uniqs allowUniqReset rest _ hgNot]
      simp only [hfd, hbody, Src.NatMap.get?_insert_self]
    · exact ih hrestNd _ hmem'

/-- Exact per-function lookup in `collectProgram`. -/
theorem collectProgram_get? (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf)
    {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    (hf : f < F.size) (hfd : F.fun? f = some fd) (hbody : bodies.get? f = some body) :
    (collectProgram F bodies borrows uniqs).get? f =
      some (collectFun fd body borrows (borrows.getD f [])
        uniqs (uniqs.getD f ([], false)) F.ctors F.known (!Own.Plain.mapHasEnsureUnique bodies)) :=
  foldl_collectProgram_get? F bodies borrows uniqs (!Own.Plain.mapHasEnsureUnique bodies)
    (List.range F.size) List.nodup_range .leaf (List.mem_range.mpr hf) hfd hbody

/-- **The array lowering's uniqueness facts**: `ArrayUniq.collectProgram`'s unique `set` sites
(`sets`) and this module's unique releases (`decs`), both replayed from the same checked ownership
bodies and signatures. Recomputed wherever it is used (the lowering, `verify-exe`'s replay of it,
`DefAsserts`' count view); never read from a certificate. -/
def collectAll (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) : ArrayUniq.ProgramUniqSets :=
  { ArrayUniq.collectProgram F bodies borrows uniqs with
    decs := collectProgram F bodies borrows uniqs }

theorem collectAll_sets (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) :
    (collectAll F bodies borrows uniqs).sets = (ArrayUniq.collectProgram F bodies borrows uniqs).sets :=
  rfl

/-- Program-level soundness of the release classification (the counterpart of
`ArrayUniq.collectProgram_sound`): from each function's entry set, `UniqDecsOk` holds over its
body, unconditionally. -/
theorem collectAll_sound (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf)
    {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    (hf : f < F.size) (hfd : F.fun? f = some fd) (hbody : bodies.get? f = some body) :
    let allowUniqReset := !Own.Plain.mapHasEnsureUnique bodies
    let U0 := funEntryUniq (fd.params.map (·.1)) (borrows.getD f []) (uniqs.getD f ([], false)).1
    let jUniqs := effectiveJUniq fd body borrows (borrows.getD f []) uniqs
      (uniqs.getD f ([], false)) F.ctors F.known allowUniqReset
    UniqDecsOk fd.vars uniqs F.ctors jUniqs
      ((collectAll F bodies borrows uniqs).decs.getD f .leaf) U0 body := by
  have hget := collectProgram_get? F bodies borrows uniqs hf hfd hbody
  have hget' : (collectAll F bodies borrows uniqs).decs.get? f = some _ := hget
  simp only [Src.NatMap.getD, hget', Option.getD_some]
  exact collectFun_sound fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
    F.ctors F.known (!Own.Plain.mapHasEnsureUnique bodies)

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

/-! ## The invariant the array simulation carries

`ArrActivation` (the array route's simulation invariant) carries `UniqDecsOk` beside
`ArrayUniq.UniqSetsOk`, for some slot base: the simulation uses its release clause only (the slot
clause concerns registers the lowering never frees, see `ArrayNative.staticDrop`), so it does not
need to know which slot base the lowering used. -/

/-- `UniqDecsOk` for some slot base. -/
def UniqDecsOkSome (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq)
    (umap : UniqDecMap) (U : Src.NatSet) (c : Own.Plain.Code) : Prop :=
  ∃ slotBase, UniqDecsOk slotBase uniqs ctors jUniqs umap U c

namespace UniqDecsOkSome
variable {uniqs : UniqSigs} {ctors : List Lam.CtorInfo} {jUniqs : JUniq} {umap : UniqDecMap}
  {U : Src.NatSet}

theorem dec {x : Fir.Var} {k : Own.Plain.Code}
    (h : UniqDecsOkSome uniqs ctors jUniqs umap U (.act (.dec x) k)) :
    UniqDecsOkSome uniqs ctors jUniqs umap (U.erase x) k :=
  let ⟨sb, hs⟩ := h; ⟨sb, hs.2⟩

theorem dropSlot {s : Nat} {k : Own.Plain.Code}
    (h : UniqDecsOkSome uniqs ctors jUniqs umap U (.dropSlot s k)) :
    UniqDecsOkSome uniqs ctors jUniqs umap U k :=
  let ⟨sb, hs⟩ := h; ⟨sb, hs.2⟩

theorem bind {x : Fir.Var} {r : Fir.Rhs} {k : Own.Plain.Code}
    (h : UniqDecsOkSome uniqs ctors jUniqs umap U (.bind x r k)) :
    UniqDecsOkSome uniqs ctors jUniqs umap (stepUniqBind U x r uniqs ctors) k :=
  let ⟨sb, hs⟩ := h; ⟨sb, hs.2⟩

/-- At a `push` onto a classified variable, the variable is an immediate or statically unique
(lane D, D3): the fact the unique `push`'s specification consumes. -/
theorem classifiedPush {Γ : Own.Plain.Ctx} {x arr : Fir.Var} {args : List Fir.Arg}
    {k : Own.Plain.Code}
    (h : UniqDecsOkSome uniqs ctors jUniqs umap U (.bind x (.prim (.arr .push) (.var arr :: args)) k))
    (huok : ArrayUniq.UOk Γ U) (hcls : umap.get? arr = some true) :
    Γ.isImm arr = true ∨ Γ.isUniq arr = true :=
  let ⟨_, hs⟩ := h; huok arr (hs.1 arr rfl hcls)

theorem jpBody {j : Fir.JoinId} {ps captured : List Fir.Var} {rec : Bool} {body k : Own.Plain.Code}
    (h : UniqDecsOkSome uniqs ctors jUniqs umap U (.jp j ps captured rec body k)) :
    UniqDecsOkSome uniqs ctors jUniqs umap (joinEntryUniq ps (jUniqs.getD j [])) body :=
  let ⟨sb, hs⟩ := h; ⟨sb, hs.1⟩

theorem jpCont {j : Fir.JoinId} {ps captured : List Fir.Var} {rec : Bool} {body k : Own.Plain.Code}
    (h : UniqDecsOkSome uniqs ctors jUniqs umap U (.jp j ps captured rec body k)) :
    UniqDecsOkSome uniqs ctors jUniqs umap U k :=
  let ⟨sb, hs⟩ := h; ⟨sb, hs.2⟩

theorem alts {x : Fir.Var} {alts : List Own.Plain.Alt} {d : Option Own.Plain.Code}
    (h : UniqDecsOkSome uniqs ctors jUniqs umap U (.case x alts d)) :
    ∃ slotBase, UniqDecsOkAlts slotBase uniqs ctors jUniqs umap U alts ∧
      UniqDecsOkOpt slotBase uniqs ctors jUniqs umap U d :=
  let ⟨sb, hs⟩ := h; ⟨sb, hs.1, hs.2⟩

/-- At a release the lowering frees, the released variable is an immediate or statically unique. -/
theorem classified {Γ : Own.Plain.Ctx} {x : Fir.Var} {k : Own.Plain.Code}
    (h : UniqDecsOkSome uniqs ctors jUniqs umap U (.act (.dec x) k))
    (huok : ArrayUniq.UOk Γ U) (hcls : umap.get? x = some true) :
    Γ.isImm x = true ∨ Γ.isUniq x = true :=
  let ⟨_, hs⟩ := h; classified_dec_uniq hs huok hcls

end UniqDecsOkSome

/-- The lowering's test of a release (`ProgramUniqSets.isUniqDec`) is the classification. -/
theorem isUniqDec_get? {U : ArrayUniq.ProgramUniqSets} {f : Nat} {x : Fir.Var}
    (h : U.isUniqDec f x = true) : (U.decs.getD f .leaf).get? x = some true := by
  unfold ArrayUniq.ProgramUniqSets.isUniqDec at h
  cases hg : (U.decs.getD f .leaf).get? x with
  | none => simp [hg] at h
  | some b => cases b <;> simp [hg] at h ⊢

end IxCC.Cfg.Rc.DropUniq
