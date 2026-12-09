import IxCC.Own.Plain.Owned
import IxCC.Src.Proof.NatMap
import IxCC.Cfg.Rc.Raw
import IxCC.Cfg.Rc.Layout
import IxCC.Cfg.Rc.Inline
import IxCC.Rt.Rc.Array.Wrappers
import IxCC.Lir.WellFormed
import IxCC.Lir.SplitEdges

/-! # Pillar 3 CFG/Array Uniqueness Flow, `arrSetUniq` & `ensureUnique` (`IxCC.Cfg.Rc.ArrayUniq`)

Provides the self-contained CFG/LIR building blocks for Pillar 3 loop-hoisted array uniqueness:

1. **Deterministic `@unique` `arrSet` replay (`collectCode` / `collectFun` / `collectProgram`):**
   Replays `Own.Plain.checkCode`'s `Ctx` (including inferred join-point `@unique` masks via
   `Own.Plain.inferJUniq`) to classify every `bind x (.prim (.arr .set) (.var arr :: _))` site
   whose target `arr` is statically guaranteed unique (`Γ.isUniq arr = true`, hence physical
   `rc == 0` at runtime). Uses monotonic intersection (`recordBind`) so soundness (`collectFun_sound`)
   holds unconditionally even if two branches reuse a variable name.
2. **Static-kind `wrapSetUniq` (5 kinds) & `wrapEnsureUniq` (5 kinds) LIR wrappers:**
   Appended at `+107..116` after `arrBase l` (zero shift to any existing `+0..106` procedure):
   * `wrapSetUniq`: 0 `rc == 0` check, 0 cold `Ops.set` call;
   * `wrapEnsureUniq`: 3-way immediate / `rc == 0` fast path + cold `Ops.extract(a, 0, |a|)` + `dec`
     clone (reusing existing proved `Ops.extract` and `Gen.decArr` for both shared and immortal
     `.rodata` cells).
3. **Inline fast-path builders (`expandArrSetUniq`, `expandEnsureUniq`):**
   * Packed `arrSetUniq`: 3 blocks (`b0` empty, `b1` bounds, `bTrap`), direct `store k.width` +
     `dst := arr` in `contLbl` — **0 RC check, 0 cold call, 0 merge join block**!
   * Boxed `arrSetUniq`: 5 blocks (`b0`, `b1`, `bStore`, `bDec`, `bTrap`), **0 RC check, 0 cold `Ops.set`**!
   * `ensureUnique`: 3 blocks (`b0` odd skip, `b1` `rc == 0` skip, `bCold` redirect to `wrapEnsureUniq`),
     matching `ArrayInline`'s existing `StackRel.consColdRedirect` with zero new stack relations. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.ArrayUniq

open IxCC.Own.Plain (Ctx JUniq BorrowSigs UniqSigs bindStep effectiveJUniq)
open IxCC.Cfg.Rc.Native (Layout)
open IxCC.Cfg.Rc.Inline (cellAddr)
open IxCC.Rt.Rc.Array
open IxCC.Rt.Rc.Procs (v i to)

/-! ## Section 1: Deterministic `@unique` `arrSet` Replay & Soundness -/

/-- Per-function map `x ↦ true` iff every binding of `x` in the function body is an `arrSet`
whose array operand is statically guaranteed unique (`Γ.isUniq arr = true`). -/
abbrev UniqSetMap := Src.NatMap Bool

/-- The static uniqueness facts the array lowering uses, per `FunId`:
* `sets`: each function's `UniqSetMap` (`collectProgram`), read through `getD`/`get?`/`insert`;
* `decs`: each function's classification of releases `dec x` (`x ↦ true`: every such release
  releases a statically unique value), computed by `Cfg.Rc.DropUniq.collectAll` (lane D, the
  static drop); empty unless that function computed it. -/
structure ProgramUniqSets where
  sets : Src.NatMap UniqSetMap := .leaf
  decs : Src.NatMap (Src.NatMap Bool) := .leaf

/-- No classification. -/
def ProgramUniqSets.leaf : ProgramUniqSets := {}

/-- Function `f`'s `UniqSetMap`, or `d`. -/
def ProgramUniqSets.getD (U : ProgramUniqSets) (f : Nat) (d : UniqSetMap) : UniqSetMap :=
  U.sets.getD f d

/-- Function `f`'s `UniqSetMap`. -/
def ProgramUniqSets.get? (U : ProgramUniqSets) (f : Nat) : Option UniqSetMap :=
  U.sets.get? f

/-- Set function `f`'s `UniqSetMap`. -/
def ProgramUniqSets.insert (U : ProgramUniqSets) (f : Nat) (m : UniqSetMap) : ProgramUniqSets :=
  { U with sets := U.sets.insert f m }

theorem ProgramUniqSets.get?_insert_self (U : ProgramUniqSets) (f : Nat) (m : UniqSetMap) :
    (U.insert f m).get? f = some m :=
  Src.NatMap.get?_insert_self U.sets f m

theorem ProgramUniqSets.get?_insert_ne (U : ProgramUniqSets) {f g : Nat} (m : UniqSetMap)
    (hne : g ≠ f) : (U.insert f m).get? g = U.get? g :=
  Src.NatMap.get?_insert_ne U.sets m hne

/-- Query whether binding `x` in function `f` is a statically unique `arrSet` site. -/
def ProgramUniqSets.isUniqSet (U : ProgramUniqSets) (f : Nat) (x : Fir.Var) : Bool :=
  (U.getD f .leaf).get? x == some true

/-- Query whether every release `dec x` in function `f` releases a statically unique value
(`decs`; lane D). -/
def ProgramUniqSets.isUniqDec (U : ProgramUniqSets) (f : Nat) (x : Fir.Var) : Bool :=
  (U.decs.getD f .leaf).get? x == some true

/-- Monotonically record a binding of `x`: once marked `false`, `x` stays `false` forever. -/
def recordBind (m : UniqSetMap) (x : Fir.Var) (ok : Bool) : UniqSetMap :=
  match m.get? x with
  | none => m.insert x ok
  | some prev => m.insert x (prev && ok)

theorem recordBind_preserves_false (m : UniqSetMap) (x y : Fir.Var) (ok : Bool)
    (h : m.get? y = some false) : (recordBind m x ok).get? y = some false := by
  unfold recordBind
  cases hx : m.get? x with
  | none =>
    have hne : y ≠ x := by intro he; subst he; rw [hx] at h; cases h
    rw [Src.NatMap.get?_insert_ne _ _ hne]; exact h
  | some prev =>
    by_cases he : y = x
    · subst he
      rw [hx] at h; cases h
      simp [Src.NatMap.get?_insert_self]
    · rw [Src.NatMap.get?_insert_ne _ _ he]; exact h

theorem recordBind_self_false (m : UniqSetMap) (x : Fir.Var) :
    (recordBind m x false).get? x = some false := by
  unfold recordBind
  cases m.get? x <;> simp [Src.NatMap.get?_insert_self]

/-- Whether `r` is an `arrSet` targeting a variable `arr` tracked as statically unique in `U`. -/
def isUniqArrSetRhs (U : Src.NatSet) : Fir.Rhs → Bool
  | .prim (.arr .set) (.var arr :: _) => U.contains arr
  | _ => false

/-- Erase every variable occurring in `args` from `U`. -/
def eraseArgs (U : Src.NatSet) : List Fir.Arg → Src.NatSet
  | [] => U
  | .var y :: rest => eraseArgs (U.erase y) rest
  | _ :: rest => eraseArgs U rest

/-- Erase every consumed variable occurring in `(uses, args)` from `U`. -/
def eraseConsumed (U : Src.NatSet) : List Own.Plain.ArgUse → List Fir.Arg → Src.NatSet
  | .consume :: us, .var y :: as => eraseConsumed (U.erase y) us as
  | _ :: us, _ :: as => eraseConsumed U us as
  | _, _ => U

/-- Update the lightweight `@unique` variable set `U` across `bind x r` (100% `Γd`-independent). -/
def stepUniqBind (U : Src.NatSet) (x : Fir.Var) (r : Fir.Rhs)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) : Src.NatSet :=
  match r with
  | .arg (.var y) => if U.contains y then Src.NatSet.insert (U.erase y) x else U.erase x
  | .arg _ => U.insert x
  | .ctor _ args => (eraseArgs U args).insert x
  | .call f args =>
    let U1 := eraseArgs U args
    if (uniqs.getD f ([], false)).2 then U1.insert x else U1.erase x
  | .proj _ _ _ => U.erase x
  | .prim op args =>
    let sig := Own.Plain.primSig ctors op args.length
    let U1 := eraseConsumed U sig.args args
    match sig.result with
    | .imm | .fresh true => U1.insert x
    | _ => U1.erase x

/-- Function-entry `@unique` variable set (equals `(Ctx.entryWith ...).uniq`). -/
def funEntryUniq (params : List Fir.Var) (selfBorrows selfUniq : List Bool) : Src.NatSet :=
  Src.NatMap.ofList ((Ctx.entryUnique params selfBorrows selfUniq).map (·, ()))

/-- Join-entry `@unique` variable set (depends ONLY on `(params, jUniqs[j])`, never on `Γd`). -/
def joinEntryUniq (params : List Fir.Var) (us : List Bool) : Src.NatSet :=
  Src.NatMap.ofList ((Ctx.entryUniqueParams params us).map (·, ()))

mutual
/-- Replay lightweight `@unique` variable flow over `c`, collecting all statically unique
`arrSet` binding destinations into `m`. -/
def collectCode (U : Src.NatSet) (c : Own.Plain.Code) (uniqs : UniqSigs)
    (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqSetMap) : UniqSetMap :=
  match c with
  | .act (.inc x _) k => collectCode (U.erase x) k uniqs ctors jUniqs m
  | .act (.dec x) k => collectCode (U.erase x) k uniqs ctors jUniqs m
  | .bind x r k =>
    let m1 := recordBind m x (isUniqArrSetRhs U r)
    collectCode (stepUniqBind U x r uniqs ctors) k uniqs ctors jUniqs m1
  | .ensureUnique dst src k =>
    let m1 := recordBind m dst false
    collectCode (Src.NatSet.insert (U.erase src) dst) k uniqs ctors jUniqs m1
  | .reset _ x _ _ _ k => collectCode (U.erase x) k uniqs ctors jUniqs m
  | .reuse x _ _ args _ k =>
    let m1 := recordBind m x false
    collectCode ((eraseArgs U args).insert x) k uniqs ctors jUniqs m1
  | .dropSlot _ k => collectCode U k uniqs ctors jUniqs m
  | .jp j ps _ _ body k =>
    let m1 := collectCode (joinEntryUniq ps (jUniqs.getD j [])) body uniqs ctors jUniqs m
    collectCode U k uniqs ctors jUniqs m1
  | .case _ alts d =>
    let m1 := collectAlts U alts uniqs ctors jUniqs m
    collectOpt U d uniqs ctors jUniqs m1
  | .jmp .. | .ret .. | .tcall .. | .trap => m

def collectAlts (U : Src.NatSet) (alts : List Own.Plain.Alt)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqSetMap) :
    UniqSetMap :=
  match alts with
  | [] => m
  | .mk _ body :: rest =>
    let m1 := collectCode U body uniqs ctors jUniqs m
    collectAlts U rest uniqs ctors jUniqs m1

def collectOpt (U : Src.NatSet) (d : Option Own.Plain.Code)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqSetMap) :
    UniqSetMap :=
  match d with
  | none => m
  | some c => collectCode U c uniqs ctors jUniqs m
end

/-- Infer join-point `@unique` masks (via `effectiveJUniq`, matching `checkBodyE`) and collect
all statically unique `arrSet` sites for one function body. -/
def collectFun (fd : Fir.Fun) (body : Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (selfBorrows : List Bool := [])
    (uniqs : UniqSigs := .leaf) (selfUniq : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (allowUniqReset : Bool := true) : UniqSetMap :=
  let U0 := funEntryUniq (fd.params.map (·.1)) selfBorrows selfUniq.1
  let jUniqs := effectiveJUniq fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset
  collectCode U0 body uniqs ctors jUniqs .leaf

/-- Collect statically unique `arrSet` sites for every function in `F`. -/
def collectProgram (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) : ProgramUniqSets :=
  let allowUniqReset := !Own.Plain.mapHasEnsureUnique bodies
  (List.range F.size).foldl (init := .leaf) fun acc f =>
    match F.fun? f, bodies.get? f with
    | some fd, some body =>
      let umap := collectFun fd body borrows (borrows.getD f [])
        uniqs (uniqs.getD f ([], false)) F.ctors F.known allowUniqReset
      acc.insert f umap
    | _, _ => acc

/-! ### Unconditional Soundness of `collectCode` / `collectFun` & `UOk` Preservation -/

mutual
theorem collectCode_preserves_false (U : Src.NatSet) (c : Own.Plain.Code)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqSetMap)
    {y : Fir.Var} (h : m.get? y = some false) :
    (collectCode U c uniqs ctors jUniqs m).get? y = some false := by
  match c with
  | .act (.inc x _) k => exact collectCode_preserves_false (U.erase x) k uniqs ctors jUniqs m h
  | .act (.dec x) k => exact collectCode_preserves_false (U.erase x) k uniqs ctors jUniqs m h
  | .bind x r k =>
    have h1 := recordBind_preserves_false m x y (isUniqArrSetRhs U r) h
    exact collectCode_preserves_false (stepUniqBind U x r uniqs ctors) k uniqs ctors jUniqs _ h1
  | .ensureUnique dst src k =>
    have h1 := recordBind_preserves_false m dst y false h
    exact collectCode_preserves_false (Src.NatSet.insert (U.erase src) dst) k uniqs ctors jUniqs _ h1
  | .reset _ x _ _ _ k => exact collectCode_preserves_false (U.erase x) k uniqs ctors jUniqs m h
  | .reuse x _ _ args _ k =>
    have h1 := recordBind_preserves_false m x y false h
    exact collectCode_preserves_false ((eraseArgs U args).insert x) k uniqs ctors jUniqs _ h1
  | .dropSlot _ k => exact collectCode_preserves_false U k uniqs ctors jUniqs m h
  | .jp j ps _ _ body k =>
    have h1 := collectCode_preserves_false (joinEntryUniq ps (jUniqs.getD j [])) body uniqs ctors jUniqs m h
    exact collectCode_preserves_false U k uniqs ctors jUniqs _ h1
  | .case _ alts d =>
    have h1 := collectAlts_preserves_false U alts uniqs ctors jUniqs m h
    exact collectOpt_preserves_false U d uniqs ctors jUniqs _ h1
  | .jmp .. | .ret .. | .tcall .. | .trap => exact h

theorem collectAlts_preserves_false (U : Src.NatSet) (alts : List Own.Plain.Alt)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqSetMap)
    {y : Fir.Var} (h : m.get? y = some false) :
    (collectAlts U alts uniqs ctors jUniqs m).get? y = some false := by
  match alts with
  | [] => exact h
  | .mk _ body :: rest =>
    have h1 := collectCode_preserves_false U body uniqs ctors jUniqs m h
    exact collectAlts_preserves_false U rest uniqs ctors jUniqs _ h1

theorem collectOpt_preserves_false (U : Src.NatSet) (d : Option Own.Plain.Code)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m : UniqSetMap)
    {y : Fir.Var} (h : m.get? y = some false) :
    (collectOpt U d uniqs ctors jUniqs m).get? y = some false := by
  match d with
  | none => exact h
  | some c => exact collectCode_preserves_false U c uniqs ctors jUniqs m h
end

mutual
/-- Structural invariant carried alongside `ArrActivation`: every reachable
`bind x (.prim (.arr .set) (.var arr :: _))` classified `true` by `umap` has `U.contains arr = true`,
and every join body satisfies `UniqSetsOk` from `joinEntryUniq ps (jUniqs.getD j [])` (independent of `Γd`). -/
def UniqSetsOk (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq)
    (umap : UniqSetMap) (U : Src.NatSet) : Own.Plain.Code → Prop
  | .act (.inc x _) k => UniqSetsOk uniqs ctors jUniqs umap (U.erase x) k
  | .act (.dec x) k => UniqSetsOk uniqs ctors jUniqs umap (U.erase x) k
  | .bind x r k =>
    (∀ arr args, r = .prim (.arr .set) (.var arr :: args) →
      umap.get? x = some true → U.contains arr = true) ∧
    UniqSetsOk uniqs ctors jUniqs umap (stepUniqBind U x r uniqs ctors) k
  | .ensureUnique dst src k =>
    UniqSetsOk uniqs ctors jUniqs umap (Src.NatSet.insert (U.erase src) dst) k
  | .reset _ x _ _ _ k => UniqSetsOk uniqs ctors jUniqs umap (U.erase x) k
  | .reuse x _ _ args _ k => UniqSetsOk uniqs ctors jUniqs umap ((eraseArgs U args).insert x) k
  | .dropSlot _ k => UniqSetsOk uniqs ctors jUniqs umap U k
  | .jp j ps _ _ body k =>
    UniqSetsOk uniqs ctors jUniqs umap (joinEntryUniq ps (jUniqs.getD j [])) body ∧
    UniqSetsOk uniqs ctors jUniqs umap U k
  | .case _ alts d =>
    UniqSetsOkAlts uniqs ctors jUniqs umap U alts ∧
    UniqSetsOkOpt uniqs ctors jUniqs umap U d
  | .jmp .. | .ret .. | .tcall .. | .trap => True

def UniqSetsOkAlts (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq)
    (umap : UniqSetMap) (U : Src.NatSet) : List Own.Plain.Alt → Prop
  | [] => True
  | .mk _ body :: rest =>
    UniqSetsOk uniqs ctors jUniqs umap U body ∧
    UniqSetsOkAlts uniqs ctors jUniqs umap U rest

def UniqSetsOkOpt (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq)
    (umap : UniqSetMap) (U : Src.NatSet) : Option Own.Plain.Code → Prop
  | none => True
  | some c => UniqSetsOk uniqs ctors jUniqs umap U c
end

mutual
theorem collectCode_sound (U : Src.NatSet) (c : Own.Plain.Code)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m mFinal : UniqSetMap)
    (hExt : ∀ y, (collectCode U c uniqs ctors jUniqs m).get? y = some false →
      mFinal.get? y = some false) :
    UniqSetsOk uniqs ctors jUniqs mFinal U c := by
  match c with
  | .act (.inc x _) k =>
    exact collectCode_sound (U.erase x) k uniqs ctors jUniqs m mFinal hExt
  | .act (.dec x) k =>
    exact collectCode_sound (U.erase x) k uniqs ctors jUniqs m mFinal hExt
  | .bind x r k =>
    constructor
    · intro arr args hr htrue
      cases hu : U.contains arr with
      | true => rfl
      | false =>
        exfalso
        have h1 : (recordBind m x (isUniqArrSetRhs U r)).get? x = some false := by
          simp only [hr, isUniqArrSetRhs, hu]
          exact recordBind_self_false m x
        have hcol := collectCode_preserves_false (stepUniqBind U x r uniqs ctors) k uniqs ctors jUniqs _ h1
        have hfalse := hExt x hcol
        rw [htrue] at hfalse; cases hfalse
    · exact collectCode_sound (stepUniqBind U x r uniqs ctors) k uniqs ctors jUniqs
        (recordBind m x (isUniqArrSetRhs U r)) mFinal hExt
  | .ensureUnique dst src k =>
    exact collectCode_sound (Src.NatSet.insert (U.erase src) dst) k uniqs ctors jUniqs (recordBind m dst false) mFinal hExt
  | .reset _ x _ _ _ k =>
    exact collectCode_sound (U.erase x) k uniqs ctors jUniqs m mFinal hExt
  | .reuse x _ _ args _ k =>
    exact collectCode_sound ((eraseArgs U args).insert x) k uniqs ctors jUniqs (recordBind m x false) mFinal hExt
  | .dropSlot _ k =>
    exact collectCode_sound U k uniqs ctors jUniqs m mFinal hExt
  | .jp j ps _ _ body k =>
    constructor
    · apply collectCode_sound (joinEntryUniq ps (jUniqs.getD j [])) body uniqs ctors jUniqs m mFinal
      intro y hy
      exact hExt y (collectCode_preserves_false U k uniqs ctors jUniqs _ hy)
    · exact collectCode_sound U k uniqs ctors jUniqs
        (collectCode (joinEntryUniq ps (jUniqs.getD j [])) body uniqs ctors jUniqs m) mFinal hExt
  | .case _ alts d =>
    constructor
    · apply collectAlts_sound U alts uniqs ctors jUniqs m mFinal
      intro y hy
      exact hExt y (collectOpt_preserves_false U d uniqs ctors jUniqs _ hy)
    · exact collectOpt_sound U d uniqs ctors jUniqs
        (collectAlts U alts uniqs ctors jUniqs m) mFinal hExt
  | .jmp .. | .ret .. | .tcall .. | .trap => trivial

theorem collectAlts_sound (U : Src.NatSet) (alts : List Own.Plain.Alt)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m mFinal : UniqSetMap)
    (hExt : ∀ y, (collectAlts U alts uniqs ctors jUniqs m).get? y = some false →
      mFinal.get? y = some false) :
    UniqSetsOkAlts uniqs ctors jUniqs mFinal U alts := by
  match alts with
  | [] => trivial
  | .mk _ body :: rest =>
    constructor
    · apply collectCode_sound U body uniqs ctors jUniqs m mFinal
      intro y hy
      exact hExt y (collectAlts_preserves_false U rest uniqs ctors jUniqs _ hy)
    · exact collectAlts_sound U rest uniqs ctors jUniqs
        (collectCode U body uniqs ctors jUniqs m) mFinal hExt

theorem collectOpt_sound (U : Src.NatSet) (d : Option Own.Plain.Code)
    (uniqs : UniqSigs) (ctors : List Lam.CtorInfo) (jUniqs : JUniq) (m mFinal : UniqSetMap)
    (hExt : ∀ y, (collectOpt U d uniqs ctors jUniqs m).get? y = some false →
      mFinal.get? y = some false) :
    UniqSetsOkOpt uniqs ctors jUniqs mFinal U d := by
  match d with
  | none => trivial
  | some c => exact collectCode_sound U c uniqs ctors jUniqs m mFinal hExt
end

/-- Entry-point soundness for `collectFun`. -/
theorem collectFun_sound (fd : Fir.Fun) (body : Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (selfBorrows : List Bool := [])
    (uniqs : UniqSigs := .leaf) (selfUniq : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (allowUniqReset : Bool := true) :
    let U0 := funEntryUniq (fd.params.map (·.1)) selfBorrows selfUniq.1
    let jUniqs := effectiveJUniq fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset
    UniqSetsOk uniqs ctors jUniqs
      (collectFun fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset) U0 body := by
  dsimp only [collectFun]
  exact collectCode_sound _ body uniqs ctors _ .leaf _ (fun _ h => h)

private theorem foldl_collectProgram_get?_not_mem (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (allowUniqReset : Bool) (fs : List Nat) (acc : ProgramUniqSets) {f : Nat} (hnot : f ∉ fs) :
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
    exact ProgramUniqSets.get?_insert_ne _ _ hne

private theorem foldl_collectProgram_get? (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (allowUniqReset : Bool) (fs : List Nat) (hnodup : fs.Nodup) (acc : ProgramUniqSets)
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
      simp only [hfd, hbody, ProgramUniqSets.get?_insert_self]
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

/-- Program-level soundness for `collectProgram`. -/
theorem collectProgram_sound (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf)
    {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    (hf : f < F.size) (hfd : F.fun? f = some fd) (hbody : bodies.get? f = some body) :
    let allowUniqReset := !Own.Plain.mapHasEnsureUnique bodies
    let U0 := funEntryUniq (fd.params.map (·.1)) (borrows.getD f []) (uniqs.getD f ([], false)).1
    let jUniqs := effectiveJUniq fd body borrows (borrows.getD f []) uniqs
      (uniqs.getD f ([], false)) F.ctors F.known allowUniqReset
    UniqSetsOk uniqs F.ctors jUniqs
      ((collectProgram F bodies borrows uniqs).getD f .leaf) U0 body := by
  have hget := collectProgram_get? F bodies borrows uniqs hf hfd hbody
  have hget' : (collectProgram F bodies borrows uniqs).sets.get? f = some _ := hget
  simp only [ProgramUniqSets.getD, Src.NatMap.getD, hget', Option.getD_some]
  exact collectFun_sound fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
    F.ctors F.known (!Own.Plain.mapHasEnsureUnique bodies)

/-! ### Linking `U` to `Own.Plain.Ctx` (`UOk`) -/

/-- Every variable in `U` is either statically immediate (traps on `arrSet`) or statically
guaranteed unique (`Γ.isUniq x = true`, hence `rc = 1, mode = .dyn` on any heap cell). -/
def UOk (Γ : Ctx) (U : Src.NatSet) : Prop :=
  ∀ x, U.contains x = true → Γ.isImm x = true ∨ Γ.isUniq x = true

private theorem natMap_get?_erase {α : Type} (m : Src.NatMap α) (k k' : Nat) :
    (m.erase k).get? k' = if k' = k then none else m.get? k' :=
  Src.NatMap.get?_setF (k + 1) m k none k' (Nat.lt_succ_self k)

private theorem natSet_contains_erase (s : Src.NatSet) (k k' : Nat) :
    (s.erase k).contains k' = (decide (k' ≠ k) && s.contains k') := by
  simp only [Src.NatMap.contains, natMap_get?_erase]
  by_cases h : k' = k <;> simp [h]

private theorem natSet_contains_insert (s : Src.NatSet) (k k' : Nat) :
    (Src.NatSet.insert s k).contains k' = (decide (k' = k) || s.contains k') := by
  simp only [Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert]
  by_cases h : k' = k <;> simp [h]

theorem UOk.funEntry (params : List Fir.Var) (selfBorrows selfUniq : List Bool) :
    UOk (Ctx.entryWith params selfBorrows selfUniq) (funEntryUniq params selfBorrows selfUniq) :=
  fun _ hx => Or.inr hx

private theorem mem_of_ofList_unit {xs : List Nat} {x : Nat} :
    ∀ {acc : Src.NatSet},
      ((xs.map (·, ())).foldl (fun m p => Src.NatMap.insert m p.1 p.2) acc).contains x = true →
      x ∈ xs ∨ acc.contains x = true := by
  induction xs with
  | nil => intro acc h; exact Or.inr h
  | cons a rest ih =>
    intro acc h
    simp only [List.map_cons, List.foldl_cons] at h
    rcases ih h with hmem | hacc
    · exact Or.inl (List.mem_cons_of_mem _ hmem)
    · simp only [Src.NatMap.contains, Src.NatMap.get?_insert] at hacc
      by_cases he : x = a
      · exact Or.inl (he ▸ List.mem_cons_self)
      · simp only [he, ↓reduceIte] at hacc; exact Or.inr hacc

theorem UOk.joinEntry {Γ : Ctx} {params : List Fir.Var} {us : List Bool}
    (h : ∀ p ∈ Ctx.entryUniqueParams params us, Γ.isUniq p = true) :
    UOk Γ (joinEntryUniq params us) := by
  intro x hx
  unfold joinEntryUniq Src.NatMap.ofList at hx
  rcases mem_of_ofList_unit hx with hmem | hleaf
  · exact Or.inr (h x hmem)
  · simp [Src.NatMap.contains, Src.NatMap.get?] at hleaf

theorem UOk.setCtor {Γ : Ctx} {U : Src.NatSet} (h : UOk Γ U) (x : Fir.Var) (key : Key.CtorKey) :
    UOk (Γ.setCtor x key) U := h

theorem UOk.release {Γ : Ctx} {U : Src.NatSet} (h : UOk Γ U) :
    UOk Γ.release U := h

theorem UOk.addOwn {Γ : Ctx} {U : Src.NatSet} (h : UOk Γ U) (x n : Nat) :
    UOk (Γ.addOwn x n) U := h

theorem UOk.addUniqOwn {Γ : Ctx} {U : Src.NatSet} (h : UOk Γ U) (x : Fir.Var) :
    UOk (Γ.addUniqOwn x) (Src.NatSet.insert U x) := by
  intro z hz
  rw [natSet_contains_insert, Bool.or_eq_true, decide_eq_true_eq] at hz
  rcases hz with rfl | hz
  · exact Or.inr (by simp [Ctx.addUniqOwn, Ctx.addOwn, Ctx.isUniq, natSet_contains_insert])
  · rcases h z hz with hi | hu
    · exact Or.inl hi
    · exact Or.inr (by
        simp only [Ctx.addUniqOwn, Ctx.addOwn, Ctx.isUniq, natSet_contains_insert, Bool.or_eq_true] at hu ⊢
        exact Or.inr hu)

theorem UOk.setImm {Γ : Ctx} {U : Src.NatSet} (h : UOk Γ U) (x : Fir.Var) :
    UOk (Γ.setImm x) (Src.NatSet.insert U x) := by
  intro z hz
  rw [natSet_contains_insert, Bool.or_eq_true, decide_eq_true_eq] at hz
  rcases hz with rfl | hz
  · exact Or.inl (by simp [Ctx.setImm, Ctx.isImm, natSet_contains_insert])
  · by_cases hzx : z = x
    · subst hzx; exact Or.inl (by simp [Ctx.setImm, Ctx.isImm, natSet_contains_insert])
    · rcases h z hz with hi | hu
      · exact Or.inl (by
          simp only [Ctx.setImm, Ctx.isImm, natSet_contains_insert, Bool.or_eq_true] at hi ⊢
          exact Or.inr hi)
      · exact Or.inr (by
          simp only [Ctx.setImm, Ctx.isUniq, natSet_contains_erase, Bool.and_eq_true,
            decide_eq_true_eq] at hu ⊢
          exact ⟨hzx, hu⟩)

theorem UOk.setImmUniq {Γ : Ctx} {U : Src.NatSet} (h : UOk Γ U) (x : Fir.Var) :
    UOk (Γ.setImmUniq x) (Src.NatSet.insert U x) := by
  intro z hz
  rw [natSet_contains_insert, Bool.or_eq_true, decide_eq_true_eq] at hz
  rcases hz with rfl | hz
  · exact Or.inl (by simp [Ctx.setImmUniq, Ctx.setImm, Ctx.isImm, natSet_contains_insert])
  · by_cases hzx : z = x
    · subst hzx; exact Or.inl (by simp [Ctx.setImmUniq, Ctx.setImm, Ctx.isImm, natSet_contains_insert])
    · rcases h z hz with hi | hu
      · exact Or.inl (by
          simp only [Ctx.setImmUniq, Ctx.setImm, Ctx.isImm, natSet_contains_insert, Bool.or_eq_true] at hi ⊢
          exact Or.inr hi)
      · exact Or.inr (by
          simp only [Ctx.setImmUniq, Ctx.setImm, Ctx.isUniq, natSet_contains_insert,
            Bool.or_eq_true] at hu ⊢
          exact Or.inr hu)

theorem UOk.mono {Γ : Ctx} {U U' : Src.NatSet} (h : UOk Γ U)
    (hsub : ∀ z, U'.contains z = true → U.contains z = true) : UOk Γ U' :=
  fun z hz => h z (hsub z hz)

theorem UOk.erase {Γ : Ctx} {U : Src.NatSet} (h : UOk Γ U) (x : Fir.Var) :
    UOk Γ (U.erase x) := fun z hz => by
  rw [natSet_contains_erase, Bool.and_eq_true] at hz
  exact h z hz.2

theorem UOk.take {Γ Γ' : Ctx} {U : Src.NatSet} {x : Fir.Var}
    (ht : Γ.take x = .ok Γ') (h : UOk Γ U) :
    UOk Γ' (U.erase x) := by
  intro z hz
  rw [natSet_contains_erase, Bool.and_eq_true, decide_eq_true_eq] at hz
  unfold Ctx.take at ht
  split at ht
  · cases ht; exact h z hz.2
  · cases ho : Γ.own.get? x with
    | none =>
      simp only [ho] at ht
      repeat (split at ht <;> try cases ht)
    | some n =>
      cases n with
      | zero =>
        simp only [ho] at ht
        repeat (split at ht <;> try cases ht)
      | succ n =>
        simp only [ho, Except.ok.injEq] at ht; subst ht
        rcases h z hz.2 with hi | hu
        · exact Or.inl hi
        · exact Or.inr (by
            simp only [Ctx.isUniq, natSet_contains_erase, Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
            exact ⟨hz.1, hu⟩)

theorem UOk.takeArg {Γ Γ' : Ctx} {U : Src.NatSet} {a : Fir.Arg}
    (ht : Γ.takeArg a = .ok Γ') (h : UOk Γ U) :
    UOk Γ' (eraseArgs U [a]) := by
  cases a with
  | var y => exact h.take ht
  | lit _ | erased => cases ht; exact h

theorem UOk.takeArgs {Γ Γ' : Ctx} {U : Src.NatSet} {args : List Fir.Arg}
    (ht : Γ.takeArgs args = .ok Γ') (h : UOk Γ U) :
    UOk Γ' (eraseArgs U args) := by
  induction args generalizing Γ U with
  | nil => cases ht; exact h
  | cons a rest ih =>
    unfold Ctx.takeArgs at ht
    cases h1 : Γ.takeArg a with
    | error _ => simp [h1, bind, Except.bind] at ht
    | ok Γ₁ =>
      simp only [h1, bind, Except.bind] at ht
      cases a with
      | var y => exact ih ht (h.take h1)
      | lit _ | erased => cases h1; exact ih ht h

theorem UOk.takeOwnedUniqueArgs {Γ Γ' : Ctx} {U : Src.NatSet}
    {bs us : List Bool} {args : List Fir.Arg}
    (ht : Γ.takeOwnedUniqueArgs bs us args = .ok Γ') (h : UOk Γ U) :
    UOk Γ' (eraseArgs U args) := by
  induction args generalizing Γ U bs us with
  | nil => cases ht; exact h
  | cons a rest ih =>
    cases bs with
    | nil =>
      cases us with
      | nil =>
        unfold Ctx.takeOwnedUniqueArgs at ht
        cases h1 : Γ.takeArg a with
        | error _ => simp [h1, bind, Except.bind] at ht
        | ok Γ₁ =>
          simp only [h1, bind, Except.bind] at ht
          cases a with
          | var y => exact ih ht (h.take h1)
          | lit _ | erased => cases h1; exact ih ht h
      | cons u us' =>
        cases u with
        | false =>
          unfold Ctx.takeOwnedUniqueArgs at ht
          cases h1 : Γ.takeArg a with
          | error _ => simp [h1, bind, Except.bind] at ht
          | ok Γ₁ =>
            simp only [h1, bind, Except.bind] at ht
            cases a with
            | var y => exact ih ht (h.take h1)
            | lit _ | erased => cases h1; exact ih ht h
        | true =>
          unfold Ctx.takeOwnedUniqueArgs at ht
          cases a with
          | var y =>
            dsimp only at ht
            cases hu : Γ.isUniq y with
            | false => simp [hu, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ht
            | true =>
              simp only [hu, ↓reduceIte, bind, Except.bind] at ht
              cases h1 : Γ.take y with
              | error _ => simp [h1] at ht
              | ok Γ₁ => simp only [h1] at ht; exact ih ht (h.take h1)
          | lit _ | erased => exact ih ht h
    | cons b bs' =>
      cases b with
      | true =>
        unfold Ctx.takeOwnedUniqueArgs at ht
        cases a with
        | var y =>
          cases us with
          | nil => exact ih ht (h.erase y)
          | cons _ _ => exact ih ht (h.erase y)
        | lit _ | erased =>
          cases us with
          | nil => exact ih ht h
          | cons _ _ => exact ih ht h
      | false =>
        cases us with
        | nil =>
          unfold Ctx.takeOwnedUniqueArgs at ht
          cases h1 : Γ.takeArg a with
          | error _ => simp [h1, bind, Except.bind] at ht
          | ok Γ₁ =>
            simp only [h1, bind, Except.bind] at ht
            cases a with
            | var y => exact ih ht (h.take h1)
            | lit _ | erased => cases h1; exact ih ht h
        | cons u us' =>
          cases u with
          | false =>
            unfold Ctx.takeOwnedUniqueArgs at ht
            cases h1 : Γ.takeArg a with
            | error _ => simp [h1, bind, Except.bind] at ht
            | ok Γ₁ =>
              simp only [h1, bind, Except.bind] at ht
              cases a with
              | var y => exact ih ht (h.take h1)
              | lit _ | erased => cases h1; exact ih ht h
          | true =>
            unfold Ctx.takeOwnedUniqueArgs at ht
            cases a with
            | var y =>
              dsimp only at ht
              cases hu : Γ.isUniq y with
              | false => simp [hu, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ht
              | true =>
                simp only [hu, ↓reduceIte, bind, Except.bind] at ht
                cases h1 : Γ.take y with
                | error _ => simp [h1] at ht
                | ok Γ₁ => simp only [h1] at ht; exact ih ht (h.take h1)
            | lit _ | erased => exact ih ht h

private theorem eraseArgs_contains_not_var {U : Src.NatSet} {args : List Fir.Arg} {z : Fir.Var}
    (hz : (eraseArgs U args).contains z = true) :
    U.contains z = true ∧ Fir.Arg.var z ∉ args := by
  induction args generalizing U with
  | nil => exact ⟨hz, by simp⟩
  | cons a rest ih =>
    cases a with
    | var y =>
      obtain ⟨h1, h2⟩ := ih (U := U.erase y) hz
      rw [natSet_contains_erase, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ⟨h1.2, by simp [h1.1, h2]⟩
    | lit _ | erased =>
      obtain ⟨h1, h2⟩ := ih hz
      exact ⟨h1, by simp [h2]⟩

private theorem clearBorrowedUniq_preserves {Γ : Ctx} {bs : List Bool} {args : List Fir.Arg}
    {z : Fir.Var} (hnot : Fir.Arg.var z ∉ args) :
    (Γ.clearBorrowedUniq bs args).isImm z = Γ.isImm z ∧
    (Γ.clearBorrowedUniq bs args).isUniq z = Γ.isUniq z := by
  induction args generalizing Γ bs with
  | nil => cases bs <;> exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    have hnot' : Fir.Arg.var z ∉ rest := fun hm => hnot (List.mem_cons_of_mem _ hm)
    cases bs with
    | nil => simp [Ctx.clearBorrowedUniq]
    | cons b bs' =>
      cases b with
      | false => simpa [Ctx.clearBorrowedUniq] using ih (Γ := Γ) (bs := bs') hnot'
      | true =>
        cases a with
        | var y =>
          have hne : z ≠ y := fun he => hnot (he ▸ List.mem_cons_self)
          have hih := ih (Γ := if Γ.isImm y then Γ else Γ.clearUniq y) (bs := bs') hnot'
          cases hi : Γ.isImm y with
          | true =>
            simp only [Ctx.clearBorrowedUniq, hi, ↓reduceIte] at hih ⊢
            exact hih
          | false =>
            simp only [Ctx.clearBorrowedUniq, hi, Bool.false_eq_true, ↓reduceIte] at hih ⊢
            refine ⟨hih.1, hih.2.trans ?_⟩
            simp [Ctx.clearUniq, Ctx.isUniq, natSet_contains_erase, hne]
        | lit _ | erased => simpa [Ctx.clearBorrowedUniq] using ih (Γ := Γ) (bs := bs') hnot'

theorem UOk.takeConsumed {Γ Γ' : Ctx} {U : Src.NatSet}
    {uses : List Own.Plain.ArgUse} {args : List Fir.Arg}
    (ht : Own.Plain.takeConsumed Γ uses args = .ok Γ') (h : UOk Γ U) :
    UOk Γ' (eraseConsumed U uses args) := by
  induction uses generalizing Γ U args with
  | nil =>
    cases args <;> simp [Own.Plain.takeConsumed, eraseConsumed] at ht ⊢ <;> (subst ht; exact h)
  | cons u us ih =>
    cases args with
    | nil => simp [Own.Plain.takeConsumed, eraseConsumed] at ht ⊢; subst ht; exact h
    | cons a as =>
      cases u with
      | consume =>
        cases a with
        | var y =>
          unfold Own.Plain.takeConsumed at ht
          cases h1 : Γ.take y with
          | error _ => simp [h1, bind, Except.bind] at ht
          | ok Γ₁ => simp only [h1, bind, Except.bind] at ht; exact ih ht (h.take h1)
        | lit _ | erased => exact ih ht h
      | read | imm => exact ih ht h

theorem UOk.markImm {Γ : Ctx} {U : Src.NatSet}
    {uses : List Own.Plain.ArgUse} {args : List Fir.Arg} (h : UOk Γ U) :
    UOk (Own.Plain.markImm Γ uses args) U := by
  induction uses generalizing Γ args with
  | nil => cases args <;> exact h
  | cons u us ih =>
    cases args with
    | nil => simpa [Own.Plain.markImm] using h
    | cons a as =>
      cases u with
      | imm =>
        cases a with
        | var y =>
          apply ih
          exact (h.setImmUniq y).mono (fun z hz => by simp [natSet_contains_insert, hz])
        | lit _ | erased => exact ih h
      | read | consume => exact ih h

theorem UOk.inc {Γ Γ' : Ctx} {U : Src.NatSet} {x n : Nat}
    (hi : Γ.inc x n = .ok Γ') (h : UOk Γ U) :
    UOk Γ' (U.erase x) := by
  intro z hz
  rw [natSet_contains_erase, Bool.and_eq_true, decide_eq_true_eq] at hz
  unfold Ctx.inc at hi
  split at hi; · cases hi
  split at hi; · cases hi; exact h z hz.2
  split at hi
  · cases hi
    rcases h z hz.2 with himm | hu
    · exact Or.inl himm
    · exact Or.inr (by
        simp only [Ctx.addOwn, Ctx.clearUniq, Ctx.isUniq, natSet_contains_erase,
          Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
        exact ⟨hz.1, hu⟩)
  split at hi
  · cases hi
    rcases h z hz.2 with himm | hu
    · exact Or.inl himm
    · exact Or.inr (by
        simp only [Ctx.addOwn, Ctx.clearUniq, Ctx.isUniq, natSet_contains_erase,
          Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
        exact ⟨hz.1, hu⟩)
  split at hi
  · cases hi
    rcases h z hz.2 with himm | hu
    · exact Or.inl himm
    · exact Or.inr (by
        simp only [Ctx.addOwn, Ctx.isUniq, natSet_contains_erase,
          Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
        exact ⟨hz.1, hu⟩)
  split at hi <;> cases hi

theorem UOk.dec {Γ Γ' : Ctx} {U : Src.NatSet} {x : Fir.Var}
    (hd : Γ.dec x = .ok Γ') (h : UOk Γ U) :
    UOk Γ' (U.erase x) := by
  unfold Ctx.dec at hd
  cases ht : Γ.take x with
  | error _ => simp [ht] at hd
  | ok Γ₁ => simp only [ht, Except.ok.injEq] at hd; subst hd; exact (h.take ht).release

theorem UOk.ensureUnique {Γ Γ' : Ctx} {U : Src.NatSet} {dst src : Fir.Var}
    (he : Γ.ensureUnique dst src = .ok Γ') (h : UOk Γ U) :
    UOk Γ' (Src.NatSet.insert (U.erase src) dst) := by
  unfold Ctx.ensureUnique at he
  cases hk : Γ.known dst with
  | true =>
    simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at he
    cases he
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at he
    cases hi : Γ.isImm src with
    | true =>
      simp only [hi, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at he; subst he
      cases Γ.isUniq src
      · exact (h.erase src).setImm dst
      · exact (h.erase src).setImmUniq dst
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at he
      cases ht : Γ.take src with
      | error _ => simp [ht, bind, Except.bind] at he
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he; subst he
        exact (h.take ht).release.addUniqOwn dst

theorem UOk.bindStep {Γ Γ' : Ctx} {U : Src.NatSet} {x : Fir.Var} {r : Fir.Rhs}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {ctors : List Lam.CtorInfo}
    (hb : bindStep Γ x r borrows uniqs ctors = .ok Γ')
    (h : UOk Γ U)
    (hUniqTok : ∀ y, Γ.isUniq y = true → Γ.isImm y = false → Γ.tokens y = 1 ∧ Γ.isPbrw y = false) :
    UOk Γ' (stepUniqBind U x r uniqs ctors) := by
  cases r with
  | prim op args =>
    unfold Own.Plain.bindStep Own.Plain.primStep at hb
    simp only [stepUniqBind]
    cases hneed : Γ.needArgs args with
    | error _ => simp [hneed, bind, Except.bind] at hb
    | ok u =>
      cases u
      simp only [hneed, bind, Except.bind] at hb
      cases htc : Own.Plain.takeConsumed Γ (Own.Plain.primSig ctors op args.length).args args with
      | error _ => simp [htc] at hb
      | ok Γ₁ =>
        simp only [htc] at hb
        cases hcr : Own.Plain.checkRead Γ₁ (Own.Plain.primSig ctors op args.length).args args with
        | error _ => simp [hcr] at hb
        | ok u2 =>
          cases u2
          simp only [hcr] at hb
          have h2 : UOk (Own.Plain.markImm Γ₁ (Own.Plain.primSig ctors op args.length).args args)
              (eraseConsumed U (Own.Plain.primSig ctors op args.length).args args) :=
            (h.takeConsumed htc).markImm
          have h3 : UOk (if (Own.Plain.primSig ctors op args.length).release
              then (Own.Plain.markImm Γ₁ (Own.Plain.primSig ctors op args.length).args args).release
              else Own.Plain.markImm Γ₁ (Own.Plain.primSig ctors op args.length).args args)
              (eraseConsumed U (Own.Plain.primSig ctors op args.length).args args) := by
            split
            · exact h2.release
            · exact h2
          cases hres : (Own.Plain.primSig ctors op args.length).result with
          | imm =>
            simp only [hres, pure, Except.pure, Except.ok.injEq] at hb; subst hb
            exact h3.setImmUniq x
          | fresh b =>
            cases b with
            | true =>
              simp only [hres, pure, Except.pure, Except.ok.injEq] at hb; subst hb
              exact h3.addUniqOwn x
            | false =>
              simp only [hres, pure, Except.pure, Except.ok.injEq] at hb; subst hb
              exact (h3.erase x).addOwn x 1
          | borrowed _ =>
            simp only [hres, pure, Except.pure, Except.ok.injEq] at hb; subst hb
            exact h3.erase x
  | arg a =>
    cases a with
    | var y =>
      unfold Own.Plain.bindStep Own.Plain.bindCtx at hb
      simp only [stepUniqBind]
      cases himm : Γ.isImm y with
      | true =>
        simp only [himm, ↓reduceIte, Except.ok.injEq] at hb; subst hb
        have hsub : ∀ z, (if U.contains y then Src.NatSet.insert (U.erase y) x else U.erase x).contains z = true →
            (Src.NatSet.insert U x).contains z = true := by
          intro z hz
          split at hz
          · rw [natSet_contains_insert, Bool.or_eq_true, decide_eq_true_eq] at hz ⊢
            rcases hz with rfl | hz
            · exact Or.inl rfl
            · rw [natSet_contains_erase, Bool.and_eq_true] at hz; exact Or.inr hz.2
          · rw [natSet_contains_erase, Bool.and_eq_true] at hz
            rw [natSet_contains_insert, Bool.or_eq_true]; exact Or.inr hz.2
        cases Γ.isUniq y
        · exact (h.setImm x).mono hsub
        · exact (h.setImmUniq x).mono hsub
      | false =>
        simp only [himm, Bool.false_eq_true, ↓reduceIte] at hb
        cases hpbrw : ((Γ.tokens y == 0) && Γ.isPbrw y) with
        | true =>
          simp only [hpbrw, ↓reduceIte, Except.ok.injEq] at hb; subst hb
          have hyNotU : U.contains y = false := by
            cases hyU : U.contains y with
            | false => rfl
            | true =>
              rcases h y hyU with hi | hu
              · rw [himm] at hi; cases hi
              · have ⟨htok, _⟩ := hUniqTok y hu himm
                simp [htok] at hpbrw
          simp only [hyNotU, Bool.false_eq_true, ↓reduceIte]
          exact h.erase x
        | false =>
          simp only [hpbrw, Bool.false_eq_true, ↓reduceIte] at hb
          cases ht : Γ.take y with
          | error _ => simp [ht, bind, Except.bind] at hb
          | ok Γ₁ =>
            simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb; subst hb
            cases hyU : U.contains y with
            | true =>
              simp only [↓reduceIte]
              rcases h y hyU with hi | hu
              · rw [himm] at hi; cases hi
              · have ⟨htok, _⟩ := hUniqTok y hu himm
                simp only [hu, htok, beq_self_eq_true, Bool.and_true, ↓reduceIte]
                exact (h.take ht).addUniqOwn x
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hsub : ∀ z, (U.erase x).contains z = true → (U.erase y).contains z = true := by
                intro z hz
                rw [natSet_contains_erase, Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
                refine ⟨fun he => by subst he; rw [hyU] at hz; exact Bool.false_ne_true hz.2, hz.2⟩
              cases (Γ.isUniq y && (Γ.tokens y == 1))
              · exact ((h.take ht).mono hsub).addOwn x 1
              · exact ((h.take ht).addUniqOwn x).mono (fun z hz => by
                  rw [natSet_contains_insert, Bool.or_eq_true]; exact Or.inr (hsub z hz))
    | lit _ | erased =>
      unfold Own.Plain.bindStep Own.Plain.bindCtx at hb
      simp only [Except.ok.injEq] at hb; subst hb
      simp only [stepUniqBind]
      exact h.setImmUniq x
  | ctor c args =>
    unfold Own.Plain.bindStep Own.Plain.bindCtx at hb
    simp only [stepUniqBind]
    cases hz0 : (c.arity == 0) with
    | true =>
      simp only [hz0, ↓reduceIte, Except.ok.injEq] at hb; subst hb
      have hsub : ∀ z, (Src.NatSet.insert (eraseArgs U args) x).contains z = true →
          (Src.NatSet.insert U x).contains z = true := by
        intro z hz
        rw [natSet_contains_insert, Bool.or_eq_true, decide_eq_true_eq] at hz ⊢
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (eraseArgs_contains_not_var hz).1
      cases Own.Plain.ctor0Valid ctors c
      · exact (h.setImm x).mono hsub
      · exact (h.setImmUniq x).mono hsub
    | false =>
      simp only [hz0, Bool.false_eq_true, ↓reduceIte] at hb
      cases ht : Γ.takeArgs args with
      | error _ => simp [ht, bind, Except.bind] at hb
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb; subst hb
        exact (h.takeArgs ht).addUniqOwn x
  | call f args =>
    unfold Own.Plain.bindStep Own.Plain.bindCtx at hb
    simp only [stepUniqBind]
    cases ht : Γ.takeOwnedUniqueArgs (borrows.getD f []) (uniqs.getD f ([], false)).1 args with
    | error _ => simp [ht, bind, Except.bind] at hb
    | ok Γ₁ =>
      simp only [ht, bind, Except.bind] at hb
      cases hcb : Γ₁.checkCallBorrowed (borrows.getD f []) args with
      | error _ => simp [hcb] at hb
      | ok u =>
        cases u
        simp only [hcb, pure, Except.pure, Except.ok.injEq] at hb; subst hb
        have h1 : UOk Γ₁ (eraseArgs U args) := h.takeOwnedUniqueArgs ht
        have h2 : UOk (Γ₁.clearBorrowedUniq (borrows.getD f []) args).release (eraseArgs U args) := by
          intro z hz
          have hnot := (eraseArgs_contains_not_var hz).2
          have ⟨hI, hU⟩ := clearBorrowedUniq_preserves (Γ := Γ₁) (bs := borrows.getD f []) hnot
          rcases h1 z hz with hi | hu
          · exact Or.inl (by simpa [Ctx.release, Ctx.isImm] using hI.trans hi)
          · exact Or.inr (by simpa [Ctx.release, Ctx.isUniq] using hU.trans hu)
        cases (uniqs.getD f ([], false)).2 with
        | true => exact h2.addUniqOwn x
        | false => exact (h2.erase x).addOwn x 1
  | proj y key idx =>
    unfold Own.Plain.bindStep Own.Plain.bindCtx at hb
    simp only [stepUniqBind]
    cases hn : Γ.need y "projected" with
    | error _ => simp [hn, bind, Except.bind] at hb
    | ok u =>
      cases u
      simp only [hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb; subst hb
      cases Γ.isImm y
      · cases Γ.isPbrw y <;> exact h.erase x
      · exact (h.setImmUniq x).mono (fun z hz => by
          rw [natSet_contains_erase, Bool.and_eq_true] at hz
          rw [natSet_contains_insert, Bool.or_eq_true]; exact Or.inr hz.2)

/-- Helper predicate: whether a `Shape.Shape` statically certifies an array value (empty array
immediate `1` or live/static `ArrCell`), enabling fail-closed static-kind `ensureUnique`. -/
def isArrShape : Shape.Shape → Bool
  | .arr _ _ => true
  | _ => false

/-- Whether variable `x` in function `f` has a statically certified `.arr _ _` shape in `L`. -/
def isArrVar (L : Raw.ArrLayout) (f : Nat) (x : Fir.Var) : Bool :=
  isArrShape ((L.cert.fn f).var x)

/-! ## Section 2: Static `wrapSetUniq` & `wrapEnsureUniq` Runtime Wrappers (`+107..116`) -/

/-- Canonical 0..4 slot index for all 5 `ElemKind`s. -/
def elemKindIndex : ElemKind → Nat
  | .boxed => 0
  | .packed .w8 => 1
  | .packed .w32 => 2
  | .packed .w64 => 3
  | .packed .w16 => 4

theorem elemKindIndex_lt (k : ElemKind) : elemKindIndex k < 5 := by
  cases k with
  | boxed => decide
  | packed pw => cases pw <;> decide

theorem elemKindIndex_inj {k₁ k₂ : ElemKind} (h : elemKindIndex k₁ = elemKindIndex k₂) :
    k₁ = k₂ := by
  cases k₁ with
  | boxed =>
    cases k₂ with
    | boxed => rfl
    | packed pw => cases pw <;> simp [elemKindIndex] at h
  | packed pw₁ =>
    cases k₂ with
    | boxed => cases pw₁ <;> simp [elemKindIndex] at h
    | packed pw₂ => cases pw₁ <;> cases pw₂ <;> simp [elemKindIndex] at h ⊢

/-- Base `FunId` of the 5 static `wrapSetUniq` wrappers (`arrBase l + 107 = l.init + 110`). -/
def setUniqBase (l : Layout) : Lir.FunId := l.init + 110

/-- `FunId` of the static `wrapSetUniq` wrapper for `ElemKind` `k` (`arrBase l + 107..111`). -/
def setUniqId (l : Layout) (k : ElemKind) : Lir.FunId :=
  setUniqBase l + elemKindIndex k

/-- Base `FunId` of the 5 static `wrapEnsureUniq` wrappers (`arrBase l + 112 = l.init + 115`). -/
def ensureUniqBase (l : Layout) : Lir.FunId := l.init + 115

/-- `FunId` of the static `wrapEnsureUniq` wrapper for `ElemKind` `k` (`arrBase l + 112..116`). -/
def ensureUniqId (l : Layout) (k : ElemKind) : Lir.FunId :=
  ensureUniqBase l + elemKindIndex k

/-- Decode a `setUniqId` `FunId` back into its `ElemKind`. -/
def decodeSetUniqKind (l : Layout) (f : Lir.FunId) : Option ElemKind :=
  if f == setUniqId l .boxed then some .boxed
  else if f == setUniqId l (.packed .w8) then some (.packed .w8)
  else if f == setUniqId l (.packed .w32) then some (.packed .w32)
  else if f == setUniqId l (.packed .w64) then some (.packed .w64)
  else if f == setUniqId l (.packed .w16) then some (.packed .w16)
  else none

/-- Decode an `ensureUniqId` `FunId` back into its `ElemKind`. -/
def decodeEnsureUniqKind (l : Layout) (f : Lir.FunId) : Option ElemKind :=
  if f == ensureUniqId l .boxed then some .boxed
  else if f == ensureUniqId l (.packed .w8) then some (.packed .w8)
  else if f == ensureUniqId l (.packed .w32) then some (.packed .w32)
  else if f == ensureUniqId l (.packed .w64) then some (.packed .w64)
  else if f == ensureUniqId l (.packed .w16) then some (.packed .w16)
  else none

theorem decodeSetUniqKind_setUniqId (l : Layout) (k : ElemKind) :
    decodeSetUniqKind l (setUniqId l k) = some k := by
  cases k with
  | boxed => simp [decodeSetUniqKind]
  | packed pw =>
    cases pw <;> simp [decodeSetUniqKind, setUniqId, setUniqBase, elemKindIndex] <;> omega

theorem decodeEnsureUniqKind_ensureUniqId (l : Layout) (k : ElemKind) :
    decodeEnsureUniqKind l (ensureUniqId l k) = some k := by
  cases k with
  | boxed => simp [decodeEnsureUniqKind]
  | packed pw =>
    cases pw <;> simp [decodeEnsureUniqKind, ensureUniqId, ensureUniqBase, elemKindIndex] <;> omega

theorem decodeSetUniqKind_eq_some {l : Layout} {f : Lir.FunId} {k : ElemKind}
    (h : decodeSetUniqKind l f = some k) : f = setUniqId l k := by
  unfold decodeSetUniqKind at h
  split at h
  · cases h; exact beq_iff_eq.mp ‹_›
  · split at h
    · cases h; exact beq_iff_eq.mp ‹_›
    · split at h
      · cases h; exact beq_iff_eq.mp ‹_›
      · split at h
        · cases h; exact beq_iff_eq.mp ‹_›
        · split at h
          · cases h; exact beq_iff_eq.mp ‹_›
          · cases h

theorem decodeEnsureUniqKind_eq_some {l : Layout} {f : Lir.FunId} {k : ElemKind}
    (h : decodeEnsureUniqKind l f = some k) : f = ensureUniqId l k := by
  unfold decodeEnsureUniqKind at h
  split at h
  · cases h; exact beq_iff_eq.mp ‹_›
  · split at h
    · cases h; exact beq_iff_eq.mp ‹_›
    · split at h
      · cases h; exact beq_iff_eq.mp ‹_›
      · split at h
        · cases h; exact beq_iff_eq.mp ‹_›
        · split at h
          · cases h; exact beq_iff_eq.mp ‹_›
          · cases h

theorem sourceCount_le_setUniqId (l : Layout) (k : ElemKind) :
    l.sourceCount ≤ setUniqId l k := by
  simp only [setUniqId, setUniqBase, Layout.init, Layout.incProc]
  omega

theorem sourceCount_le_ensureUniqId (l : Layout) (k : ElemKind) :
    l.sourceCount ≤ ensureUniqId l k := by
  simp only [ensureUniqId, ensureUniqBase, Layout.init, Layout.incProc]
  omega

/-- Parameter raw-ness ABI for the 10 Pillar 3 static uniqueness wrappers (`+107..116`):
packed `wrapSetUniqRawK` (`+108..111`) takes `[none, some .w64, some pw]`; boxed `wrapSetUniq`
(`+107`) and all 5 `wrapEnsureUniq` (`+112..116`) take tagged arguments (`[]`). -/
def uniqRuntimeParamWidths (l : Layout) (g : Lir.FunId) : List (Option Src.Width) :=
  let base := setUniqBase l
  if base + 1 ≤ g && g < base + 5 then
    match g - base with
    | 1 => [none, some .w64, some .w8]
    | 2 => [none, some .w64, some .w32]
    | 3 => [none, some .w64, some .w64]
    | _ => [none, some .w64, some .w16]
  else []

/-- Boxed `@unique` `arrSet(arr, idx_tagged, val_tagged) -> arr`:
empty check, bounds check, in-place load-old + store-new, conditional `dec` of overwritten
heap element, ZERO `rc == 0` check and ZERO cold `Ops.set` call. -/
def wrapSetUniqBoxed (decFn : Lir.FunId) : Lir.Func where
  name := "rt_rc_arr_set_uniq"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    -- 0: empty check
    { term := .br .tnz .w64 (v 0) (i 1) (to 4) (to 1) },
    -- 1: decode idx by `ror (w - 1), 1` (a leaf-cell natural decodes `≥ 2^63`) + bounds check
    { body := #[
        .assign 6 (.bin .sub .w64 (v 1) (i 1)),
        .assign 3 (.bin .ror .w64 (v 6) (i 1)),
        .assign 4 (.load .w64 .zero (cellAddr 0 8))]
      term := .br .uge .w64 (v 3) (v 4) (to 4) (to 2) },
    -- 2: load old, store new, skip dec if odd immediate
    { body := #[
        .assign 5 (.load .w64 .zero (Ops.elemAt .boxed 0 3)),
        .store .w64 (Ops.elemAt .boxed 0 3) (v 2)]
      term := .br .tnz .w64 (v 5) (i 1) (to 5) (to 3) },
    -- 3: release overwritten heap element, return arr
    { body := #[.call [] decFn [v 5]]
      term := .ret [v 0]
      cold := true },
    -- 4: empty or out of range
    { term := .trap, cold := true },
    -- 5: overwritten value was immediate, return arr
    { term := .ret [v 0] }]

/-- Static packed `@unique` `arrSet(arr, idx_raw64, val_rawW) -> arr`:
empty check, bounds check, direct in-place `store k.width`, return `arr`.
ZERO `rc == 0` check, ZERO `shr 1`, ZERO cold call! -/
def wrapSetUniqRawK (k : ElemKind) : Lir.Func where
  name := s!"rt_rc_arr_set_uniq_raw{wrapKindSuffix k}"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    -- 0: empty check
    { term := .br .tnz .w64 (v 0) (i 1) (to 3) (to 1) },
    -- 1: bounds check
    { body := #[.assign 3 (.load .w64 .zero (cellAddr 0 8))]
      term := .br .uge .w64 (v 1) (v 3) (to 3) (to 2) },
    -- 2: direct in-place store, return arr
    { body := #[.store k.width (Ops.elemAt k 0 1) (v 2)]
      term := .ret [v 0] },
    -- 3: empty or out of range
    { term := .trap, cold := true }]

/-- Expected static `wrapSetUniq` LIR function for element kind `k`. -/
def wrapSetUniqFunc (decFn : Lir.FunId) : ElemKind → Lir.Func
  | .boxed => wrapSetUniqBoxed decFn
  | .packed pw => wrapSetUniqRawK (.packed pw)

/-- Static-kind `ensureUnique(arr) -> arr'`:
* odd immediate (empty array `1`) → return `arr` immediately;
* dynamic unique (`rc == 0` at `[arr + 4]`) → return `arr` immediately (99.9% taken);
* shared (`rc > 0`) or immortal `.rodata` (`rc = INT32_MIN < 0`) → clone via proved
  `Ops.extract k (arr, 0, |arr|)` and drop one ref on old `arr` via `Gen.decArr`. -/
def wrapEnsureUniq (t : ArrWrapperFns) (k : ElemKind) : Lir.Func where
  name := s!"rt_rc_arr_ensure_uniq{wrapKindSuffix k}"
  params := [0]
  results := 1
  blocks := #[
    -- 0: immediate (empty array `1`)? -> return as-is
    { term := .br .tnz .w64 (v 0) (i 1) (to 3 [v 0]) (to 1) },
    -- 1: unique (count word == 0)? -> return as-is
    { body := #[.assign 1 (.load .w32 .zero (cellAddr 0 4))]
      term := .br .eq .w32 (v 1) (i 0) (to 3 [v 0]) (to 2) },
    -- 2: shared or static/immortal: clone via Ops.extract(a, 0, |a|) + dec old
    { body := #[
        .call [2] t.size [v 0],
        .call [3] t.extract [v 0, i 0, v 2],
        .call [] t.ops.dec [v 0]]
      term := .jump (to 3 [v 3])
      cold := true },
    -- 3: return unique value
    { params := [4]
      term := .ret [v 4] }]

/-- Expected static `wrapEnsureUniq` LIR function for element kind `k`. -/
def wrapEnsureUniqFunc (sfns : ArrStaticFns) (k : ElemKind) : Lir.Func :=
  wrapEnsureUniq (sfns.forKind k) k

/-- All 10 Pillar 3 static uniqueness runtime wrappers appended after `arrPackedProcs`:
5 `wrapSetUniq` (`+107..111`) + 5 `wrapEnsureUniq` (`+112..116`). -/
def arrUniqProcs (decFn : Lir.FunId) (sfns : ArrStaticFns) : List Lir.Func :=
  [ wrapSetUniqFunc decFn .boxed,
    wrapSetUniqFunc decFn (.packed .w8),
    wrapSetUniqFunc decFn (.packed .w32),
    wrapSetUniqFunc decFn (.packed .w64),
    wrapSetUniqFunc decFn (.packed .w16),
    wrapEnsureUniqFunc sfns .boxed,
    wrapEnsureUniqFunc sfns (.packed .w8),
    wrapEnsureUniqFunc sfns (.packed .w32),
    wrapEnsureUniqFunc sfns (.packed .w64),
    wrapEnsureUniqFunc sfns (.packed .w16) ]

theorem arrUniqProcs_length (decFn : Lir.FunId) (sfns : ArrStaticFns) :
    (arrUniqProcs decFn sfns).length = 10 := rfl

theorem arrUniqProcs_getElem?_setUniq (decFn : Lir.FunId) (sfns : ArrStaticFns) (k : ElemKind) :
    (arrUniqProcs decFn sfns)[elemKindIndex k]? = some (wrapSetUniqFunc decFn k) := by
  cases k with
  | boxed => rfl
  | packed pw => cases pw <;> rfl

theorem arrUniqProcs_getElem?_ensureUniq (decFn : Lir.FunId) (sfns : ArrStaticFns) (k : ElemKind) :
    (arrUniqProcs decFn sfns)[5 + elemKindIndex k]? = some (wrapEnsureUniqFunc sfns k) := by
  cases k with
  | boxed => rfl
  | packed pw => cases pw <;> rfl

/-! ## Section 3: Inline Fast-Path Builders (for `ArrayInline.stepSingle`) -/

/-- Element address `[arr + idx * k.scale + 24]`. -/
def elemAddrK (k : ElemKind) (arr idx : Lir.VReg) : Lir.Addr :=
  { base := some (.v arr), index := some (idx, k.scale), disp := 24 }

/-- Number of closed blocks emitted by `expandArrSetUniq` (3 for packed, 5 for boxed). -/
def setUniqExtra (k : ElemKind) : Nat :=
  if k.isBoxed then 5 else 3

/-- Number of fresh temporary VRegs consumed by `expandArrSetUniq` (3 for packed, 5 for boxed). -/
def setUniqTemps (k : ElemKind) : Nat :=
  if k.isBoxed then 5 else 3

/-- Number of closed blocks emitted by `expandEnsureUniq` (always 3). -/
def ensureUniqExtra : Nat := 3

/-- Number of fresh temporary VRegs consumed by `expandEnsureUniq` (always 2). -/
def ensureUniqTemps : Nat := 2

/-- Inline expansion of static-kind `@unique` `arrSetUniq dst arr idx val k`:
* **Packed (`k = .packed pw`):** 3 blocks (`b0` empty, `b1` bounds, `bTrap`) falling straight into
  `contLbl` with `[store k.width [arr + 24 + k.scale*t0] tVal, dst := arr]` — **ZERO RC check,
  ZERO cold call, ZERO join block, ZERO phi param**!
* **Boxed (`k = .boxed`):** 5 blocks (`b0`, `b1`, `bStore`, `bDec`, `bTrap`) jumping to
  `joinLbl [dst]` — **ZERO RC check, ZERO cold `Ops.set` call**! -/
def expandArrSetUniq (decProc : Lir.FunId) (cold : Bool)
    (dst arr : Lir.VReg) (idx val : Lir.Arg) (k : ElemKind)
    (cur : Lir.Label) (nextTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    List Lir.Block × Lir.Label × Lir.VReg × List Lir.VReg × List Lir.Stmt :=
  let t0 := nextTmp
  let tVal := nextTmp + 1
  let tSz := nextTmp + 2
  if k.isBoxed then
    let tOld := nextTmp + 3
    let tX := nextTmp + 4
    let trapLbl := cur + 4
    let joinLbl := cur + 5
    let b0 : Lir.Block :=
      { params, body := (Lir.Stmt.assign tVal (.arg val) :: Lir.Stmt.assign t0 (.bin .ror .w64 (.v tX) (.imm 1)) ::
          Lir.Stmt.assign tX (.bin .sub .w64 idx (.imm 1)) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8))]
        term := .br .uge .w64 (.v t0) (.v tSz) ⟨trapLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let bStore : Lir.Block :=
      { body := #[
          Lir.Stmt.assign tOld (.load .w64 .zero (elemAddrK .boxed arr t0)),
          Lir.Stmt.store .w64 (elemAddrK .boxed arr t0) (.v tVal)]
        term := .br .tnz .w64 (.v tOld) (.imm 1) ⟨joinLbl, [.v arr]⟩ ⟨cur + 3, []⟩
        cold }
    let bDec : Lir.Block :=
      { body := #[Lir.Stmt.call [] decProc [.v tOld]]
        term := .jump ⟨joinLbl, [.v arr]⟩
        cold := true }
    let bTrap : Lir.Block :=
      { body := #[]
        term := .trap
        cold := true }
    ([b0, b1, bStore, bDec, bTrap], joinLbl, nextTmp + 5, [dst], [])
  else
    let trapLbl := cur + 2
    let contLbl := cur + 3
    let b0 : Lir.Block :=
      { params, body := (Lir.Stmt.assign tVal (.arg val) :: Lir.Stmt.assign t0 (.arg idx) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8))]
        term := .br .uge .w64 (.v t0) (.v tSz) ⟨trapLbl, []⟩ ⟨contLbl, []⟩
        cold }
    let bTrap : Lir.Block :=
      { body := #[]
        term := .trap
        cold := true }
    ([b0, b1, bTrap], contLbl, nextTmp + 3, [],
      [Lir.Stmt.assign dst (.arg (.v arr)),
       Lir.Stmt.store k.width (elemAddrK k arr t0) (.v tVal)])

/-- Inline 3-block expansion of `ensureUnique dst src` calling `wrapFn` (`ensureUniqId l k`) on
the cold `rc ≠ 0` branch (matches `StackRel.consColdRedirect` verbatim). -/
def expandEnsureUniq (cold : Bool) (dst src : Lir.VReg) (wrapFn : Lir.FunId)
    (cur : Lir.Label) (nextTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    List Lir.Block × Lir.Label × Lir.VReg × List Lir.VReg × List Lir.Stmt :=
  let tRc := nextTmp
  let tRes := nextTmp + 1
  let coldLbl := cur + 2
  let joinLbl := cur + 3
  let b0 : Lir.Block :=
    { params, body := acc.reverse.toArray
      term := .br .tnz .w64 (.v src) (.imm 1) ⟨joinLbl, [.v src]⟩ ⟨cur + 1, []⟩
      cold }
  let b1 : Lir.Block :=
    { body := #[Lir.Stmt.assign tRc (.load .w32 .zero (cellAddr src 4))]
      term := .br .eq .w32 (.v tRc) (.imm 0) ⟨joinLbl, [.v src]⟩ ⟨coldLbl, []⟩
      cold }
  let bCold : Lir.Block :=
    { body := #[Lir.Stmt.call [tRes] wrapFn [.v src]]
      term := .jump ⟨joinLbl, [.v tRes]⟩
      cold := true }
  ([b0, b1, bCold], joinLbl, nextTmp + 2, [dst], [])

theorem expandArrSetUniq_counts (decProc : Lir.FunId) (cold : Bool)
    (dst arr : Lir.VReg) (idx val : Lir.Arg) (k : ElemKind)
    (cur : Lir.Label) (nextTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    let res := expandArrSetUniq decProc cold dst arr idx val k cur nextTmp params acc
    res.1.length = setUniqExtra k ∧
    res.2.1 = cur + setUniqExtra k ∧
    res.2.2.1 = nextTmp + setUniqTemps k := by
  cases k with
  | boxed => simp [expandArrSetUniq, setUniqExtra, setUniqTemps, ElemKind.isBoxed]
  | packed pw => simp [expandArrSetUniq, setUniqExtra, setUniqTemps, ElemKind.isBoxed]

theorem expandEnsureUniq_counts (cold : Bool) (dst src : Lir.VReg) (wrapFn : Lir.FunId)
    (cur : Lir.Label) (nextTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    let res := expandEnsureUniq cold dst src wrapFn cur nextTmp params acc
    res.1.length = ensureUniqExtra ∧
    res.2.1 = cur + ensureUniqExtra ∧
    res.2.2.1 = nextTmp + ensureUniqTemps := by
  simp [expandEnsureUniq, ensureUniqExtra, ensureUniqTemps]

/-! ## Section 4: Unit `#guard` Tests -/

section Tests

private def testLayout : Layout := ⟨1, []⟩

-- 1. Decode round-trips & disjointness from all `+0..106` existing wrappers
#guard decodeSetUniqKind testLayout (setUniqId testLayout .boxed) == some .boxed
#guard decodeSetUniqKind testLayout (setUniqId testLayout (.packed .w8)) == some (.packed .w8)
#guard decodeSetUniqKind testLayout (setUniqId testLayout (.packed .w16)) == some (.packed .w16)
#guard decodeSetUniqKind testLayout (setUniqId testLayout (.packed .w32)) == some (.packed .w32)
#guard decodeSetUniqKind testLayout (setUniqId testLayout (.packed .w64)) == some (.packed .w64)

#guard decodeEnsureUniqKind testLayout (ensureUniqId testLayout .boxed) == some .boxed
#guard decodeEnsureUniqKind testLayout (ensureUniqId testLayout (.packed .w8)) == some (.packed .w8)
#guard decodeEnsureUniqKind testLayout (ensureUniqId testLayout (.packed .w16)) == some (.packed .w16)
#guard decodeEnsureUniqKind testLayout (ensureUniqId testLayout (.packed .w32)) == some (.packed .w32)
#guard decodeEnsureUniqKind testLayout (ensureUniqId testLayout (.packed .w64)) == some (.packed .w64)

#guard (List.range 107).all fun i =>
  (decodeSetUniqKind testLayout (testLayout.init + 3 + i)).isNone &&
  (decodeEnsureUniqKind testLayout (testLayout.init + 3 + i)).isNone

-- 2. Well-formedness (`splitCriticalEdges.check`) of all 10 runtime wrappers
private def stubProc (name : String) (nParams nRes : Nat) : Lir.Func where
  name
  params := List.range nParams
  results := nRes
  blocks := #[{ term := .ret (List.replicate nRes (.imm 1)) }]

private def testStaticFns : ArrStaticFns :=
  let ops : Ops.Fns :=
    { inc := 0, dec := 1, classFor := 0, classWords := 0, alloc := 0, copy := 0, incs := 0 }
  let boxed : ArrWrapperFns :=
    { ops, size := 2, get := 0, set := 0, push := 0, pop := 0, extract := 3,
      copySlice := 0, ofList := 0, consCell := 0, toList := 0 }
  let pk : IxCC.Rt.Rc.Array.PackedKindFns :=
    { ops, get := 0, set := 0, push := 0, pop := 0, extract := 3,
      copySlice := 0, ofList := 0, toList := 0 }
  { boxed, u8 := pk, u32 := pk, u64 := pk, u16 := pk }

private def testWrappersProg : Lir.Program :=
  let stubs := #[
    stubProc "stub_inc" 1 0,     -- 0
    stubProc "stub_dec" 1 0,     -- 1
    stubProc "stub_size" 1 1,    -- 2
    stubProc "stub_extract" 3 1  -- 3
  ]
  { funcs := stubs ++ (arrUniqProcs 1 testStaticFns).toArray
    main := 4 }

#guard testWrappersProg.splitCriticalEdges.check.isOk

-- 3. Well-formedness of inline `expandArrSetUniq` (packed + boxed) & `expandEnsureUniq`
private def mkInlineTestFunc (k : ElemKind) (useEnsure : Bool) : Lir.Func :=
  let (pre, cur1, tmp1, p1, acc1) :=
    if useEnsure then
      expandEnsureUniq false 3 0 9 0 10 [] []
    else
      expandArrSetUniq 1 false 3 0 (.v 1) (.v 2) k 0 10 [] []
  let tail : Lir.Block :=
    { params := p1, body := acc1.reverse.toArray, term := .ret [.v 3] }
  let _ := (cur1, tmp1)
  { name := "caller"
    params := [0, 1, 2]
    results := 1
    blocks := (pre ++ [tail]).toArray }

private def testInlineProg (k : ElemKind) (useEnsure : Bool) : Lir.Program :=
  { funcs := testWrappersProg.funcs.push (mkInlineTestFunc k useEnsure)
    main := testWrappersProg.funcs.size }

#guard (testInlineProg .boxed false).splitCriticalEdges.check.isOk
#guard (testInlineProg (.packed .w8) false).splitCriticalEdges.check.isOk
#guard (testInlineProg (.packed .w32) false).splitCriticalEdges.check.isOk
#guard (testInlineProg (.packed .w64) false).splitCriticalEdges.check.isOk
#guard (testInlineProg (.packed .w32) true).splitCriticalEdges.check.isOk

-- 4. `collectFun` replay tests across 5 ownership scenarios
private def mkDummyFun (ps : List Fir.Var) : Fir.Fun :=
  { key := .dispatch 0, params := ps.map (·, .tobj), body := .trap, vars := 20 }

-- 4a. Fresh unique array (`arrEmpty` -> `arrSet`) => unique
private def codeFreshUniq : Own.Plain.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)])
    (.bind 2 (.prim (.arr .set) [.var 1, .lit (.nat 0), .lit (.nat 7)])
      (.ret (.var 2)))

#guard (collectFun (mkDummyFun []) codeFreshUniq).get? 2 == some true

-- 4b. Non-unique parameter `0` -> `arrSet` => false
private def codeSharedParam : Own.Plain.Code :=
  .bind 1 (.prim (.arr .set) [.var 0, .lit (.nat 0), .lit (.nat 7)])
    (.ret (.var 1))

#guard (collectFun (mkDummyFun [0]) codeSharedParam).get? 1 == some false

-- 4c. `@unique` parameter `0` -> `arrSet` => true
#guard (collectFun (mkDummyFun [0]) codeSharedParam .leaf [] .leaf ([true], false)).get? 1 == some true

-- 4d. Recursive `jp` loop seeded with fresh `arrEmpty` -> `effectiveJUniq` propagates `@unique` -> `arrSet` unique!
private def codeLoopUniq : Own.Plain.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)])
    (.jp 0 [2] [] true
      (.bind 3 (.prim (.arr .set) [.var 2, .lit (.nat 0), .lit (.nat 42)])
        (.jmp 0 [.var 3]))
      (.jmp 0 [.var 1]))

#guard (collectFun (mkDummyFun []) codeLoopUniq).get? 3 == some true

-- 4e. `ensureUnique` on non-unique param `0` -> `arrSet` on `dst` => true!
private def codeEnsureUniq : Own.Plain.Code :=
  .ensureUnique 1 0
    (.bind 2 (.prim (.arr .set) [.var 1, .lit (.nat 0), .lit (.nat 7)])
      (.ret (.var 2)))

#guard (collectFun (mkDummyFun [0]) codeEnsureUniq).get? 2 == some true

-- 4e. Conflicting `case` arms binding the same var `5` (arm 1 unique, arm 2 shared) => conservatively false
private def codeConflictArms : Own.Plain.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)])
    (.case 0
      [.mk (.src 0)
        (.act (.dec 0)
          (.bind 5 (.prim (.arr .set) [.var 1, .lit (.nat 0), .lit (.nat 1)])
            (.ret (.var 5))))]
      (some
        (.act (.dec 1)
          (.bind 5 (.prim (.arr .set) [.var 0, .lit (.nat 0), .lit (.nat 2)])
            (.ret (.var 5))))))

#guard (collectFun (mkDummyFun [0]) codeConflictArms).get? 5 == some false

end Tests

end IxCC.Cfg.Rc.ArrayUniq
