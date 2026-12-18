module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJ
public import IxCK.Kernel.Verify.InductivesFast

set_option linter.unusedSimpArgs false

public section

/-!
# The fast operations as judged operations at closed stores

The uniform installer's record over a package (`DeclBlockRunJ`,
`Semantics/Inductives/DeclBlockJ.lean`) is stated at operations in the executed monad
`CheckM md` whose every success is a judgement. The circuit runs the installer at operations in
`SilentM md` (`fastOpsSilentNat`), whose successes are judgements only at closed stores
(`FastOpsPack`, `Verify/InductivesFast.lean`).

`guardOps ops` is the record in `CheckM md` that answers as `ops` at a closed store and fails
anywhere else: it is judged unconditionally (`opsJudged_guardOps`), and at a closed store its
calls, with their errors dropped, are `ops`' (`opsAgreeAt_guardOps`). A stage's run at `ops`
whose every call is at a closed store is then the same stage's run at `guardOps ops`: each
stage's transport is `toSilent (stage G …) = stage ops …` at operations that agree at the
stage's environments (`OpsAgreeAt`).
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

variable {md : Mode}

/-- A silent computation in the executed monad: its error is an internal one. -/
def fromSilent {α : Type} : SilentM md α → CheckM md α
  | .ok a => .ok a
  | .error _ => .error (.internal [])

@[simp] theorem toSilent_fromSilent {α : Type} (x : SilentM md α) :
    toSilent (fromSilent x) = x := by
  cases x with
  | ok _ => rfl
  | error u => cases u; rfl

theorem fromSilent_eq_ok {α : Type} {x : SilentM md α} {a : α}
    (h : fromSilent x = .ok a) : x = .ok a := by
  cases x with
  | ok _ => exact congrArg SilentM.ok (Except.ok.inj h)
  | error _ => exact nomatch h

open Classical in
/-- **The silent operations at closed stores**: each call at a closed store is `ops`', its
error made internal; at any other store every call fails. -/
noncomputable def guardOps (ops : CheckerOps md (SilentM md)) : CheckerOps md (CheckM md) where
  annotate env d e := if StoreClosed env then fromSilent (ops.annotate env d e)
    else .error (.internal [])
  inferType env d e := if StoreClosed env then fromSilent (ops.inferType env d e)
    else .error (.internal [])
  isDefEq env d a b := if StoreClosed env then fromSilent (ops.isDefEq env d a b)
    else .error (.internal [])
  ensureSort env d e := if StoreClosed env then fromSilent (ops.ensureSort env d e)
    else .error (.internal [])
  whnf env d e := if StoreClosed env then fromSilent (ops.whnf env d e)
    else .error (.internal [])
  leqLevel l r := fromSilent (ops.leqLevel l r)
  orElse x k := fromSilent (ops.orElse (toSilent x) (fun e => toSilent (k e)))

/-- The guarded operations are judged by every package the silent ones are judged by at
closed stores. -/
theorem opsJudged_guardOps {ops : CheckerOps md (SilentM md)} {J : Judgements md}
    (hO : FastOpsPack ops J) : OpsJudged (guardOps ops) J where
  annot env d e e' h := by
    by_cases hs : StoreClosed env
    · simp only [guardOps, if_pos hs] at h
      exact hO.annot env d e e' hs (fromSilent_eq_ok h)
    · simp only [guardOps, if_neg hs] at h; exact nomatch h
  infer env d e t h := by
    by_cases hs : StoreClosed env
    · simp only [guardOps, if_pos hs] at h
      exact hO.infer env d e t hs (fromSilent_eq_ok h)
    · simp only [guardOps, if_neg hs] at h; exact nomatch h
  defeq env d a b h := by
    by_cases hs : StoreClosed env
    · simp only [guardOps, if_pos hs] at h
      exact hO.defeq env d a b hs (fromSilent_eq_ok h)
    · simp only [guardOps, if_neg hs] at h; exact nomatch h
  sort env d t u h := by
    by_cases hs : StoreClosed env
    · simp only [guardOps, if_pos hs] at h
      exact hO.sort env d t u hs (fromSilent_eq_ok h)
    · simp only [guardOps, if_neg hs] at h; exact nomatch h
  whnf env d e w h := by
    by_cases hs : StoreClosed env
    · simp only [guardOps, if_pos hs] at h
      exact hO.whnf env d e w hs (fromSilent_eq_ok h)
    · simp only [guardOps, if_neg hs] at h; exact nomatch h
  leq l r h := hO.leq l r (fromSilent_eq_ok h)

/-- A guarded annotation succeeds only at a closed store, as the silent one. -/
theorem guardOps_annotate_ok {ops : CheckerOps md (SilentM md)} {env : Env md} {d : Nat}
    {e e' : Expr md} (h : (guardOps ops).annotate env d e = .ok e') :
    StoreClosed env ∧ ops.annotate env d e = .ok e' := by
  by_cases hs : StoreClosed env
  · simp only [guardOps, if_pos hs] at h
    exact ⟨hs, fromSilent_eq_ok h⟩
  · simp only [guardOps, if_neg hs] at h; exact nomatch h

/-- **Two operation records agree at `env`**: every call of `G` at `env`, its error dropped,
is `ops`' call; and their level comparisons agree everywhere. -/
structure OpsAgreeAt (G : CheckerOps md (CheckM md)) (ops : CheckerOps md (SilentM md))
    (env : Env md) : Prop where
  annotate : ∀ d e, toSilent (G.annotate env d e) = ops.annotate env d e
  inferType : ∀ d e, toSilent (G.inferType env d e) = ops.inferType env d e
  isDefEq : ∀ d a b, toSilent (G.isDefEq env d a b) = ops.isDefEq env d a b
  ensureSort : ∀ d e, toSilent (G.ensureSort env d e) = ops.ensureSort env d e
  whnf : ∀ d e, toSilent (G.whnf env d e) = ops.whnf env d e
  leqLevel : ∀ l r, toSilent (G.leqLevel l r) = ops.leqLevel l r

/-- At a closed store the guarded operations agree with the silent ones. -/
theorem opsAgreeAt_guardOps (ops : CheckerOps md (SilentM md)) {env : Env md}
    (hs : StoreClosed env) : OpsAgreeAt (guardOps ops) ops env where
  annotate d e := by simp only [guardOps, if_pos hs, toSilent_fromSilent]
  inferType d e := by simp only [guardOps, if_pos hs, toSilent_fromSilent]
  isDefEq d a b := by simp only [guardOps, if_pos hs, toSilent_fromSilent]
  ensureSort d e := by simp only [guardOps, if_pos hs, toSilent_fromSilent]
  whnf d e := by simp only [guardOps, if_pos hs, toSilent_fromSilent]
  leqLevel l r := by simp only [guardOps, toSilent_fromSilent]

/-! ## Generic transport lemmas -/

theorem toSilent_mapM {α β : Type} (g : α → CheckM md β) :
    ∀ (l : List α), toSilent (l.mapM g) = l.mapM (fun a => toSilent (g a))
  | [] => rfl
  | a :: l => by
    simp only [List.mapM_cons, toSilent_bind, toSilent_pure]
    congr 1; funext b
    rw [toSilent_mapM g l]

/-! ## The formers -/

section Stages

variable {G : CheckerOps md (CheckM md)} {ops : CheckerOps md (SilentM md)} {env : Env md}

theorem toSilent_checkConstantValAt (hA : OpsAgreeAt G ops env) (cv : ConstantVal md) :
    toSilent (checkConstantVal G env cv) = checkConstantVal ops env cv := by
  unfold checkConstantVal
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite, hA.annotate, hA.inferType, hA.ensureSort]

theorem toSilent_whnfTelescopeAt (hA : OpsAgreeAt G ops env) :
    ∀ (i n : Nat) (e : Expr md),
      toSilent (whnfTelescope G env i n e) = whnfTelescope ops env i n e
  | i, 0, e => by
    unfold whnfTelescope
    simp only [toSilent_bind, hA.whnf]
    congr 1; funext e'
    split <;> simp only [toSilent_pure, toSilent_throw]
  | i, n + 1, e => by
    unfold whnfTelescope
    simp only [toSilent_bind, hA.whnf]
    congr 1; funext e'
    split
    · next dom body bm =>
      simp only [toSilent_bind, toSilent_map, toSilent_pure,
        toSilent_whnfTelescopeAt hA (i + 1) n (body.instantiate1 (.fvar i dom))]
    · simp only [toSilent_throw]

theorem toSilent_checkSumTeleAt (hA : OpsAgreeAt G ops env) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) :
    toSilent (checkSumTele G env cv n cvTa₀) = checkSumTele ops env cv n cvTa₀ := by
  unfold checkSumTele
  cases cvTa₀.type.stripPis n with
  | none =>
    simp only [toSilent_bind, toSilent_map, toSilent_pure, toSilent_whnfTelescopeAt hA,
      toSilent_checkConstantValAt hA]
  | some q =>
    obtain ⟨bs, body⟩ := q
    cases body <;> simp only [toSilent_bind, toSilent_map, toSilent_pure,
      toSilent_whnfTelescopeAt hA, toSilent_checkConstantValAt hA]

theorem toSilent_checkStructDomsAtAt (hA : OpsAgreeAt G ops env) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ j : Nat,
      toSilent (checkStructDomsAt G env off fvs doms j) = checkStructDomsAt ops env off fvs doms j
  | 0 => rfl
  | j + 1 => by
    unfold checkStructDomsAt
    simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_unwrapOr, hA.isDefEq, toSilent_checkStructDomsAtAt hA off fvs doms j]

theorem toSilent_checkStructFieldSortsIAt (hA : OpsAgreeAt G ops env) (isProp large : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ j : Nat,
      toSilent (checkStructFieldSortsI G env isProp large s nP fvs idxArgs j) =
        checkStructFieldSortsI ops env isProp large s nP fvs idxArgs j
  | 0 => rfl
  | j + 1 => by
    unfold checkStructFieldSortsI
    simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
      toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_unwrapOr, hA.inferType, hA.ensureSort, hA.leqLevel,
      toSilent_checkStructFieldSortsIAt hA isProp large s nP fvs idxArgs j]

theorem toSilent_checkBlockTeleAt (hA : OpsAgreeAt G ops env) (nP : Nat) (ms : MemberShape md) :
    toSilent (checkBlockTele G env nP ms) = checkBlockTele ops env nP ms := by
  unfold checkBlockTele
  simp only [toSilent_bind, toSilent_map, toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_unwrapOr, toSilent_checkConstantValAt hA, toSilent_checkSumTeleAt hA]

theorem toSilent_checkBlockTelesAt (hA : OpsAgreeAt G ops env) (nP : Nat) :
    ∀ l : List (MemberShape md),
      toSilent (checkBlockTeles G env nP l) = checkBlockTeles ops env nP l
  | [] => rfl
  | ms :: rest => by
    unfold checkBlockTeles
    simp only [toSilent_bind, toSilent_pure, toSilent_checkBlockTeleAt hA,
      toSilent_checkBlockTelesAt hA nP rest]

theorem toSilent_checkBlockDomsAtAt (hA : OpsAgreeAt G ops env) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ j : Nat,
      toSilent (checkBlockDomsAt G env off fvs doms j) = checkBlockDomsAt ops env off fvs doms j
  | 0 => rfl
  | j + 1 => by
    unfold checkBlockDomsAt
    simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_unwrapOr, hA.isDefEq, toSilent_checkBlockDomsAtAt hA off fvs doms j]

theorem toSilent_checkBlockAgreeAt (hA : OpsAgreeAt G ops env) (nP : Nat)
    (cvTa0 : ConstantVal md) (s0 : Level) :
    ∀ l : List (ConstantVal md × Level),
      toSilent (checkBlockAgree G env nP cvTa0 s0 l) = checkBlockAgree ops env nP cvTa0 s0 l
  | [] => rfl
  | (cvTa, s) :: rest => by
    unfold checkBlockAgree
    simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_unwrapOr, toSilent_liftFueled, toSilent_checkBlockDomsAtAt hA,
      toSilent_checkBlockAgreeAt hA nP cvTa0 s0 rest]

theorem toSilent_checkBlockIndsAt (hA : OpsAgreeAt G ops env) (p : BlockParts md)
    (isRec : Bool) :
    toSilent (checkBlockInds G env p isRec) = checkBlockInds ops env p isRec := by
  unfold checkBlockInds
  split
  · rfl
  · simp only [toSilent_bind, toSilent_pure, toSilent_checkBlockTeleAt hA,
      toSilent_checkBlockTelesAt hA, toSilent_checkBlockAgreeAt hA]

/-! ## The constructors and the index sorts -/

theorem toSilent_checkDeclCtorAt (hA : OpsAgreeAt G ops env) (env₀ : Env md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvC : ConstantVal md) (nF : Nat) (cvTa : ConstantVal md) :
    toSilent (checkDeclCtor G env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa) =
      checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa := by
  unfold checkDeclCtor
  simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_unwrapOr, toSilent_checkConstantValAt hA, toSilent_checkStructDomsAtAt hA,
    toSilent_checkStructFieldSortsIAt hA]

theorem toSilent_checkDeclCtorsAt (hA : OpsAgreeAt G ops env) (env₀ : Env md) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level) (isProp large : Bool)
    (cvTa : ConstantVal md) :
    ∀ l : List (ConstantVal md × Nat),
      toSilent (checkDeclCtors G env₀ env T lps nP nIdx resSort isProp large cvTa l) =
        checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large cvTa l
  | [] => rfl
  | c :: cs => by
    unfold checkDeclCtors
    simp only [toSilent_bind, toSilent_pure, toSilent_checkDeclCtorAt hA,
      toSilent_checkDeclCtorsAt hA env₀ T lps nP nIdx resSort isProp large cvTa cs]

theorem toSilent_checkBlockCtorsAt (hA : OpsAgreeAt G ops env) (env₀ : Env md)
    (p : BlockShape md) :
    ∀ l : List (MemberShape md × ConstantVal md),
      toSilent (checkBlockCtors G env₀ env p l) = checkBlockCtors ops env₀ env p l
  | [] => rfl
  | (ms, cvTa) :: rest => by
    unfold checkBlockCtors
    simp only [toSilent_bind, toSilent_pure, toSilent_checkDeclCtorsAt hA,
      toSilent_checkBlockCtorsAt hA env₀ p rest]

theorem toSilent_checkBlockIdxSortsAt (hA : OpsAgreeAt G ops env) (p : BlockShape md) :
    ∀ l : List (MemberShape md × ConstantVal md),
      toSilent (checkBlockIdxSorts G env p l) = checkBlockIdxSorts ops env p l
  | [] => rfl
  | (ms, cvTa) :: rest => by
    unfold checkBlockIdxSorts
    simp only [toSilent_bind, toSilent_pure, toSilent_unwrapOr,
      toSilent_checkStructFieldSortsIAt hA, toSilent_checkBlockIdxSortsAt hA p rest]

end Stages

end Ix.Kernel
