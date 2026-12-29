import IxCCAiur.Mutable.Pass
import IxCCAiur.DeadJpEraseProof
import IxCC.Own.Plain.AlphaRename
import IxCC.Fir.Proof.Lang
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Certified STARK-Friendly FIR Optimization Pipeline (`IxCCAiur.Mutable.StarkFirOpt`)

Replaces x86-64 ELF-oriented `IxCC.Own.Plain.FirOpt.runRaw` (which inlines callees into local
join points, unrolls loops, and fuses array literals into giant single-block builders, causing
severe STARK chip bloat in Aiur) with a non-bloating, zero-duplication, 100% unconditionally
semantics-preserving FIR optimization pipeline tailored for Mutable Aiur (`v3`).

## Pipeline (`starkFirOpt`)
1. **`DeadJpErase.eraseProgram`** — bottom-up dead join-point elimination (including transitively
   dead `.jp` chains).
2. **`copyPropFir`** — single-pass certified:
   - Copy / literal / erased propagation (`.bind x (.arg a) k`), respecting variable shadowing
     via `killSubstVar` with an $O(\log V)$ SSA fast path (`targets : NatSet`);
   - Dominated `.proj` common-subexpression elimination and local constructor-to-projection
     deforestation (`ProjMap`, bounded to 64 active entries);
   - Certified in-range fixed-width word identity folding (`word w .toNat`, `word w .ofNat`,
     `word w (.convert w')` eliminated whenever the operand is statically proven `< w.size`);
   - Extended dead-binding elimination dropping dead total copies, dead literals, dead `.erased`,
     self-copies (`let x := arg x` when `x ∈ bound`), and dead saturated total constructor
     allocations (`as.length == ci.arity && as.all (isBoundArg bound)`).
3. **`dcePurePrimFir`** — dead pure `Nat`/`Bool` primitive elimination (including dead
   `Nat.pow 2 64` chains left by `UInt64.size` erasure or exposed by `DeadJpErase`/`copyPropFir`).
4. **`sinkTotalCtorFir`** — certified total constructor allocation sinking into the unique `case`
   arm where the allocation is free (zero code duplication, zero new join points, eliminates
   dead-arm allocations and Perceus `inc`/`dec` traffic) plus total-value `arrSet`/`arrGet`
   reordering for in-place FBIP array mutation.
5. **`dcePurePrimFir ∘ copyPropFir`** — cleanup of second-order dead bindings and newly-local
   constructor-projection pairs exposed by DCE and sinking.
6. **`DeadJpErase.eraseProgram`** — final dead join-point cleanup.
7. **`unshareArrEmptyFir`** — materializes a fresh `.prim (.arr .empty) [.lit (.nat cap)]` binding
   at each use site of a shared empty-array variable so polymorphic array builders do not alias
   one shared empty-array variable across distinct element types.
8. **`clonePolyFunsFir`** — certified compact polymorphic function specialization via the generic
   cloning kernel `applyClonePlan` (allocating clone IDs strictly above `cloneBase F`, validating
   every redirected call target via `checkedRedirect`) driven by an untrusted, zero-TCB,
   budget-capped planner (`planCompactPolyClones`).
9. **`IxCC.Own.Plain.AlphaRename.run`** — monotone variable compaction (`0 .. vars - 1`) and
   shadowing elimination for `Own.Plain.checkOwnedAuto`.
10. **`alphaRenameJpsFir`** — lexical `JoinId` alpha-renaming eliminating all duplicate sibling
    and nested `JoinId`s (`definedJpsCode` pairwise distinct, strictly `< fd.joins`) while keeping
    unbound `.jmp`s fail-closed and uncaptured.

## Soundness Guarantees
Every pass and the full composed pipeline `starkFirOpt` satisfy **unconditional exact two-way
big-step equivalence** with **zero** well-formedness, `ValCanonical`, fuel, or `.stuck`-disjunct
hypotheses, using strictly standard axioms `[propext, Classical.choice, Quot.sound]`:
- `copyPropFir_evalCall_eq` / `copyPropFir_evalCall_backward`
- `sinkTotalCtorFir_evalCall_eq` / `sinkTotalCtorFir_evalCall_backward`
- `unshareArrEmptyFir_evalCall_eq` / `unshareArrEmptyFir_evalCall_backward`
- `applyClonePlan_evalCall_eq` / `clonePolyFunsFir_evalCall_eq` / `clonePolyFunsFir_evalCall_backward`
- `alphaRename_evalCall_eq` / `alphaRename_evalCall_backward`
- `alphaRenameJpsFir_evalCall_eq` / `alphaRenameJpsFir_evalCall_backward`
- `starkFirOpt_evalCall_eq` / `starkFirOpt_evalCall_backward` / `starkFirOpt_evalCall_forward`
- `starkFirOpt_run_eq` / `starkFirOpt_run_backward`
- `starkFirOpt_firRun_eq` / `starkFirOpt_firRun_backward`
- Structural freshness: `alphaRenameJpsCode_definedJps_nodup` / `starkFirOpt_definedJps_nodup` /
  `starkFirOpt_definedJps_lt_joins`
-/

set_option autoImplicit false

namespace IxCCAiur.Mutable

open IxCC.Fir
open IxCC.Src (NatMap NatSet Width WordOp)
open IxCC.Sem (Result)

/-! ## 1. Shared `NatMap` / `NatSet` / Environment Helpers -/

/-- Insert a list of variables into a `NatSet`. -/
def insertVarList (s : NatSet) : List Var → NatSet
  | [] => s
  | x :: xs => insertVarList (s.insert x) xs

/-- Erase a list of keys from any `NatMap`. -/
def eraseMapList {α : Type} (m : NatMap α) : List Var → NatMap α
  | [] => m
  | x :: xs => eraseMapList (m.erase x) xs

/-- Whether `a` is guaranteed to evaluate to `some _` whenever every variable in `bound` is
bound in the environment. -/
def isBoundArg (bound : NatSet) : Arg → Bool
  | .var x => bound.contains x
  | .lit _ | .erased => true

private theorem natMap_get?_map_sfo {α β : Type} (f : α → β) :
    ∀ (m : NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [NatMap.map, NatMap.get?]
    split
    · rfl
    · split
      · exact natMap_get?_map_sfo f z (k / 2)
      · exact natMap_get?_map_sfo f o (k / 2)

private theorem natMap_get?_erase_sfo {α : Type} (m : NatMap α) (k k' : Nat) :
    (m.erase k).get? k' = if k' = k then none else m.get? k' :=
  NatMap.get?_setF (k + 1) m k none k' (Nat.lt_succ_self k)

private theorem natSet_contains_insert_sfo (s : NatSet) (k k' : Nat) :
    (s.insert k).contains k' = (k' == k || s.contains k') := by
  simp only [NatMap.contains, NatSet.insert, NatMap.get?_insert]
  by_cases h : k' = k
  · simp [h]
  · simp [h]

private theorem natSet_contains_erase_sfo (s : NatSet) (k k' : Nat) :
    (s.erase k).contains k' = (k' != k && s.contains k') := by
  simp only [NatMap.contains, natMap_get?_erase_sfo]
  by_cases h : k' = k
  · simp [h]
  · simp [h]

private theorem insertVarList_contains (s : NatSet) (ps : List Var) (v : Var) :
    (insertVarList s ps).contains v = true ↔ v ∈ ps ∨ s.contains v = true := by
  induction ps generalizing s with
  | nil => simp [insertVarList]
  | cons p ps ih =>
    simp only [insertVarList, ih, natSet_contains_insert_sfo, Bool.or_eq_true, beq_iff_eq,
      List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

private theorem eraseMapList_get? {α : Type} (m : NatMap α) (ps : List Var) (v : Var) :
    (eraseMapList m ps).get? v = if v ∈ ps then none else m.get? v := by
  induction ps generalizing m with
  | nil => simp [eraseMapList]
  | cons p ps ih =>
    simp only [eraseMapList, ih, natMap_get?_erase_sfo, List.mem_cons]
    by_cases hv : v ∈ ps
    · simp [hv]
    · by_cases hvp : v = p
      · simp [hvp]
      · simp [hv, hvp]

private theorem bindAll_get?_not_mem_sfo {ρ : Env} {x : Var} :
    ∀ {xs : List Var} {vs : List Val}, x ∉ xs → (bindAll ρ xs vs).get? x = ρ.get? x
  | [], _, _ => by cases ‹List Val› <;> rfl
  | _ :: _, [], _ => rfl
  | y :: xs, v :: vs, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [bindAll]
    rw [bindAll_get?_not_mem_sfo hx.2, NatMap.get?_insert_ne _ _ hx.1]

private theorem bindAll_get?_mem_eq_sfo {ρ₁ ρ₂ : Env} {x : Var} :
    ∀ {xs : List Var} {vs : List Val}, xs.length = vs.length → x ∈ xs →
      (bindAll ρ₁ xs vs).get? x = (bindAll ρ₂ xs vs).get? x
  | [], _, _, hx => by cases hx
  | _ :: _, [], hlen, _ => by simp at hlen
  | y :: xs, v :: vs, hlen, hx => by
    have hlen' : xs.length = vs.length := by simpa using hlen
    simp only [bindAll]
    by_cases hmem : x ∈ xs
    · exact bindAll_get?_mem_eq_sfo hlen' hmem
    · simp only [List.mem_cons] at hx
      have hxy : x = y := by
        rcases hx with rfl | h
        · rfl
        · exact absurd h hmem
      subst hxy
      rw [bindAll_get?_not_mem_sfo hmem, bindAll_get?_not_mem_sfo hmem,
        NatMap.get?_insert_self, NatMap.get?_insert_self]

private theorem bindAll_get?_isSome_of_mem {ρ : Env} {x : Var} :
    ∀ {xs : List Var} {vs : List Val}, xs.length = vs.length → x ∈ xs →
      ∃ w, (bindAll ρ xs vs).get? x = some w
  | [], _, _, hx => by cases hx
  | _ :: _, [], hlen, _ => by simp at hlen
  | y :: xs, v :: vs, hlen, hx => by
    have hlen' : xs.length = vs.length := by simpa using hlen
    simp only [bindAll]
    by_cases hmem : x ∈ xs
    · exact bindAll_get?_isSome_of_mem hlen' hmem
    · simp only [List.mem_cons] at hx
      have hxy : x = y := by
        rcases hx with rfl | h
        · rfl
        · exact absurd h hmem
      subst hxy
      exact ⟨v, by rw [bindAll_get?_not_mem_sfo hmem, NatMap.get?_insert_self]⟩

/-- Every variable in `bound` is bound to some value in `ρ`. -/
private def EnvBoundOk (bound : NatSet) (ρ : Env) : Prop :=
  ∀ v, bound.contains v = true → ∃ w, ρ.get? v = some w

private theorem envBoundOk_leaf (ρ : Env) : EnvBoundOk .leaf ρ := by
  intro v h
  simp [NatMap.contains, NatMap.get?] at h

private theorem envBoundOk_insert {bound : NatSet} {ρ : Env} {x : Var} {w : Val}
    (h : EnvBoundOk bound ρ) :
    EnvBoundOk (bound.insert x) (ρ.insert x w) := by
  intro v hv
  rw [natSet_contains_insert_sfo, Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with rfl | hv
  · exact ⟨w, NatMap.get?_insert_self _ _ _⟩
  · by_cases hvx : v = x
    · subst hvx; exact ⟨w, NatMap.get?_insert_self _ _ _⟩
    · rw [NatMap.get?_insert_ne _ _ hvx]; exact h v hv

private theorem envBoundOk_bindAll {bound : NatSet} {ρ : Env} {ps : List Var} {vs : List Val}
    (h : EnvBoundOk bound ρ) (hlen : vs.length = ps.length) :
    EnvBoundOk (insertVarList bound ps) (bindAll ρ ps vs) := by
  intro v hv
  rw [insertVarList_contains] at hv
  by_cases hmem : v ∈ ps
  · exact bindAll_get?_isSome_of_mem hlen.symm hmem
  · rcases hv with h1 | h2
    · exact absurd h1 hmem
    · rw [bindAll_get?_not_mem_sfo hmem]; exact h v h2

private theorem isBoundArg_eval {bound : NatSet} {ρ : Env} {a : Arg}
    (hb : EnvBoundOk bound ρ) (ha : isBoundArg bound a = true) :
    ∃ v, a.eval ρ = some v := by
  cases a with
  | var x => exact hb x ha
  | lit l => exact ⟨.lit l, rfl⟩
  | erased => exact ⟨.erased, rfl⟩

private theorem isBoundArgs_eval {bound : NatSet} {ρ : Env} :
    ∀ {as : List Arg}, EnvBoundOk bound ρ → as.all (isBoundArg bound) = true →
      ∃ vs, evalArgs ρ as = some vs ∧ vs.length = as.length
  | [], _, _ => ⟨[], rfl, rfl⟩
  | a :: as, hb, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨v, hv⟩ := isBoundArg_eval hb hall.1
    obtain ⟨vs, hvs, hlen⟩ := isBoundArgs_eval hb hall.2
    exact ⟨v :: vs, by rw [evalArgs_cons, hv, hvs]; rfl, by simp [hlen]⟩

/-- Environments `ρ` and `ρ'` agree on every variable free in `c`. -/
private def EnvAgreeSfo (c : Code) (ρ ρ' : Env) : Prop :=
  ∀ v, varFreeInCode v c = true → ρ.get? v = ρ'.get? v

private theorem arg_eval_agree {ρ ρ' : Env} {a : Arg}
    (h : ∀ v, varFreeInArg v a = true → ρ.get? v = ρ'.get? v) :
    a.eval ρ = a.eval ρ' := by
  cases a with
  | var x => exact h x (by simp [varFreeInArg])
  | lit _ | erased => rfl

private theorem evalArgs_agree {ρ ρ' : Env} :
    ∀ {as : List Arg},
      (∀ v, varFreeInArgs v as = true → ρ.get? v = ρ'.get? v) →
      evalArgs ρ as = evalArgs ρ' as
  | [], _ => rfl
  | a :: as, h => by
    rw [evalArgs_cons, evalArgs_cons]
    have ha : a.eval ρ = a.eval ρ' := arg_eval_agree fun v hv =>
      h v (by simp [varFreeInArgs, hv])
    have has : evalArgs ρ as = evalArgs ρ' as := evalArgs_agree fun v hv =>
      h v (by simp [varFreeInArgs] at hv ⊢; exact Or.inr hv)
    rw [ha, has]

private theorem evalRhs_agree {F : Program} {ρ ρ' : Env} {r : Rhs}
    (h : ∀ v, varFreeInRhs v r = true → ρ.get? v = ρ'.get? v) :
    evalRhs F ρ r = evalRhs F ρ' r := by
  cases r with
  | arg a => simp only [evalRhs_arg, arg_eval_agree h]
  | ctor ci as => simp only [evalRhs_ctor, evalArgs_agree h]
  | proj x ci i => simp only [evalRhs_proj, h x (by simp [varFreeInRhs])]
  | prim op as => simp only [evalRhs_prim, evalArgs_agree h]
  | call _ _ => rfl

/-! ## 2. Certified Copy Propagation, Dominated Proj CSE, Word Identity Folding & Extended DCE -/

/-- Drop every mapping in `m` whose RHS is `.var y`. -/
def killRhsVar (y : Var) : NatMap Arg → NatMap Arg
  | .leaf => .leaf
  | .node v z o =>
    let v' := match v with
      | some (.var w) => if w == y then none else some (.var w)
      | other => other
    .node v' (killRhsVar y z) (killRhsVar y o)

/-- Erase variable `x` from `subst` and (when `x ∈ targets`) drop every mapping whose RHS is
`.var x`, preserving soundness under variable shadowing in $O(\log V)$ on the SSA fast path. -/
def killSubstVar (subst : NatMap Arg) (targets : NatSet) (x : Var) : NatMap Arg × NatSet :=
  if targets.contains x then
    (killRhsVar x (subst.erase x), targets.erase x)
  else
    (subst.erase x, targets)

/-- Apply `killSubstVar` across a list of newly bound variables (e.g., join-point parameters). -/
def killSubstVars (subst : NatMap Arg) (targets : NatSet) : List Var → NatMap Arg × NatSet
  | [] => (subst, targets)
  | x :: xs =>
    let (s1, t1) := killSubstVar subst targets x
    killSubstVars s1 t1 xs

/-- Substitute a single argument through `subst`. -/
def substArg (subst : NatMap Arg) : Arg → Arg
  | .var x =>
    match subst.get? x with
    | some a => a
    | none => .var x
  | a => a

/-- Substitute a variable position (`.proj` / `.case` scrutinee) when `subst` maps it to another
variable. -/
def substVar (subst : NatMap Arg) (x : Var) : Var :=
  match subst.get? x with
  | some (.var y) => y
  | _ => x

/-- Substitute an argument list through `subst`. -/
def substArgs (subst : NatMap Arg) (as : List Arg) : List Arg :=
  as.map (substArg subst)

/-- Substitute a right-hand side through `subst`. -/
def substRhs (subst : NatMap Arg) : Rhs → Rhs
  | .arg a => .arg (substArg subst a)
  | .ctor ci as => .ctor ci (substArgs subst as)
  | .proj y ck i => .proj (substVar subst y) ck i
  | .prim op as => .prim op (substArgs subst as)
  | .call f as => .call f (substArgs subst as)

/-- Bounded table of dominated projections `(y, ck, idx, a)`: guarantees `a` evaluates to the
exact value of `.proj y ck idx` in the current environment. -/
abbrev ProjMap := List (Var × IxCC.Key.CtorKey × Nat × Arg)

/-- Maximum number of active projection-CSE / ctor-field entries tracked per lexical path. -/
def maxProjEntries : Nat := 64

/-- Look up a dominated projection `(y, ck, idx)`. -/
def lookupProj (y : Var) (ck : IxCC.Key.CtorKey) (idx : Nat) : ProjMap → Option Arg
  | [] => none
  | (y', ck', idx', a) :: rest =>
    if y' == y && ck' == ck && idx' == idx then some a else lookupProj y ck idx rest

/-- True iff `a` is not `.var x`. -/
def argNotVar (x : Var) : Arg → Bool
  | .var w => w != x
  | _ => true

/-- Kill all projection entries mentioning `x` as scrutinee or RHS variable. -/
def killProjVar (x : Var) (projs : ProjMap) : ProjMap :=
  projs.filter fun (y, _, _, a) => y != x && argNotVar x a

/-- Kill all projection entries mentioning any variable in `ps`. -/
def killProjVars (ps : List Var) (projs : ProjMap) : ProjMap :=
  projs.filter fun (y, _, _, a) => !ps.contains y && !ps.any (fun p => !argNotVar p a)

/-- Record known fields of a saturated constructor binding `x := ctor ci as`. -/
def addCtorProjs (x : Var) (ck : IxCC.Key.CtorKey) : Nat → List Arg → ProjMap → ProjMap
  | _, [], acc => acc
  | idx, a :: rest, acc =>
    let acc' := if argNotVar x a then (x, ck, idx, a) :: acc else acc
    addCtorProjs x ck (idx + 1) rest acc'

/-- Tightest fixed-width bound for a literal `Nat`, if `< 2^64`. -/
def natLitWidth? (n : Nat) : Option Width :=
  if n < Width.w8.size then some .w8
  else if n < Width.w16.size then some .w16
  else if n < Width.w32.size then some .w32
  else if n < Width.w64.size then some .w64
  else none

/-- Tightest statically tracked width of an argument under `widths`. -/
def argWidth? (widths : NatMap Width) : Arg → Option Width
  | .lit (.nat n) => natLitWidth? n
  | .var y => widths.get? y
  | _ => none

/-- Whether argument `a` is statically known to evaluate to `.lit (.nat n)` with `n < w.size`. -/
def argWidthLE (widths : NatMap Width) (w : Width) : Arg → Bool
  | .lit (.nat n) => decide (n < w.size)
  | .var y =>
    match widths.get? y with
    | some w' => decide (w'.bits ≤ w.bits)
    | none => false
  | _ => false

/-- Statically guaranteed word width of the result of `r` whenever `evalRhs F ρ r = .ok v`. -/
def rhsResultWidth? (widths : NatMap Width) : Rhs → Option Width
  | .arg a => argWidth? widths a
  | .prim (.word w op) _ =>
    if !op.isDecision && op != .toNat then some (op.resultWidth w) else none
  | _ => none

/-- Local RHS simplification using dominated projections and statically in-range word identities:
- dominated `.proj y ck idx` or projection of a known `.ctor` → `.arg a`;
- `word w .toNat [a]` when `a < w.size` → `.arg a`;
- `word w .ofNat [a]` when `a < w.size` → `.arg a`;
- `word w (.convert w') [a]` when `a < w.size ∧ a < w'.size` → `.arg a`. -/
def simplifyRhs (projs : ProjMap) (widths : NatMap Width) : Rhs → Rhs
  | .proj y ck idx =>
    match lookupProj y ck idx projs with
    | some a => .arg a
    | none => .proj y ck idx
  | .prim (.word w .toNat) [a] =>
    if argWidthLE widths w a then .arg a else .prim (.word w .toNat) [a]
  | .prim (.word w .ofNat) [a] =>
    if argWidthLE widths w a then .arg a else .prim (.word w .ofNat) [a]
  | .prim (.word w (.convert w')) [a] =>
    if argWidthLE widths w a && argWidthLE widths w' a then .arg a
    else .prim (.word w (.convert w')) [a]
  | r => r

/-- Whether `r` is a total copy, literal, erased, or saturated bound constructor allocation
that is unconditionally guaranteed to succeed (`evalRhs F ρ r = .ok _`) under `bound`. -/
def isTotalCopyOrCtor (bound : NatSet) : Rhs → Bool
  | .arg a => isBoundArg bound a
  | .ctor ci as => as.length == ci.arity && as.all (isBoundArg bound)
  | _ => false

/-- Whether `r` is the no-op self-copy `.arg (.var x)` on an already-bound variable `x`. -/
def isSelfCopy (bound : NatSet) (x : Var) : Rhs → Bool
  | .arg (.var y) => x == y && bound.contains x
  | _ => false

/-- Update `(subst, targets)` after binding `x := r'`. -/
def nextSubst (subst : NatMap Arg) (targets : NatSet) (x : Var) (r' : Rhs) :
    NatMap Arg × NatSet :=
  let (subst1, targets1) := killSubstVar subst targets x
  match r' with
  | .arg (.var y) =>
    if y == x then (subst1, targets1)
    else (subst1.insert x (.var y), targets1.insert y)
  | .arg (.lit l) => (subst1.insert x (.lit l), targets1)
  | .arg .erased => (subst1.insert x .erased, targets1)
  | _ => (subst1, targets1)

/-- Update `projs` after binding `x := r'`. -/
def nextProjs (projs : ProjMap) (x : Var) (r' : Rhs) : ProjMap :=
  let projs1 := killProjVar x projs
  match r' with
  | .proj y ck idx =>
    if x != y then ((y, ck, idx, .var x) :: projs1).take maxProjEntries else projs1
  | .ctor ci as =>
    if as.length == ci.arity then
      (addCtorProjs x ci.key 0 as projs1).take maxProjEntries
    else projs1
  | _ => projs1

/-- Update `widths` after binding `x := r'`. -/
def nextWidths (widths : NatMap Width) (x : Var) (r' : Rhs) : NatMap Width :=
  match rhsResultWidth? widths r' with
  | some w => widths.insert x w
  | none => widths.erase x

mutual

/-- Single-pass certified copy/literal/erased propagation, dominated `.proj` CSE, local
constructor-projection deforestation, in-range word identity folding, and dead total
copy/literal/constructor elimination on `IxCC.Fir.Code`. -/
def copyPropCode (bound : NatSet) (subst : NatMap Arg) (targets : NatSet)
    (projs : ProjMap) (widths : NatMap Width) : Code → Code
  | .bind x r k =>
    let r' := simplifyRhs projs widths (substRhs subst r)
    if isSelfCopy bound x r' then
      copyPropCode bound subst targets projs widths k
    else
      let boundK := bound.insert x
      let (substK, targetsK) := nextSubst subst targets x r'
      let projsK := nextProjs projs x r'
      let widthsK := nextWidths widths x r'
      let k' := copyPropCode boundK substK targetsK projsK widthsK k
      if isTotalCopyOrCtor bound r' && !varFreeInCode x k' then
        k'
      else
        .bind x r' k'
  | .jp j ps isRec b k =>
    let boundB := insertVarList bound ps
    let (substB, targetsB) := killSubstVars subst targets ps
    let projsB := killProjVars ps projs
    let widthsB := eraseMapList widths ps
    .jp j ps isRec
      (copyPropCode boundB substB targetsB projsB widthsB b)
      (copyPropCode bound subst targets projs widths k)
  | .jmp j as => .jmp j (substArgs subst as)
  | .case x alts d =>
    .case (substVar subst x)
      (copyPropAlts bound subst targets projs widths alts)
      (copyPropOpt bound subst targets projs widths d)
  | .ret a => .ret (substArg subst a)
  | .tcall f as => .tcall f (substArgs subst as)
  | .trap => .trap

def copyPropAlts (bound : NatSet) (subst : NatMap Arg) (targets : NatSet)
    (projs : ProjMap) (widths : NatMap Width) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest =>
    .mk key (copyPropCode bound subst targets projs widths b) ::
      copyPropAlts bound subst targets projs widths rest

def copyPropOpt (bound : NatSet) (subst : NatMap Arg) (targets : NatSet)
    (projs : ProjMap) (widths : NatMap Width) : Option Code → Option Code
  | none => none
  | some c => some (copyPropCode bound subst targets projs widths c)

end

/-- Apply `copyPropCode` to a single `Fir.Fun`, seeding `bound` with its parameters and
preserving all metadata. -/
def copyPropFun (fd : Fun) : Fun :=
  { fd with
    body := copyPropCode (insertVarList .leaf (fd.params.map Prod.fst)) .leaf .leaf [] .leaf fd.body }

/-- Certified copy propagation, dominated `.proj` CSE, local ctor-proj deforestation, in-range
word identity folding, and extended dead-binding elimination pass on `IxCC.Fir.Program`. -/
def copyPropFir (F : Program) : Program :=
  { F with funs := F.funs.map copyPropFun }

@[simp] theorem copyPropFir_exports (F : Program) : (copyPropFir F).exports = F.exports := rfl
@[simp] theorem copyPropFir_size (F : Program) : (copyPropFir F).size = F.size := rfl
@[simp] theorem copyPropFir_ctors (F : Program) : (copyPropFir F).ctors = F.ctors := rfl
@[simp] theorem copyPropFir_known (F : Program) : (copyPropFir F).known = F.known := rfl

theorem copyPropFir_fun? (F : Program) (f : FunId) :
    (copyPropFir F).fun? f = (F.fun? f).map copyPropFun :=
  natMap_get?_map_sfo copyPropFun F.funs f

@[simp] theorem copyPropFun_params (fd : Fun) : (copyPropFun fd).params = fd.params := rfl

@[simp] theorem copyPropFir_evalRhs (F : Program) (ρ : Env) (r : Rhs) :
    evalRhs (copyPropFir F) ρ r = evalRhs F ρ r := by
  cases r <;> rfl

/-! ### Proof of Exact Semantic Equivalence for `copyPropFir` -/

private def SubstOk (subst : NatMap Arg) (ρ : Env) : Prop :=
  ∀ z a, subst.get? z = some a → a.eval ρ = ρ.get? z

private def TargetsOk (subst : NatMap Arg) (targets : NatSet) : Prop :=
  ∀ z w, subst.get? z = some (.var w) → targets.contains w = true

private def ProjsOk (F : Program) (projs : ProjMap) (ρ : Env) : Prop :=
  ∀ y ck idx a, (y, ck, idx, a) ∈ projs →
    ∃ v, a.eval ρ = some v ∧ evalRhs F ρ (.proj y ck idx) = .ok v

private def WidthOk (widths : NatMap Width) (ρ : Env) : Prop :=
  ∀ x w, widths.get? x = some w → ∃ n, ρ.get? x = some (.lit (.nat n)) ∧ n < w.size

private theorem get?_killRhsVar (y : Var) :
    ∀ (m : NatMap Arg) (k : Nat),
      (killRhsVar y m).get? k =
        match m.get? k with
        | some (.var w) => if w == y then none else some (.var w)
        | other => other
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [killRhsVar, NatMap.get?]
    split
    · rfl
    · split
      · exact get?_killRhsVar y z (k / 2)
      · exact get?_killRhsVar y o (k / 2)

private theorem killSubstVar_spec {subst : NatMap Arg} {targets : NatSet} {x : Var}
    (ht : TargetsOk subst targets) :
    (∀ z a, (killSubstVar subst targets x).1.get? z = some a →
      z ≠ x ∧ argNotVar x a = true ∧ subst.get? z = some a) ∧
    TargetsOk (killSubstVar subst targets x).1 (killSubstVar subst targets x).2 := by
  unfold killSubstVar
  by_cases htx : targets.contains x = true
  · simp only [htx, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro z a hget
      rw [get?_killRhsVar, natMap_get?_erase_sfo] at hget
      by_cases hzx : z = x
      · simp [hzx] at hget
      · simp only [hzx, ↓reduceIte] at hget
        cases hsz : subst.get? z with
        | none => simp [hsz] at hget
        | some b =>
          rw [hsz] at hget
          cases b with
          | var w =>
            dsimp only at hget
            by_cases hwx : w = x
            · subst hwx; simp at hget
            · have hbeq : (w == x) = false := beq_false_of_ne hwx
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hget
              subst hget
              exact ⟨hzx, bne_iff_ne.mpr hwx, rfl⟩
          | lit l =>
            simp only [Option.some.injEq] at hget; subst hget
            exact ⟨hzx, rfl, rfl⟩
          | erased =>
            simp only [Option.some.injEq] at hget; subst hget
            exact ⟨hzx, rfl, rfl⟩
    · intro z w hget
      rw [get?_killRhsVar, natMap_get?_erase_sfo] at hget
      by_cases hzx : z = x
      · simp [hzx] at hget
      · simp only [hzx, ↓reduceIte] at hget
        cases hsz : subst.get? z with
        | none => simp [hsz] at hget
        | some b =>
          rw [hsz] at hget
          cases b with
          | var u =>
            dsimp only at hget
            by_cases hux : u = x
            · subst hux; simp at hget
            · have hbeq : (u == x) = false := beq_false_of_ne hux
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Arg.var.injEq] at hget
              subst hget
              rw [natSet_contains_erase_sfo, Bool.and_eq_true, bne_iff_ne]
              exact ⟨hux, ht z u hsz⟩
          | lit _ | erased => simp at hget
  · have htxF : targets.contains x = false := Bool.eq_false_iff.mpr htx
    simp only [htxF, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro z a hget
      rw [natMap_get?_erase_sfo] at hget
      by_cases hzx : z = x
      · simp [hzx] at hget
      · simp only [hzx, ↓reduceIte] at hget
        refine ⟨hzx, ?_, hget⟩
        cases a with
        | lit _ | erased => rfl
        | var w =>
          simp only [argNotVar, bne_iff_ne]
          intro hwx
          subst hwx
          exact htx (ht z w hget)
    · intro z w hget
      rw [natMap_get?_erase_sfo] at hget
      by_cases hzx : z = x
      · simp [hzx] at hget
      · simp only [hzx, ↓reduceIte] at hget
        exact ht z w hget

private theorem killSubstVars_spec {subst : NatMap Arg} {targets : NatSet} {ps : List Var}
    (ht : TargetsOk subst targets) :
    (∀ z a, (killSubstVars subst targets ps).1.get? z = some a →
      z ∉ ps ∧ (∀ p ∈ ps, argNotVar p a = true) ∧ subst.get? z = some a) ∧
    TargetsOk (killSubstVars subst targets ps).1 (killSubstVars subst targets ps).2 := by
  induction ps generalizing subst targets with
  | nil =>
    exact ⟨fun _ _ h => ⟨by simp, by simp, h⟩, ht⟩
  | cons p ps ih =>
    simp only [killSubstVars]
    obtain ⟨h1, ht1⟩ := killSubstVar_spec (x := p) ht
    obtain ⟨h2, ht2⟩ := ih ht1
    refine ⟨fun z a hget => ?_, ht2⟩
    obtain ⟨hzNotPs, haNotPs, hget1⟩ := h2 z a hget
    obtain ⟨hzNeP, haNeP, hget0⟩ := h1 z a hget1
    refine ⟨by simp [hzNeP, hzNotPs], fun q hq => ?_, hget0⟩
    rcases List.mem_cons.mp hq with rfl | hqPs
    · exact haNeP
    · exact haNotPs q hqPs

private theorem arg_eval_insert_of_argNotVar {ρ : Env} {x : Var} {v : Val} {a : Arg}
    (h : argNotVar x a = true) :
    a.eval (ρ.insert x v) = a.eval ρ := by
  cases a with
  | lit _ | erased => rfl
  | var w =>
    simp only [argNotVar, bne_iff_ne] at h
    exact NatMap.get?_insert_ne ρ v h

private theorem substArg_eval {subst : NatMap Arg} {ρ : Env}
    (hsub : SubstOk subst ρ) (a : Arg) :
    (substArg subst a).eval ρ = a.eval ρ := by
  cases a with
  | lit _ | erased => rfl
  | var x =>
    simp only [substArg]
    cases hs : subst.get? x with
    | none => rfl
    | some b => exact hsub x b hs

private theorem substArgs_eval {subst : NatMap Arg} {ρ : Env}
    (hsub : SubstOk subst ρ) :
    ∀ (as : List Arg), evalArgs ρ (substArgs subst as) = evalArgs ρ as
  | [] => rfl
  | a :: as => by
    simp only [substArgs, List.map_cons]
    rw [evalArgs_cons, evalArgs_cons, substArg_eval hsub a]
    have ih := substArgs_eval hsub as
    simp only [substArgs] at ih
    rw [ih]

private theorem substVar_get? {subst : NatMap Arg} {ρ : Env}
    (hsub : SubstOk subst ρ) (x : Var) :
    ρ.get? (substVar subst x) = ρ.get? x := by
  unfold substVar
  cases hs : subst.get? x with
  | none => rfl
  | some b =>
    cases b with
    | var y => exact hsub x (.var y) hs
    | lit _ | erased => rfl

private theorem evalRhs_substRhs {F : Program} {subst : NatMap Arg} {ρ : Env}
    (hsub : SubstOk subst ρ) (r : Rhs) :
    evalRhs F ρ (substRhs subst r) = evalRhs F ρ r := by
  cases r with
  | arg a => simp only [substRhs, evalRhs_arg, substArg_eval hsub a]
  | ctor ci as => simp only [substRhs, evalRhs_ctor, substArgs_eval hsub as]
  | proj y ck i => simp only [substRhs, evalRhs_proj, substVar_get? hsub y]
  | prim op as => simp only [substRhs, evalRhs_prim, substArgs_eval hsub as]
  | call _ _ => rfl

private theorem lookupProj_mem {y : Var} {ck : IxCC.Key.CtorKey} {idx : Nat} :
    ∀ {projs : ProjMap} {a : Arg},
      lookupProj y ck idx projs = some a → (y, ck, idx, a) ∈ projs
  | [], _, h => by simp [lookupProj] at h
  | (y', ck', idx', a') :: rest, a, h => by
    simp only [lookupProj] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupProj_mem h)

private theorem argWidthLE_eval {widths : NatMap Width} {ρ : Env} {w : Width} {a : Arg}
    (hw : WidthOk widths ρ) (ha : argWidthLE widths w a = true) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < w.size := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [argWidthLE, decide_eq_true_eq] at ha
      exact ⟨n, rfl, ha⟩
    | str _ => simp [argWidthLE] at ha
  | erased => simp [argWidthLE] at ha
  | var y =>
    simp only [argWidthLE] at ha
    cases hget : widths.get? y with
    | none => simp [hget] at ha
    | some w' =>
      rw [hget] at ha
      simp only [decide_eq_true_eq] at ha
      obtain ⟨n, hn, hlt⟩ := hw y w' hget
      exact ⟨n, hn, Nat.lt_of_lt_of_le hlt (Width.size_le_of_bits_le ha)⟩

private theorem evalRhs_simplifyRhs {F : Program} {projs : ProjMap} {widths : NatMap Width}
    {ρ : Env} (hproj : ProjsOk F projs ρ) (hw : WidthOk widths ρ) (r : Rhs) :
    evalRhs F ρ (simplifyRhs projs widths r) = evalRhs F ρ r := by
  cases r with
  | proj y ck idx =>
    simp only [simplifyRhs]
    cases hl : lookupProj y ck idx projs with
    | none => rfl
    | some a =>
      obtain ⟨v, ha, hpr⟩ := hproj y ck idx a (lookupProj_mem hl)
      rw [hpr, evalRhs_arg, ha]; rfl
  | prim op as =>
    cases op with
    | word w wop =>
      cases wop with
      | toNat =>
        cases as with
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [simplifyRhs]
            by_cases hle : argWidthLE widths w a = true
            · simp only [hle, ↓reduceIte]
              obtain ⟨n, ha, hlt⟩ := argWidthLE_eval hw hle
              simp only [evalRhs_arg, evalRhs_prim, evalArgs_cons, evalArgs_nil, ha,
                Option.bind_some, Option.map_some, Result.ofOption, Result.bind_ok,
                primResult, natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, WordOp.arity,
                WordOp.isDecision, WordOp.eval, IxCC.Src.WordResult.val, hlt, decide_true,
                Bool.or_true, ↓reduceIte]
              rfl
            · simp [hle]
          | cons _ _ => rfl
        | nil => rfl
      | ofNat =>
        cases as with
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [simplifyRhs]
            by_cases hle : argWidthLE widths w a = true
            · simp only [hle, ↓reduceIte]
              obtain ⟨n, ha, hlt⟩ := argWidthLE_eval hw hle
              have hmod : n % w.size = n := Nat.mod_eq_of_lt hlt
              simp only [evalRhs_arg, evalRhs_prim, evalArgs_cons, evalArgs_nil, ha,
                Option.bind_some, Option.map_some, Result.ofOption, Result.bind_ok,
                primResult, natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, WordOp.arity,
                WordOp.isDecision, WordOp.eval, IxCC.Src.WordResult.val, hmod]
              rfl
            · simp [hle]
          | cons _ _ => rfl
        | nil => rfl
      | convert w' =>
        cases as with
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [simplifyRhs]
            by_cases hle : (argWidthLE widths w a && argWidthLE widths w' a) = true
            · simp only [hle, ↓reduceIte]
              simp only [Bool.and_eq_true] at hle
              obtain ⟨n, ha, hlt1⟩ := argWidthLE_eval hw hle.1
              obtain ⟨n2, ha2, hlt2⟩ := argWidthLE_eval hw hle.2
              rw [ha] at ha2
              cases ha2
              have hval : (WordOp.eval w (.convert w') n 0).val = n := by
                simp only [WordOp.eval]
                split
                · rfl
                · exact Nat.mod_eq_of_lt hlt2
              simp only [evalRhs_arg, evalRhs_prim, evalArgs_cons, evalArgs_nil, ha,
                Option.bind_some, Option.map_some, Result.ofOption, Result.bind_ok,
                primResult, natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, WordOp.arity,
                WordOp.isDecision, hlt1, decide_true, Bool.or_true, ↓reduceIte, hval]
              rfl
            · simp [hle]
          | cons _ _ => rfl
        | nil => rfl
      | _ => rfl
    | _ => rfl
  | arg _ | ctor _ _ | call _ _ => rfl

private theorem simplifyRhs_substRhs_call {subst : NatMap Arg} {projs : ProjMap}
    {widths : NatMap Width} (f : FunId) (as : List Arg) :
    simplifyRhs projs widths (substRhs subst (.call f as)) = .call f (substArgs subst as) := rfl

private theorem simplifyRhs_substRhs_ne_call {subst : NatMap Arg} {projs : ProjMap}
    {widths : NatMap Width} {r : Rhs} (hne : ∀ f as, r ≠ .call f as) :
    ∀ f as, simplifyRhs projs widths (substRhs subst r) ≠ .call f as := by
  intro f as h
  cases r with
  | call g bs => exact hne g bs rfl
  | arg _ | ctor _ _ => simp [substRhs, simplifyRhs] at h
  | proj y ck idx =>
    simp only [substRhs, simplifyRhs] at h
    split at h <;> cases h
  | prim op bs =>
    cases op with
    | word w wop =>
      cases wop with
      | toNat | ofNat | convert _ =>
        cases bs with
        | nil => simp [substRhs, substArgs, simplifyRhs] at h
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [substRhs, substArgs, List.map_cons, List.map_nil, simplifyRhs] at h
            split at h <;> cases h
          | cons _ _ => simp [substRhs, substArgs, simplifyRhs] at h
      | _ => simp [substRhs, simplifyRhs] at h
    | _ => simp [substRhs, simplifyRhs] at h

private theorem wordOp_eval_isWord (w : Width) (op : WordOp)
    (hnd : op.isDecision = false) (hnt : op ≠ .toNat) (a b : Nat) :
    ∃ n, op.eval w a b = .word (op.resultWidth w) n := by
  cases op with
  | convert w' =>
    simp only [WordOp.eval, WordOp.resultWidth]
    split <;> exact ⟨_, rfl⟩
  | decEq | decLt | decLe => cases hnd
  | toNat => exact absurd rfl hnt
  | _ => exact ⟨_, rfl⟩

private theorem wordOp_eval3_isWord (w : Width) (op : WordOp)
    (a b c : Nat) {res : IxCC.Src.WordResult}
    (h : op.eval3 w a b c = some res) :
    ∃ n, res = .word (op.resultWidth w) n := by
  cases op <;> simp only [WordOp.eval3] at h <;> simp only [WordOp.resultWidth]
  all_goals first
    | (cases h; exact ⟨_, rfl⟩)
    | (split at h <;> cases h; exact ⟨_, rfl⟩)
    | cases h

private theorem wordSem_result_lt {w : Width} {op : WordOp} {ns : List Nat}
    {r : IxCC.Src.PrimResult} (hnd : op.isDecision = false) (hnt : op ≠ .toNat)
    (hsem : IxCC.Lam.wordSem w op ns = some r) :
    ∃ n, r = .nat n ∧ n < (op.resultWidth w).size := by
  cases ns with
  | nil => simp [IxCC.Lam.wordSem] at hsem
  | cons a t1 =>
    cases t1 with
    | nil =>
      simp only [IxCC.Lam.wordSem, hnd, Bool.or_false] at hsem
      split at hsem
      · cases hsem
      · split at hsem
        · rename_i hcond
          simp only [Option.some.injEq] at hsem
          subst hsem
          obtain ⟨n, hword⟩ := wordOp_eval_isWord w op hnd hnt a 0
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          have hlt := WordOp.eval_word_lt w op a 0 hcond (Width.size_pos w)
            (op.resultWidth w) n hword
          exact ⟨n, by rw [hword]; rfl, hlt⟩
        · cases hsem
    | cons b t2 =>
      cases t2 with
      | nil =>
        simp only [IxCC.Lam.wordSem, hnd, Bool.or_false] at hsem
        split at hsem
        · cases hsem
        · split at hsem
          · rename_i hcond
            simp only [Option.some.injEq] at hsem
            subst hsem
            obtain ⟨n, hword⟩ := wordOp_eval_isWord w op hnd hnt a b
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hlt := WordOp.eval_word_lt w op a b (Or.inr hcond.1) hcond.2
              (op.resultWidth w) n hword
            exact ⟨n, by rw [hword]; rfl, hlt⟩
          · cases hsem
      | cons c t3 =>
        cases t3 with
        | nil =>
          simp only [IxCC.Lam.wordSem, hnd, Bool.or_false] at hsem
          split at hsem
          · cases hsem
          · split at hsem
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              cases he3 : op.eval3 w a b c with
              | none => simp [he3] at hsem
              | some res =>
                rw [he3] at hsem
                simp only [Option.map_some, Option.some.injEq] at hsem
                subst hsem
                obtain ⟨n, rfl⟩ := wordOp_eval3_isWord w op a b c he3
                have hlt := WordOp.eval3_word_lt w op a b c hcond.1.1 hcond.1.2 hcond.2
                  (op.resultWidth w) n he3
                exact ⟨n, rfl, hlt⟩
            · cases hsem
        | cons _ _ => simp [IxCC.Lam.wordSem] at hsem

private theorem natLitWidth?_spec {n : Nat} {w : Width} (h : natLitWidth? n = some w) :
    n < w.size := by
  unfold natLitWidth? at h
  split at h
  · cases h; assumption
  · split at h
    · cases h; assumption
    · split at h
      · cases h; assumption
      · split at h
        · cases h; assumption
        · cases h

private theorem rhsResultWidth?_spec {F : Program} {widths : NatMap Width} {ρ : Env}
    {r : Rhs} {v : Val} {w : Width}
    (hw : WidthOk widths ρ)
    (hres : rhsResultWidth? widths r = some w)
    (hev : evalRhs F ρ r = .ok v) :
    ∃ n, v = .lit (.nat n) ∧ n < w.size := by
  cases r with
  | arg a =>
    simp only [evalRhs_arg, Result.ofOption] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some v0 =>
      simp only [ha, Result.ok.injEq] at hev; subst hev
      cases a with
      | lit l =>
        cases l with
        | nat n =>
          simp only [Arg.eval, Option.some.injEq] at ha; subst ha
          exact ⟨n, rfl, natLitWidth?_spec hres⟩
        | str _ => simp [rhsResultWidth?, argWidth?] at hres
      | erased => simp [rhsResultWidth?, argWidth?] at hres
      | var y =>
        simp only [rhsResultWidth?, argWidth?] at hres
        obtain ⟨n, hy, hlt⟩ := hw y w hres
        rw [Arg.eval, hy] at ha
        cases ha
        exact ⟨n, rfl, hlt⟩
  | prim op as =>
    cases op with
    | word w0 wop =>
      simp only [rhsResultWidth?] at hres
      split at hres
      · rename_i hcond
        simp only [Option.some.injEq] at hres
        subst hres
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
        simp only [evalRhs_prim] at hev
        cases has : evalArgs ρ as with
        | none => simp [has, Result.ofOption, Result.bind] at hev
        | some vs =>
          simp only [has, Result.ofOption, Result.bind_ok, primResult] at hev
          cases hna : natArgs vs with
          | none =>
            rw [hna] at hev
            simp [arrResult] at hev
          | some ns =>
            rw [hna] at hev
            cases hsem : IxCC.Lam.wordSem w0 wop ns with
            | none =>
              simp only [IxCC.Lam.Prim.sem, hsem, arrResult] at hev
              cases hev
            | some pr =>
              obtain ⟨n, rfl, hlt⟩ := wordSem_result_lt hcond.1 hcond.2 hsem
              simp only [IxCC.Lam.Prim.sem, hsem, Result.ok.injEq] at hev
              subst hev
              exact ⟨n, rfl, hlt⟩
      · cases hres
    | _ => simp [rhsResultWidth?] at hres
  | ctor _ _ | proj _ _ _ | call _ _ => simp [rhsResultWidth?] at hres

private theorem widthOk_update {F : Program} {widths : NatMap Width} {ρ : Env}
    {x : Var} {r : Rhs} {v : Val}
    (hw : WidthOk widths ρ) (hev : evalRhs F ρ r = .ok v) :
    WidthOk (match rhsResultWidth? widths r with | some w => widths.insert x w | none => widths.erase x)
      (ρ.insert x v) := by
  cases hres : rhsResultWidth? widths r with
  | none =>
    intro z wz hz
    rw [natMap_get?_erase_sfo] at hz
    by_cases hzx : z = x
    · simp [hzx] at hz
    · simp only [hzx, ↓reduceIte] at hz
      rw [NatMap.get?_insert_ne _ _ hzx]
      exact hw z wz hz
  | some w =>
    obtain ⟨n, rfl, hlt⟩ := rhsResultWidth?_spec hw hres hev
    intro z wz hz
    by_cases hzx : z = x
    · subst hzx
      rw [NatMap.get?_insert_self] at hz ⊢
      cases hz
      exact ⟨n, rfl, hlt⟩
    · rw [NatMap.get?_insert_ne _ _ hzx] at hz ⊢
      exact hw z wz hz

private theorem projsOk_take {F : Program} {projs : ProjMap} {ρ : Env} {n : Nat}
    (h : ProjsOk F projs ρ) : ProjsOk F (projs.take n) ρ :=
  fun y ck idx a hmem => h y ck idx a (List.mem_of_mem_take hmem)

private theorem projsOk_killProjVar {F : Program} {projs : ProjMap} {ρ : Env}
    {x : Var} {v : Val} (h : ProjsOk F projs ρ) :
    ProjsOk F (killProjVar x projs) (ρ.insert x v) := by
  intro y ck idx a hmem
  simp only [killProjVar, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hmem
  obtain ⟨hmem0, hyx, haNotX⟩ := hmem
  obtain ⟨w, haw, hpr⟩ := h y ck idx a hmem0
  refine ⟨w, ?_, ?_⟩
  · rwa [arg_eval_insert_of_argNotVar haNotX]
  · rwa [evalRhs_proj, NatMap.get?_insert_ne _ _ hyx, ← evalRhs_proj]

private theorem evalArgs_getElem? {ρ : Env} :
    ∀ {as : List Arg} {vs : List Val} {i : Nat} {a : Arg},
      evalArgs ρ as = some vs → as[i]? = some a →
      ∃ w, a.eval ρ = some w ∧ vs[i]? = some w
  | [], _, _, _, _, ha => by simp at ha
  | b :: bs, vs, 0, a, hvs, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    rw [evalArgs_cons] at hvs
    cases hb : b.eval ρ with
    | none => simp [hb] at hvs
    | some w =>
      cases hbs : evalArgs ρ bs with
      | none => simp [hb, hbs] at hvs
      | some ws =>
        simp only [hb, hbs, Option.bind_some, Option.map_some, Option.some.injEq] at hvs
        subst hvs
        exact ⟨w, rfl, rfl⟩
  | b :: bs, vs, i + 1, a, hvs, ha => by
    simp only [List.getElem?_cons_succ] at ha
    rw [evalArgs_cons] at hvs
    cases hb : b.eval ρ with
    | none => simp [hb] at hvs
    | some w =>
      cases hbs : evalArgs ρ bs with
      | none => simp [hb, hbs] at hvs
      | some ws =>
        simp only [hb, hbs, Option.bind_some, Option.map_some, Option.some.injEq] at hvs
        subst hvs
        exact evalArgs_getElem? (i := i) hbs ha

private theorem projsOk_addCtorProjs {F : Program} {ρ : Env} {x : Var} {ci : CtorInfo}
    {vs : List Val} :
    ∀ (idx : Nat) (as : List Arg) (acc : ProjMap),
      (∀ i a, as[i]? = some a → ∃ w, a.eval ρ = some w ∧ vs[idx + i]? = some w) →
      ProjsOk F acc (ρ.insert x (.ctor ci vs)) →
      ProjsOk F (addCtorProjs x ci.key idx as acc) (ρ.insert x (.ctor ci vs))
  | _, [], acc, _, hacc => hacc
  | idx, a :: rest, acc, hget, hacc => by
    simp only [addCtorProjs]
    have hrest : ∀ i b, rest[i]? = some b → ∃ w, b.eval ρ = some w ∧ vs[idx + 1 + i]? = some w := by
      intro i b hb
      have := hget (i + 1) b (by simpa using hb)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    apply projsOk_addCtorProjs (idx + 1) rest _ hrest
    split
    · rename_i haNotX
      intro y ck j b hmem
      rcases List.mem_cons.mp hmem with heq | hmemAcc
      · cases heq
        obtain ⟨w, haw, hvidx⟩ := hget 0 a rfl
        refine ⟨w, ?_, ?_⟩
        · rwa [arg_eval_insert_of_argNotVar haNotX]
        · simp only [evalRhs_proj, NatMap.get?_insert_self, Result.ofOption, Result.bind_ok,
            projVal, Val.asCtor, ↓reduceIte]
          simp only [Nat.add_zero] at hvidx
          rw [hvidx]
      · exact hacc y ck j b hmemAcc
    · exact hacc

private theorem isTotalCopyOrCtor_eval {F : Program} {bound : NatSet} {ρ : Env} {r : Rhs}
    (hb : EnvBoundOk bound ρ) (ht : isTotalCopyOrCtor bound r = true) :
    ∃ v, evalRhs F ρ r = .ok v := by
  cases r with
  | arg a =>
    obtain ⟨v, hv⟩ := isBoundArg_eval hb ht
    exact ⟨v, by simp [evalRhs_arg, hv, Result.ofOption]⟩
  | ctor ci as =>
    simp only [isTotalCopyOrCtor, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨vs, hvs, hlen⟩ := isBoundArgs_eval hb ht.2
    exact ⟨.ctor ci vs, by simp [evalRhs_ctor, hvs, hlen.trans ht.1, Result.ofOption]⟩
  | proj _ _ _ | prim _ _ | call _ _ => simp [isTotalCopyOrCtor] at ht

private theorem isTotalCopyOrCtor_ne_call {bound : NatSet} {r : Rhs}
    (ht : isTotalCopyOrCtor bound r = true) : ∀ f as, r ≠ .call f as := by
  intro f as h; subst h; simp [isTotalCopyOrCtor] at ht

private theorem isSelfCopy_spec {bound : NatSet} {x : Var} {r : Rhs}
    (h : isSelfCopy bound x r = true) :
    r = .arg (.var x) ∧ bound.contains x = true := by
  cases r with
  | arg a =>
    cases a with
    | var y =>
      simp only [isSelfCopy, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨by rw [h.1], h.2⟩
    | lit _ | erased => simp [isSelfCopy] at h
  | ctor _ _ | proj _ _ _ | prim _ _ | call _ _ => simp [isSelfCopy] at h

/-- Join-point entry relation for `copyPropFir`. -/
private def JEntryCopy (F : Program) (e e' : JEntry) : Prop :=
  e.id = e'.id ∧
  e.charged = e'.charged ∧
  e.params = e'.params ∧
  e.isRec = e'.isRec ∧
  ∃ bound subst targets projs widths,
    e'.body = copyPropCode (insertVarList bound e.params)
      (killSubstVars subst targets e.params).1
      (killSubstVars subst targets e.params).2
      (killProjVars e.params projs)
      (eraseMapList widths e.params) e.body ∧
    EnvBoundOk bound e.env ∧
    SubstOk subst e.env ∧
    TargetsOk subst targets ∧
    ProjsOk F projs e.env ∧
    WidthOk widths e.env ∧
    (∀ v, v ∉ e.params → varFreeInCode v e'.body = true →
      e.env.get? v = e'.env.get? v)

private inductive JStackCopy (F : Program) : List JEntry → List JEntry → Prop where
  | nil : JStackCopy F [] []
  | cons {e e' : JEntry} {J J' : List JEntry} :
      JEntryCopy F e e' → JStackCopy F J J' → JStackCopy F (e :: J) (e' :: J')

private theorem jStackCopy_lookupJ {F : Program} {J J' : List JEntry}
    (hrel : JStackCopy F J J') (j : JoinId) :
    (lookupJ j J = none ∧ lookupJ j J' = none) ∨
    (∃ e rest e' rest',
      lookupJ j J = some (e, rest) ∧
      lookupJ j J' = some (e', rest') ∧
      JEntryCopy F e e' ∧
      JStackCopy F rest rest') := by
  induction hrel with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons e e' J J' he hrest ih =>
    simp only [lookupJ, he.1]
    by_cases hid : e'.id = j
    · simp only [hid, ite_true]
      exact Or.inr ⟨e, J, e', J', rfl, rfl, he, hrest⟩
    · simp only [hid, ite_false]
      exact ih

private theorem jStackCopy_after {F : Program} {e e' : JEntry} {rest rest' : List JEntry}
    (he : JEntryCopy F e e') (hrest : JStackCopy F rest rest') :
    JStackCopy F (e.after rest) (e'.after rest') := by
  obtain ⟨hid, _, hps, hrec, bound, subst, targets, projs, widths,
    hbody, hb, hs, ht, hp, hw, hagree⟩ := he
  unfold JEntry.after
  rw [hrec]
  cases e'.isRec with
  | false => exact hrest
  | true =>
    exact .cons ⟨hid, rfl, hps, rfl, bound, subst, targets, projs, widths,
      hbody, hb, hs, ht, hp, hw, hagree⟩ hrest

private theorem copyPropFir_evalCall_eq_of_lt {F : Program} {k : Nat}
    (ih : ∀ j < k, ∀ bound subst targets projs widths ρ ρ' J J' c,
      EnvBoundOk bound ρ →
      SubstOk subst ρ →
      TargetsOk subst targets →
      ProjsOk F projs ρ →
      WidthOk widths ρ →
      EnvAgreeSfo (copyPropCode bound subst targets projs widths c) ρ ρ' →
      JStackCopy F J J' →
      eval (copyPropFir F) j ρ' J' (copyPropCode bound subst targets projs widths c) =
        eval F j ρ J c)
    (f : FunId) (vs : List Val) :
    evalCall (copyPropFir F) k f vs = evalCall F k f vs := by
  rw [evalCall_eq, evalCall_eq, copyPropFir_fun?]
  cases hfun : F.fun? f with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, copyPropFun_params]
    by_cases hlen : vs.length = fd.params.length
    · simp only [hlen, ite_true]
      cases k with
      | zero => rfl
      | succ j =>
        simp only [IxCC.Sem.later, copyPropFun]
        exact ih j (Nat.lt_succ_self j)
          (insertVarList .leaf (fd.params.map Prod.fst)) .leaf .leaf [] .leaf
          (bindAll .leaf (fd.params.map Prod.fst) vs)
          (bindAll .leaf (fd.params.map Prod.fst) vs) [] [] fd.body
          (envBoundOk_bindAll (envBoundOk_leaf .leaf) (by simpa using hlen))
          (fun _ _ h => by cases h)
          (fun _ _ h => by cases h)
          (fun _ _ _ _ h => by cases h)
          (fun _ _ h => by cases h)
          (fun _ _ => rfl) .nil
    · simp only [hlen, ite_false]

private theorem copyPropFir_eval_eq_aux (F : Program) :
    ∀ (k : Nat) (bound : NatSet) (subst : NatMap Arg) (targets : NatSet)
      (projs : ProjMap) (widths : NatMap Width) (ρ ρ' : Env) (J J' : List JEntry) (c : Code),
      EnvBoundOk bound ρ →
      SubstOk subst ρ →
      TargetsOk subst targets →
      ProjsOk F projs ρ →
      WidthOk widths ρ →
      EnvAgreeSfo (copyPropCode bound subst targets projs widths c) ρ ρ' →
      JStackCopy F J J' →
      eval (copyPropFir F) k ρ' J' (copyPropCode bound subst targets projs widths c) =
        eval F k ρ J c := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    have hcall : ∀ f vs, evalCall (copyPropFir F) k f vs = evalCall F k f vs :=
      copyPropFir_evalCall_eq_of_lt ihK
    intro bound subst targets projs widths ρ ρ' J J' c
    suffices hmeas : ∀ (m : Nat) (bound : NatSet) (subst : NatMap Arg) (targets : NatSet)
        (projs : ProjMap) (widths : NatMap Width) (ρ ρ' : Env) (J J' : List JEntry) (c : Code),
        c.size + jweight J ≤ m →
        EnvBoundOk bound ρ →
        SubstOk subst ρ →
        TargetsOk subst targets →
        ProjsOk F projs ρ →
        WidthOk widths ρ →
        EnvAgreeSfo (copyPropCode bound subst targets projs widths c) ρ ρ' →
        JStackCopy F J J' →
        eval (copyPropFir F) k ρ' J' (copyPropCode bound subst targets projs widths c) =
          eval F k ρ J c from
      hmeas (c.size + jweight J) bound subst targets projs widths ρ ρ' J J' c (Nat.le_refl _)
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihM =>
      intro bound subst targets projs widths ρ ρ' J J' c hm hb hsub ht hproj hw hagree hjrel
      cases c with
      | bind x r body =>
        let r' := simplifyRhs projs widths (substRhs subst r)
        have hlt : body.size + jweight J < m := by simp only [Code.size] at hm; omega
        have hrEq : evalRhs F ρ r' = evalRhs F ρ r := by
          dsimp only [r']
          rw [evalRhs_simplifyRhs hproj hw, evalRhs_substRhs hsub]
        by_cases hself : isSelfCopy bound x r' = true
        · have hcpEq : copyPropCode bound subst targets projs widths (.bind x r body) =
              copyPropCode bound subst targets projs widths body := by
            dsimp only [r'] at hself
            simp only [copyPropCode, hself, ↓reduceIte]
          rw [hcpEq] at hagree ⊢
          obtain ⟨hr'Eq, hbx⟩ := isSelfCopy_spec hself
          obtain ⟨v, hv⟩ := hb x hbx
          have hneCall : ∀ f as, r ≠ .call f as := by
            intro f as h; subst h
            have hc := simplifyRhs_substRhs_call (subst := subst) (projs := projs) (widths := widths) f as
            change r' = .call f (substArgs subst as) at hc
            rw [hr'Eq] at hc; cases hc
          have hrv : evalRhs F ρ r = .ok v := by
            rw [← hrEq, hr'Eq, evalRhs_arg, Arg.eval, hv]; rfl
          rw [eval_bindRhs F k ρ J x r body hneCall, hrv, Result.bind_ok]
          have hρEq : ∀ z, (ρ.insert x v).get? z = ρ.get? z := by
            intro z
            by_cases hzx : z = x
            · subst hzx; rw [NatMap.get?_insert_self, hv]
            · exact NatMap.get?_insert_ne ρ v hzx
          have hb' : EnvBoundOk bound (ρ.insert x v) := fun z hz => by rw [hρEq]; exact hb z hz
          have hsub' : SubstOk subst (ρ.insert x v) := fun z a ha => by
            rw [hρEq]
            have haEq : a.eval (ρ.insert x v) = a.eval ρ :=
              arg_eval_agree fun u _ => hρEq u
            rw [haEq]; exact hsub z a ha
          have hproj' : ProjsOk F projs (ρ.insert x v) := fun y ck idx a hmP => by
            obtain ⟨w, haw, hpr⟩ := hproj y ck idx a hmP
            refine ⟨w, ?_, ?_⟩
            · rw [arg_eval_agree fun u _ => hρEq u]; exact haw
            · rw [evalRhs_agree fun u _ => hρEq u]; exact hpr
          have hw' : WidthOk widths (ρ.insert x v) := fun z wz hz => by
            rw [hρEq]; exact hw z wz hz
          have hagree' : EnvAgreeSfo (copyPropCode bound subst targets projs widths body)
              (ρ.insert x v) ρ' := fun z hz => by
            rw [hρEq]; exact hagree z hz
          exact ihM (body.size + jweight J) hlt bound subst targets projs widths
            (ρ.insert x v) ρ' J J' body (Nat.le_refl _) hb' hsub' ht hproj' hw' hagree' hjrel
        · let boundK := bound.insert x
          let stK := nextSubst subst targets x r'
          let projsK := nextProjs projs x r'
          let widthsK := nextWidths widths x r'
          let body' := copyPropCode boundK stK.1 stK.2 projsK widthsK body
          have hselfF : isSelfCopy bound x (simplifyRhs projs widths (substRhs subst r)) = false :=
            Bool.eq_false_iff.mpr hself
          have hcpEq : copyPropCode bound subst targets projs widths (.bind x r body) =
              if isTotalCopyOrCtor bound r' && !varFreeInCode x body' then body'
              else .bind x r' body' := by
            simp only [copyPropCode, hselfF, Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [hcpEq] at hagree ⊢
          have hst1 := killSubstVar_spec (x := x) ht
          have hsub1 : ∀ v, SubstOk (killSubstVar subst targets x).1 (ρ.insert x v) := by
            intro v z a hget
            obtain ⟨hzx, haNotX, hget0⟩ := hst1.1 z a hget
            rw [NatMap.get?_insert_ne _ _ hzx, arg_eval_insert_of_argNotVar haNotX]
            exact hsub z a hget0
          have hsubK_of_rhs : ∀ v, evalRhs F ρ r' = .ok v →
              SubstOk stK.1 (ρ.insert x v) ∧ TargetsOk stK.1 stK.2 := by
            intro v hrv'
            dsimp only [stK, nextSubst]
            cases hr' : r' with
            | arg a =>
              rw [hr'] at hrv'
              simp only [evalRhs_arg, Result.ofOption] at hrv'
              cases ha : a.eval ρ with
              | none => simp [ha] at hrv'
              | some v0 =>
                simp only [ha, Result.ok.injEq] at hrv'; subst hrv'
                cases a with
                | var y =>
                  by_cases hyx : y = x
                  · subst hyx; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨hsub1 v0, hst1.2⟩
                  · have hbeq : (y == x) = false := beq_false_of_ne hyx
                    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
                    refine ⟨fun z b hget => ?_, fun z u hget => ?_⟩
                    · by_cases hzx : z = x
                      · subst hzx
                        rw [NatMap.get?_insert_self] at hget ⊢
                        cases hget
                        simp only [Arg.eval, NatMap.get?_insert_ne _ _ hyx]
                        exact ha
                      · rw [NatMap.get?_insert_ne _ _ hzx] at hget
                        exact hsub1 v0 z b hget
                    · by_cases hzx : z = x
                      · subst hzx
                        rw [NatMap.get?_insert_self] at hget
                        cases hget
                        rw [natSet_contains_insert_sfo, beq_self_eq_true]; rfl
                      · rw [NatMap.get?_insert_ne _ _ hzx] at hget
                        rw [natSet_contains_insert_sfo, hst1.2 z u hget, Bool.or_true]
                | lit l =>
                  simp only [Arg.eval, Option.some.injEq] at ha; subst ha
                  refine ⟨fun z b hget => ?_, fun z u hget => ?_⟩
                  · by_cases hzx : z = x
                    · subst hzx; rw [NatMap.get?_insert_self] at hget ⊢; cases hget; rfl
                    · rw [NatMap.get?_insert_ne _ _ hzx] at hget; exact hsub1 (.lit l) z b hget
                  · by_cases hzx : z = x
                    · subst hzx; rw [NatMap.get?_insert_self] at hget; cases hget
                    · rw [NatMap.get?_insert_ne _ _ hzx] at hget; exact hst1.2 z u hget
                | erased =>
                  simp only [Arg.eval, Option.some.injEq] at ha; subst ha
                  refine ⟨fun z b hget => ?_, fun z u hget => ?_⟩
                  · by_cases hzx : z = x
                    · subst hzx; rw [NatMap.get?_insert_self] at hget ⊢; cases hget; rfl
                    · rw [NatMap.get?_insert_ne _ _ hzx] at hget; exact hsub1 .erased z b hget
                  · by_cases hzx : z = x
                    · subst hzx; rw [NatMap.get?_insert_self] at hget; cases hget
                    · rw [NatMap.get?_insert_ne _ _ hzx] at hget; exact hst1.2 z u hget
            | ctor _ _ | proj _ _ _ | prim _ _ | call _ _ =>
              exact ⟨hsub1 v, hst1.2⟩
          have hprojK_of_rhs : ∀ v, evalRhs F ρ r' = .ok v →
              ProjsOk F projsK (ρ.insert x v) := by
            intro v hrv'
            have hp1 : ProjsOk F (killProjVar x projs) (ρ.insert x v) := projsOk_killProjVar hproj
            dsimp only [projsK, nextProjs]
            cases hr' : r' with
            | proj y ck idx =>
              by_cases hxy : x = y
              · subst hxy; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; exact hp1
              · have hbne : (x != y) = true := bne_iff_ne.mpr hxy
                simp only [hbne, ↓reduceIte]
                apply projsOk_take
                intro y' ck' idx' a' hmem
                rcases List.mem_cons.mp hmem with heq | hmem1
                · cases heq
                  rw [hr'] at hrv'
                  refine ⟨v, NatMap.get?_insert_self ρ x v, ?_⟩
                  rwa [evalRhs_proj, NatMap.get?_insert_ne _ _ (Ne.symm hxy), ← evalRhs_proj]
                · exact hp1 y' ck' idx' a' hmem1
            | ctor ci as =>
              by_cases hlen : as.length = ci.arity
              · simp only [hlen, beq_self_eq_true, ↓reduceIte]
                rw [hr', evalRhs_ctor] at hrv'
                cases has : evalArgs ρ as with
                | none => simp [has, Result.ofOption, Result.bind] at hrv'
                | some vs =>
                  simp only [has, Result.ofOption, Result.bind_ok] at hrv'
                  split at hrv'
                  · simp only [Result.ok.injEq] at hrv'; subst hrv'
                    apply projsOk_take
                    refine projsOk_addCtorProjs 0 as (killProjVar x projs) ?_ hp1
                    intro i a ha
                    simpa using evalArgs_getElem? has ha
                  · cases hrv'
              · have hbeq : (as.length == ci.arity) = false := beq_false_of_ne hlen
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact hp1
            | arg _ | prim _ _ | call _ _ => exact hp1
          have hwK_of_rhs : ∀ v, evalRhs F ρ r' = .ok v → WidthOk widthsK (ρ.insert x v) :=
            fun v hrv' => widthOk_update hw hrv'
          by_cases hdrop : (isTotalCopyOrCtor bound r' && !varFreeInCode x body') = true
          · -- Dead total copy / literal / erased / saturated constructor binding eliminated!
            simp only [hdrop, ↓reduceIte] at hagree ⊢
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
            obtain ⟨htot, hnotFree⟩ := hdrop
            obtain ⟨v, hrv'⟩ := isTotalCopyOrCtor_eval (F := F) hb htot
            have hneCall : ∀ f as, r ≠ .call f as := by
              intro f as h; subst h
              exact isTotalCopyOrCtor_ne_call htot f (substArgs subst as) rfl
            rw [eval_bindRhs F k ρ J x r body hneCall, ← hrEq, hrv', Result.bind_ok]
            obtain ⟨hsubK, htK⟩ := hsubK_of_rhs v hrv'
            have hagreeK : EnvAgreeSfo body' (ρ.insert x v) ρ' := by
              intro z hz
              have hzx : z ≠ x := fun heq => by subst heq; rw [hnotFree] at hz; cases hz
              rw [NatMap.get?_insert_ne _ _ hzx]
              exact hagree z hz
            exact ihM (body.size + jweight J) hlt boundK stK.1 stK.2 projsK widthsK
              (ρ.insert x v) ρ' J J' body (Nat.le_refl _) (envBoundOk_insert hb)
              hsubK htK (hprojK_of_rhs v hrv') (hwK_of_rhs v hrv') hagreeK hjrel
          · -- Binding kept!
            simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hagree ⊢
            have hagreeR' : ∀ z, varFreeInRhs z r' = true → ρ.get? z = ρ'.get? z :=
              fun z hz => hagree z (by simp [varFreeInCode, hz])
            have hagreeBody : ∀ v, EnvAgreeSfo body' (ρ.insert x v) (ρ'.insert x v) := by
              intro v z hz
              by_cases hzx : z = x
              · subst hzx; simp [NatMap.get?_insert_self]
              · rw [NatMap.get?_insert_ne _ _ hzx, NatMap.get?_insert_ne _ _ hzx]
                exact hagree z (by simp [varFreeInCode, hzx, hz])
            have hnonCall : (∀ f as, r ≠ .call f as) →
                eval (copyPropFir F) k ρ' J' (.bind x r' body') =
                  eval F k ρ J (.bind x r body) := by
              intro hne
              have hne' := simplifyRhs_substRhs_ne_call (subst := subst) (projs := projs)
                (widths := widths) hne
              rw [eval_bindRhs (copyPropFir F) k ρ' J' x r' body' hne',
                eval_bindRhs F k ρ J x r body hne,
                copyPropFir_evalRhs,
                ← evalRhs_agree hagreeR',
                ← hrEq]
              cases hrv' : evalRhs F ρ r' with
              | ok v =>
                simp only [Result.bind_ok]
                obtain ⟨hsubK, htK⟩ := hsubK_of_rhs v hrv'
                exact ihM (body.size + jweight J) hlt boundK stK.1 stK.2 projsK widthsK
                  (ρ.insert x v) (ρ'.insert x v) J J' body (Nat.le_refl _)
                  (envBoundOk_insert hb) hsubK htK (hprojK_of_rhs v hrv')
                  (hwK_of_rhs v hrv') (hagreeBody v) hjrel
              | timeout | resource _ | trap | stuck => rfl
            cases r with
            | call f as =>
              have hr'Call : r' = .call f (substArgs subst as) := rfl
              rw [hr'Call, eval_bindCall, eval_bindCall]
              have hasEq : evalArgs ρ' (substArgs subst as) = evalArgs ρ as := by
                rw [← evalArgs_agree (fun z hz => hagreeR' z (by simpa [hr'Call, varFreeInRhs] using hz)),
                  substArgs_eval hsub]
              rw [hasEq]
              cases evalArgs ρ as with
              | none => rfl
              | some vs =>
                simp only [Result.ofOption, Result.bind_ok, hcall]
                cases evalCall F k f vs with
                | ok v =>
                  simp only [Result.bind_ok]
                  have hstKEq : stK = killSubstVar subst targets x := rfl
                  have hpKEq : projsK = killProjVar x projs := rfl
                  have hwKEq : widthsK = widths.erase x := rfl
                  have hwK : WidthOk widthsK (ρ.insert x v) := by
                    rw [hwKEq]
                    intro z wz hz
                    rw [natMap_get?_erase_sfo] at hz
                    by_cases hzx : z = x
                    · simp [hzx] at hz
                    · simp only [hzx, ↓reduceIte] at hz
                      rw [NatMap.get?_insert_ne _ _ hzx]; exact hw z wz hz
                  exact ihM (body.size + jweight J) hlt boundK stK.1 stK.2 projsK widthsK
                    (ρ.insert x v) (ρ'.insert x v) J J' body (Nat.le_refl _)
                    (envBoundOk_insert hb)
                    (by rw [hstKEq]; exact hsub1 v)
                    (by rw [hstKEq]; exact hst1.2)
                    (by rw [hpKEq]; exact projsOk_killProjVar hproj)
                    hwK (hagreeBody v) hjrel
                | timeout | resource _ | trap | stuck => rfl
            | arg _ => exact hnonCall (by intro _ _ h; cases h)
            | ctor _ _ => exact hnonCall (by intro _ _ h; cases h)
            | proj _ _ _ => exact hnonCall (by intro _ _ h; cases h)
            | prim _ _ => exact hnonCall (by intro _ _ h; cases h)
      | jp j ps isRec b body =>
        simp only [copyPropCode] at hagree ⊢
        rw [eval_jp, eval_jp]
        let e : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec }
        let e' : JEntry := {
          id := j, charged := false, env := ρ', params := ps,
          body := copyPropCode (insertVarList bound ps)
            (killSubstVars subst targets ps).1 (killSubstVars subst targets ps).2
            (killProjVars ps projs) (eraseMapList widths ps) b,
          isRec := isRec }
        have heRel : JEntryCopy F e e' :=
          ⟨rfl, rfl, rfl, rfl, bound, subst, targets, projs, widths,
            rfl, hb, hsub, ht, hproj, hw, fun v hvNot hvFree =>
            hagree v (by simp [varFreeInCode]; exact Or.inl ⟨hvNot, hvFree⟩)⟩
        have hagreeBody : EnvAgreeSfo (copyPropCode bound subst targets projs widths body) ρ ρ' :=
          fun v hv => hagree v (by simp [varFreeInCode, hv])
        have hlt : body.size + jweight (e :: J) < m := by
          simp only [Code.size, jweight, JEntry.weight, e, Bool.false_eq_true, ite_false] at hm ⊢
          omega
        exact ihM (body.size + jweight (e :: J)) hlt bound subst targets projs widths
          ρ ρ' (e :: J) (e' :: J') body (Nat.le_refl _) hb hsub ht hproj hw hagreeBody
          (.cons heRel hjrel)
      | jmp j as =>
        simp only [copyPropCode] at hagree ⊢
        rw [eval_jmp, eval_jmp]
        rcases jStackCopy_lookupJ hjrel j with ⟨hl, hl'⟩ | ⟨e, rest, e', rest', hl, hl', heRel, hrestRel⟩
        · rw [hl, hl']; rfl
        · rw [hl, hl']
          simp only [Result.ofOption, Result.bind_ok]
          have hasEq : evalArgs ρ' (substArgs subst as) = evalArgs ρ as := by
            rw [← evalArgs_agree fun v hv => hagree v (by simpa [varFreeInCode] using hv),
              substArgs_eval hsub]
          rw [hasEq]
          cases evalArgs ρ as with
          | none => rfl
          | some vs =>
            simp only [Result.bind_ok, jumpTo]
            obtain ⟨hid, hchg, hps, hrec, boundE, substE, targetsE, projsE, widthsE,
              hbodyE, hbE, hsubE, htE, hprojE, hwE, hagreeE⟩ := heRel
            rw [← hps, ← hchg]
            by_cases hlen : vs.length = e.params.length
            · simp only [hlen, ↓reduceIte]
              have hbBind : EnvBoundOk (insertVarList boundE e.params)
                  (bindAll e.env e.params vs) :=
                envBoundOk_bindAll hbE hlen
              obtain ⟨hks, htBind⟩ := killSubstVars_spec (ps := e.params) htE
              have hsubBind : SubstOk (killSubstVars substE targetsE e.params).1
                  (bindAll e.env e.params vs) := by
                intro z a hget
                obtain ⟨hzNot, haNot, hget0⟩ := hks z a hget
                rw [bindAll_get?_not_mem_sfo hzNot]
                have haEq : a.eval (bindAll e.env e.params vs) = a.eval e.env := by
                  cases a with
                  | lit _ | erased => rfl
                  | var w =>
                    have hwNot : w ∉ e.params := by
                      intro hmem
                      have := haNot w hmem
                      simp [argNotVar] at this
                    exact bindAll_get?_not_mem_sfo hwNot
                rw [haEq]; exact hsubE z a hget0
              have hprojBind : ProjsOk F (killProjVars e.params projsE)
                  (bindAll e.env e.params vs) := by
                intro y ck idx a hmem
                simp only [killProjVars, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                  List.any_eq_false] at hmem
                obtain ⟨hmem0, hyNotC, haNot⟩ := hmem
                have hyNot : y ∉ e.params := fun hmP => by
                  have := List.contains_iff_mem.mpr hmP
                  rw [hyNotC] at this; cases this
                obtain ⟨w, haw, hpr⟩ := hprojE y ck idx a hmem0
                refine ⟨w, ?_, ?_⟩
                · cases a with
                  | lit _ | erased => exact haw
                  | var u =>
                    have huNot : u ∉ e.params := by
                      intro hmu
                      have := haNot u hmu
                      simp [argNotVar] at this
                    rwa [Arg.eval, bindAll_get?_not_mem_sfo huNot]
                · rwa [evalRhs_proj, bindAll_get?_not_mem_sfo hyNot, ← evalRhs_proj]
              have hwBind : WidthOk (eraseMapList widthsE e.params)
                  (bindAll e.env e.params vs) := by
                intro z wz hz
                rw [eraseMapList_get?] at hz
                by_cases hmem : z ∈ e.params
                · simp [hmem] at hz
                · simp only [hmem, ↓reduceIte] at hz
                  rw [bindAll_get?_not_mem_sfo hmem]
                  exact hwE z wz hz
              have hagreeBind : EnvAgreeSfo e'.body (bindAll e.env e.params vs)
                  (bindAll e'.env e.params vs) := by
                intro v hv
                by_cases hmem : v ∈ e.params
                · exact bindAll_get?_mem_eq_sfo hlen.symm hmem
                · rw [bindAll_get?_not_mem_sfo hmem, bindAll_get?_not_mem_sfo hmem]
                  exact hagreeE v hmem hv
              have hafterRel : JStackCopy F (e.after rest) (e'.after rest') :=
                jStackCopy_after ⟨hid, hchg, hps, hrec, boundE, substE, targetsE, projsE, widthsE,
                  hbodyE, hbE, hsubE, htE, hprojE, hwE, hagreeE⟩ hrestRel
              cases hc : e.charged with
              | true =>
                simp only [ite_true]
                cases k with
                | zero => rfl
                | succ j' =>
                  simp only [IxCC.Sem.later]
                  rw [hbodyE] at hagreeBind ⊢
                  exact ihK j' (Nat.lt_succ_self j')
                    (insertVarList boundE e.params)
                    (killSubstVars substE targetsE e.params).1
                    (killSubstVars substE targetsE e.params).2
                    (killProjVars e.params projsE)
                    (eraseMapList widthsE e.params)
                    (bindAll e.env e.params vs) (bindAll e'.env e.params vs)
                    (e.after rest) (e'.after rest') e.body
                    hbBind hsubBind htBind hprojBind hwBind hagreeBind hafterRel
              | false =>
                simp only [Bool.false_eq_true, ite_false]
                have hlt : e.body.size + jweight (e.after rest) < m := by
                  have hjm := jump_measure hl hc
                  simp only [Code.size] at hjm hm
                  omega
                rw [hbodyE] at hagreeBind ⊢
                exact ihM (e.body.size + jweight (e.after rest)) hlt
                  (insertVarList boundE e.params)
                  (killSubstVars substE targetsE e.params).1
                  (killSubstVars substE targetsE e.params).2
                  (killProjVars e.params projsE)
                  (eraseMapList widthsE e.params)
                  (bindAll e.env e.params vs) (bindAll e'.env e.params vs)
                  (e.after rest) (e'.after rest') e.body
                  (Nat.le_refl _) hbBind hsubBind htBind hprojBind hwBind hagreeBind hafterRel
            · simp [hlen]
      | case x alts d =>
        simp only [copyPropCode] at hagree ⊢
        rw [eval_case, eval_case, copyPropFir_known]
        have hxEq : ρ'.get? (substVar subst x) = ρ.get? x := by
          rw [← hagree (substVar subst x) (by simp [varFreeInCode]), substVar_get? hsub x]
        rw [hxEq]
        cases ρ.get? x with
        | none => rfl
        | some v =>
          simp only [Result.ofOption, Result.bind_ok]
          cases v.asCtor F.known with
          | none => rfl
          | some p =>
            obtain ⟨key, _⟩ := p
            have hagreeAlts : ∀ v, varFreeInAlts v
                (copyPropAlts bound subst targets projs widths alts) = true →
                ρ.get? v = ρ'.get? v :=
              fun v hv => hagree v (by simp [varFreeInCode, hv])
            have hagreeOpt : ∀ v, varFreeInOpt v
                (copyPropOpt bound subst targets projs widths d) = true →
                ρ.get? v = ρ'.get? v :=
              fun v hv => hagree v (by simp [varFreeInCode, hv])
            have hmAlts : Code.altsSize alts + Code.optSize d + jweight J < m := by
              simp only [Code.size] at hm; omega
            clear hm hagree hxEq
            induction alts with
            | nil =>
              simp only [copyPropAlts]
              rw [evalAlts_nil, evalAlts_nil]
              cases d with
              | none => rfl
              | some dc =>
                simp only [copyPropOpt] at hagreeOpt ⊢
                have hlt : dc.size + jweight J < m := by
                  simp only [Code.altsSize, Code.optSize] at hmAlts; omega
                exact ihM (dc.size + jweight J) hlt bound subst targets projs widths
                  ρ ρ' J J' dc (Nat.le_refl _) hb hsub ht hproj hw hagreeOpt hjrel
            | cons alt rest ihA =>
              cases alt with
              | mk key' arm =>
                simp only [copyPropAlts] at hagreeAlts ⊢
                rw [evalAlts_cons, evalAlts_cons]
                by_cases hkey : key' = key
                · simp only [hkey, ite_true]
                  have hlt : arm.size + jweight J < m := by
                    simp only [Code.altsSize] at hmAlts; omega
                  have hagreeArm : EnvAgreeSfo
                      (copyPropCode bound subst targets projs widths arm) ρ ρ' :=
                    fun v hv => hagreeAlts v (by simp [varFreeInAlts, hv])
                  exact ihM (arm.size + jweight J) hlt bound subst targets projs widths
                    ρ ρ' J J' arm (Nat.le_refl _) hb hsub ht hproj hw hagreeArm hjrel
                · simp only [hkey, ite_false]
                  have hagreeRest : ∀ v, varFreeInAlts v
                      (copyPropAlts bound subst targets projs widths rest) = true →
                      ρ.get? v = ρ'.get? v :=
                    fun v hv => hagreeAlts v (by simp [varFreeInAlts, hv])
                  have hmRest : Code.altsSize rest + Code.optSize d + jweight J < m := by
                    simp only [Code.altsSize] at hmAlts; omega
                  exact ihA hagreeRest hmRest
      | ret a =>
        simp only [copyPropCode] at hagree ⊢
        rw [eval_ret, eval_ret]
        have haEq : (substArg subst a).eval ρ' = a.eval ρ := by
          rw [← arg_eval_agree fun v hv => hagree v (by simpa [varFreeInCode] using hv),
            substArg_eval hsub]
        rw [haEq]
      | tcall f as =>
        simp only [copyPropCode] at hagree ⊢
        rw [eval_tcall, eval_tcall]
        have hasEq : evalArgs ρ' (substArgs subst as) = evalArgs ρ as := by
          rw [← evalArgs_agree fun v hv => hagree v (by simpa [varFreeInCode] using hv),
            substArgs_eval hsub]
        rw [hasEq]
        cases evalArgs ρ as with
        | none => rfl
        | some vs => simp only [Result.ofOption, Result.bind_ok, hcall]
      | trap =>
        simp only [copyPropCode]
        rw [eval_trap, eval_trap]

/-- **Exact Semantic Equivalence of `copyPropFir`**:
unconditional two-way `Fir.evalCall` equality for all `F`, `k`, `f`, `vs`. -/
theorem copyPropFir_evalCall_eq (F : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall (copyPropFir F) k f vs = evalCall F k f vs :=
  copyPropFir_evalCall_eq_of_lt (fun j _ => copyPropFir_eval_eq_aux F j) f vs

/-- **Backward Soundness of `copyPropFir`** (unconditional, same clock `k`). -/
theorem copyPropFir_evalCall_backward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {v : Val}
    (h : evalCall (copyPropFir F) k f vs = .ok v) :
    evalCall F k f vs = .ok v := by
  rwa [copyPropFir_evalCall_eq] at h

/-! ## 3. Certified Total Constructor Allocation Sinking & Safe `arrSet`/`arrGet` Reordering -/

/-- Count how many `case` alternatives use `x` free. -/
def countAltsFree (x : Var) : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => (if varFreeInCode x b then 1 else 0) + countAltsFree x rest

/-- Count how many arms (`alts` + optional default) of a `case` use `x` free. -/
def countArmsFree (x : Var) (alts : List Alt) (dflt : Option Code) : Nat :=
  countAltsFree x alts + match dflt with
    | some d => if varFreeInCode x d then 1 else 0
    | none => 0

/-- Total number of arms in a `case`. -/
def countCaseArms (alts : List Alt) (dflt : Option Code) : Nat :=
  alts.length + if dflt.isSome then 1 else 0

/-- Pure non-call, non-allocating, non-array RHS that a sunk constructor binding may move past
without extending live ranges across heap allocations or array mutations. -/
def isPureSinkPast : Rhs → Bool
  | .arg _ => true
  | .proj _ _ _ => true
  | .ctor ci _ => ci.arity == 0
  | .prim op _ => !op.isArr
  | .call _ _ => false

/-- Whether sinking `x := ctor ci as` through pure non-dependent bindings and non-capturing join
declarations reaches a multi-arm `case` where `x` is free in exactly one arm. -/
def canSinkCtorToCase (x : Var) (as : List Arg) : Code → Bool
  | .case s alts dflt =>
    s != x && countCaseArms alts dflt ≥ 2 && countArmsFree x alts dflt == 1
  | .bind y r k =>
    isPureSinkPast r && y != x && !varFreeInRhs x r && !varFreeInArgs y as &&
      canSinkCtorToCase x as k
  | .jp _ ps _ b k =>
    (ps.contains x || !varFreeInCode x b) && canSinkCtorToCase x as k
  | _ => false

mutual

/-- Sink a total constructor binding `.bind x (.ctor ci as)` into the unique arm of a multi-arm
`case` where `x` occurs free, recursing into nested `case`s inside that arm. Never duplicates
code and never creates new join points. -/
def sinkCtorBind (x : Var) (ci : CtorInfo) (as : List Arg) : Code → Code
  | .case s alts dflt =>
    if s != x && countCaseArms alts dflt ≥ 2 && countArmsFree x alts dflt == 1 then
      .case s (sinkCtorAlts x ci as alts) (sinkCtorOpt x ci as dflt)
    else
      .bind x (.ctor ci as) (.case s alts dflt)
  | .bind y r k =>
    if isPureSinkPast r && y != x && !varFreeInRhs x r && !varFreeInArgs y as &&
        canSinkCtorToCase x as k then
      .bind y r (sinkCtorBind x ci as k)
    else
      .bind x (.ctor ci as) (.bind y r k)
  | .jp j ps isRec b k =>
    if (ps.contains x || !varFreeInCode x b) && canSinkCtorToCase x as k then
      .jp j ps isRec b (sinkCtorBind x ci as k)
    else
      .bind x (.ctor ci as) (.jp j ps isRec b k)
  | k => .bind x (.ctor ci as) k

def sinkCtorAlts (x : Var) (ci : CtorInfo) (as : List Arg) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest =>
    .mk key (if varFreeInCode x b then sinkCtorBind x ci as b else b) ::
      sinkCtorAlts x ci as rest

def sinkCtorOpt (x : Var) (ci : CtorInfo) (as : List Arg) : Option Code → Option Code
  | none => none
  | some d => some (if varFreeInCode x d then sinkCtorBind x ci as d else d)

end

/-- Reorder an immediately adjacent `y := arrSet a i val; z := arrGet a i` into
`z := arrGet a i; y := arrSet a i val` when `val` is statically guaranteed bound (`isBoundArg`),
preserving exact two-way equality (including `.trap` and `.stuck`) while keeping `a` unique at
`arrSet` for in-place FBIP array mutation. -/
def reorderSafeArrSetGet (bound : NatSet) (y : Var) (op : IxCC.Lam.Prim) (as : List Arg)
    (k : Code) : Code :=
  match op, as, k with
  | .arr .set, [a, i, val], .bind z (.prim (.arr .get) [a', i']) k' =>
    if a == a' && i == i' && isBoundArg bound val && y != z &&
        !varFreeInArg y a && !varFreeInArg y i &&
        !varFreeInArg z a && !varFreeInArg z i && !varFreeInArg z val then
      .bind z (.prim (.arr .get) [a, i]) (.bind y (.prim (.arr .set) [a, i, val]) k')
    else
      .bind y (.prim op as) k
  | _, _, _ => .bind y (.prim op as) k

mutual

/-- Bottom-up certified total constructor allocation sinking and safe `arrSet`/`arrGet`
reordering on `IxCC.Fir.Code`. -/
def sinkTotalCtorCode (bound : NatSet) : Code → Code
  | .bind x (.ctor ci as) k =>
    let k' := sinkTotalCtorCode (bound.insert x) k
    if as.length == ci.arity && as.all (isBoundArg bound) then
      sinkCtorBind x ci as k'
    else
      .bind x (.ctor ci as) k'
  | .bind x (.prim op as) k =>
    reorderSafeArrSetGet bound x op as (sinkTotalCtorCode (bound.insert x) k)
  | .bind x r k => .bind x r (sinkTotalCtorCode (bound.insert x) k)
  | .jp j ps isRec b k =>
    .jp j ps isRec
      (sinkTotalCtorCode (insertVarList bound ps) b)
      (sinkTotalCtorCode bound k)
  | .case s alts d =>
    .case s (sinkTotalCtorAlts bound alts) (sinkTotalCtorOpt bound d)
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .tcall f as => .tcall f as
  | .trap => .trap

def sinkTotalCtorAlts (bound : NatSet) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest =>
    .mk key (sinkTotalCtorCode bound b) :: sinkTotalCtorAlts bound rest

def sinkTotalCtorOpt (bound : NatSet) : Option Code → Option Code
  | none => none
  | some c => some (sinkTotalCtorCode bound c)

end

/-- Apply `sinkTotalCtorCode` to one `Fir.Fun`, preserving all metadata. -/
def sinkTotalCtorFun (fd : Fun) : Fun :=
  { fd with body := sinkTotalCtorCode (insertVarList .leaf (fd.params.map Prod.fst)) fd.body }

/-- Certified total constructor allocation sinking and safe `arrSet`/`arrGet` reordering pass
on `IxCC.Fir.Program`. -/
def sinkTotalCtorFir (F : Program) : Program :=
  { F with funs := F.funs.map sinkTotalCtorFun }

@[simp] theorem sinkTotalCtorFir_exports (F : Program) : (sinkTotalCtorFir F).exports = F.exports := rfl
@[simp] theorem sinkTotalCtorFir_size (F : Program) : (sinkTotalCtorFir F).size = F.size := rfl
@[simp] theorem sinkTotalCtorFir_ctors (F : Program) : (sinkTotalCtorFir F).ctors = F.ctors := rfl
@[simp] theorem sinkTotalCtorFir_known (F : Program) : (sinkTotalCtorFir F).known = F.known := rfl

theorem sinkTotalCtorFir_fun? (F : Program) (f : FunId) :
    (sinkTotalCtorFir F).fun? f = (F.fun? f).map sinkTotalCtorFun :=
  natMap_get?_map_sfo sinkTotalCtorFun F.funs f

@[simp] theorem sinkTotalCtorFun_params (fd : Fun) : (sinkTotalCtorFun fd).params = fd.params := rfl

@[simp] theorem sinkTotalCtorFir_evalRhs (F : Program) (ρ : Env) (r : Rhs) :
    evalRhs (sinkTotalCtorFir F) ρ r = evalRhs F ρ r := by
  cases r <;> rfl

/-! ### Proof of Exact Semantic Equivalence for `sinkTotalCtorFir` -/

/-- Same-code join-entry environment congruence relation (for `eval_env_congr_sfo`). -/
private def JEntryAgreeSfo (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.params = e₂.params ∧
  e₁.body = e₂.body ∧ e₁.isRec = e₂.isRec ∧
  ∀ v, v ∉ e₁.params → varFreeInCode v e₁.body = true → e₁.env.get? v = e₂.env.get? v

private inductive JStackAgreeSfo : List JEntry → List JEntry → Prop where
  | nil : JStackAgreeSfo [] []
  | cons {e₁ e₂ : JEntry} {J₁ J₂ : List JEntry} :
      JEntryAgreeSfo e₁ e₂ → JStackAgreeSfo J₁ J₂ → JStackAgreeSfo (e₁ :: J₁) (e₂ :: J₂)

private theorem jStackAgreeSfo_refl : ∀ J : List JEntry, JStackAgreeSfo J J
  | [] => .nil
  | _ :: J => .cons ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩ (jStackAgreeSfo_refl J)

private theorem jStackAgreeSfo_lookupJ {J₁ J₂ : List JEntry}
    (h : JStackAgreeSfo J₁ J₂) (j : JoinId) :
    (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
    (∃ e₁ rest₁ e₂ rest₂,
      lookupJ j J₁ = some (e₁, rest₁) ∧
      lookupJ j J₂ = some (e₂, rest₂) ∧
      JEntryAgreeSfo e₁ e₂ ∧
      JStackAgreeSfo rest₁ rest₂) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons e₁ e₂ J₁ J₂ he hrest ih =>
    simp only [lookupJ, ← he.1]
    by_cases hid : e₁.id = j
    · simp only [hid, ite_true]
      exact Or.inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · simp only [hid, ite_false]
      exact ih

private theorem jStackAgreeSfo_after {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryAgreeSfo e₁ e₂) (hr : JStackAgreeSfo r₁ r₂) :
    JStackAgreeSfo (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, hps, hbody, hrec, hagree⟩ := he
  unfold JEntry.after
  rw [← hrec]
  cases e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, hps, hbody, rfl, hagree⟩ hr

private theorem eval_env_congr_sfo (Q : Program) :
    ∀ (k : Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
      EnvAgreeSfo c ρ₁ ρ₂ → JStackAgreeSfo J₁ J₂ →
      eval Q k ρ₁ J₁ c = eval Q k ρ₂ J₂ c := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    intro ρ₁ ρ₂ J₁ J₂ c
    suffices hmeas : ∀ (m : Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
        c.size + jweight J₁ ≤ m → EnvAgreeSfo c ρ₁ ρ₂ → JStackAgreeSfo J₁ J₂ →
        eval Q k ρ₁ J₁ c = eval Q k ρ₂ J₂ c from
      hmeas (c.size + jweight J₁) ρ₁ ρ₂ J₁ J₂ c (Nat.le_refl _)
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihM =>
      intro ρ₁ ρ₂ J₁ J₂ c hm hagree hj
      cases c with
      | bind x r body =>
        have hlt : body.size + jweight J₁ < m := by simp only [Code.size] at hm; omega
        have hagreeR : ∀ z, varFreeInRhs z r = true → ρ₁.get? z = ρ₂.get? z :=
          fun z hz => hagree z (by simp [varFreeInCode, hz])
        have hagreeB : ∀ v, EnvAgreeSfo body (ρ₁.insert x v) (ρ₂.insert x v) := by
          intro v z hz
          by_cases hzx : z = x
          · subst hzx; simp [NatMap.get?_insert_self]
          · rw [NatMap.get?_insert_ne _ _ hzx, NatMap.get?_insert_ne _ _ hzx]
            exact hagree z (by simp [varFreeInCode, hzx, hz])
        have hnonCall : (∀ f bs, r ≠ .call f bs) →
            eval Q k ρ₁ J₁ (.bind x r body) = eval Q k ρ₂ J₂ (.bind x r body) := by
          intro hne
          rw [eval_bindRhs Q k ρ₁ J₁ x r body hne, eval_bindRhs Q k ρ₂ J₂ x r body hne,
            evalRhs_agree hagreeR]
          cases evalRhs Q ρ₂ r with
          | ok v =>
            simp only [Result.bind_ok]
            exact ihM (body.size + jweight J₁) hlt (ρ₁.insert x v) (ρ₂.insert x v)
              J₁ J₂ body (Nat.le_refl _) (hagreeB v) hj
          | timeout | resource _ | trap | stuck => rfl
        cases r with
        | call f as =>
          rw [eval_bindCall, eval_bindCall, evalArgs_agree hagreeR]
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vs =>
            simp only [Result.ofOption, Result.bind_ok]
            cases evalCall Q k f vs with
            | ok v =>
              simp only [Result.bind_ok]
              exact ihM (body.size + jweight J₁) hlt (ρ₁.insert x v) (ρ₂.insert x v)
                J₁ J₂ body (Nat.le_refl _) (hagreeB v) hj
            | timeout | resource _ | trap | stuck => rfl
        | arg _ => exact hnonCall (by intro _ _ h; cases h)
        | ctor _ _ => exact hnonCall (by intro _ _ h; cases h)
        | proj _ _ _ => exact hnonCall (by intro _ _ h; cases h)
        | prim _ _ => exact hnonCall (by intro _ _ h; cases h)
      | jp j ps isRec b body =>
        rw [eval_jp, eval_jp]
        let e₁ : JEntry := { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := isRec }
        let e₂ : JEntry := { id := j, charged := false, env := ρ₂, params := ps, body := b, isRec := isRec }
        have he : JEntryAgreeSfo e₁ e₂ :=
          ⟨rfl, rfl, rfl, rfl, rfl, fun v hnot hfree =>
            hagree v (by simp [varFreeInCode]; exact Or.inl ⟨hnot, hfree⟩)⟩
        have hagreeB : EnvAgreeSfo body ρ₁ ρ₂ := fun v hv => hagree v (by simp [varFreeInCode, hv])
        have hlt : body.size + jweight (e₁ :: J₁) < m := by
          simp only [Code.size, jweight, JEntry.weight, e₁, Bool.false_eq_true, ite_false] at hm ⊢
          omega
        exact ihM (body.size + jweight (e₁ :: J₁)) hlt ρ₁ ρ₂ (e₁ :: J₁) (e₂ :: J₂) body
          (Nat.le_refl _) hagreeB (.cons he hj)
      | jmp j as =>
        rw [eval_jmp, eval_jmp]
        rcases jStackAgreeSfo_lookupJ hj j with ⟨hl1, hl2⟩ | ⟨e₁, r₁, e₂, r₂, hl1, hl2, he, hrest⟩
        · rw [hl1, hl2]; rfl
        · rw [hl1, hl2, evalArgs_agree fun v hv => hagree v (by simpa [varFreeInCode] using hv)]
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vs =>
            simp only [Result.ofOption, Result.bind_ok, jumpTo]
            obtain ⟨hid, hchg, hps, hbody, hrec, henv⟩ := he
            rw [← hps, ← hchg, ← hbody]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              have hagreeB : EnvAgreeSfo e₁.body (bindAll e₁.env e₁.params vs)
                  (bindAll e₂.env e₁.params vs) := by
                intro v hv
                by_cases hmem : v ∈ e₁.params
                · exact bindAll_get?_mem_eq_sfo hlen.symm hmem
                · rw [bindAll_get?_not_mem_sfo hmem, bindAll_get?_not_mem_sfo hmem]
                  exact henv v hmem hv
              have hafter := jStackAgreeSfo_after ⟨hid, hchg, hps, hbody, hrec, henv⟩ hrest
              cases hc : e₁.charged with
              | true =>
                simp only [ite_true]
                cases k with
                | zero => rfl
                | succ k' =>
                  simp only [IxCC.Sem.later]
                  exact ihK k' (Nat.lt_succ_self k') (bindAll e₁.env e₁.params vs)
                    (bindAll e₂.env e₁.params vs) (e₁.after r₁) (e₂.after r₂) e₁.body hagreeB hafter
              | false =>
                simp only [Bool.false_eq_true, ite_false]
                have hlt : e₁.body.size + jweight (e₁.after r₁) < m := by
                  have hjm := jump_measure hl1 hc
                  simp only [Code.size] at hjm hm; omega
                exact ihM (e₁.body.size + jweight (e₁.after r₁)) hlt
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂) e₁.body (Nat.le_refl _) hagreeB hafter
            · simp [hlen]
      | case x alts d =>
        rw [eval_case, eval_case, hagree x (by simp [varFreeInCode])]
        cases ρ₂.get? x with
        | none => rfl
        | some v =>
          simp only [Result.ofOption, Result.bind_ok]
          cases v.asCtor Q.known with
          | none => rfl
          | some p =>
            obtain ⟨key, _⟩ := p
            dsimp only
            have hagreeAlts : ∀ v, varFreeInAlts v alts = true → ρ₁.get? v = ρ₂.get? v :=
              fun v hv => hagree v (by simp [varFreeInCode, hv])
            have hagreeOpt : ∀ v, varFreeInOpt v d = true → ρ₁.get? v = ρ₂.get? v :=
              fun v hv => hagree v (by simp [varFreeInCode, hv])
            have hmAlts : Code.altsSize alts + Code.optSize d + jweight J₁ < m := by
              simp only [Code.size] at hm; omega
            clear hm hagree
            induction alts with
            | nil =>
              rw [evalAlts_nil, evalAlts_nil]
              cases d with
              | none => rfl
              | some dc =>
                have hlt : dc.size + jweight J₁ < m := by
                  simp only [Code.altsSize, Code.optSize] at hmAlts; omega
                exact ihM (dc.size + jweight J₁) hlt ρ₁ ρ₂ J₁ J₂ dc
                  (Nat.le_refl _) hagreeOpt hj
            | cons alt rest ihA =>
              cases alt with
              | mk key' arm =>
                rw [evalAlts_cons, evalAlts_cons]
                by_cases hkey : key' = key
                · simp only [hkey, ite_true]
                  have hlt : arm.size + jweight J₁ < m := by
                    simp only [Code.altsSize] at hmAlts; omega
                  exact ihM (arm.size + jweight J₁) hlt ρ₁ ρ₂ J₁ J₂ arm (Nat.le_refl _)
                    (fun v hv => hagreeAlts v (by simp [varFreeInAlts, hv])) hj
                · simp only [hkey, ite_false]
                  exact ihA (fun v hv => hagreeAlts v (by simp [varFreeInAlts, hv]))
                    (by simp only [Code.altsSize] at hmAlts; omega)
      | ret a =>
        rw [eval_ret, eval_ret, arg_eval_agree fun v hv => hagree v (by simpa [varFreeInCode] using hv)]
      | tcall f as =>
        rw [eval_tcall, eval_tcall, evalArgs_agree fun v hv => hagree v (by simpa [varFreeInCode] using hv)]
      | trap =>
        rw [eval_trap, eval_trap]

private theorem eval_insert_not_free_sfo {Q : Program} {k : Nat} {ρ : Env} {J : List JEntry}
    {x : Var} {v : Val} {c : Code} (hf : varFreeInCode x c = false) :
    eval Q k (ρ.insert x v) J c = eval Q k ρ J c := by
  refine eval_env_congr_sfo Q k (ρ.insert x v) ρ J J c ?_ (jStackAgreeSfo_refl J)
  intro y hy
  have hne : y ≠ x := fun h => by subst h; rw [hf] at hy; cases hy
  exact NatMap.get?_insert_ne ρ v hne

mutual

private theorem eval_sinkCtorBind_eq (Q : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (x : Var) (ci : CtorInfo) (as : List Arg) {v : Val}
    (hv : evalRhs Q ρ (.ctor ci as) = .ok v) (s : Code) :
    eval Q k ρ J (sinkCtorBind x ci as s) = eval Q k (ρ.insert x v) J s := by
  cases s with
  | case u alts d =>
    unfold sinkCtorBind
    split
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      rw [eval_case, eval_case, NatMap.get?_insert_ne ρ v hcond.1.1]
      cases ρ.get? u with
      | none => rfl
      | some vu =>
        simp only [Result.ofOption, Result.bind_ok]
        cases vu.asCtor Q.known with
        | none => rfl
        | some p => exact evalAlts_sinkCtorBind_eq Q k ρ J x ci as hv p.1 alts d
    · rw [eval_bind_ctor, hv]; rfl
  | bind y r body =>
    unfold sinkCtorBind
    split
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨⟨hpure, hyx⟩, hrx⟩, hyas⟩, _⟩ := hcond
      have hrEq : evalRhs Q (ρ.insert x v) r = evalRhs Q ρ r := by
        refine evalRhs_agree fun z hz => ?_
        have hzx : z ≠ x := fun h => by subst h; rw [hrx] at hz; cases hz
        exact NatMap.get?_insert_ne ρ v hzx
      have hv' : ∀ vy, evalRhs Q (ρ.insert y vy) (.ctor ci as) = .ok v := by
        intro vy
        have heq : evalRhs Q (ρ.insert y vy) (.ctor ci as) = evalRhs Q ρ (.ctor ci as) := by
          refine evalRhs_agree fun z hz => ?_
          have hzy : z ≠ y := fun h => by
            subst h; simp only [varFreeInRhs] at hz; rw [hyas] at hz; cases hz
          exact NatMap.get?_insert_ne ρ vy hzy
        rw [heq, hv]
      have hswap : ∀ vy,
          eval Q k ((ρ.insert y vy).insert x v) J body =
            eval Q k ((ρ.insert x v).insert y vy) J body := by
        intro vy
        refine eval_env_congr_sfo Q k _ _ J J body (fun z _ => ?_) (jStackAgreeSfo_refl J)
        by_cases hzx : z = x
        · subst hzx
          rw [NatMap.get?_insert_self, NatMap.get?_insert_ne _ _ (Ne.symm hyx),
            NatMap.get?_insert_self]
        · by_cases hzy : z = y
          · subst hzy
            rw [NatMap.get?_insert_ne _ _ hyx, NatMap.get?_insert_self, NatMap.get?_insert_self]
          · rw [NatMap.get?_insert_ne _ _ hzx, NatMap.get?_insert_ne _ _ hzy,
              NatMap.get?_insert_ne _ _ hzy, NatMap.get?_insert_ne _ _ hzx]
      have hneCall : ∀ f bs, r ≠ .call f bs := by
        intro f bs heq; subst heq; simp [isPureSinkPast] at hpure
      rw [eval_bindRhs Q k ρ J y r _ hneCall, eval_bindRhs Q k (ρ.insert x v) J y r body hneCall,
        hrEq]
      cases evalRhs Q ρ r with
      | ok vy =>
        simp only [Result.bind_ok]
        rw [eval_sinkCtorBind_eq Q k (ρ.insert y vy) J x ci as (hv' vy) body, hswap vy]
      | timeout | resource _ | trap | stuck => rfl
    · rw [eval_bind_ctor, hv]; rfl
  | jp j ps isRec b body =>
    unfold sinkCtorBind
    split
    · next hcond =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        List.contains_iff_mem] at hcond
      rw [eval_jp, eval_jp]
      rw [eval_sinkCtorBind_eq Q k ρ _ x ci as hv body]
      refine eval_env_congr_sfo Q k _ _ _ _ body (fun _ _ => rfl) ?_
      refine .cons ?_ (jStackAgreeSfo_refl J)
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun y hyNot hyFree => ?_⟩
      have hne : y ≠ x := fun h => by
        subst h
        rcases hcond.1 with hmem | hnf
        · exact hyNot hmem
        · rw [hnf] at hyFree; cases hyFree
      exact (NatMap.get?_insert_ne ρ v hne).symm
    · rw [eval_bind_ctor, hv]; rfl
  | jmp _ _ | ret _ | tcall _ _ | trap =>
    unfold sinkCtorBind
    rw [eval_bind_ctor, hv]; rfl
termination_by s.size
decreasing_by
  all_goals simp_wf
  all_goals try simp only [Code.size]
  all_goals omega

private theorem evalAlts_sinkCtorBind_eq (Q : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (x : Var) (ci : CtorInfo) (as : List Arg) {v : Val}
    (hv : evalRhs Q ρ (.ctor ci as) = .ok v)
    (key : IxCC.Key.CtorKey) (alts : List Alt) (d : Option Code) :
    evalAlts Q k ρ J key (sinkCtorAlts x ci as alts) (sinkCtorOpt x ci as d) =
      evalAlts Q k (ρ.insert x v) J key alts d := by
  cases alts with
  | nil =>
    simp only [sinkCtorAlts]
    rw [evalAlts_nil, evalAlts_nil]
    cases d with
    | none => rfl
    | some b =>
      simp only [sinkCtorOpt]
      cases hf : varFreeInCode x b with
      | true =>
        simp only [↓reduceIte]
        exact eval_sinkCtorBind_eq Q k ρ J x ci as hv b
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (eval_insert_not_free_sfo hf).symm
  | cons a rest =>
    cases a with
    | mk key' body =>
      simp only [sinkCtorAlts]
      rw [evalAlts_cons, evalAlts_cons]
      split
      · cases hf : varFreeInCode x body with
        | true =>
          simp only [↓reduceIte]
          exact eval_sinkCtorBind_eq Q k ρ J x ci as hv body
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (eval_insert_not_free_sfo hf).symm
      · exact evalAlts_sinkCtorBind_eq Q k ρ J x ci as hv key rest d
termination_by Code.altsSize alts + Code.optSize d + 1
decreasing_by
  all_goals simp_wf
  all_goals try simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

end

private theorem arg_eval_insert_not_free {ρ : Env} {x : Var} {v : Val} {a : Arg}
    (h : varFreeInArg x a = false) : a.eval (ρ.insert x v) = a.eval ρ := by
  refine arg_eval_agree fun y hy => ?_
  have hne : y ≠ x := fun heq => by subst heq; rw [h] at hy; cases hy
  exact NatMap.get?_insert_ne ρ v hne

private theorem eval_reorderSafeArrSetGet_eq (Q : Program) (k : Nat) (bound : NatSet) (ρ : Env)
    (J : List JEntry) (y : Var) (op : IxCC.Lam.Prim) (as : List Arg) (c : Code)
    (hb : EnvBoundOk bound ρ) :
    eval Q k ρ J (reorderSafeArrSetGet bound y op as c) =
      eval Q k ρ J (.bind y (.prim op as) c) := by
  unfold reorderSafeArrSetGet
  split
  · next a i val z a' i' k' =>
    split
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hvalB⟩, hyz⟩, hya⟩, hyi⟩, hza⟩, hzi⟩, hzval⟩ := hcond
      obtain ⟨vv, hval⟩ := isBoundArg_eval hb hvalB
      rw [eval_bind_prim, eval_bind_prim]
      simp only [evalRhs_prim, evalArgs_cons, evalArgs_nil]
      cases ha : a.eval ρ with
      | none => rfl
      | some va =>
        cases hi : i.eval ρ with
        | none => rfl
        | some vi =>
          simp only [hval, Option.bind_some, Option.map_some, Result.ofOption,
            Result.bind_ok, primResult_arr, IxCC.Src.ArrOp.eval, modelOf]
          cases hasA : va.asArr with
          | none => rfl
          | some xs =>
            cases hasN : vi.asNat with
            | none => rfl
            | some n =>
              by_cases hlt : n < xs.length
              · simp only [hlt, ↓reduceIte, List.getElem?_eq_getElem hlt, Result.bind_ok]
                rw [eval_bind_prim, eval_bind_prim]
                simp only [evalRhs_prim, evalArgs_cons, evalArgs_nil,
                  arg_eval_insert_not_free hya, arg_eval_insert_not_free hyi,
                  arg_eval_insert_not_free hza, arg_eval_insert_not_free hzi,
                  arg_eval_insert_not_free hzval, ha, hi, hval, Option.bind_some, Option.map_some,
                  Result.ofOption, Result.bind_ok, primResult_arr, IxCC.Src.ArrOp.eval, modelOf,
                  hasA, hasN, List.getElem?_eq_getElem hlt, hlt, ↓reduceIte]
                refine eval_env_congr_sfo Q k _ _ J J k' (fun u _ => ?_) (jStackAgreeSfo_refl J)
                by_cases huz : u = z
                · subst huz
                  rw [NatMap.get?_insert_ne _ _ (Ne.symm hyz), NatMap.get?_insert_self,
                    NatMap.get?_insert_self]
                · by_cases huy : u = y
                  · subst huy
                    rw [NatMap.get?_insert_self, NatMap.get?_insert_ne _ _ hyz,
                      NatMap.get?_insert_self]
                  · rw [NatMap.get?_insert_ne _ _ huy, NatMap.get?_insert_ne _ _ huz,
                      NatMap.get?_insert_ne _ _ huz, NatMap.get?_insert_ne _ _ huy]
              · have hnone : xs[n]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
                simp only [hlt, ↓reduceIte, hnone]
                rfl
    · rfl
  · rfl

private def JEntrySinkCtor (e e' : JEntry) : Prop :=
  e.id = e'.id ∧ e.charged = e'.charged ∧ e.env = e'.env ∧
  e.params = e'.params ∧ e.isRec = e'.isRec ∧
  ∃ bound, e'.body = sinkTotalCtorCode (insertVarList bound e.params) e.body ∧
    EnvBoundOk bound e.env

private inductive JStackSinkCtor : List JEntry → List JEntry → Prop where
  | nil : JStackSinkCtor [] []
  | cons {e e' : JEntry} {J J' : List JEntry} :
      JEntrySinkCtor e e' → JStackSinkCtor J J' → JStackSinkCtor (e :: J) (e' :: J')

private theorem jStackSinkCtor_lookupJ {J J' : List JEntry}
    (h : JStackSinkCtor J J') (j : JoinId) :
    (lookupJ j J = none ∧ lookupJ j J' = none) ∨
    (∃ e rest e' rest',
      lookupJ j J = some (e, rest) ∧ lookupJ j J' = some (e', rest') ∧
      JEntrySinkCtor e e' ∧ JStackSinkCtor rest rest') := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons e e' J J' he hrest ih =>
    simp only [lookupJ, he.1]
    by_cases hid : e'.id = j
    · simp only [hid, ite_true]
      exact Or.inr ⟨e, J, e', J', rfl, rfl, he, hrest⟩
    · simp only [hid, ite_false]
      exact ih

private theorem jStackSinkCtor_after {e e' : JEntry} {r r' : List JEntry}
    (he : JEntrySinkCtor e e') (hr : JStackSinkCtor r r') :
    JStackSinkCtor (e.after r) (e'.after r') := by
  obtain ⟨hid, _, henv, hps, hrec, bound, hbody, hb⟩ := he
  unfold JEntry.after
  rw [hrec]
  cases e'.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, henv, hps, rfl, bound, hbody, hb⟩ hr

private theorem sinkTotalCtorFir_evalCall_eq_of_lt {F : Program} {k : Nat}
    (ih : ∀ j < k, ∀ bound ρ J J' c,
      EnvBoundOk bound ρ → JStackSinkCtor J J' →
      eval (sinkTotalCtorFir F) j ρ J' (sinkTotalCtorCode bound c) = eval F j ρ J c)
    (f : FunId) (vs : List Val) :
    evalCall (sinkTotalCtorFir F) k f vs = evalCall F k f vs := by
  rw [evalCall_eq, evalCall_eq, sinkTotalCtorFir_fun?]
  cases hfun : F.fun? f with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, sinkTotalCtorFun_params]
    by_cases hlen : vs.length = fd.params.length
    · simp only [hlen, ite_true]
      cases k with
      | zero => rfl
      | succ j =>
        simp only [IxCC.Sem.later, sinkTotalCtorFun]
        exact ih j (Nat.lt_succ_self j)
          (insertVarList .leaf (fd.params.map Prod.fst))
          (bindAll .leaf (fd.params.map Prod.fst) vs) [] [] fd.body
          (envBoundOk_bindAll (envBoundOk_leaf .leaf) (by simpa using hlen)) .nil
    · simp only [hlen, ite_false]

private theorem sinkTotalCtorFir_eval_eq_aux (F : Program) :
    ∀ (k : Nat) (bound : NatSet) (ρ : Env) (J J' : List JEntry) (c : Code),
      EnvBoundOk bound ρ → JStackSinkCtor J J' →
      eval (sinkTotalCtorFir F) k ρ J' (sinkTotalCtorCode bound c) = eval F k ρ J c := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    have hcall : ∀ f vs, evalCall (sinkTotalCtorFir F) k f vs = evalCall F k f vs :=
      sinkTotalCtorFir_evalCall_eq_of_lt ihK
    intro bound ρ J J' c
    suffices hmeas : ∀ (m : Nat) (bound : NatSet) (ρ : Env) (J J' : List JEntry) (c : Code),
        c.size + jweight J ≤ m → EnvBoundOk bound ρ → JStackSinkCtor J J' →
        eval (sinkTotalCtorFir F) k ρ J' (sinkTotalCtorCode bound c) = eval F k ρ J c from
      hmeas (c.size + jweight J) bound ρ J J' c (Nat.le_refl _)
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihM =>
      intro bound ρ J J' c hm hb hjrel
      cases c with
      | bind x r body =>
        have hlt : body.size + jweight J < m := by simp only [Code.size] at hm; omega
        cases r with
        | ctor ci as =>
          simp only [sinkTotalCtorCode]
          by_cases htot : (as.length == ci.arity && as.all (isBoundArg bound)) = true
          · simp only [htot, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at htot
            obtain ⟨vs, hvs, hlen⟩ := isBoundArgs_eval hb htot.2
            have hv : evalRhs F ρ (.ctor ci as) = .ok (.ctor ci vs) := by
              simp [evalRhs_ctor, hvs, hlen.trans htot.1, Result.ofOption]
            have hv' : evalRhs (sinkTotalCtorFir F) ρ (.ctor ci as) = .ok (.ctor ci vs) := by
              rw [sinkTotalCtorFir_evalRhs]; exact hv
            rw [eval_bind_ctor F k ρ J x ci as body, hv, Result.bind_ok,
              eval_sinkCtorBind_eq (sinkTotalCtorFir F) k ρ J' x ci as hv']
            exact ihM (body.size + jweight J) hlt (bound.insert x) (ρ.insert x (.ctor ci vs))
              J J' body (Nat.le_refl _) (envBoundOk_insert hb) hjrel
          · simp only [htot, Bool.false_eq_true, ↓reduceIte]
            rw [eval_bind_ctor, eval_bind_ctor, sinkTotalCtorFir_evalRhs]
            cases evalRhs F ρ (.ctor ci as) with
            | ok v =>
              simp only [Result.bind_ok]
              exact ihM (body.size + jweight J) hlt (bound.insert x) (ρ.insert x v)
                J J' body (Nat.le_refl _) (envBoundOk_insert hb) hjrel
            | timeout | resource _ | trap | stuck => rfl
        | prim op as =>
          simp only [sinkTotalCtorCode]
          rw [eval_reorderSafeArrSetGet_eq (sinkTotalCtorFir F) k bound ρ J' x op as _ hb,
            eval_bind_prim, eval_bind_prim, sinkTotalCtorFir_evalRhs]
          cases evalRhs F ρ (.prim op as) with
          | ok v =>
            simp only [Result.bind_ok]
            exact ihM (body.size + jweight J) hlt (bound.insert x) (ρ.insert x v)
              J J' body (Nat.le_refl _) (envBoundOk_insert hb) hjrel
          | timeout | resource _ | trap | stuck => rfl
        | call f as =>
          simp only [sinkTotalCtorCode]
          rw [eval_bindCall, eval_bindCall]
          cases evalArgs ρ as with
          | none => rfl
          | some vs =>
            simp only [Result.ofOption, Result.bind_ok, hcall]
            cases evalCall F k f vs with
            | ok v =>
              simp only [Result.bind_ok]
              exact ihM (body.size + jweight J) hlt (bound.insert x) (ρ.insert x v)
                J J' body (Nat.le_refl _) (envBoundOk_insert hb) hjrel
            | timeout | resource _ | trap | stuck => rfl
        | arg a =>
          simp only [sinkTotalCtorCode]
          rw [eval_bind_arg, eval_bind_arg, sinkTotalCtorFir_evalRhs]
          cases evalRhs F ρ (.arg a) with
          | ok v =>
            simp only [Result.bind_ok]
            exact ihM (body.size + jweight J) hlt (bound.insert x) (ρ.insert x v)
              J J' body (Nat.le_refl _) (envBoundOk_insert hb) hjrel
          | timeout | resource _ | trap | stuck => rfl
        | proj y ck idx =>
          simp only [sinkTotalCtorCode]
          rw [eval_bind_proj, eval_bind_proj, sinkTotalCtorFir_evalRhs]
          cases evalRhs F ρ (.proj y ck idx) with
          | ok v =>
            simp only [Result.bind_ok]
            exact ihM (body.size + jweight J) hlt (bound.insert x) (ρ.insert x v)
              J J' body (Nat.le_refl _) (envBoundOk_insert hb) hjrel
          | timeout | resource _ | trap | stuck => rfl
      | jp j ps isRec b body =>
        simp only [sinkTotalCtorCode]
        rw [eval_jp, eval_jp]
        let e : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec }
        let e' : JEntry := {
          id := j, charged := false, env := ρ, params := ps,
          body := sinkTotalCtorCode (insertVarList bound ps) b, isRec := isRec }
        have hlt : body.size + jweight (e :: J) < m := by
          simp only [Code.size, jweight, JEntry.weight, e, Bool.false_eq_true, ite_false] at hm ⊢
          omega
        exact ihM (body.size + jweight (e :: J)) hlt bound ρ (e :: J) (e' :: J') body
          (Nat.le_refl _) hb (.cons ⟨rfl, rfl, rfl, rfl, rfl, bound, rfl, hb⟩ hjrel)
      | jmp j as =>
        simp only [sinkTotalCtorCode]
        rw [eval_jmp, eval_jmp]
        rcases jStackSinkCtor_lookupJ hjrel j with ⟨hl, hl'⟩ | ⟨e, rest, e', rest', hl, hl', heRel, hrestRel⟩
        · rw [hl, hl']; rfl
        · rw [hl, hl']
          cases evalArgs ρ as with
          | none => rfl
          | some vs =>
            simp only [Result.ofOption, Result.bind_ok, jumpTo]
            obtain ⟨hid, hchg, henv, hps, hrec, boundE, hbodyE, hbE⟩ := heRel
            rw [← hps, ← hchg, ← henv, hbodyE]
            by_cases hlen : vs.length = e.params.length
            · simp only [hlen, ↓reduceIte]
              have hbBind := envBoundOk_bindAll hbE hlen
              have hafter := jStackSinkCtor_after ⟨hid, hchg, henv, hps, hrec, boundE, hbodyE, hbE⟩ hrestRel
              cases hc : e.charged with
              | true =>
                simp only [ite_true]
                cases k with
                | zero => rfl
                | succ j' =>
                  simp only [IxCC.Sem.later]
                  exact ihK j' (Nat.lt_succ_self j') (insertVarList boundE e.params)
                    (bindAll e.env e.params vs) (e.after rest) (e'.after rest') e.body hbBind hafter
              | false =>
                simp only [Bool.false_eq_true, ite_false]
                have hlt : e.body.size + jweight (e.after rest) < m := by
                  have hjm := jump_measure hl hc
                  simp only [Code.size] at hjm hm; omega
                exact ihM (e.body.size + jweight (e.after rest)) hlt
                  (insertVarList boundE e.params) (bindAll e.env e.params vs)
                  (e.after rest) (e'.after rest') e.body (Nat.le_refl _) hbBind hafter
            · simp [hlen]
      | case x alts d =>
        simp only [sinkTotalCtorCode]
        rw [eval_case, eval_case, sinkTotalCtorFir_known]
        cases ρ.get? x with
        | none => rfl
        | some v =>
          simp only [Result.ofOption, Result.bind_ok]
          cases v.asCtor F.known with
          | none => rfl
          | some p =>
            obtain ⟨key, _⟩ := p
            have hmAlts : Code.altsSize alts + Code.optSize d + jweight J < m := by
              simp only [Code.size] at hm; omega
            clear hm
            induction alts with
            | nil =>
              simp only [sinkTotalCtorAlts]
              rw [evalAlts_nil, evalAlts_nil]
              cases d with
              | none => rfl
              | some dc =>
                simp only [sinkTotalCtorOpt]
                have hlt : dc.size + jweight J < m := by
                  simp only [Code.altsSize, Code.optSize] at hmAlts; omega
                exact ihM (dc.size + jweight J) hlt bound ρ J J' dc (Nat.le_refl _) hb hjrel
            | cons alt rest ihA =>
              cases alt with
              | mk key' arm =>
                simp only [sinkTotalCtorAlts]
                rw [evalAlts_cons, evalAlts_cons]
                by_cases hkey : key' = key
                · simp only [hkey, ite_true]
                  have hlt : arm.size + jweight J < m := by
                    simp only [Code.altsSize] at hmAlts; omega
                  exact ihM (arm.size + jweight J) hlt bound ρ J J' arm (Nat.le_refl _) hb hjrel
                · simp only [hkey, ite_false]
                  exact ihA (by simp only [Code.altsSize] at hmAlts; omega)
      | ret a => simp only [sinkTotalCtorCode]; rw [eval_ret, eval_ret]
      | tcall f as =>
        simp only [sinkTotalCtorCode]
        rw [eval_tcall, eval_tcall]
        cases evalArgs ρ as with
        | none => rfl
        | some vs => simp only [Result.ofOption, Result.bind_ok, hcall]
      | trap => simp only [sinkTotalCtorCode]; rw [eval_trap, eval_trap]

/-- **Exact Semantic Equivalence of `sinkTotalCtorFir`**:
unconditional two-way `Fir.evalCall` equality for all `F`, `k`, `f`, `vs`. -/
theorem sinkTotalCtorFir_evalCall_eq (F : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall (sinkTotalCtorFir F) k f vs = evalCall F k f vs :=
  sinkTotalCtorFir_evalCall_eq_of_lt (fun j _ => sinkTotalCtorFir_eval_eq_aux F j) f vs

/-- **Backward Soundness of `sinkTotalCtorFir`** (unconditional, same clock `k`). -/
theorem sinkTotalCtorFir_evalCall_backward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {v : Val}
    (h : evalCall (sinkTotalCtorFir F) k f vs = .ok v) :
    evalCall F k f vs = .ok v := by
  rwa [sinkTotalCtorFir_evalCall_eq] at h

/-! ## 4. Exact Two-Way Semantic Equivalence for `IxCC.Own.Plain.AlphaRename.run` -/

section AlphaRenameExact

open IxCC.Own.Plain.AlphaRename

private theorem mapWithKeyAux_get?_sfo {α β : Type} (f : Nat → α → β) :
    ∀ (m : NatMap α) (base step k : Nat),
      (mapWithKeyAux f base step m).get? k = (m.get? k).map (f (base + k * step))
  | .leaf, _, _, _ => rfl
  | .node v z o, base, step, k => by
    simp only [mapWithKeyAux, NatMap.get?, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    split
    · next hk =>
      have hk0 : k = 0 := beq_iff_eq.mp hk
      subst hk0; simp
    · next hk =>
      have hne : k ≠ 0 := fun h => hk (beq_iff_eq.mpr h)
      split
      · next hev =>
        have hmod : k / 2 + k / 2 = k := beq_iff_eq.mp hev
        rw [mapWithKeyAux_get?_sfo f z base (2 * step) (k / 2)]
        have hmul : k / 2 * (2 * step) = k * step := by
          have : k / 2 * 2 = k := by omega
          rw [← Nat.mul_assoc, this]
        rw [hmul]
      · next hodd =>
        have hmod : k / 2 + k / 2 ≠ k := fun h => hodd (beq_iff_eq.mpr h)
        rw [mapWithKeyAux_get?_sfo f o (base + step) (2 * step) (k / 2)]
        have hmul : base + step + k / 2 * (2 * step) = base + k * step := by
          have h1 : k = 2 * (k / 2) + 1 := by omega
          calc base + step + k / 2 * (2 * step)
              = base + (1 + 2 * (k / 2)) * step := by
                rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (k / 2) 2, Nat.add_assoc]
            _ = base + k * step := by congr 2; omega
        rw [hmul]

private theorem alphaRename_fun? (P : Program) (f : FunId) :
    (IxCC.Own.Plain.AlphaRename.run P).fun? f = (P.fun? f).map (renameFun f) := by
  unfold IxCC.Own.Plain.AlphaRename.run Program.fun?
  rw [mapWithKeyAux_get?_sfo renameFun P.funs 0 1 f]
  simp

private theorem allocVars_length_sfo :
    ∀ (ps : List Var) (ren : NatMap Nat) (next : Nat),
      (allocVars ps ren next).1.length = ps.length
  | [], _, _ => rfl
  | _ :: ps, ren, next => by simp only [allocVars, List.length_cons, allocVars_length_sfo ps]

private theorem allocParams_length_sfo :
    ∀ (ps : List (Var × Rep)) (ren : NatMap Nat) (next : Nat),
      (allocParams ps ren next).1.length = ps.length
  | [], _, _ => rfl
  | (_, _) :: ps, ren, next => by
    simp only [allocParams, List.length_cons, allocParams_length_sfo ps]

private theorem renameFun_params_length_sfo (self : FunId) (fd : Fun) :
    (renameFun self fd).params.length = fd.params.length := by
  unfold renameFun
  split
  · exact allocParams_length_sfo fd.params .leaf 0
  · rfl

private abbrev RenEnvEq (bound : NatSet) (ren : NatMap Nat) (next : Nat) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ y, bound.contains y = true → ren.getD y 0 < next ∧ ρ₁.get? y = ρ₂.get? (ren.getD y 0)

private theorem renEnvEq_mono {bound : NatSet} {ren : NatMap Nat} {n₁ n₂ : Nat}
    {ρ₁ ρ₂ : Env} (hle : n₁ ≤ n₂) (he : RenEnvEq bound ren n₁ ρ₁ ρ₂) :
    RenEnvEq bound ren n₂ ρ₁ ρ₂ :=
  fun y hy => ⟨Nat.lt_of_lt_of_le (he y hy).1 hle, (he y hy).2⟩

private theorem allocVars_le_sfo :
    ∀ (ps : List Var) (ren : NatMap Nat) (next : Nat),
      next ≤ (allocVars ps ren next).2.2
  | [], _, next => Nat.le_refl next
  | p :: ps, ren, next =>
    Nat.le_trans (Nat.le_succ next) (allocVars_le_sfo ps (ren.insert p next) (next + 1))

private theorem renCode_le_sfo (self : FunId) :
    ∀ (ren : NatMap Nat) (next : Nat) (c : Code), next ≤ (renCode self ren next c).2
  | ren, next, .bind x _ body =>
    Nat.le_trans (Nat.le_succ next) (renCode_le_sfo self (ren.insert x next) (next + 1) body)
  | ren, next, .jp _ ps _ b body =>
    let h1 := allocVars_le_sfo ps ren next
    let h2 := renCode_le_sfo self (allocVars ps ren next).2.1 (allocVars ps ren next).2.2 b
    let h3 := renCode_le_sfo self ren
      (renCode self (allocVars ps ren next).2.1 (allocVars ps ren next).2.2 b).2 body
    Nat.le_trans h1 (Nat.le_trans h2 h3)
  | ren, next, .case _ alts d =>
    Nat.le_trans (renAlts_le_sfo self ren next alts)
      (renOpt_le_sfo self ren (renAlts self ren next alts).2 d)
  | ren, next, .tcall _ _ => by simp only [renCode]; split <;> omega
  | _, next, .jmp _ _ | _, next, .ret _ | _, next, .trap => Nat.le_refl next
where
  renAlts_le_sfo (self : FunId) :
      ∀ (ren : NatMap Nat) (next : Nat) (alts : List Alt), next ≤ (renAlts self ren next alts).2
    | _, next, [] => Nat.le_refl next
    | ren, next, .mk _ b :: rest =>
      Nat.le_trans (renCode_le_sfo self ren next b)
        (renAlts_le_sfo self ren (renCode self ren next b).2 rest)
  renOpt_le_sfo (self : FunId) :
      ∀ (ren : NatMap Nat) (next : Nat) (d : Option Code), next ≤ (renOpt self ren next d).2
    | _, next, none => Nat.le_refl next
    | ren, next, some c => renCode_le_sfo self ren next c

private theorem renEnvEq_insert {bound : NatSet} {ren : NatMap Nat} {next : Nat}
    {ρ₁ ρ₂ : Env} (he : RenEnvEq bound ren next ρ₁ ρ₂) (x : Var) (v : Val) :
    RenEnvEq (bound.insert x) (ren.insert x next) (next + 1)
      (ρ₁.insert x v) (ρ₂.insert next v) := by
  intro y hy
  rw [natSet_contains_insert_sfo, Bool.or_eq_true, beq_iff_eq] at hy
  by_cases hyx : y = x
  · subst hyx
    simp only [NatMap.getD, NatMap.get?_insert_self, Option.getD_some,
      Nat.lt_succ_self, true_and]
  · rcases hy with h1 | h2
    · exact absurd h1 hyx
    · obtain ⟨hlt, hget⟩ := he y h2
      have hren : (ren.insert x next).getD y 0 = ren.getD y 0 := by
        simp only [NatMap.getD, NatMap.get?_insert_ne _ _ hyx]
      rw [hren]
      exact ⟨Nat.lt_succ_of_lt hlt, by
        rw [NatMap.get?_insert_ne _ _ hyx, NatMap.get?_insert_ne _ _ (Nat.ne_of_lt hlt)]; exact hget⟩

private theorem renEnvEq_allocVars :
    ∀ {ps : List Var} {vs : List Val} {bound : NatSet} {ren : NatMap Nat}
      {next : Nat} {ρ₁ ρ₂ : Env},
      vs.length = ps.length →
      RenEnvEq bound ren next ρ₁ ρ₂ →
      RenEnvEq (insertVars bound ps) (allocVars ps ren next).2.1 (allocVars ps ren next).2.2
        (bindAll ρ₁ ps vs) (bindAll ρ₂ (allocVars ps ren next).1 vs)
  | [], [], _, _, _, _, _, _, he => he
  | [], _ :: _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, bound, ren, next, ρ₁, ρ₂, hlen, he => by
    simp only [insertVars, allocVars, bindAll]
    exact renEnvEq_allocVars (by simpa using hlen) (renEnvEq_insert he p v)

private theorem renEnvEq_allocParams :
    ∀ {ps : List (Var × Rep)} {vs : List Val} {bound : NatSet} {ren : NatMap Nat}
      {next : Nat} {ρ₁ ρ₂ : Env},
      vs.length = ps.length →
      RenEnvEq bound ren next ρ₁ ρ₂ →
      RenEnvEq (insertVars bound (ps.map (·.1))) (allocParams ps ren next).2.1
        (allocParams ps ren next).2.2
        (bindAll ρ₁ (ps.map (·.1)) vs) (bindAll ρ₂ ((allocParams ps ren next).1.map (·.1)) vs)
  | [], [], _, _, _, _, _, _, he => he
  | [], _ :: _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen
  | (p, _) :: ps, v :: vs, bound, ren, next, ρ₁, ρ₂, hlen, he => by
    simp only [List.map_cons, insertVars, allocParams, bindAll]
    exact renEnvEq_allocParams (by simpa using hlen) (renEnvEq_insert he p v)

private theorem renArg_eval_eq {bound : NatSet} {ren : NatMap Nat} {next : Nat}
    {ρ₁ ρ₂ : Env} (he : RenEnvEq bound ren next ρ₁ ρ₂) {a : Arg} (hc : closedArg bound a = true) :
    (renArg ren a).eval ρ₂ = a.eval ρ₁ := by
  cases a with
  | lit _ | erased => rfl
  | var x => exact (he x hc).2.symm

private theorem renArgs_eval_eq {bound : NatSet} {ren : NatMap Nat} {next : Nat}
    {ρ₁ ρ₂ : Env} (he : RenEnvEq bound ren next ρ₁ ρ₂) :
    ∀ {as : List Arg}, closedArgs bound as = true →
      evalArgs ρ₂ (renArgs ren as) = evalArgs ρ₁ as
  | [], _ => rfl
  | a :: rest, hc => by
    simp only [closedArgs, Bool.and_eq_true] at hc
    simp only [renArgs, List.map_cons, evalArgs, renArg_eval_eq he hc.1]
    have ih := renArgs_eval_eq he hc.2
    simp only [renArgs] at ih
    rw [ih]

private theorem renRhs_eval_eq {P : Program} {bound : NatSet} {ren : NatMap Nat}
    {next : Nat} {ρ₁ ρ₂ : Env} (he : RenEnvEq bound ren next ρ₁ ρ₂)
    {r : Rhs} (hc : closedRhs bound r = true) :
    evalRhs (IxCC.Own.Plain.AlphaRename.run P) ρ₂ (renRhs ren r) = evalRhs P ρ₁ r := by
  cases r with
  | arg a => simp only [renRhs, evalRhs, renArg_eval_eq he hc]
  | ctor ci as => simp only [renRhs, evalRhs, renArgs_eval_eq he hc]
  | proj x ck i => simp only [renRhs, evalRhs, (he x hc).2]; rfl
  | prim op as =>
    simp only [renRhs, evalRhs, renArgs_eval_eq he hc]
    cases evalArgs ρ₁ as with
    | none => rfl
    | some vs => rfl
  | call _ _ => rfl

private structure RenJEq (fn : FunId) (e₁ e₂ : JEntry) : Prop where
  id_eq : e₁.id = e₂.id
  charged_eq : e₁.charged = e₂.charged
  isRec_eq : e₁.isRec = e₂.isRec
  state : ∃ bound ren next,
    closedCode (insertVars bound e₁.params) e₁.body = true ∧
    RenEnvEq bound ren next e₁.env e₂.env ∧
    e₂.params = (allocVars e₁.params ren next).1 ∧
    e₂.body = (renCode fn (allocVars e₁.params ren next).2.1 (allocVars e₁.params ren next).2.2 e₁.body).1

private inductive JStackRenEq (self : FunId) : List JEntry → List JEntry → Prop where
  | nil : JStackRenEq self [] []
  | cons {e₁ e₂ : JEntry} {J₁ J₂ : List JEntry} :
      RenJEq self e₁ e₂ → JStackRenEq self J₁ J₂ → JStackRenEq self (e₁ :: J₁) (e₂ :: J₂)

private theorem renJEq_after {self : FunId} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : RenJEq self e₁ e₂) (hr : JStackRenEq self r₁ r₂) :
    JStackRenEq self (e₁.after r₁) (e₂.after r₂) := by
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := he.isRec_eq.symm.trans h1
    simp only [JEntry.after, h1, h2]; exact hr
  | true =>
    have h2 : e₂.isRec = true := he.isRec_eq.symm.trans h1
    simp only [JEntry.after, h1, h2]
    exact .cons ⟨he.id_eq, rfl, rfl, he.state⟩ hr

private theorem renJEq_lookup {self : FunId} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, JStackRenEq self J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      (∃ e₁ r₁ e₂ r₂,
        lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        RenJEq self e₁ e₂ ∧ JStackRenEq self r₁ r₂)
  | [], [], .nil => Or.inl ⟨rfl, rfl⟩
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.id_eq]
    by_cases hje : e₂.id = j
    · simp only [hje, ↓reduceIte]; exact Or.inr ⟨e₁, r₁, e₂, r₂, rfl, rfl, he, hr⟩
    · simp only [hje, ↓reduceIte]; exact renJEq_lookup j hr

private theorem eval_renCode_eq_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, evalCall (IxCC.Own.Plain.AlphaRename.run P) k g vs = evalCall P k g vs)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (self : FunId) (bound : NatSet) (ren : NatMap Nat) (next : Nat)
        (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
      closedCode bound c = true →
      RenEnvEq bound ren next ρ₁ ρ₂ →
      JStackRenEq self J₁ J₂ →
      eval (IxCC.Own.Plain.AlphaRename.run P) k0 ρ₂ J₂ (renCode self ren next c).1 =
        eval P k0 ρ₁ J₁ c) :
    ∀ (m : Nat) (self : FunId) (bound : NatSet) (ren : NatMap Nat) (next : Nat)
      (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      closedCode bound c = true →
      RenEnvEq bound ren next ρ₁ ρ₂ →
      JStackRenEq self J₁ J₂ →
      eval (IxCC.Own.Plain.AlphaRename.run P) k ρ₂ J₂ (renCode self ren next c).1 =
        eval P k ρ₁ J₁ c := by
  intro m; induction m with
  | zero => intro _ _ _ _ c _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro self bound ren next c ρ₁ ρ₂ J₁ J₂ hm hcl he hJ
    cases c with
    | bind x r body =>
      simp only [closedCode, Bool.and_eq_true] at hcl
      have hnonCall : (∀ f bs, r ≠ .call f bs) → (∀ f bs, renRhs ren r ≠ .call f bs) →
          eval (IxCC.Own.Plain.AlphaRename.run P) k ρ₂ J₂
            (renCode self ren next (.bind x r body)).1 = eval P k ρ₁ J₁ (.bind x r body) := by
        intro hne hne'
        simp only [renCode]
        rw [eval_bindRhs (IxCC.Own.Plain.AlphaRename.run P) k ρ₂ J₂ next (renRhs ren r) _ hne',
          eval_bindRhs P k ρ₁ J₁ x r body hne, renRhs_eval_eq he hcl.1]
        cases evalRhs P ρ₁ r with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih self (bound.insert x) (ren.insert x next) (next + 1) body
            (ρ₁.insert x v) (ρ₂.insert next v) J₁ J₂
            (by simp [Code.size] at hm; omega) hcl.2 (renEnvEq_insert he x v) hJ
        | timeout | resource _ | trap | stuck => rfl
      cases r with
      | call g as =>
        simp only [renCode, renRhs]
        rw [eval_bindCall, eval_bindCall, renArgs_eval_eq he hcl.1]
        cases evalArgs ρ₁ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, hCall]
          cases evalCall P k g vs with
          | ok v =>
            simp only [Result.bind_ok]
            exact ih self (bound.insert x) (ren.insert x next) (next + 1) body
              (ρ₁.insert x v) (ρ₂.insert next v) J₁ J₂
              (by simp [Code.size] at hm; omega) hcl.2 (renEnvEq_insert he x v) hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg _ => exact hnonCall (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      | ctor _ _ => exact hnonCall (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      | proj _ _ _ => exact hnonCall (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      | prim _ _ => exact hnonCall (by intro _ _ h; cases h) (by intro _ _ h; cases h)
    | jp j ps rec b body =>
      simp only [closedCode, Bool.and_eq_true] at hcl
      simp only [renCode]
      rw [eval_jp, eval_jp]
      have hle1 : next ≤ (renCode self (allocVars ps ren next).2.1 (allocVars ps ren next).2.2 b).2 :=
        Nat.le_trans (allocVars_le_sfo ps ren next) (renCode_le_sfo self _ _ b)
      have hje : RenJEq self
          { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ₂, params := (allocVars ps ren next).1,
            body := (renCode self (allocVars ps ren next).2.1 (allocVars ps ren next).2.2 b).1,
            isRec := rec } :=
        ⟨rfl, rfl, rfl, ⟨bound, ren, next, hcl.1, he, rfl, rfl⟩⟩
      exact ih self bound ren _ body ρ₁ ρ₂ _ _
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
        hcl.2 (renEnvEq_mono hle1 he) (.cons hje hJ)
    | jmp j as =>
      simp only [renCode]
      rw [eval_jmp, eval_jmp, renArgs_eval_eq he hcl]
      rcases renJEq_lookup j hJ with ⟨hl1, hl2⟩ | ⟨e₁, r₁, e₂, r₂, hl1, hl2, hje, hr⟩
      · rw [hl1, hl2]; rfl
      · rw [hl1, hl2]
        cases evalArgs ρ₁ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo]
          obtain ⟨bJ, renJ, nextJ, hclJ, heJ, hpsJ, hbodyJ⟩ := hje.state
          have hplen : e₂.params.length = e₁.params.length := by
            rw [hpsJ]; exact allocVars_length_sfo e₁.params renJ nextJ
          rw [hplen, ← hje.charged_eq]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            have heB := renEnvEq_allocVars hlen heJ
            rw [hpsJ, hbodyJ]
            cases hch : e₁.charged with
            | true =>
              simp only [ite_true]
              cases k with
              | zero => rfl
              | succ k0 =>
                simp only [IxCC.Sem.later]
                exact hSmall k0 rfl self (insertVars bJ e₁.params)
                  (allocVars e₁.params renJ nextJ).2.1 (allocVars e₁.params renJ nextJ).2.2
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env (allocVars e₁.params renJ nextJ).1 vs)
                  (e₁.after r₁) (e₂.after r₂) e₁.body hclJ heB (renJEq_after hje hr)
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hw := lookupJ_weight j hl1
              have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
              exact ih self (insertVars bJ e₁.params)
                (allocVars e₁.params renJ nextJ).2.1 (allocVars e₁.params renJ nextJ).2.2 e₁.body
                (bindAll e₁.env e₁.params vs) (bindAll e₂.env (allocVars e₁.params renJ nextJ).1 vs)
                (e₁.after r₁) (e₂.after r₂)
                (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
                hclJ heB (renJEq_after hje hr)
          · simp [hlen]
    | case s alts d =>
      simp only [closedCode, Bool.and_eq_true] at hcl
      simp only [renCode]
      rw [eval_case, eval_case, ← (he s hcl.1.1).2]
      cases ρ₁.get? s with
      | none => rfl
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        change (match v.asCtor P.known with | some (key, _) => _ | none => (.stuck : Result Val)) = _
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          have hAlts : ∀ (as' : List Alt) (n' : Nat),
              next ≤ n' →
              closedAlts bound as' = true →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              evalAlts (IxCC.Own.Plain.AlphaRename.run P) k ρ₂ J₂ key
                (renAlts self ren n' as').1 (renOpt self ren (renAlts self ren n' as').2 d).1 =
                evalAlts P k ρ₁ J₁ key as' d := by
            intro as'; induction as' with
            | nil =>
              intro n' hn' _ hsz
              cases d with
              | none => simp only [renAlts, renOpt]; rw [evalAlts_nil, evalAlts_nil]
              | some dc =>
                simp only [renAlts, renOpt]; rw [evalAlts_nil, evalAlts_nil]
                exact ih self bound ren n' dc ρ₁ ρ₂ J₁ J₂
                  (by simp [Code.optSize] at hsz; omega) hcl.2 (renEnvEq_mono hn' he) hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro n' hn' hca hsz
                simp only [closedAlts, Bool.and_eq_true] at hca
                simp only [renAlts]
                rw [evalAlts_cons, evalAlts_cons]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih self bound ren n' ab ρ₁ ρ₂ J₁ J₂
                    (by simp [Code.altsSize] at hsz; omega) hca.1 (renEnvEq_mono hn' he) hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (renCode self ren n' ab).2 (Nat.le_trans hn' (renCode_le_sfo self ren n' ab))
                    hca.2 (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts next (Nat.le_refl _) hcl.1.2 (by simp [Code.size] at hm; omega)
    | ret a =>
      simp only [renCode]
      rw [eval_ret, eval_ret, renArg_eval_eq he hcl]
    | tcall g as =>
      simp only [renCode]
      by_cases htail : (g == self || (renArgs ren as).length ≤ maxCrossTailArgs) = true
      · simp only [htail, ↓reduceIte]
        rw [eval_tcall, eval_tcall, renArgs_eval_eq he hcl]
        cases evalArgs ρ₁ as with
        | none => rfl
        | some vs => simp only [Result.ofOption, Result.bind_ok, hCall]
      · simp only [htail, Bool.false_eq_true, ↓reduceIte]
        rw [eval_bindCall, eval_tcall, renArgs_eval_eq he hcl]
        cases evalArgs ρ₁ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, hCall]
          cases evalCall P k g vs with
          | ok v =>
            simp only [Result.bind_ok]
            rw [eval_ret, Arg.eval, NatMap.get?_insert_self]; rfl
          | timeout | resource _ | trap | stuck => rfl
    | trap => simp only [renCode]; rw [eval_trap, eval_trap]

private theorem eval_same_body_eq_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, evalCall (IxCC.Own.Plain.AlphaRename.run P) k g vs = evalCall P k g vs)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (ρ : Env) (J : List JEntry) (c : Code),
        eval (IxCC.Own.Plain.AlphaRename.run P) k0 ρ J c = eval P k0 ρ J c) :
    ∀ (m : Nat) (c : Code) (ρ : Env) (J : List JEntry),
      c.size + jweight J ≤ m →
      eval (IxCC.Own.Plain.AlphaRename.run P) k ρ J c = eval P k ρ J c := by
  intro m; induction m with
  | zero => intro c _ J hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J hm
    cases c with
    | bind x r body =>
      have hnonCall : (∀ f bs, r ≠ .call f bs) →
          eval (IxCC.Own.Plain.AlphaRename.run P) k ρ J (.bind x r body) =
            eval P k ρ J (.bind x r body) := by
        intro hne
        have hrEq : evalRhs (IxCC.Own.Plain.AlphaRename.run P) ρ r = evalRhs P ρ r := by
          cases r <;> rfl
        rw [eval_bindRhs (IxCC.Own.Plain.AlphaRename.run P) k ρ J x r body hne,
          eval_bindRhs P k ρ J x r body hne, hrEq]
        cases evalRhs P ρ r with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
        | timeout | resource _ | trap | stuck => rfl
      cases r with
      | call g as =>
        rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, hCall]
          cases evalCall P k g vs with
          | ok v =>
            simp only [Result.bind_ok]
            exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
          | timeout | resource _ | trap | stuck => rfl
      | arg _ => exact hnonCall (by intro _ _ h; cases h)
      | ctor _ _ => exact hnonCall (by intro _ _ h; cases h)
      | proj _ _ _ => exact hnonCall (by intro _ _ h; cases h)
      | prim _ _ => exact hnonCall (by intro _ _ h; cases h)
    | jp j ps rec b body =>
      rw [eval_jp, eval_jp]
      exact ih body ρ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J)
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
    | jmp j as =>
      rw [eval_jmp, eval_jmp]
      cases hl : lookupJ j J with
      | none => rfl
      | some p =>
        obtain ⟨e, rest⟩ := p
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo]
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte]
            cases hc : e.charged with
            | true =>
              simp only [ite_true]
              cases k with
              | zero => rfl
              | succ k0 =>
                simp only [IxCC.Sem.later]
                exact hSmall k0 rfl (bindAll e.env e.params vs) (e.after rest) e.body
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hw := lookupJ_weight j hl
              have hwa : jweight (e.after rest) = jweight rest := e.jweight_after rest
              exact ih e.body (bindAll e.env e.params vs) (e.after rest)
                (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega)
          · simp [hlen]
    | case s alts d =>
      rw [eval_case, eval_case]
      cases ρ.get? s with
      | none => rfl
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        change (match v.asCtor P.known with | some (key, _) => _ | none => (.stuck : Result Val)) = _
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              evalAlts (IxCC.Own.Plain.AlphaRename.run P) k ρ J key as' d =
                evalAlts P k ρ J key as' d := by
            intro as'; induction as' with
            | nil =>
              intro hsz
              cases d with
              | none => rw [evalAlts_nil, evalAlts_nil]
              | some dc =>
                rw [evalAlts_nil, evalAlts_nil]
                exact ih dc ρ J (by simp [Code.optSize] at hsz; omega)
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz
                rw [evalAlts_cons, evalAlts_cons]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega)
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by simp [Code.size] at hm; omega)
    | ret a => rw [eval_ret, eval_ret]
    | tcall g as =>
      rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs => simp only [Result.ofOption, Result.bind_ok, hCall]
    | trap => rw [eval_trap, eval_trap]

private theorem alphaRename_joint_eq (P : Program) :
    ∀ (k : Nat),
      (∀ g vs, evalCall (IxCC.Own.Plain.AlphaRename.run P) k g vs = evalCall P k g vs) ∧
      (∀ (self : FunId) (bound : NatSet) (ren : NatMap Nat) (next : Nat)
        (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
        closedCode bound c = true →
        RenEnvEq bound ren next ρ₁ ρ₂ →
        JStackRenEq self J₁ J₂ →
        eval (IxCC.Own.Plain.AlphaRename.run P) k ρ₂ J₂ (renCode self ren next c).1 =
          eval P k ρ₁ J₁ c) ∧
      (∀ (ρ : Env) (J : List JEntry) (c : Code),
        eval (IxCC.Own.Plain.AlphaRename.run P) k ρ J c = eval P k ρ J c) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, evalCall (IxCC.Own.Plain.AlphaRename.run P) 0 g vs = evalCall P 0 g vs := by
      intro g vs
      rw [evalCall_eq, evalCall_eq, alphaRename_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun,
          renameFun_params_length_sfo]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
    refine ⟨hCall,
      fun self bound ren next ρ₁ ρ₂ J₁ J₂ c hcl he hJ =>
        eval_renCode_eq_step P 0 hCall (fun _ h => nomatch h)
          (c.size + jweight J₁) self bound ren next c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hcl he hJ,
      fun ρ J c =>
        eval_same_body_eq_step P 0 hCall (fun _ h => nomatch h)
          (c.size + jweight J) c ρ J (Nat.le_refl _)⟩
  | succ k ih =>
    obtain ⟨_, ihRen, ihSame⟩ := ih
    have hCall : ∀ g vs, evalCall (IxCC.Own.Plain.AlphaRename.run P) (k + 1) g vs =
        evalCall P (k + 1) g vs := by
      intro g vs
      rw [evalCall_eq, evalCall_eq, alphaRename_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun,
          renameFun_params_length_sfo]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, IxCC.Sem.later]
          unfold renameFun
          by_cases hcl : closedCode (insertVars .leaf (fd.params.map (·.1))) fd.body = true
          · simp only [hcl, ↓reduceIte]
            have he0 : RenEnvEq .leaf .leaf 0 .leaf .leaf := fun _ h => by
              simp [NatMap.contains, NatMap.get?] at h
            exact ihRen g (insertVars .leaf (fd.params.map (·.1)))
              (allocParams fd.params .leaf 0).2.1 (allocParams fd.params .leaf 0).2.2
              (bindAll .leaf (fd.params.map (·.1)) vs)
              (bindAll .leaf ((allocParams fd.params .leaf 0).1.map (·.1)) vs)
              [] [] fd.body hcl (renEnvEq_allocParams hlen he0) .nil
          · simp only [hcl, Bool.false_eq_true, ↓reduceIte]
            exact ihSame (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
        · simp [hlen]
    refine ⟨hCall,
      fun self bound ren next ρ₁ ρ₂ J₁ J₂ c hcl he hJ =>
        eval_renCode_eq_step P (k + 1) hCall (fun k0 hk => by cases hk; exact ihRen)
          (c.size + jweight J₁) self bound ren next c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hcl he hJ,
      fun ρ J c =>
        eval_same_body_eq_step P (k + 1) hCall (fun k0 hk => by cases hk; exact ihSame)
          (c.size + jweight J) c ρ J (Nat.le_refl _)⟩

/-- **Exact Semantic Equivalence of `IxCC.Own.Plain.AlphaRename.run`**:
unconditional two-way `Fir.evalCall` equality for all `F`, `k`, `f`, `vs`. -/
theorem alphaRename_evalCall_eq (F : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall (IxCC.Own.Plain.AlphaRename.run F) k f vs = evalCall F k f vs :=
  (alphaRename_joint_eq F k).1 f vs

/-- **Backward Soundness of `IxCC.Own.Plain.AlphaRename.run`** (unconditional, same clock `k`). -/
theorem alphaRename_evalCall_backward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {v : Val}
    (h : evalCall (IxCC.Own.Plain.AlphaRename.run F) k f vs = .ok v) :
    evalCall F k f vs = .ok v := by
  rwa [alphaRename_evalCall_eq] at h

private theorem alphaRename_fun?_params_length (F : Program) (f : FunId) :
    ((IxCC.Own.Plain.AlphaRename.run F).fun? f).map (·.params.length) =
      (F.fun? f).map (·.params.length) := by
  rw [alphaRename_fun?]
  cases F.fun? f with
  | none => rfl
  | some fd => exact congrArg some (renameFun_params_length_sfo f fd)

end AlphaRenameExact

/-! ## 5. Certified Lexical `JoinId` Alpha-Renaming (`alphaRenameJpsFir`) -/

mutual

/-- Strict upper bound on all lexically unbound `JoinId`s referenced by `.jmp` in `c`.
Returns `0` whenever every `.jmp` is bound by an enclosing `.jp`. -/
def unboundJpBoundCode (bound : NatSet) : Code → Nat
  | .bind _ _ k => unboundJpBoundCode bound k
  | .jp j _ isRec b k =>
    let boundB := if isRec then bound.insert j else bound
    Nat.max (unboundJpBoundCode boundB b) (unboundJpBoundCode (bound.insert j) k)
  | .jmp j _ => if bound.contains j then 0 else j + 1
  | .case _ alts d => Nat.max (unboundJpBoundAlts bound alts) (unboundJpBoundOpt bound d)
  | .ret _ | .tcall _ _ | .trap => 0

def unboundJpBoundAlts (bound : NatSet) : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => Nat.max (unboundJpBoundCode bound b) (unboundJpBoundAlts bound rest)

def unboundJpBoundOpt (bound : NatSet) : Option Code → Nat
  | none => 0
  | some c => unboundJpBoundCode bound c

end

mutual

/-- Pre-order list of all `JoinId`s bound by `.jp` nodes in `c`. -/
def definedJpsCode : Code → List JoinId
  | .bind _ _ k => definedJpsCode k
  | .jp j _ _ b k => j :: (definedJpsCode b ++ definedJpsCode k)
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => []
  | .case _ alts d => definedJpsAlts alts ++ definedJpsOpt d

def definedJpsAlts : List Alt → List JoinId
  | [] => []
  | .mk _ b :: rest => definedJpsCode b ++ definedJpsAlts rest

def definedJpsOpt : Option Code → List JoinId
  | none => []
  | some c => definedJpsCode c

end

mutual

/-- Lexical `JoinId` alpha-renaming on `IxCC.Fir.Code`.
Allocates a strictly fresh `JoinId` for every `.jp` node starting at `nextJp`, mapping bound
`.jmp` targets via `jmap` and leaving unbound `.jmp` targets unchanged (fail-closed).
Never modifies `Var`s, `Rhs`, `Arg`, or `params`. -/
def alphaRenameJpsCode (jmap : NatMap JoinId) (nextJp : Nat) : Code → Code × Nat
  | .bind x r k =>
    let (k', next1) := alphaRenameJpsCode jmap nextJp k
    (.bind x r k', next1)
  | .jp j ps isRec b k =>
    let j' := nextJp
    let jmapB := if isRec then jmap.insert j j' else jmap
    let (b', next1) := alphaRenameJpsCode jmapB (j' + 1) b
    let (k', next2) := alphaRenameJpsCode (jmap.insert j j') next1 k
    (.jp j' ps isRec b' k', next2)
  | .jmp j args =>
    let j' := match jmap.get? j with
      | some target => target
      | none => j
    (.jmp j' args, nextJp)
  | .case x alts d =>
    let (alts', next1) := alphaRenameJpsAlts jmap nextJp alts
    let (d', next2) := alphaRenameJpsOpt jmap next1 d
    (.case x alts' d', next2)
  | .ret a => (.ret a, nextJp)
  | .tcall f args => (.tcall f args, nextJp)
  | .trap => (.trap, nextJp)

def alphaRenameJpsAlts (jmap : NatMap JoinId) (nextJp : Nat) : List Alt → List Alt × Nat
  | [] => ([], nextJp)
  | .mk key b :: rest =>
    let (b', next1) := alphaRenameJpsCode jmap nextJp b
    let (rest', next2) := alphaRenameJpsAlts jmap next1 rest
    (.mk key b' :: rest', next2)

def alphaRenameJpsOpt (jmap : NatMap JoinId) (nextJp : Nat) : Option Code → Option Code × Nat
  | none => (none, nextJp)
  | some c =>
    let (c', next1) := alphaRenameJpsCode jmap nextJp c
    (some c', next1)

end

/-- Alpha-rename every `.jp` in a single `Fir.Fun` to strictly fresh `JoinId`s starting at
`unboundJpBoundCode .leaf fd.body` (`0` whenever all `.jmp`s are lexically bound), so unbound
jumps can never be captured by newly allocated join IDs, and update `fd.joins` to `hi`. -/
def alphaRenameJpsFun (fd : Fun) : Fun :=
  let start := unboundJpBoundCode .leaf fd.body
  let (body', hi) := alphaRenameJpsCode .leaf start fd.body
  { fd with body := body', joins := hi }

/-- Certified lexical `JoinId` alpha-renaming pass on `IxCC.Fir.Program`.
Eliminates all duplicate sibling and nested `JoinId`s across every function while preserving
`exports`, `size`, `ctors`, `known`, `params`, and all `Var` bindings. -/
def alphaRenameJpsFir (F : Program) : Program :=
  { F with funs := F.funs.map alphaRenameJpsFun }

@[simp] theorem alphaRenameJpsFir_exports (F : Program) :
    (alphaRenameJpsFir F).exports = F.exports := rfl
@[simp] theorem alphaRenameJpsFir_size (F : Program) :
    (alphaRenameJpsFir F).size = F.size := rfl
@[simp] theorem alphaRenameJpsFir_ctors (F : Program) :
    (alphaRenameJpsFir F).ctors = F.ctors := rfl
@[simp] theorem alphaRenameJpsFir_known (F : Program) :
    (alphaRenameJpsFir F).known = F.known := rfl

theorem alphaRenameJpsFir_fun? (F : Program) (f : FunId) :
    (alphaRenameJpsFir F).fun? f = (F.fun? f).map alphaRenameJpsFun :=
  natMap_get?_map_sfo alphaRenameJpsFun F.funs f

@[simp] theorem alphaRenameJpsFun_params (fd : Fun) :
    (alphaRenameJpsFun fd).params = fd.params := rfl

@[simp] theorem alphaRenameJpsFir_evalRhs (F : Program) (ρ : Env) (r : Rhs) :
    evalRhs (alphaRenameJpsFir F) ρ r = evalRhs F ρ r := by
  cases r <;> rfl

/-! ### Structural Freshness & Exact Semantic Equivalence for `alphaRenameJpsFir` -/

section AlphaRenameJpsExact

theorem alphaRenameJpsCode_le :
    ∀ (jmap : NatMap JoinId) (nextJp : Nat) (c : Code),
      nextJp ≤ (alphaRenameJpsCode jmap nextJp c).2
  | jmap, nextJp, .bind _ _ k => alphaRenameJpsCode_le jmap nextJp k
  | jmap, nextJp, .jp j _ isRec b k =>
    let jmapB := if isRec then jmap.insert j nextJp else jmap
    let h1 := alphaRenameJpsCode_le jmapB (nextJp + 1) b
    let h2 := alphaRenameJpsCode_le (jmap.insert j nextJp)
      (alphaRenameJpsCode jmapB (nextJp + 1) b).2 k
    Nat.le_trans (Nat.le_succ nextJp) (Nat.le_trans h1 h2)
  | jmap, nextJp, .case _ alts d =>
    Nat.le_trans (alphaRenameJpsAlts_le jmap nextJp alts)
      (alphaRenameJpsOpt_le jmap (alphaRenameJpsAlts jmap nextJp alts).2 d)
  | _, nextJp, .jmp _ _ | _, nextJp, .ret _ | _, nextJp, .tcall _ _ | _, nextJp, .trap =>
    Nat.le_refl nextJp
where
  alphaRenameJpsAlts_le :
      ∀ (jmap : NatMap JoinId) (nextJp : Nat) (alts : List Alt),
        nextJp ≤ (alphaRenameJpsAlts jmap nextJp alts).2
    | _, nextJp, [] => Nat.le_refl nextJp
    | jmap, nextJp, .mk _ b :: rest =>
      Nat.le_trans (alphaRenameJpsCode_le jmap nextJp b)
        (alphaRenameJpsAlts_le jmap (alphaRenameJpsCode jmap nextJp b).2 rest)
  alphaRenameJpsOpt_le :
      ∀ (jmap : NatMap JoinId) (nextJp : Nat) (d : Option Code),
        nextJp ≤ (alphaRenameJpsOpt jmap nextJp d).2
    | _, nextJp, none => Nat.le_refl nextJp
    | jmap, nextJp, some c => alphaRenameJpsCode_le jmap nextJp c

private theorem list_range'_append_eq (s a b : Nat) (h1 : s ≤ a) (h2 : a ≤ b) :
    List.range' s (a - s) ++ List.range' a (b - a) = List.range' s (b - s) := by
  have h : ∀ n s a b, a - s = n → s ≤ a → a ≤ b →
      List.range' s n ++ List.range' a (b - a) = List.range' s (b - s) := by
    intro n; induction n with
    | zero =>
      intro s a b hn h1 h2
      have hsa : s = a := by omega
      subst hsa
      simp [List.range']
    | succ n ih =>
      intro s a b hn h1 h2
      have hbs : b - s = (b - (s + 1)) + 1 := by omega
      rw [hbs]
      simp only [List.range', List.cons_append]
      congr 1
      exact ih (s + 1) a b (by omega) (by omega) h2
  exact h (a - s) s a b rfl h1 h2

private theorem mem_list_range'_iff {s n j : Nat} :
    j ∈ List.range' s n ↔ s ≤ j ∧ j < s + n := by
  induction n generalizing s with
  | zero => simp [List.range']
  | succ n ih =>
    simp only [List.range', List.mem_cons, ih]
    omega

private theorem nodup_list_range' (s n : Nat) : (List.range' s n).Nodup := by
  induction n generalizing s with
  | zero => exact List.nodup_nil
  | succ n ih =>
    simp only [List.range', List.nodup_cons]
    refine ⟨fun hmem => ?_, ih (s + 1)⟩
    have ⟨hge, _⟩ := mem_list_range'_iff.mp hmem
    omega

/-- `alphaRenameJpsCode jmap start c` binds the exact contiguous interval
`List.range' start (next - start)` in pre-order. -/
theorem definedJpsCode_alphaRenameJpsCode :
    ∀ (jmap : NatMap JoinId) (start : Nat) (c : Code),
      definedJpsCode (alphaRenameJpsCode jmap start c).1 =
        List.range' start ((alphaRenameJpsCode jmap start c).2 - start)
  | jmap, start, .bind _ _ k => definedJpsCode_alphaRenameJpsCode jmap start k
  | jmap, start, .jp j _ isRec b k => by
    simp only [alphaRenameJpsCode, definedJpsCode]
    have h1 : start + 1 ≤
        (alphaRenameJpsCode (if isRec then jmap.insert j start else jmap) (start + 1) b).2 :=
      alphaRenameJpsCode_le _ (start + 1) b
    have h2 : (alphaRenameJpsCode (if isRec then jmap.insert j start else jmap) (start + 1) b).2 ≤
        (alphaRenameJpsCode (jmap.insert j start)
          (alphaRenameJpsCode (if isRec then jmap.insert j start else jmap) (start + 1) b).2 k).2 :=
      alphaRenameJpsCode_le _ _ k
    rw [definedJpsCode_alphaRenameJpsCode (if isRec then jmap.insert j start else jmap) (start + 1) b,
      definedJpsCode_alphaRenameJpsCode (jmap.insert j start) _ k,
      list_range'_append_eq (start + 1) _ _ h1 h2]
    have hsub :
        (alphaRenameJpsCode (jmap.insert j start)
          (alphaRenameJpsCode (if isRec then jmap.insert j start else jmap) (start + 1) b).2 k).2 - start =
        ((alphaRenameJpsCode (jmap.insert j start)
          (alphaRenameJpsCode (if isRec then jmap.insert j start else jmap) (start + 1) b).2 k).2 - (start + 1)) + 1 := by
      omega
    rw [hsub]
    rfl
  | jmap, start, .case _ alts d => by
    simp only [alphaRenameJpsCode, definedJpsCode]
    have h1 : start ≤ (alphaRenameJpsAlts jmap start alts).2 :=
      alphaRenameJpsCode_le.alphaRenameJpsAlts_le jmap start alts
    have h2 : (alphaRenameJpsAlts jmap start alts).2 ≤
        (alphaRenameJpsOpt jmap (alphaRenameJpsAlts jmap start alts).2 d).2 :=
      alphaRenameJpsCode_le.alphaRenameJpsOpt_le jmap _ d
    rw [definedJpsAlts_alphaRenameJpsAlts jmap start alts,
      definedJpsOpt_alphaRenameJpsOpt jmap _ d,
      list_range'_append_eq start _ _ h1 h2]
  | _, start, .jmp _ _ | _, start, .ret _ | _, start, .tcall _ _ | _, start, .trap => by
    simp [alphaRenameJpsCode, definedJpsCode]
where
  definedJpsAlts_alphaRenameJpsAlts :
      ∀ (jmap : NatMap JoinId) (start : Nat) (alts : List Alt),
        definedJpsAlts (alphaRenameJpsAlts jmap start alts).1 =
          List.range' start ((alphaRenameJpsAlts jmap start alts).2 - start)
    | _, start, [] => by simp [alphaRenameJpsAlts, definedJpsAlts]
    | jmap, start, .mk _ b :: rest => by
      simp only [alphaRenameJpsAlts, definedJpsAlts]
      have h1 : start ≤ (alphaRenameJpsCode jmap start b).2 :=
        alphaRenameJpsCode_le jmap start b
      have h2 : (alphaRenameJpsCode jmap start b).2 ≤
          (alphaRenameJpsAlts jmap (alphaRenameJpsCode jmap start b).2 rest).2 :=
        alphaRenameJpsCode_le.alphaRenameJpsAlts_le jmap _ rest
      rw [definedJpsCode_alphaRenameJpsCode jmap start b,
        definedJpsAlts_alphaRenameJpsAlts jmap _ rest,
        list_range'_append_eq start _ _ h1 h2]
  definedJpsOpt_alphaRenameJpsOpt :
      ∀ (jmap : NatMap JoinId) (start : Nat) (d : Option Code),
        definedJpsOpt (alphaRenameJpsOpt jmap start d).1 =
          List.range' start ((alphaRenameJpsOpt jmap start d).2 - start)
    | _, start, none => by simp [alphaRenameJpsOpt, definedJpsOpt]
    | jmap, start, some c => definedJpsCode_alphaRenameJpsCode jmap start c

/-- Every `.jp` produced by `alphaRenameJpsCode jmap start c` receives a pairwise distinct
`JoinId`. -/
theorem alphaRenameJpsCode_definedJps_nodup (jmap : NatMap JoinId) (start : Nat) (c : Code) :
    (definedJpsCode (alphaRenameJpsCode jmap start c).1).Nodup := by
  rw [definedJpsCode_alphaRenameJpsCode]
  exact nodup_list_range' start _

/-- Every `.jp` produced by `alphaRenameJpsCode jmap start c` lies in `[start, next)`. -/
theorem alphaRenameJpsCode_definedJps_bounds (jmap : NatMap JoinId) (start : Nat) (c : Code)
    {j : JoinId} (hj : j ∈ definedJpsCode (alphaRenameJpsCode jmap start c).1) :
    start ≤ j ∧ j < (alphaRenameJpsCode jmap start c).2 := by
  rw [definedJpsCode_alphaRenameJpsCode, mem_list_range'_iff] at hj
  have hle := alphaRenameJpsCode_le jmap start c
  exact ⟨hj.1, Nat.lt_of_lt_of_le hj.2 (by omega)⟩

/-- Every `.jp` in `alphaRenameJpsFun fd` receives a pairwise distinct `JoinId`. -/
theorem alphaRenameJpsFun_definedJps_nodup (fd : Fun) :
    (definedJpsCode (alphaRenameJpsFun fd).body).Nodup :=
  alphaRenameJpsCode_definedJps_nodup .leaf (unboundJpBoundCode .leaf fd.body) fd.body

/-- Every `.jp` in `alphaRenameJpsFun fd` is strictly `< (alphaRenameJpsFun fd).joins`. -/
theorem alphaRenameJpsFun_definedJps_lt_joins (fd : Fun)
    {j : JoinId} (hj : j ∈ definedJpsCode (alphaRenameJpsFun fd).body) :
    j < (alphaRenameJpsFun fd).joins :=
  (alphaRenameJpsCode_definedJps_bounds .leaf (unboundJpBoundCode .leaf fd.body) fd.body hj).2

/-- Lexical join-stack correspondence between original stack `J₁` and alpha-renamed stack `J₂`
at fresh counter `next`, lexical bound set `bound`, and mapping `jmap`, with all unbound jumps
strictly below `start` and all allocated target join IDs in `[start, next)`. -/
private inductive JStackJpRel (start : Nat) :
    List JEntry → List JEntry → Nat → NatSet → NatMap JoinId → Prop where
  | nil {next : Nat} :
      start ≤ next →
      JStackJpRel start [] [] next .leaf .leaf
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} {nextJ next : Nat}
      {boundJ : NatSet} {jmapJ : NatMap JoinId} :
      JStackJpRel start r₁ r₂ nextJ boundJ jmapJ →
      start ≤ nextJ →
      e₂.id = nextJ →
      nextJ < next →
      e₁.charged = e₂.charged →
      e₁.env = e₂.env →
      e₁.params = e₂.params →
      e₁.isRec = e₂.isRec →
      unboundJpBoundCode (if e₁.isRec then boundJ.insert e₁.id else boundJ) e₁.body ≤ start →
      e₂.body = (alphaRenameJpsCode
        (if e₁.isRec then jmapJ.insert e₁.id nextJ else jmapJ) (nextJ + 1) e₁.body).1 →
      JStackJpRel start (e₁ :: r₁) (e₂ :: r₂) next (boundJ.insert e₁.id) (jmapJ.insert e₁.id nextJ)

private theorem JStackJpRel.start_le {start : Nat} {J₁ J₂ : List JEntry} {next : Nat}
    {bound : NatSet} {jmap : NatMap JoinId}
    (h : JStackJpRel start J₁ J₂ next bound jmap) :
    start ≤ next := by
  cases h with
  | nil hst => exact hst
  | cons _ hst _ hlt _ _ _ _ _ _ => exact Nat.le_of_lt (Nat.lt_of_le_of_lt hst hlt)

private theorem JStackJpRel.mono {start : Nat} {J₁ J₂ : List JEntry} {next next' : Nat}
    {bound : NatSet} {jmap : NatMap JoinId}
    (hle : next ≤ next') (h : JStackJpRel start J₁ J₂ next bound jmap) :
    JStackJpRel start J₁ J₂ next' bound jmap := by
  cases h with
  | nil hst => exact .nil (Nat.le_trans hst hle)
  | cons htail hst hid hlt hch henv hps hrec hubB hbody =>
    exact .cons htail hst hid (Nat.lt_of_lt_of_le hlt hle) hch henv hps hrec hubB hbody

private theorem JStackJpRel.jmap_lt {start : Nat} :
    ∀ {J₁ J₂ : List JEntry} {next : Nat} {bound : NatSet} {jmap : NatMap JoinId},
      JStackJpRel start J₁ J₂ next bound jmap →
      ∀ {j j' : JoinId}, jmap.get? j = some j' → j' < next
  | _, _, _, _, _, .nil _, _, _, hget => by simp [NatMap.get?] at hget
  | _, _, _, _, _, .cons (e₁ := e₁) htail _ _ hlt _ _ _ _ _ _, j, j', hget => by
    by_cases hje : j = e₁.id
    · subst hje
      rw [NatMap.get?_insert_self] at hget
      cases hget
      exact hlt
    · rw [NatMap.get?_insert_ne _ _ hje] at hget
      exact Nat.lt_trans (htail.jmap_lt hget) hlt

private theorem JStackJpRel.bound_false_of_get?_none {start : Nat} :
    ∀ {J₁ J₂ : List JEntry} {next : Nat} {bound : NatSet} {jmap : NatMap JoinId},
      JStackJpRel start J₁ J₂ next bound jmap →
      ∀ {j : JoinId}, jmap.get? j = none → bound.contains j = false
  | _, _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, _, .cons (e₁ := e₁) htail _ _ _ _ _ _ _ _ _, j, hget => by
    by_cases hje : j = e₁.id
    · subst hje
      rw [NatMap.get?_insert_self] at hget
      cases hget
    · rw [NatMap.get?_insert_ne _ _ hje] at hget
      rw [natSet_contains_insert_sfo, beq_false_of_ne hje, Bool.false_or]
      exact htail.bound_false_of_get?_none hget

private theorem JStackJpRel.lookupJ_none_left {start : Nat} :
    ∀ {J₁ J₂ : List JEntry} {next : Nat} {bound : NatSet} {jmap : NatMap JoinId},
      JStackJpRel start J₁ J₂ next bound jmap →
      ∀ {j : JoinId}, jmap.get? j = none → lookupJ j J₁ = none
  | _, _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, _, .cons (e₁ := e₁) htail _ _ _ _ _ _ _ _ _, j, hget => by
    by_cases hje : j = e₁.id
    · subst hje
      rw [NatMap.get?_insert_self] at hget
      cases hget
    · rw [NatMap.get?_insert_ne _ _ hje] at hget
      have hne : e₁.id ≠ j := Ne.symm hje
      simp only [lookupJ, hne, ↓reduceIte]
      exact htail.lookupJ_none_left hget

private theorem JStackJpRel.lookupJ_none_right {start : Nat} :
    ∀ {J₁ J₂ : List JEntry} {next : Nat} {bound : NatSet} {jmap : NatMap JoinId},
      JStackJpRel start J₁ J₂ next bound jmap →
      ∀ {j : JoinId}, j < start → lookupJ j J₂ = none
  | _, _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, _, .cons (e₂ := e₂) htail hst hid _ _ _ _ _ _ _, j, hjlt => by
    have hne : e₂.id ≠ j := by rw [hid]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hjlt hst)
    simp only [lookupJ, hne, ↓reduceIte]
    exact htail.lookupJ_none_right hjlt

private theorem JStackJpRel.lookupJ_some {start : Nat} :
    ∀ {J₁ J₂ : List JEntry} {next : Nat} {bound : NatSet} {jmap : NatMap JoinId},
      JStackJpRel start J₁ J₂ next bound jmap →
      ∀ {j j' : JoinId}, jmap.get? j = some j' →
      ∃ e₁ r₁ e₂ r₂ nextB boundB jmapB,
        lookupJ j J₁ = some (e₁, r₁) ∧
        lookupJ j' J₂ = some (e₂, r₂) ∧
        e₁.charged = e₂.charged ∧
        e₁.env = e₂.env ∧
        e₁.params = e₂.params ∧
        unboundJpBoundCode boundB e₁.body ≤ start ∧
        e₂.body = (alphaRenameJpsCode jmapB nextB e₁.body).1 ∧
        JStackJpRel start (e₁.after r₁) (e₂.after r₂) nextB boundB jmapB
  | _, _, _, _, _, .nil _, _, _, hget => by simp [NatMap.get?] at hget
  | _, _, _, _, _, .cons (e₁ := e₁) (e₂ := e₂) (r₁ := r₁) (r₂ := r₂) (nextJ := nextJ)
      (boundJ := boundJ) (jmapJ := jmapJ)
      htail hst hid _ hch henv hps hrec hubB hbody, j, j', hget => by
    by_cases hje : j = e₁.id
    · subst hje
      rw [NatMap.get?_insert_self] at hget
      cases hget
      refine ⟨e₁, r₁, e₂, r₂, nextJ + 1,
        (if e₁.isRec then boundJ.insert e₁.id else boundJ),
        (if e₁.isRec then jmapJ.insert e₁.id nextJ else jmapJ),
        by simp [lookupJ], by simp [lookupJ, hid], hch, henv, hps, hubB, hbody, ?_⟩
      cases hrec1 : e₁.isRec with
      | false =>
        have hrec2 : e₂.isRec = false := hrec.symm.trans hrec1
        simp only [JEntry.after, hrec1, hrec2, Bool.false_eq_true, ↓reduceIte]
        exact htail.mono (Nat.le_succ nextJ)
      | true =>
        have hrec2 : e₂.isRec = true := hrec.symm.trans hrec1
        simp only [JEntry.after, hrec1, hrec2, ↓reduceIte]
        exact .cons htail hst hid (Nat.lt_succ_self nextJ) rfl henv hps
          rfl (by simpa [hrec1] using hubB) (by simpa [hrec1] using hbody)
    · rw [NatMap.get?_insert_ne _ _ hje] at hget
      have hjlt : j' < nextJ := htail.jmap_lt hget
      have hne1 : e₁.id ≠ j := Ne.symm hje
      have hne2 : e₂.id ≠ j' := by rw [hid]; exact Nat.ne_of_gt hjlt
      obtain ⟨e₁', r₁', e₂', r₂', nextB, boundB, jmapB, hl1, hl2, hch', henv', hps',
        hubB', hbody', hJafter⟩ := htail.lookupJ_some hget
      exact ⟨e₁', r₁', e₂', r₂', nextB, boundB, jmapB,
        by simp only [lookupJ, hne1, ↓reduceIte]; exact hl1,
        by simp only [lookupJ, hne2, ↓reduceIte]; exact hl2,
        hch', henv', hps', hubB', hbody', hJafter⟩

private theorem eval_alphaRenameJps_eq_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, evalCall (alphaRenameJpsFir P) k g vs = evalCall P k g vs)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (start next : Nat) (bound : NatSet) (jmap : NatMap JoinId)
        (ρ : Env) (J₁ J₂ : List JEntry) (c : Code),
      unboundJpBoundCode bound c ≤ start →
      JStackJpRel start J₁ J₂ next bound jmap →
      eval (alphaRenameJpsFir P) k0 ρ J₂ (alphaRenameJpsCode jmap next c).1 =
        eval P k0 ρ J₁ c) :
    ∀ (m : Nat) (start next : Nat) (bound : NatSet) (jmap : NatMap JoinId)
      (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      unboundJpBoundCode bound c ≤ start →
      JStackJpRel start J₁ J₂ next bound jmap →
      eval (alphaRenameJpsFir P) k ρ J₂ (alphaRenameJpsCode jmap next c).1 =
        eval P k ρ J₁ c := by
  intro m; induction m with
  | zero => intro _ _ _ _ c _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro start next bound jmap c ρ J₁ J₂ hm hub hJ
    cases c with
    | bind x r body =>
      have hnonCall : (∀ f bs, r ≠ .call f bs) →
          eval (alphaRenameJpsFir P) k ρ J₂ (alphaRenameJpsCode jmap next (.bind x r body)).1 =
            eval P k ρ J₁ (.bind x r body) := by
        intro hne
        simp only [alphaRenameJpsCode]
        rw [eval_bindRhs (alphaRenameJpsFir P) k ρ J₂ x r _ hne,
          eval_bindRhs P k ρ J₁ x r body hne, alphaRenameJpsFir_evalRhs]
        cases evalRhs P ρ r with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih start next bound jmap body (ρ.insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega) hub hJ
        | timeout | resource _ | trap | stuck => rfl
      cases r with
      | call g as =>
        simp only [alphaRenameJpsCode]
        rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, hCall]
          cases evalCall P k g vs with
          | ok v =>
            simp only [Result.bind_ok]
            exact ih start next bound jmap body (ρ.insert x v) J₁ J₂
              (by simp [Code.size] at hm; omega) hub hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg _ => exact hnonCall (by intro _ _ h; cases h)
      | ctor _ _ => exact hnonCall (by intro _ _ h; cases h)
      | proj _ _ _ => exact hnonCall (by intro _ _ h; cases h)
      | prim _ _ => exact hnonCall (by intro _ _ h; cases h)
    | jp j ps isRec b body =>
      simp only [unboundJpBoundCode, Nat.max_le] at hub
      simp only [alphaRenameJpsCode]
      rw [eval_jp, eval_jp]
      have hst : start ≤ next := hJ.start_le
      have hlt : next < (alphaRenameJpsCode
          (if isRec then jmap.insert j next else jmap) (next + 1) b).2 :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self next) (alphaRenameJpsCode_le _ (next + 1) b)
      have hJ' : JStackJpRel start
          ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec } :: J₁)
          ({ id := next, charged := false, env := ρ, params := ps,
             body := (alphaRenameJpsCode
               (if isRec then jmap.insert j next else jmap) (next + 1) b).1,
             isRec := isRec } :: J₂)
          (alphaRenameJpsCode (if isRec then jmap.insert j next else jmap) (next + 1) b).2
          (bound.insert j) (jmap.insert j next) :=
        .cons hJ hst rfl hlt rfl rfl rfl rfl hub.1 rfl
      exact ih start _ (bound.insert j) (jmap.insert j next) body ρ _ _
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hub.2 hJ'
    | jmp j as =>
      simp only [alphaRenameJpsCode]
      cases hget : jmap.get? j with
      | none =>
        rw [eval_jmp, eval_jmp]
        have hbF : bound.contains j = false := hJ.bound_false_of_get?_none hget
        have hjlt : j < start := by
          simp only [unboundJpBoundCode, hbF, Bool.false_eq_true, ↓reduceIte] at hub
          exact hub
        rw [hJ.lookupJ_none_left hget, hJ.lookupJ_none_right hjlt]
        rfl
      | some j' =>
        rw [eval_jmp, eval_jmp]
        obtain ⟨e₁, r₁, e₂, r₂, nextB, boundB, jmapB, hl1, hl2, hch, henv, hps, hubB,
          hbody, hJafter⟩ := hJ.lookupJ_some hget
        rw [hl1, hl2]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo, ← hps, ← henv, ← hch]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            cases hc : e₁.charged with
            | true =>
              simp only [ite_true]
              cases k with
              | zero => rfl
              | succ k0 =>
                simp only [IxCC.Sem.later]
                rw [hbody]
                exact hSmall k0 rfl start nextB boundB jmapB
                  (bindAll e₁.env e₁.params vs) (e₁.after r₁) (e₂.after r₂) e₁.body hubB hJafter
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hw := lookupJ_weight j hl1
              have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
              rw [hbody]
              exact ih start nextB boundB jmapB e₁.body
                (bindAll e₁.env e₁.params vs) (e₁.after r₁) (e₂.after r₂)
                (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hubB hJafter
          · simp [hlen]
    | case s alts d =>
      simp only [unboundJpBoundCode, Nat.max_le] at hub
      simp only [alphaRenameJpsCode]
      rw [eval_case, eval_case]
      cases ρ.get? s with
      | none => rfl
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        change (match v.asCtor P.known with | some (key, _) => _ | none => (.stuck : Result Val)) = _
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          have hAlts : ∀ (as' : List Alt) (n' : Nat),
              next ≤ n' →
              unboundJpBoundAlts bound as' ≤ start →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              evalAlts (alphaRenameJpsFir P) k ρ J₂ key
                (alphaRenameJpsAlts jmap n' as').1
                (alphaRenameJpsOpt jmap (alphaRenameJpsAlts jmap n' as').2 d).1 =
                evalAlts P k ρ J₁ key as' d := by
            intro as'; induction as' with
            | nil =>
              intro n' hn' _ hsz
              cases d with
              | none => simp only [alphaRenameJpsAlts, alphaRenameJpsOpt]; rw [evalAlts_nil, evalAlts_nil]
              | some dc =>
                simp only [alphaRenameJpsAlts, alphaRenameJpsOpt]; rw [evalAlts_nil, evalAlts_nil]
                exact ih start n' bound jmap dc ρ J₁ J₂
                  (by simp [Code.optSize] at hsz; omega) hub.2 (hJ.mono hn')
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro n' hn' hubA hsz
                simp only [unboundJpBoundAlts, Nat.max_le] at hubA
                simp only [alphaRenameJpsAlts]
                rw [evalAlts_cons, evalAlts_cons]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih start n' bound jmap ab ρ J₁ J₂
                    (by simp [Code.altsSize] at hsz; omega) hubA.1 (hJ.mono hn')
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (alphaRenameJpsCode jmap n' ab).2
                    (Nat.le_trans hn' (alphaRenameJpsCode_le jmap n' ab))
                    hubA.2 (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts next (Nat.le_refl _) hub.1 (by simp [Code.size] at hm; omega)
    | ret a => simp only [alphaRenameJpsCode]; rw [eval_ret, eval_ret]
    | tcall g as =>
      simp only [alphaRenameJpsCode]
      rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs => simp only [Result.ofOption, Result.bind_ok, hCall]
    | trap => simp only [alphaRenameJpsCode]; rw [eval_trap, eval_trap]

private theorem alphaRenameJps_joint_eq (P : Program) :
    ∀ (k : Nat),
      (∀ g vs, evalCall (alphaRenameJpsFir P) k g vs = evalCall P k g vs) ∧
      (∀ (start next : Nat) (bound : NatSet) (jmap : NatMap JoinId)
        (ρ : Env) (J₁ J₂ : List JEntry) (c : Code),
        unboundJpBoundCode bound c ≤ start →
        JStackJpRel start J₁ J₂ next bound jmap →
        eval (alphaRenameJpsFir P) k ρ J₂ (alphaRenameJpsCode jmap next c).1 =
          eval P k ρ J₁ c) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, evalCall (alphaRenameJpsFir P) 0 g vs = evalCall P 0 g vs := by
      intro g vs
      rw [evalCall_eq, evalCall_eq, alphaRenameJpsFir_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun,
          alphaRenameJpsFun_params]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
    exact ⟨hCall,
      fun start next bound jmap ρ J₁ J₂ c hub hJ =>
        eval_alphaRenameJps_eq_step P 0 hCall (fun _ h => nomatch h)
          (c.size + jweight J₁) start next bound jmap c ρ J₁ J₂ (Nat.le_refl _) hub hJ⟩
  | succ k ih =>
    obtain ⟨_, ihEval⟩ := ih
    have hCall : ∀ g vs, evalCall (alphaRenameJpsFir P) (k + 1) g vs = evalCall P (k + 1) g vs := by
      intro g vs
      rw [evalCall_eq, evalCall_eq, alphaRenameJpsFir_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun,
          alphaRenameJpsFun_params]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, IxCC.Sem.later]
          unfold alphaRenameJpsFun
          exact ihEval (unboundJpBoundCode .leaf fd.body) (unboundJpBoundCode .leaf fd.body)
            .leaf .leaf (bindAll .leaf (fd.params.map (·.1)) vs) [] [] fd.body
            (Nat.le_refl _) (.nil (Nat.le_refl _))
        · simp [hlen]
    exact ⟨hCall,
      fun start next bound jmap ρ J₁ J₂ c hub hJ =>
        eval_alphaRenameJps_eq_step P (k + 1) hCall (fun k0 hk => by cases hk; exact ihEval)
          (c.size + jweight J₁) start next bound jmap c ρ J₁ J₂ (Nat.le_refl _) hub hJ⟩

/-- **Exact Semantic Equivalence of `alphaRenameJpsFir`**:
unconditional two-way `Fir.evalCall` equality for all `F`, `k`, `f`, `vs`. -/
theorem alphaRenameJpsFir_evalCall_eq (F : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall (alphaRenameJpsFir F) k f vs = evalCall F k f vs :=
  (alphaRenameJps_joint_eq F k).1 f vs

/-- **Backward Soundness of `alphaRenameJpsFir`** (unconditional, same clock `k`). -/
theorem alphaRenameJpsFir_evalCall_backward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {v : Val}
    (h : evalCall (alphaRenameJpsFir F) k f vs = .ok v) :
    evalCall F k f vs = .ok v := by
  rwa [alphaRenameJpsFir_evalCall_eq] at h

end AlphaRenameJpsExact

/-! ## 5b. Certified `Array.empty` Unsharing (`unshareArrEmptyFir`) -/

/-- Strict upper bound on every `Var` occurring in an `Arg`. -/
def allVarsBoundArg : Arg → Nat
  | .var x => x + 1
  | .lit _ | .erased => 0

/-- Strict upper bound on every `Var` occurring in a list of `Arg`s. -/
def allVarsBoundArgs : List Arg → Nat
  | [] => 0
  | a :: rest => Nat.max (allVarsBoundArg a) (allVarsBoundArgs rest)

/-- Strict upper bound on every `Var` occurring in an `Rhs`. -/
def allVarsBoundRhs : Rhs → Nat
  | .arg a => allVarsBoundArg a
  | .ctor _ as => allVarsBoundArgs as
  | .proj x _ _ => x + 1
  | .prim _ as => allVarsBoundArgs as
  | .call _ as => allVarsBoundArgs as

/-- Strict upper bound on every `Var` in a list of variables. -/
def allVarsBoundVars : List Var → Nat
  | [] => 0
  | x :: rest => Nat.max (x + 1) (allVarsBoundVars rest)

mutual

/-- Strict upper bound on every `Var` appearing anywhere in `c` (bound, free, params,
case scrutinees, proj scrutinees, args). Guarantees freshly allocated vars `≥ start`
never collide with or shadow any variable in `c`. -/
def allVarsBoundCode : Code → Nat
  | .bind x r k => Nat.max (Nat.max (x + 1) (allVarsBoundRhs r)) (allVarsBoundCode k)
  | .jp _ ps _ b k => Nat.max (Nat.max (allVarsBoundVars ps) (allVarsBoundCode b)) (allVarsBoundCode k)
  | .jmp _ as => allVarsBoundArgs as
  | .case x alts d => Nat.max (x + 1) (Nat.max (allVarsBoundAlts alts) (allVarsBoundOpt d))
  | .ret a => allVarsBoundArg a
  | .tcall _ as => allVarsBoundArgs as
  | .trap => 0

def allVarsBoundAlts : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => Nat.max (allVarsBoundCode b) (allVarsBoundAlts rest)

def allVarsBoundOpt : Option Code → Nat
  | none => 0
  | some c => allVarsBoundCode c

end

/-- Count free occurrences of `v` in an `Arg`. -/
def countVarUsesArg (v : Var) : Arg → Nat
  | .var x => if x == v then 1 else 0
  | .lit _ | .erased => 0

/-- Count free occurrences of `v` in a list of `Arg`s. -/
def countVarUsesArgs (v : Var) : List Arg → Nat
  | [] => 0
  | a :: rest => countVarUsesArg v a + countVarUsesArgs v rest

/-- Count free occurrences of `v` in an `Rhs`. -/
def countVarUsesRhs (v : Var) : Rhs → Nat
  | .arg a => countVarUsesArg v a
  | .ctor _ as => countVarUsesArgs v as
  | .proj x _ _ => if x == v then 1 else 0
  | .prim _ as => countVarUsesArgs v as
  | .call _ as => countVarUsesArgs v as

mutual

/-- Count lexical free occurrences of `v` in `c` (purely heuristic for deciding whether to
unshare a shared `arrEmpty` binding). -/
def countVarUsesCode (v : Var) : Code → Nat
  | .bind x r k =>
    countVarUsesRhs v r + (if x == v then 0 else countVarUsesCode v k)
  | .jp _ ps _ b k =>
    (if ps.contains v then 0 else countVarUsesCode v b) + countVarUsesCode v k
  | .jmp _ as => countVarUsesArgs v as
  | .case x alts d =>
    (if x == v then 1 else 0) + countVarUsesAlts v alts + countVarUsesOpt v d
  | .ret a => countVarUsesArg v a
  | .tcall _ as => countVarUsesArgs v as
  | .trap => 0

def countVarUsesAlts (v : Var) : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countVarUsesCode v b + countVarUsesAlts v rest

def countVarUsesOpt (v : Var) : Option Code → Nat
  | none => 0
  | some c => countVarUsesCode v c

end

/-- Materialize fresh `.prim (.arr .empty) [.lit (.nat cap)]` bindings for every argument
in `as` whose variable is mapped in `emptyMap`. -/
def unshareArgs (emptyMap : NatMap Nat) (nextV : Nat) :
    List Arg → List (Var × Nat) × List Arg × Nat
  | [] => ([], [], nextV)
  | a :: rest =>
    match a with
    | .var x =>
      match emptyMap.get? x with
      | some cap =>
        let (pre, rest', n2) := unshareArgs emptyMap (nextV + 1) rest
        ((nextV, cap) :: pre, .var nextV :: rest', n2)
      | none =>
        let (pre, rest', n2) := unshareArgs emptyMap nextV rest
        (pre, a :: rest', n2)
    | _ =>
      let (pre, rest', n2) := unshareArgs emptyMap nextV rest
      (pre, a :: rest', n2)

/-- Materialize a single argument if mapped in `emptyMap`. -/
def unshareArg (emptyMap : NatMap Nat) (nextV : Nat) (a : Arg) :
    List (Var × Nat) × Arg × Nat :=
  match a with
  | .var x =>
    match emptyMap.get? x with
    | some cap => ([(nextV, cap)], .var nextV, nextV + 1)
    | none => ([], a, nextV)
  | _ => ([], a, nextV)

/-- Prepend a list of fresh `arrEmpty` literal bindings before `k`. -/
def wrapArrEmptyBinds : List (Var × Nat) → Code → Code
  | [], k => k
  | (v, cap) :: rest, k =>
    .bind v (.prim (.arr .empty) [.lit (.nat cap)]) (wrapArrEmptyBinds rest k)

mutual

/-- Certified `Array.empty` unsharing pass on `IxCC.Fir.Code`:
Whenever `x := arrEmpty cap` is shared across `≥ 2` uses (or dead with literal `cap`),
materialize a fresh `arrEmpty` binding at each use site so polymorphic array builders
(`cfMkFill*Loop`, `ExprCache`, `InternCache`, `SubstMemo`, `KeyTable`, etc.) each receive
an independent empty-array variable. -/
def unshareArrEmptyCode (emptyMap : NatMap Nat) (nextV : Nat) : Code → Code × Nat
  | .bind x r k =>
    match r with
    | .prim (.arr .empty) [.lit (.nat cap)] =>
      if countVarUsesCode x k == 1 then
        let (k', n1) := unshareArrEmptyCode (emptyMap.erase x) nextV k
        (.bind x (.prim (.arr .empty) [.lit (.nat cap)]) k', n1)
      else
        unshareArrEmptyCode (emptyMap.insert x cap) nextV k
    | .prim (.arr .empty) [capArg] =>
      let (pre, capArg', n1) := unshareArg emptyMap nextV capArg
      let emK := if countVarUsesCode x k ≥ 2 then emptyMap.insert x 0 else emptyMap.erase x
      let (k', n2) := unshareArrEmptyCode emK n1 k
      (wrapArrEmptyBinds pre (.bind x (.prim (.arr .empty) [capArg']) k'), n2)
    | .arg a =>
      let (pre, a', n1) := unshareArg emptyMap nextV a
      let (k', n2) := unshareArrEmptyCode (emptyMap.erase x) n1 k
      (wrapArrEmptyBinds pre (.bind x (.arg a') k'), n2)
    | .ctor ci as =>
      let (pre, as', n1) := unshareArgs emptyMap nextV as
      let (k', n2) := unshareArrEmptyCode (emptyMap.erase x) n1 k
      (wrapArrEmptyBinds pre (.bind x (.ctor ci as') k'), n2)
    | .proj y ck idx =>
      match emptyMap.get? y with
      | some cap =>
        let (k', n1) := unshareArrEmptyCode (emptyMap.erase x) (nextV + 1) k
        (.bind nextV (.prim (.arr .empty) [.lit (.nat cap)]) (.bind x (.proj nextV ck idx) k'), n1)
      | none =>
        let (k', n1) := unshareArrEmptyCode (emptyMap.erase x) nextV k
        (.bind x (.proj y ck idx) k', n1)
    | .prim op as =>
      let (pre, as', n1) := unshareArgs emptyMap nextV as
      let (k', n2) := unshareArrEmptyCode (emptyMap.erase x) n1 k
      (wrapArrEmptyBinds pre (.bind x (.prim op as') k'), n2)
    | .call g as =>
      let (pre, as', n1) := unshareArgs emptyMap nextV as
      let (k', n2) := unshareArrEmptyCode (emptyMap.erase x) n1 k
      (wrapArrEmptyBinds pre (.bind x (.call g as') k'), n2)
  | .jp j ps isRec b k =>
    let (b', n1) := unshareArrEmptyCode (eraseMapList emptyMap ps) nextV b
    let (k', n2) := unshareArrEmptyCode emptyMap n1 k
    (.jp j ps isRec b' k', n2)
  | .jmp j as =>
    let (pre, as', n1) := unshareArgs emptyMap nextV as
    (wrapArrEmptyBinds pre (.jmp j as'), n1)
  | .case x alts d =>
    let (alts', n1) := unshareArrEmptyAlts emptyMap nextV alts
    let (d', n2) := unshareArrEmptyOpt emptyMap n1 d
    match emptyMap.get? x with
    | some cap =>
      (.bind n2 (.prim (.arr .empty) [.lit (.nat cap)]) (.case n2 alts' d'), n2 + 1)
    | none => (.case x alts' d', n2)
  | .ret a =>
    let (pre, a', n1) := unshareArg emptyMap nextV a
    (wrapArrEmptyBinds pre (.ret a'), n1)
  | .tcall g as =>
    let (pre, as', n1) := unshareArgs emptyMap nextV as
    (wrapArrEmptyBinds pre (.tcall g as'), n1)
  | .trap => (.trap, nextV)

def unshareArrEmptyAlts (emptyMap : NatMap Nat) (nextV : Nat) : List Alt → List Alt × Nat
  | [] => ([], nextV)
  | .mk key b :: rest =>
    let (b', n1) := unshareArrEmptyCode emptyMap nextV b
    let (rest', n2) := unshareArrEmptyAlts emptyMap n1 rest
    (.mk key b' :: rest', n2)

def unshareArrEmptyOpt (emptyMap : NatMap Nat) (nextV : Nat) :
    Option Code → Option Code × Nat
  | none => (none, nextV)
  | some c =>
    let (c', n1) := unshareArrEmptyCode emptyMap nextV c
    (some c', n1)

end

/-- Unshare shared `Array.empty` bindings in a single `Fir.Fun`. -/
def unshareArrEmptyFun (fd : Fun) : Fun :=
  let start := Nat.max fd.vars (allVarsBoundCode fd.body)
  let (body', hi) := unshareArrEmptyCode .leaf start fd.body
  { fd with body := body', vars := hi }

/-- Certified `Array.empty` unsharing pass on `IxCC.Fir.Program`. -/
def unshareArrEmptyFir (F : Program) : Program :=
  { F with funs := F.funs.map unshareArrEmptyFun }

@[simp] theorem unshareArrEmptyFir_exports (F : Program) :
    (unshareArrEmptyFir F).exports = F.exports := rfl
@[simp] theorem unshareArrEmptyFir_size (F : Program) :
    (unshareArrEmptyFir F).size = F.size := rfl
@[simp] theorem unshareArrEmptyFir_ctors (F : Program) :
    (unshareArrEmptyFir F).ctors = F.ctors := rfl
@[simp] theorem unshareArrEmptyFir_known (F : Program) :
    (unshareArrEmptyFir F).known = F.known := rfl

theorem unshareArrEmptyFir_fun? (F : Program) (f : FunId) :
    (unshareArrEmptyFir F).fun? f = (F.fun? f).map unshareArrEmptyFun :=
  natMap_get?_map_sfo unshareArrEmptyFun F.funs f

@[simp] theorem unshareArrEmptyFun_params (fd : Fun) :
    (unshareArrEmptyFun fd).params = fd.params := rfl

@[simp] theorem unshareArrEmptyFir_evalRhs (F : Program) (ρ : Env) (r : Rhs) :
    evalRhs (unshareArrEmptyFir F) ρ r = evalRhs F ρ r := by
  cases r <;> rfl

/-! ### Proof of Exact Semantic Equivalence for `unshareArrEmptyFir` -/

section UnshareArrEmptyExact

private theorem evalRhs_arrEmpty_lit (P : Program) (ρ : Env) (cap : Nat) :
    evalRhs P ρ (.prim (.arr .empty) [.lit (.nat cap)]) = .ok (.ctor (arrInfo 0) []) := by
  simp [evalRhs_prim, evalArgs_cons, evalArgs_nil, Arg.eval, Result.ofOption, Result.bind_ok,
    primResult_arr, IxCC.Src.ArrOp.eval, modelOf, Val.asNat]

private theorem evalRhs_arrEmpty_ok_eq {P : Program} {ρ : Env} {a : Arg} {v : Val}
    (h : evalRhs P ρ (.prim (.arr .empty) [a]) = .ok v) :
    v = .ctor (arrInfo 0) [] := by
  simp only [evalRhs_prim, evalArgs_cons, evalArgs_nil] at h
  cases ha : a.eval ρ with
  | none => simp [ha, Result.ofOption, Result.bind] at h
  | some va =>
    simp only [ha, Option.bind_some, Option.map_some, Result.ofOption, Result.bind_ok,
      primResult_arr, IxCC.Src.ArrOp.eval, modelOf] at h
    cases hva : Val.asNat va with
    | none => simp [hva] at h
    | some _ =>
      simp only [hva, Result.ok.injEq] at h
      exact h.symm

private def bindEmpties (ρ : Env) : List (Var × Nat) → Env
  | [] => ρ
  | (v, _) :: rest => bindEmpties (ρ.insert v (.ctor (arrInfo 0) [])) rest

private theorem eval_wrapArrEmptyBinds (P : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (pre : List (Var × Nat)) (c : Code) :
    eval P k ρ J (wrapArrEmptyBinds pre c) = eval P k (bindEmpties ρ pre) J c := by
  induction pre generalizing ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, cap⟩
    simp only [wrapArrEmptyBinds, bindEmpties]
    rw [eval_bindRhs P k ρ J v (.prim (.arr .empty) [.lit (.nat cap)]) _ (by intro _ _ h; cases h),
      evalRhs_arrEmpty_lit]
    simp only [Result.bind_ok]
    exact ih (ρ.insert v (.ctor (arrInfo 0) []))

private theorem bindEmpties_get?_of_not_mem {ρ : Env} {w : Var} :
    ∀ {pre : List (Var × Nat)}, (∀ p ∈ pre, p.1 ≠ w) →
      (bindEmpties ρ pre).get? w = ρ.get? w
  | [], _ => rfl
  | (v, _) :: rest, hne => by
    simp only [bindEmpties]
    have hv : v ≠ w := hne (v, _) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 ≠ w := fun p hp => hne p (List.mem_cons_of_mem _ hp)
    rw [bindEmpties_get?_of_not_mem hrest, NatMap.get?_insert_ne _ _ (Ne.symm hv)]

private def UnshareEnvRel (start : Nat) (emptyMap : NatMap Nat) (ρ₁ ρ₂ : Env) : Prop :=
  (∀ x cap, emptyMap.get? x = some cap → ρ₁.get? x = some (.ctor (arrInfo 0) [])) ∧
  (∀ v, v < start → emptyMap.get? v = none → ρ₂.get? v = ρ₁.get? v)

private theorem unshareEnvRel_insert_same {start : Nat} {emptyMap : NatMap Nat} {ρ₁ ρ₂ : Env}
    {x : Var} {v : Val} (h : UnshareEnvRel start emptyMap ρ₁ ρ₂) :
    UnshareEnvRel start (emptyMap.erase x) (ρ₁.insert x v) (ρ₂.insert x v) := by
  refine ⟨fun y cap hget => ?_, fun w hw hget => ?_⟩
  · rw [natMap_get?_erase_sfo] at hget
    by_cases hyx : y = x
    · simp [hyx] at hget
    · simp only [hyx, ↓reduceIte] at hget
      rw [NatMap.get?_insert_ne _ _ hyx]
      exact h.1 y cap hget
  · by_cases hwx : w = x
    · subst hwx; rw [NatMap.get?_insert_self, NatMap.get?_insert_self]
    · rw [natMap_get?_erase_sfo] at hget
      simp only [hwx, ↓reduceIte] at hget
      rw [NatMap.get?_insert_ne _ _ hwx, NatMap.get?_insert_ne _ _ hwx]
      exact h.2 w hw hget

private theorem unshareEnvRel_insert_empty_left {start : Nat} {emptyMap : NatMap Nat}
    {ρ₁ ρ₂ : Env} {x cap : Nat} (h : UnshareEnvRel start emptyMap ρ₁ ρ₂) :
    UnshareEnvRel start (emptyMap.insert x cap) (ρ₁.insert x (.ctor (arrInfo 0) [])) ρ₂ := by
  refine ⟨fun y c hget => ?_, fun w hw hget => ?_⟩
  · rw [NatMap.get?_insert] at hget
    by_cases hyx : y = x
    · subst hyx; exact NatMap.get?_insert_self _ _ _
    · simp only [hyx, ↓reduceIte] at hget
      rw [NatMap.get?_insert_ne _ _ hyx]
      exact h.1 y c hget
  · rw [NatMap.get?_insert] at hget
    by_cases hwx : w = x
    · simp [hwx] at hget
    · simp only [hwx, ↓reduceIte] at hget
      rw [NatMap.get?_insert_ne _ _ hwx]
      exact h.2 w hw hget

private theorem unshareEnvRel_insert_empty_both {start : Nat} {emptyMap : NatMap Nat}
    {ρ₁ ρ₂ : Env} {x cap : Nat} (h : UnshareEnvRel start emptyMap ρ₁ ρ₂) :
    UnshareEnvRel start (emptyMap.insert x cap)
      (ρ₁.insert x (.ctor (arrInfo 0) [])) (ρ₂.insert x (.ctor (arrInfo 0) [])) := by
  refine ⟨fun y c hget => ?_, fun w hw hget => ?_⟩
  · rw [NatMap.get?_insert] at hget
    by_cases hyx : y = x
    · subst hyx; exact NatMap.get?_insert_self _ _ _
    · simp only [hyx, ↓reduceIte] at hget
      rw [NatMap.get?_insert_ne _ _ hyx]
      exact h.1 y c hget
  · rw [NatMap.get?_insert] at hget
    by_cases hwx : w = x
    · simp [hwx] at hget
    · simp only [hwx, ↓reduceIte] at hget
      rw [NatMap.get?_insert_ne _ _ hwx, NatMap.get?_insert_ne _ _ hwx]
      exact h.2 w hw hget

private theorem unshareEnvRel_insert_fresh {start : Nat} {emptyMap : NatMap Nat}
    {ρ₁ ρ₂ : Env} {fresh : Var} {v : Val} (h : UnshareEnvRel start emptyMap ρ₁ ρ₂)
    (hge : start ≤ fresh) :
    UnshareEnvRel start emptyMap ρ₁ (ρ₂.insert fresh v) := by
  refine ⟨h.1, fun w hw hget => ?_⟩
  have hne : w ≠ fresh := Nat.ne_of_lt (Nat.lt_of_lt_of_le hw hge)
  rw [NatMap.get?_insert_ne _ _ hne]
  exact h.2 w hw hget

private theorem unshareEnvRel_bindEmpties {start : Nat} {emptyMap : NatMap Nat}
    {ρ₁ ρ₂ : Env} {pre : List (Var × Nat)} (h : UnshareEnvRel start emptyMap ρ₁ ρ₂)
    (hge : ∀ p ∈ pre, start ≤ p.1) :
    UnshareEnvRel start emptyMap ρ₁ (bindEmpties ρ₂ pre) := by
  refine ⟨h.1, fun w hw hget => ?_⟩
  rw [bindEmpties_get?_of_not_mem (fun p hp => Nat.ne_of_gt (Nat.lt_of_lt_of_le hw (hge p hp)))]
  exact h.2 w hw hget

private theorem unshareEnvRel_bindAll {start : Nat} {emptyMap : NatMap Nat}
    {ρ₁ ρ₂ : Env} {ps : List Var} {vs : List Val}
    (h : UnshareEnvRel start emptyMap ρ₁ ρ₂) (hlen : vs.length = ps.length) :
    UnshareEnvRel start (eraseMapList emptyMap ps) (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs) := by
  refine ⟨fun y cap hget => ?_, fun w hw hget => ?_⟩
  · rw [eraseMapList_get?] at hget
    by_cases hmem : y ∈ ps
    · simp [hmem] at hget
    · simp only [hmem, ↓reduceIte] at hget
      rw [bindAll_get?_not_mem_sfo hmem]
      exact h.1 y cap hget
  · by_cases hmem : w ∈ ps
    · exact bindAll_get?_mem_eq_sfo hlen.symm hmem
    · rw [eraseMapList_get?] at hget
      simp only [hmem, ↓reduceIte] at hget
      rw [bindAll_get?_not_mem_sfo hmem, bindAll_get?_not_mem_sfo hmem]
      exact h.2 w hw hget

private theorem unshareArg_spec {start : Nat} {emptyMap : NatMap Nat} {ρ₁ ρ₂ : Env}
    {nextV : Nat} {a : Arg}
    (hrel : UnshareEnvRel start emptyMap ρ₁ ρ₂)
    (hb : allVarsBoundArg a ≤ start) :
    let res := unshareArg emptyMap nextV a
    nextV ≤ res.2.2 ∧
    (∀ p ∈ res.1, nextV ≤ p.1 ∧ p.1 < res.2.2) ∧
    res.2.1.eval (bindEmpties ρ₂ res.1) = a.eval ρ₁ := by
  cases a with
  | lit _ | erased => exact ⟨Nat.le_refl _, by simp [unshareArg], rfl⟩
  | var x =>
    simp only [allVarsBoundArg] at hb
    simp only [unshareArg]
    cases hget : emptyMap.get? x with
    | none =>
      refine ⟨Nat.le_refl _, by simp, ?_⟩
      simp only [bindEmpties, Arg.eval]
      exact hrel.2 x hb hget
    | some cap =>
      refine ⟨Nat.le_succ nextV, ?_, ?_⟩
      · intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      · simp only [bindEmpties, Arg.eval, NatMap.get?_insert_self]
        exact (hrel.1 x cap hget).symm

private theorem unshareArgs_spec {start : Nat} {emptyMap : NatMap Nat} :
    ∀ {as : List Arg} {nextV : Nat} {ρ₁ ρ₂ : Env},
      UnshareEnvRel start emptyMap ρ₁ ρ₂ →
      allVarsBoundArgs as ≤ start →
      start ≤ nextV →
      let res := unshareArgs emptyMap nextV as
      nextV ≤ res.2.2 ∧
      (∀ p ∈ res.1, nextV ≤ p.1 ∧ p.1 < res.2.2) ∧
      evalArgs (bindEmpties ρ₂ res.1) res.2.1 = evalArgs ρ₁ as
  | [], nextV, _, _, _, _, _ => ⟨Nat.le_refl _, by simp [unshareArgs], rfl⟩
  | a :: rest, nextV, ρ₁, ρ₂, hrel, hb, hle => by
    simp only [allVarsBoundArgs, Nat.max_le] at hb
    cases a with
    | lit l =>
      obtain ⟨h1, h2, h3⟩ := unshareArgs_spec (as := rest) (nextV := nextV) hrel hb.2 hle
      refine ⟨h1, h2, ?_⟩
      simp only [unshareArgs]
      rw [evalArgs_cons, evalArgs_cons, h3]; rfl
    | erased =>
      obtain ⟨h1, h2, h3⟩ := unshareArgs_spec (as := rest) (nextV := nextV) hrel hb.2 hle
      refine ⟨h1, h2, ?_⟩
      simp only [unshareArgs]
      rw [evalArgs_cons, evalArgs_cons, h3]; rfl
    | var x =>
      simp only [allVarsBoundArg] at hb
      simp only [unshareArgs]
      cases hget : emptyMap.get? x with
      | none =>
        obtain ⟨h1, h2, h3⟩ := unshareArgs_spec (as := rest) (nextV := nextV) hrel hb.2 hle
        refine ⟨h1, h2, ?_⟩
        rw [evalArgs_cons, evalArgs_cons, h3]
        have hxlt : x < nextV := Nat.lt_of_lt_of_le hb.1 hle
        have hgetx : (bindEmpties ρ₂ (unshareArgs emptyMap nextV rest).1).get? x = ρ₁.get? x := by
          rw [bindEmpties_get?_of_not_mem (fun p hp => Nat.ne_of_gt (Nat.lt_of_lt_of_le hxlt (h2 p hp).1))]
          exact hrel.2 x hb.1 hget
        simp [Arg.eval, hgetx]
      | some cap =>
        have hrel' : UnshareEnvRel start emptyMap ρ₁ (ρ₂.insert nextV (.ctor (arrInfo 0) [])) :=
          unshareEnvRel_insert_fresh hrel hle
        obtain ⟨h1, h2, h3⟩ := unshareArgs_spec (as := rest) (nextV := nextV + 1)
          hrel' hb.2 (Nat.le_trans hle (Nat.le_succ nextV))
        refine ⟨Nat.le_trans (Nat.le_succ nextV) h1, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpr
          · exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self nextV) h1⟩
          · exact ⟨Nat.le_trans (Nat.le_succ nextV) (h2 p hpr).1, (h2 p hpr).2⟩
        · simp only [bindEmpties]
          rw [evalArgs_cons, evalArgs_cons, h3]
          have hgetFresh :
              (bindEmpties (ρ₂.insert nextV (.ctor (arrInfo 0) []))
                (unshareArgs emptyMap (nextV + 1) rest).1).get? nextV =
                some (.ctor (arrInfo 0) []) := by
            rw [bindEmpties_get?_of_not_mem (fun p hp =>
              Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nextV) (h2 p hp).1))]
            exact NatMap.get?_insert_self _ _ _
          simp [Arg.eval, hgetFresh, hrel.1 x cap hget]

private theorem unshareArg_le (emptyMap : NatMap Nat) (nextV : Nat) (a : Arg) :
    nextV ≤ (unshareArg emptyMap nextV a).2.2 := by
  cases a with
  | lit _ | erased => exact Nat.le_refl _
  | var z =>
    simp only [unshareArg]
    cases emptyMap.get? z with
    | none => exact Nat.le_refl _
    | some _ => exact Nat.le_succ _

private theorem unshareArrEmptyCode_le :
    ∀ (emptyMap : NatMap Nat) (nextV : Nat) (c : Code),
      nextV ≤ (unshareArrEmptyCode emptyMap nextV c).2
  | emptyMap, nextV, .bind x r k => by
    cases r with
    | arg a =>
      simp only [unshareArrEmptyCode]
      exact Nat.le_trans (unshareArg_le emptyMap nextV a) (unshareArrEmptyCode_le _ _ k)
    | ctor ci as =>
      simp only [unshareArrEmptyCode]
      exact Nat.le_trans (unshareArgs_le emptyMap nextV as) (unshareArrEmptyCode_le _ _ k)
    | proj y ck idx =>
      simp only [unshareArrEmptyCode]
      cases emptyMap.get? y with
      | none => exact unshareArrEmptyCode_le _ _ k
      | some _ => exact Nat.le_trans (Nat.le_succ nextV) (unshareArrEmptyCode_le _ _ k)
    | call g as =>
      simp only [unshareArrEmptyCode]
      exact Nat.le_trans (unshareArgs_le emptyMap nextV as) (unshareArrEmptyCode_le _ _ k)
    | prim op as =>
      cases op with
      | arr aop =>
        cases aop with
        | empty =>
          cases as with
          | cons capArg rest =>
            cases rest with
            | nil =>
              cases capArg with
              | lit l =>
                cases l with
                | nat n =>
                  simp only [unshareArrEmptyCode]
                  split <;> exact unshareArrEmptyCode_le _ _ k
                | str s =>
                  simp only [unshareArrEmptyCode]
                  exact unshareArrEmptyCode_le _ _ k
              | var z =>
                simp only [unshareArrEmptyCode]
                exact Nat.le_trans (unshareArg_le emptyMap nextV (.var z)) (unshareArrEmptyCode_le _ _ k)
              | erased =>
                simp only [unshareArrEmptyCode]
                exact unshareArrEmptyCode_le _ _ k
            | cons _ _ =>
              simp only [unshareArrEmptyCode]
              exact Nat.le_trans (unshareArgs_le emptyMap nextV _) (unshareArrEmptyCode_le _ _ k)
          | nil =>
            simp only [unshareArrEmptyCode]
            exact unshareArrEmptyCode_le _ _ k
        | replicate | size | get | set | push | pop | append | extract | copySlice
        | ofList | toList | toLimbs | ofLimbs =>
          simp only [unshareArrEmptyCode]
          exact Nat.le_trans (unshareArgs_le emptyMap nextV as) (unshareArrEmptyCode_le _ _ k)
      | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
      | natLand | natLor | natXor | natShl | natShr | natPred
      | natBeq | natBle | natBlt | word _ _ =>
        simp only [unshareArrEmptyCode]
        exact Nat.le_trans (unshareArgs_le emptyMap nextV as) (unshareArrEmptyCode_le _ _ k)
  | emptyMap, nextV, .jp _ ps _ b k =>
    Nat.le_trans (unshareArrEmptyCode_le (eraseMapList emptyMap ps) nextV b)
      (unshareArrEmptyCode_le emptyMap _ k)
  | emptyMap, nextV, .jmp _ as => unshareArgs_le emptyMap nextV as
  | emptyMap, nextV, .case x alts d => by
    simp only [unshareArrEmptyCode]
    have h1 := unshareArrEmptyAlts_le emptyMap nextV alts
    have h2 := unshareArrEmptyOpt_le emptyMap (unshareArrEmptyAlts emptyMap nextV alts).2 d
    cases emptyMap.get? x with
    | none => exact Nat.le_trans h1 h2
    | some _ => exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_succ _))
  | emptyMap, nextV, .ret a => by
    simp only [unshareArrEmptyCode]
    exact unshareArg_le emptyMap nextV a
  | emptyMap, nextV, .tcall _ as => unshareArgs_le emptyMap nextV as
  | _, nextV, .trap => Nat.le_refl nextV
where
  unshareArgs_le (emptyMap : NatMap Nat) :
      ∀ (nextV : Nat) (as : List Arg), nextV ≤ (unshareArgs emptyMap nextV as).2.2
    | nextV, [] => Nat.le_refl nextV
    | nextV, .var z :: rest => by
      simp only [unshareArgs]
      cases emptyMap.get? z with
      | none => exact unshareArgs_le emptyMap nextV rest
      | some _ => exact Nat.le_trans (Nat.le_succ nextV) (unshareArgs_le emptyMap (nextV + 1) rest)
    | nextV, .lit _ :: rest => unshareArgs_le emptyMap nextV rest
    | nextV, .erased :: rest => unshareArgs_le emptyMap nextV rest
  unshareArrEmptyAlts_le (emptyMap : NatMap Nat) :
      ∀ (nextV : Nat) (alts : List Alt), nextV ≤ (unshareArrEmptyAlts emptyMap nextV alts).2
    | nextV, [] => Nat.le_refl nextV
    | nextV, .mk _ b :: rest =>
      Nat.le_trans (unshareArrEmptyCode_le emptyMap nextV b)
        (unshareArrEmptyAlts_le emptyMap (unshareArrEmptyCode emptyMap nextV b).2 rest)
  unshareArrEmptyOpt_le (emptyMap : NatMap Nat) :
      ∀ (nextV : Nat) (d : Option Code), nextV ≤ (unshareArrEmptyOpt emptyMap nextV d).2
    | nextV, none => Nat.le_refl nextV
    | nextV, some c => unshareArrEmptyCode_le emptyMap nextV c

private inductive JStackUnshareRel (start : Nat) : List JEntry → List JEntry → Prop
  | nil : JStackUnshareRel start [] []
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} {emptyMap : NatMap Nat} {nextV : Nat} :
      JStackUnshareRel start r₁ r₂ →
      start ≤ nextV →
      e₁.id = e₂.id →
      e₁.charged = e₂.charged →
      e₁.params = e₂.params →
      e₁.isRec = e₂.isRec →
      allVarsBoundCode e₁.body ≤ start →
      UnshareEnvRel start emptyMap e₁.env e₂.env →
      e₂.body = (unshareArrEmptyCode (eraseMapList emptyMap e₁.params) nextV e₁.body).1 →
      JStackUnshareRel start (e₁ :: r₁) (e₂ :: r₂)

private theorem JStackUnshareRel.lookupJ_eq {start : Nat} :
    ∀ {J₁ J₂ : List JEntry}, JStackUnshareRel start J₁ J₂ → ∀ (j : JoinId),
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      (∃ e₁ r₁ e₂ r₂ emptyMap nextV,
        lookupJ j J₁ = some (e₁, r₁) ∧
        lookupJ j J₂ = some (e₂, r₂) ∧
        start ≤ nextV ∧
        e₁.charged = e₂.charged ∧
        e₁.params = e₂.params ∧
        allVarsBoundCode e₁.body ≤ start ∧
        UnshareEnvRel start emptyMap e₁.env e₂.env ∧
        e₂.body = (unshareArrEmptyCode (eraseMapList emptyMap e₁.params) nextV e₁.body).1 ∧
        JStackUnshareRel start (e₁.after r₁) (e₂.after r₂))
  | _, _, .nil, _ => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons (e₁ := e₁) (e₂ := e₂) (r₁ := r₁) (r₂ := r₂)
      (emptyMap := emptyMap) (nextV := nextV)
      htail hle hid hch hps hrec hb henv hbody, j => by
    by_cases hje : e₁.id = j
    · have hje2 : e₂.id = j := hid.symm.trans hje
      right
      refine ⟨e₁, r₁, e₂, r₂, emptyMap, nextV,
        by simp [lookupJ, hje], by simp [lookupJ, hje2],
        hle, hch, hps, hb, henv, hbody, ?_⟩
      cases hrec1 : e₁.isRec with
      | false =>
        have hrec2 : e₂.isRec = false := hrec.symm.trans hrec1
        simp only [JEntry.after, hrec1, hrec2, Bool.false_eq_true, ↓reduceIte]
        exact htail
      | true =>
        have hrec2 : e₂.isRec = true := hrec.symm.trans hrec1
        simp only [JEntry.after, hrec1, hrec2, ↓reduceIte]
        exact .cons htail hle hid rfl hps rfl hb henv hbody
    · have hje2 : e₂.id ≠ j := fun h => hje (hid.trans h)
      rcases htail.lookupJ_eq j with ⟨h1, h2⟩ | ⟨e₁', r₁', e₂', r₂', em', nv', hl1, hl2, hle', hch',
        hps', hb', henv', hbody', hJ'⟩
      · exact Or.inl ⟨by simp [lookupJ, hje, h1], by simp [lookupJ, hje2, h2]⟩
      · exact Or.inr ⟨e₁', r₁', e₂', r₂', em', nv',
          by simp [lookupJ, hje, hl1], by simp [lookupJ, hje2, hl2],
          hle', hch', hps', hb', henv', hbody', hJ'⟩

private theorem eval_unshareArrEmpty_eq_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, evalCall (unshareArrEmptyFir P) k g vs = evalCall P k g vs)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (start nextV : Nat) (emptyMap : NatMap Nat)
        (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
      allVarsBoundCode c ≤ start →
      start ≤ nextV →
      UnshareEnvRel start emptyMap ρ₁ ρ₂ →
      JStackUnshareRel start J₁ J₂ →
      eval (unshareArrEmptyFir P) k0 ρ₂ J₂ (unshareArrEmptyCode emptyMap nextV c).1 =
        eval P k0 ρ₁ J₁ c) :
    ∀ (m : Nat) (start nextV : Nat) (emptyMap : NatMap Nat)
      (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      allVarsBoundCode c ≤ start →
      start ≤ nextV →
      UnshareEnvRel start emptyMap ρ₁ ρ₂ →
      JStackUnshareRel start J₁ J₂ →
      eval (unshareArrEmptyFir P) k ρ₂ J₂ (unshareArrEmptyCode emptyMap nextV c).1 =
        eval P k ρ₁ J₁ c := by
  intro m; induction m with
  | zero => intro _ _ _ c _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro start nextV emptyMap c ρ₁ ρ₂ J₁ J₂ hm hb hle hrel hJ
    cases c with
    | bind x r body =>
      simp only [allVarsBoundCode, Nat.max_le] at hb
      have hGeneralPrim : ∀ (op : IxCC.Lam.Prim) (as : List Arg),
          allVarsBoundArgs as ≤ start →
          let res := unshareArgs emptyMap nextV as
          eval (unshareArrEmptyFir P) k ρ₂ J₂
            (wrapArrEmptyBinds res.1
              (.bind x (.prim op res.2.1) (unshareArrEmptyCode (emptyMap.erase x) res.2.2 body).1)) =
            eval P k ρ₁ J₁ (.bind x (.prim op as) body) := by
        intro op as hbas
        dsimp only
        obtain ⟨hnext, hpre, hargs⟩ := unshareArgs_spec hrel hbas hle
        rw [eval_wrapArrEmptyBinds]
        rw [eval_bindRhs (unshareArrEmptyFir P) k _ J₂ x (.prim op _) _ (by intro _ _ h; cases h),
          eval_bindRhs P k ρ₁ J₁ x (.prim op as) body (by intro _ _ h; cases h),
          unshareArrEmptyFir_evalRhs]
        simp only [evalRhs_prim, hargs]
        cases evalArgs ρ₁ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok]
          cases primResult P op vs with
          | ok v =>
            simp only [Result.bind_ok]
            have hrelB := unshareEnvRel_bindEmpties hrel
              (fun p hp => Nat.le_trans hle (hpre p hp).1)
            exact ih start _ (emptyMap.erase x) body (ρ₁.insert x v) _ J₁ J₂
              (by simp [Code.size] at hm; omega) hb.2 (Nat.le_trans hle hnext)
              (unshareEnvRel_insert_same hrelB) hJ
          | timeout | resource _ | trap | stuck => rfl
      cases r with
      | arg a =>
        simp only [allVarsBoundRhs] at hb
        simp only [unshareArrEmptyCode]
        obtain ⟨hnext, hpre, ha⟩ := unshareArg_spec (nextV := nextV) hrel hb.1.2
        rw [eval_wrapArrEmptyBinds]
        rw [eval_bindRhs (unshareArrEmptyFir P) k _ J₂ x (.arg _) _ (by intro _ _ h; cases h),
          eval_bindRhs P k ρ₁ J₁ x (.arg a) body (by intro _ _ h; cases h),
          unshareArrEmptyFir_evalRhs]
        simp only [evalRhs_arg, ha]
        cases a.eval ρ₁ with
        | none => rfl
        | some v =>
          simp only [Result.ofOption, Result.bind_ok]
          have hrelB := unshareEnvRel_bindEmpties hrel
            (fun p hp => Nat.le_trans hle (hpre p hp).1)
          exact ih start _ (emptyMap.erase x) body (ρ₁.insert x v) _ J₁ J₂
            (by simp [Code.size] at hm; omega) hb.2 (Nat.le_trans hle hnext)
            (unshareEnvRel_insert_same hrelB) hJ
      | ctor ci as =>
        simp only [allVarsBoundRhs] at hb
        simp only [unshareArrEmptyCode]
        obtain ⟨hnext, hpre, hargs⟩ := unshareArgs_spec hrel hb.1.2 hle
        rw [eval_wrapArrEmptyBinds]
        rw [eval_bindRhs (unshareArrEmptyFir P) k _ J₂ x (.ctor ci _) _ (by intro _ _ h; cases h),
          eval_bindRhs P k ρ₁ J₁ x (.ctor ci as) body (by intro _ _ h; cases h),
          unshareArrEmptyFir_evalRhs]
        have hctEq : evalRhs P (bindEmpties ρ₂ (unshareArgs emptyMap nextV as).1)
            (.ctor ci (unshareArgs emptyMap nextV as).2.1) = evalRhs P ρ₁ (.ctor ci as) := by
          simp only [evalRhs_ctor, hargs]
        rw [hctEq]
        cases evalRhs P ρ₁ (.ctor ci as) with
        | ok v =>
          simp only [Result.bind_ok]
          have hrelB := unshareEnvRel_bindEmpties hrel
            (fun p hp => Nat.le_trans hle (hpre p hp).1)
          exact ih start _ (emptyMap.erase x) body (ρ₁.insert x v) _ J₁ J₂
            (by simp [Code.size] at hm; omega) hb.2 (Nat.le_trans hle hnext)
            (unshareEnvRel_insert_same hrelB) hJ
        | timeout | resource _ | trap | stuck => rfl
      | proj y ck idx =>
        simp only [allVarsBoundRhs] at hb
        simp only [unshareArrEmptyCode]
        cases hget : emptyMap.get? y with
        | none =>
          rw [eval_bindRhs (unshareArrEmptyFir P) k ρ₂ J₂ x (.proj y ck idx) _ (by intro _ _ h; cases h),
            eval_bindRhs P k ρ₁ J₁ x (.proj y ck idx) body (by intro _ _ h; cases h),
            unshareArrEmptyFir_evalRhs]
          have hprEq : evalRhs P ρ₂ (.proj y ck idx) = evalRhs P ρ₁ (.proj y ck idx) := by
            simp only [evalRhs_proj, hrel.2 y hb.1.2 hget]
          rw [hprEq]
          cases evalRhs P ρ₁ (.proj y ck idx) with
          | ok v =>
            simp only [Result.bind_ok]
            exact ih start nextV (emptyMap.erase x) body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
              (by simp [Code.size] at hm; omega) hb.2 hle
              (unshareEnvRel_insert_same hrel) hJ
          | timeout | resource _ | trap | stuck => rfl
        | some cap =>
          rw [eval_bindRhs (unshareArrEmptyFir P) k ρ₂ J₂ nextV (.prim (.arr .empty) [.lit (.nat cap)]) _
              (by intro _ _ h; cases h),
            evalRhs_arrEmpty_lit]
          simp only [Result.bind_ok]
          rw [eval_bindRhs (unshareArrEmptyFir P) k _ J₂ x (.proj nextV ck idx) _ (by intro _ _ h; cases h),
            eval_bindRhs P k ρ₁ J₁ x (.proj y ck idx) body (by intro _ _ h; cases h),
            unshareArrEmptyFir_evalRhs]
          have hprEq : evalRhs P (ρ₂.insert nextV (.ctor (arrInfo 0) [])) (.proj nextV ck idx) =
              evalRhs P ρ₁ (.proj y ck idx) := by
            simp only [evalRhs_proj, NatMap.get?_insert_self, hrel.1 y cap hget]
          rw [hprEq]
          cases evalRhs P ρ₁ (.proj y ck idx) with
          | ok v =>
            simp only [Result.bind_ok]
            exact ih start (nextV + 1) (emptyMap.erase x) body (ρ₁.insert x v) _ J₁ J₂
              (by simp [Code.size] at hm; omega) hb.2 (Nat.le_trans hle (Nat.le_succ nextV))
              (unshareEnvRel_insert_same (unshareEnvRel_insert_fresh hrel hle)) hJ
          | timeout | resource _ | trap | stuck => rfl
      | call g as =>
        simp only [allVarsBoundRhs] at hb
        simp only [unshareArrEmptyCode]
        obtain ⟨hnext, hpre, hargs⟩ := unshareArgs_spec hrel hb.1.2 hle
        rw [eval_wrapArrEmptyBinds, eval_bindCall, eval_bindCall, hargs]
        cases evalArgs ρ₁ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, hCall]
          cases evalCall P k g vs with
          | ok v =>
            simp only [Result.bind_ok]
            have hrelB := unshareEnvRel_bindEmpties hrel
              (fun p hp => Nat.le_trans hle (hpre p hp).1)
            exact ih start _ (emptyMap.erase x) body (ρ₁.insert x v) _ J₁ J₂
              (by simp [Code.size] at hm; omega) hb.2 (Nat.le_trans hle hnext)
              (unshareEnvRel_insert_same hrelB) hJ
          | timeout | resource _ | trap | stuck => rfl
      | prim op as =>
        simp only [allVarsBoundRhs] at hb
        have hSingleEmpty : ∀ (capArg : Arg),
            allVarsBoundArg capArg ≤ start →
            let res := unshareArg emptyMap nextV capArg
            let emK := if countVarUsesCode x body ≥ 2 then emptyMap.insert x 0 else emptyMap.erase x
            eval (unshareArrEmptyFir P) k ρ₂ J₂
              (wrapArrEmptyBinds res.1
                (.bind x (.prim (.arr .empty) [res.2.1]) (unshareArrEmptyCode emK res.2.2 body).1)) =
              eval P k ρ₁ J₁ (.bind x (.prim (.arr .empty) [capArg]) body) := by
          intro capArg hba
          dsimp only
          obtain ⟨hnext, hpre, ha⟩ := unshareArg_spec (nextV := nextV) hrel hba
          rw [eval_wrapArrEmptyBinds]
          rw [eval_bindRhs (unshareArrEmptyFir P) k _ J₂ x (.prim (.arr .empty) [_]) _ (by intro _ _ h; cases h),
            eval_bindRhs P k ρ₁ J₁ x (.prim (.arr .empty) [capArg]) body (by intro _ _ h; cases h),
            unshareArrEmptyFir_evalRhs]
          have hRhsEq : evalRhs P (bindEmpties ρ₂ (unshareArg emptyMap nextV capArg).1)
              (.prim (.arr .empty) [(unshareArg emptyMap nextV capArg).2.1]) =
              evalRhs P ρ₁ (.prim (.arr .empty) [capArg]) := by
            simp only [evalRhs_prim, evalArgs_cons, evalArgs_nil, ha]
          rw [hRhsEq]
          cases hev : evalRhs P ρ₁ (.prim (.arr .empty) [capArg]) with
          | ok v =>
            simp only [Result.bind_ok]
            have hv := evalRhs_arrEmpty_ok_eq hev
            subst hv
            have hrelB := unshareEnvRel_bindEmpties hrel
              (fun p hp => Nat.le_trans hle (hpre p hp).1)
            by_cases hcnt : countVarUsesCode x body ≥ 2
            · simp only [hcnt, ↓reduceIte]
              exact ih start _ (emptyMap.insert x 0) body _ _ J₁ J₂
                (by simp [Code.size] at hm; omega) hb.2 (Nat.le_trans hle hnext)
                (unshareEnvRel_insert_empty_both hrelB) hJ
            · simp only [hcnt, ↓reduceIte]
              exact ih start _ (emptyMap.erase x) body _ _ J₁ J₂
                (by simp [Code.size] at hm; omega) hb.2 (Nat.le_trans hle hnext)
                (unshareEnvRel_insert_same hrelB) hJ
          | timeout | resource _ | trap | stuck => rfl
        cases op with
        | arr aop =>
          cases aop with
          | empty =>
            cases as with
            | cons capArg rest =>
              cases rest with
              | nil =>
                have hba : allVarsBoundArg capArg ≤ start := by
                  simp only [allVarsBoundArgs, Nat.max_le] at hb; exact hb.1.2.1
                cases capArg with
                | lit l =>
                  cases l with
                  | nat cap =>
                    simp only [unshareArrEmptyCode]
                    by_cases h1 : countVarUsesCode x body == 1
                    · simp only [h1, ↓reduceIte]
                      rw [eval_bindRhs (unshareArrEmptyFir P) k ρ₂ J₂ x _ _ (by intro _ _ h; cases h),
                        eval_bindRhs P k ρ₁ J₁ x _ body (by intro _ _ h; cases h),
                        unshareArrEmptyFir_evalRhs, evalRhs_arrEmpty_lit, evalRhs_arrEmpty_lit]
                      simp only [Result.bind_ok]
                      exact ih start nextV (emptyMap.erase x) body _ _ J₁ J₂
                        (by simp [Code.size] at hm; omega) hb.2 hle
                        (unshareEnvRel_insert_same hrel) hJ
                    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                      rw [eval_bindRhs P k ρ₁ J₁ x _ body (by intro _ _ h; cases h),
                        evalRhs_arrEmpty_lit]
                      simp only [Result.bind_ok]
                      exact ih start nextV (emptyMap.insert x cap) body _ ρ₂ J₁ J₂
                        (by simp [Code.size] at hm; omega) hb.2 hle
                        (unshareEnvRel_insert_empty_left hrel) hJ
                  | str s =>
                    simp only [unshareArrEmptyCode]
                    exact hSingleEmpty (.lit (.str s)) hba
                | var z =>
                  simp only [unshareArrEmptyCode]
                  exact hSingleEmpty (.var z) hba
                | erased =>
                  simp only [unshareArrEmptyCode]
                  exact hSingleEmpty .erased hba
              | cons _ _ =>
                simp only [unshareArrEmptyCode]
                exact hGeneralPrim (.arr .empty) _ hb.1.2
            | nil =>
              simp only [unshareArrEmptyCode]
              exact hGeneralPrim (.arr .empty) [] hb.1.2
          | replicate | size | get | set | push | pop | append | extract | copySlice
          | ofList | toList | toLimbs | ofLimbs =>
            simp only [unshareArrEmptyCode]
            exact hGeneralPrim (.arr _) as hb.1.2
        | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
        | natLand | natLor | natXor | natShl | natShr | natPred
        | natBeq | natBle | natBlt | word _ _ =>
          simp only [unshareArrEmptyCode]
          exact hGeneralPrim _ as hb.1.2
    | jp j ps isRec b body =>
      simp only [allVarsBoundCode, Nat.max_le] at hb
      simp only [unshareArrEmptyCode]
      rw [eval_jp, eval_jp]
      have hJ' : JStackUnshareRel start
          ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := isRec } :: J₁)
          ({ id := j, charged := false, env := ρ₂, params := ps,
             body := (unshareArrEmptyCode (eraseMapList emptyMap ps) nextV b).1,
             isRec := isRec } :: J₂) :=
        .cons hJ hle rfl rfl rfl rfl hb.1.2 hrel rfl
      exact ih start _ emptyMap body ρ₁ ρ₂ _ _
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hb.2
        (Nat.le_trans hle (unshareArrEmptyCode_le _ nextV b)) hrel hJ'
    | jmp j as =>
      simp only [allVarsBoundCode] at hb
      simp only [unshareArrEmptyCode]
      obtain ⟨_, _, hargs⟩ := unshareArgs_spec hrel hb hle
      rw [eval_wrapArrEmptyBinds, eval_jmp, eval_jmp]
      rcases hJ.lookupJ_eq j with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, emB, nvB, hl1, hl2, hleB, hch, hps,
        hbB, henvB, hbodyB, hJafter⟩
      · rw [h1, h2]; rfl
      · rw [hl1, hl2, hargs]
        cases evalArgs ρ₁ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo, ← hps, ← hch]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            have hrelB := unshareEnvRel_bindAll henvB hlen
            cases hc : e₁.charged with
            | true =>
              simp only [ite_true]
              cases k with
              | zero => rfl
              | succ k0 =>
                simp only [IxCC.Sem.later]
                rw [hbodyB]
                exact hSmall k0 rfl start nvB (eraseMapList emB e₁.params)
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂) e₁.body hbB hleB hrelB hJafter
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hw := lookupJ_weight j hl1
              have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
              rw [hbodyB]
              exact ih start nvB (eraseMapList emB e₁.params) e₁.body
                (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                (e₁.after r₁) (e₂.after r₂)
                (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega)
                hbB hleB hrelB hJafter
          · simp [hlen]
    | case x alts d =>
      simp only [allVarsBoundCode, Nat.max_le] at hb
      simp only [unshareArrEmptyCode]
      have hAlts : ∀ (as' : List Alt) (n' : Nat) (ρ₂' : Env),
          start ≤ n' →
          UnshareEnvRel start emptyMap ρ₁ ρ₂' →
          allVarsBoundAlts as' ≤ start →
          Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
          ∀ key,
            evalAlts (unshareArrEmptyFir P) k ρ₂' J₂ key
              (unshareArrEmptyAlts emptyMap n' as').1
              (unshareArrEmptyOpt emptyMap (unshareArrEmptyAlts emptyMap n' as').2 d).1 =
              evalAlts P k ρ₁ J₁ key as' d := by
        intro as'; induction as' with
        | nil =>
          intro n' ρ₂' hn' hrel' _ hsz key
          cases d with
          | none => simp only [unshareArrEmptyAlts, unshareArrEmptyOpt]; rw [evalAlts_nil, evalAlts_nil]
          | some dc =>
            simp only [unshareArrEmptyAlts, unshareArrEmptyOpt]; rw [evalAlts_nil, evalAlts_nil]
            exact ih start n' emptyMap dc ρ₁ ρ₂' J₁ J₂
              (by simp [Code.optSize] at hsz; omega) hb.2.2 hn' hrel' hJ
        | cons alt rest ihA =>
          cases alt with
          | mk ak ab =>
            intro n' ρ₂' hn' hrel' hbA hsz key
            simp only [allVarsBoundAlts, Nat.max_le] at hbA
            simp only [unshareArrEmptyAlts]
            rw [evalAlts_cons, evalAlts_cons]
            by_cases hkeq : ak = key
            · simp only [hkeq, ↓reduceIte]
              exact ih start n' emptyMap ab ρ₁ ρ₂' J₁ J₂
                (by simp [Code.altsSize] at hsz; omega) hbA.1 hn' hrel' hJ
            · simp only [hkeq, ↓reduceIte]
              exact ihA (unshareArrEmptyCode emptyMap n' ab).2 ρ₂'
                (Nat.le_trans hn' (unshareArrEmptyCode_le emptyMap n' ab))
                hrel' hbA.2 (by simp [Code.altsSize] at hsz; omega) key
      cases hget : emptyMap.get? x with
      | none =>
        rw [eval_case, eval_case, hrel.2 x hb.1 hget]
        cases ρ₁.get? x with
        | none => rfl
        | some v =>
          simp only [Result.ofOption, Result.bind_ok]
          change (match v.asCtor P.known with | some (key, _) => _ | none => (.stuck : Result Val)) = _
          cases v.asCtor P.known with
          | none => rfl
          | some kv =>
            obtain ⟨key, _⟩ := kv
            exact hAlts alts nextV ρ₂ hle hrel hb.2.1 (by simp [Code.size] at hm; omega) key
      | some cap =>
        dsimp only
        have hn2 : start ≤ (unshareArrEmptyOpt emptyMap (unshareArrEmptyAlts emptyMap nextV alts).2 d).2 :=
          Nat.le_trans hle (Nat.le_trans (unshareArrEmptyCode_le.unshareArrEmptyAlts_le emptyMap nextV alts)
            (unshareArrEmptyCode_le.unshareArrEmptyOpt_le emptyMap _ d))
        rw [eval_bindRhs (unshareArrEmptyFir P) k ρ₂ J₂
              (unshareArrEmptyOpt emptyMap (unshareArrEmptyAlts emptyMap nextV alts).2 d).2
              (.prim (.arr .empty) [.lit (.nat cap)]) _
            (by intro _ _ h; cases h),
          evalRhs_arrEmpty_lit]
        simp only [Result.bind_ok]
        rw [eval_case, eval_case, NatMap.get?_insert_self, hrel.1 x cap hget]
        simp only [Result.ofOption, Result.bind_ok, Val.asCtor]
        exact hAlts alts nextV (ρ₂.insert _ (.ctor (arrInfo 0) [])) hle
          (unshareEnvRel_insert_fresh hrel hn2) hb.2.1 (by simp [Code.size] at hm; omega)
          (arrInfo 0).key
    | ret a =>
      simp only [allVarsBoundCode] at hb
      simp only [unshareArrEmptyCode]
      obtain ⟨_, _, ha⟩ := unshareArg_spec hrel hb
      rw [eval_wrapArrEmptyBinds, eval_ret, eval_ret, ha]
    | tcall g as =>
      simp only [allVarsBoundCode] at hb
      simp only [unshareArrEmptyCode]
      obtain ⟨_, _, hargs⟩ := unshareArgs_spec hrel hb hle
      rw [eval_wrapArrEmptyBinds, eval_tcall, eval_tcall, hargs]
      cases evalArgs ρ₁ as with
      | none => rfl
      | some vs => simp only [Result.ofOption, Result.bind_ok, hCall]
    | trap => simp only [unshareArrEmptyCode]; rw [eval_trap, eval_trap]

private theorem unshareArrEmpty_joint_eq (P : Program) :
    ∀ (k : Nat),
      (∀ g vs, evalCall (unshareArrEmptyFir P) k g vs = evalCall P k g vs) ∧
      (∀ (start nextV : Nat) (emptyMap : NatMap Nat)
        (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
        allVarsBoundCode c ≤ start →
        start ≤ nextV →
        UnshareEnvRel start emptyMap ρ₁ ρ₂ →
        JStackUnshareRel start J₁ J₂ →
        eval (unshareArrEmptyFir P) k ρ₂ J₂ (unshareArrEmptyCode emptyMap nextV c).1 =
          eval P k ρ₁ J₁ c) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, evalCall (unshareArrEmptyFir P) 0 g vs = evalCall P 0 g vs := by
      intro g vs
      rw [evalCall_eq, evalCall_eq, unshareArrEmptyFir_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun,
          unshareArrEmptyFun_params]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
    exact ⟨hCall,
      fun start nextV emptyMap ρ₁ ρ₂ J₁ J₂ c hb hle hrel hJ =>
        eval_unshareArrEmpty_eq_step P 0 hCall (fun _ h => nomatch h)
          (c.size + jweight J₁) start nextV emptyMap c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hb hle hrel hJ⟩
  | succ k ih =>
    obtain ⟨_, ihEval⟩ := ih
    have hCall : ∀ g vs, evalCall (unshareArrEmptyFir P) (k + 1) g vs = evalCall P (k + 1) g vs := by
      intro g vs
      rw [evalCall_eq, evalCall_eq, unshareArrEmptyFir_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun,
          unshareArrEmptyFun_params]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, IxCC.Sem.later]
          unfold unshareArrEmptyFun
          exact ihEval (Nat.max fd.vars (allVarsBoundCode fd.body))
            (Nat.max fd.vars (allVarsBoundCode fd.body)) .leaf
            (bindAll .leaf (fd.params.map (·.1)) vs) (bindAll .leaf (fd.params.map (·.1)) vs)
            [] [] fd.body (Nat.le_max_right _ _) (Nat.le_refl _)
            ⟨fun _ _ h => by simp [NatMap.get?] at h, fun _ _ _ => rfl⟩ .nil
        · simp [hlen]
    exact ⟨hCall,
      fun start nextV emptyMap ρ₁ ρ₂ J₁ J₂ c hb hle hrel hJ =>
        eval_unshareArrEmpty_eq_step P (k + 1) hCall (fun k0 hk => by cases hk; exact ihEval)
          (c.size + jweight J₁) start nextV emptyMap c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hb hle hrel hJ⟩

/-- **Exact Semantic Equivalence of `unshareArrEmptyFir`**:
unconditional two-way `Fir.evalCall` equality for all `F`, `k`, `f`, `vs`. -/
theorem unshareArrEmptyFir_evalCall_eq (F : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall (unshareArrEmptyFir F) k f vs = evalCall F k f vs :=
  (unshareArrEmpty_joint_eq F k).1 f vs

/-- **Backward Soundness of `unshareArrEmptyFir`** (unconditional, same clock `k`). -/
theorem unshareArrEmptyFir_evalCall_backward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {v : Val}
    (h : evalCall (unshareArrEmptyFir F) k f vs = .ok v) :
    evalCall F k f vs = .ok v := by
  rwa [unshareArrEmptyFir_evalCall_eq] at h

end UnshareArrEmptyExact

/-! ## 5c. Certified Generic Function-Cloning Kernel (`applyClonePlan`) & Compact Poly-Specialization (`clonePolyFunsFir`) -/

/-- Map over every entry of a `NatMap` with access to its key. -/
def natMapMapWithKeyAux {α β : Type} (f : Nat → α → β) : NatMap α → Nat → Nat → NatMap β
  | .leaf, _, _ => .leaf
  | .node v z o, k, w =>
    .node (v.map (f k))
      (natMapMapWithKeyAux f z k (2 * w))
      (natMapMapWithKeyAux f o (k + w) (2 * w))

/-- Key-aware map over a `NatMap`. -/
def natMapMapWithKey {α β : Type} (f : Nat → α → β) (m : NatMap α) : NatMap β :=
  natMapMapWithKeyAux f m 0 1

/-- Strict upper bound on all keys stored in `m`. -/
def maxKeyNatMap {α : Type} (m : NatMap α) : Nat :=
  m.toList.foldl (fun acc e => Nat.max acc (e.1 + 1)) 0

/-- Strict upper bound on all `FunId`s in `exports`. -/
def maxExportBound (exports : List FunId) : Nat :=
  exports.foldl (fun acc f => Nat.max acc (f + 1)) 0

mutual

/-- Strict upper bound on all `FunId`s referenced by `.call` / `.tcall` in `c`. -/
def maxCallCode : Code → Nat
  | .bind _ (.call g _) k => Nat.max (g + 1) (maxCallCode k)
  | .bind _ _ k => maxCallCode k
  | .jp _ _ _ b k => Nat.max (maxCallCode b) (maxCallCode k)
  | .case _ alts d => Nat.max (maxCallAlts alts) (maxCallOpt d)
  | .tcall g _ => g + 1
  | .jmp _ _ | .ret _ | .trap => 0

def maxCallAlts : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => Nat.max (maxCallCode b) (maxCallAlts rest)

def maxCallOpt : Option Code → Nat
  | none => 0
  | some c => maxCallCode c

end

/-- Strict upper bound on all `FunId`s referenced by `.call` / `.tcall` in any function of `F`. -/
def maxCallProg (F : Program) : Nat :=
  F.funs.toList.foldl (fun acc e => Nat.max acc (maxCallCode e.2.body)) 0

/-- Fresh base `FunId` strictly above `F.size`, every key in `F.funs`, every export in
`F.exports`, and every `.call`/`.tcall` target in any function body of `F`.
Prevents new clones from colliding with original IDs or capturing unbound calls. -/
def cloneBase (F : Program) : Nat :=
  Nat.max (Nat.max (Nat.max F.size (maxKeyNatMap F.funs)) (maxExportBound F.exports))
    (maxCallProg F)

/-- Untrusted function-cloning plan consumed by the certified `applyClonePlan` kernel:
- `clones`: list of `(origId, siteMap)` pairs; entry `idx` is materialized at `cloneBase F + idx`
  if `origId < cloneBase F` and `F.fun? origId` is `some _`.
- `rewrites`: per-original-function map `f ↦ (siteIdx ↦ targetFunId)`.
Every redirect is dynamically verified by `checkedRedirect` against `origOf origMap`, so an
arbitrary/adversarial `ClonePlan` can never violate semantic equivalence. -/
structure ClonePlan where
  clones : List (FunId × NatMap FunId) := []
  rewrites : NatMap (NatMap FunId) := .leaf
  deriving Inhabited

/-- Map any `FunId` back to its original `FunId` in `F`. -/
def origOf (origMap : NatMap FunId) (f : FunId) : FunId :=
  (origMap.get? f).getD f

/-- Certified single call-site redirect: rewrites target `g` to `g'` ONLY when `origOf origMap g' = g`. -/
def checkedRedirect (origMap : NatMap FunId) (sm : NatMap FunId) (siteIdx : Nat)
    (g : FunId) : FunId :=
  match sm.get? siteIdx with
  | some g' => if origOf origMap g' == g then g' else g
  | none => g

mutual

/-- Certified DFS call-site rewriter on `IxCC.Fir.Code`: only replaces `.call`/`.tcall` targets
via `checkedRedirect`, preserving every other construct identically. -/
def rewriteCallsCode (origMap : NatMap FunId) (sm : NatMap FunId) (idx : Nat) :
    Code → Code × Nat
  | .bind x (.call g as) k =>
    let g' := checkedRedirect origMap sm idx g
    let (k', idx') := rewriteCallsCode origMap sm (idx + 1) k
    (.bind x (.call g' as) k', idx')
  | .bind x r k =>
    let (k', idx') := rewriteCallsCode origMap sm idx k
    (.bind x r k', idx')
  | .jp j ps isRec b k =>
    let (b', idx1) := rewriteCallsCode origMap sm idx b
    let (k', idx2) := rewriteCallsCode origMap sm idx1 k
    (.jp j ps isRec b' k', idx2)
  | .case x alts d =>
    let (alts', idx1) := rewriteCallsAlts origMap sm idx alts
    let (d', idx2) := rewriteCallsOpt origMap sm idx1 d
    (.case x alts' d', idx2)
  | .tcall g as =>
    (.tcall (checkedRedirect origMap sm idx g) as, idx + 1)
  | .jmp j as => (.jmp j as, idx)
  | .ret a => (.ret a, idx)
  | .trap => (.trap, idx)

def rewriteCallsAlts (origMap : NatMap FunId) (sm : NatMap FunId) (idx : Nat) :
    List Alt → List Alt × Nat
  | [] => ([], idx)
  | .mk key b :: rest =>
    let (b', idx1) := rewriteCallsCode origMap sm idx b
    let (rest', idx2) := rewriteCallsAlts origMap sm idx1 rest
    (.mk key b' :: rest', idx2)

def rewriteCallsOpt (origMap : NatMap FunId) (sm : NatMap FunId) (idx : Nat) :
    Option Code → Option Code × Nat
  | none => (none, idx)
  | some c =>
    let (c', idx1) := rewriteCallsCode origMap sm idx c
    (some c', idx1)

end

/-- Build `origMap : NatMap FunId` mapping each valid clone `base + idx ↦ origId`. -/
def buildOrigMapAux (F : Program) (base : Nat) :
    Nat → List (FunId × NatMap FunId) → NatMap FunId → NatMap FunId
  | _, [], acc => acc
  | idx, (origId, _) :: rest, acc =>
    let acc' :=
      if origId < base && (F.fun? origId).isSome then
        acc.insert (base + idx) origId
      else acc
    buildOrigMapAux F base (idx + 1) rest acc'

/-- Insert each valid cloned function body (rewritten through `rewriteCallsCode`) at `base + idx`. -/
def insertClonesAux (F : Program) (origMap : NatMap FunId) (base : Nat) :
    Nat → List (FunId × NatMap FunId) → NatMap Fun → NatMap Fun
  | _, [], acc => acc
  | idx, (origId, sm) :: rest, acc =>
    let acc' :=
      if origId < base then
        match F.fun? origId with
        | some fd =>
          acc.insert (base + idx) { fd with body := (rewriteCallsCode origMap sm 0 fd.body).1 }
        | none => acc
      else acc
    insertClonesAux F origMap base (idx + 1) rest acc'

/-- **Certified Generic Function-Cloning Kernel (`applyClonePlan`)**:
Applies any untrusted `ClonePlan` safely by allocating clones strictly above `cloneBase F`
and validating every redirected call target via `checkedRedirect`. Returns `F` identically
when `plan.clones` is empty. -/
def applyClonePlan (F : Program) (plan : ClonePlan) : Program :=
  if plan.clones.isEmpty then F
  else
    let base := cloneBase F
    let origMap := buildOrigMapAux F base 0 plan.clones .leaf
    let funsOrig := natMapMapWithKey
      (fun f fd =>
        match plan.rewrites.get? f with
        | some sm => { fd with body := (rewriteCallsCode origMap sm 0 fd.body).1 }
        | none => fd)
      F.funs
    let funsFinal := insertClonesAux F origMap base 0 plan.clones funsOrig
    { F with funs := funsFinal, size := base + plan.clones.length }

@[simp] theorem applyClonePlan_exports (F : Program) (plan : ClonePlan) :
    (applyClonePlan F plan).exports = F.exports := by
  unfold applyClonePlan; split <;> rfl

@[simp] theorem applyClonePlan_ctors (F : Program) (plan : ClonePlan) :
    (applyClonePlan F plan).ctors = F.ctors := by
  unfold applyClonePlan; split <;> rfl

@[simp] theorem applyClonePlan_known (F : Program) (plan : ClonePlan) :
    (applyClonePlan F plan).known = F.known := by
  unfold applyClonePlan; split <;> rfl

theorem applyClonePlan_size_le (F : Program) (plan : ClonePlan) :
    F.size ≤ (applyClonePlan F plan).size := by
  unfold applyClonePlan
  split
  · exact Nat.le_refl _
  · dsimp only
    have h1 : F.size ≤ cloneBase F := by
      unfold cloneBase
      exact Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    exact Nat.le_trans h1 (Nat.le_add_right _ _)

@[simp] theorem applyClonePlan_evalRhs (F : Program) (plan : ClonePlan) (ρ : Env) (r : Rhs) :
    evalRhs (applyClonePlan F plan) ρ r = evalRhs F ρ r := by
  unfold applyClonePlan
  split
  · rfl
  · cases r <;> rfl

/-! ### Proof of Exact Semantic Equivalence for `applyClonePlan` -/

section ApplyClonePlanExact

private theorem natMapMapWithKeyAux_get? {α β : Type} (f : Nat → α → β) :
    ∀ (m : NatMap α) (k w j : Nat),
      (natMapMapWithKeyAux f m k w).get? j = (m.get? j).map (f (k + w * j))
  | .leaf, _, _, _ => rfl
  | .node v z o, k, w, j => by
    simp only [natMapMapWithKeyAux, NatMap.get?, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    by_cases hj : j = 0
    · subst hj; simp
    · have hj' : (j == 0) = false := by simpa using hj
      simp only [hj', Bool.false_eq_true, ↓reduceIte]
      by_cases he : j / 2 + j / 2 = j
      · have he' : (j / 2 + j / 2 == j) = true := beq_iff_eq.mpr he
        simp only [he', ↓reduceIte]
        rw [natMapMapWithKeyAux_get? f z k (2 * w) (j / 2)]
        have hk : k + 2 * w * (j / 2) = k + w * j := by
          generalize hq : j / 2 = q at *
          have hjq : j = 2 * q := by omega
          subst hjq
          rw [Nat.mul_assoc, Nat.mul_left_comm]
        rw [hk]
      · have he' : (j / 2 + j / 2 == j) = false := beq_false_of_ne he
        simp only [he', Bool.false_eq_true, ↓reduceIte]
        rw [natMapMapWithKeyAux_get? f o (k + w) (2 * w) (j / 2)]
        have hk : k + w + 2 * w * (j / 2) = k + w * j := by
          generalize hq : j / 2 = q at *
          have hjq : j = 2 * q + 1 := by omega
          subst hjq
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm w 2 q]
          omega
        rw [hk]

private theorem natMapMapWithKey_get? {α β : Type} (f : Nat → α → β) (m : NatMap α) (j : Nat) :
    (natMapMapWithKey f m).get? j = (m.get? j).map (f j) := by
  have h := natMapMapWithKeyAux_get? f m 0 1 j
  simpa [natMapMapWithKey] using h

private theorem foldl_max_ge {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init
  | [], _ => Nat.le_refl _
  | x :: rest, init =>
    Nat.le_trans (Nat.le_max_left init (f x)) (foldl_max_ge f rest _)

private theorem foldl_max_mem {α : Type} (f : α → Nat) :
    ∀ {xs : List α} {x : α} (init : Nat), x ∈ xs →
      f x ≤ xs.foldl (fun acc y => Nat.max acc (f y)) init
  | [], _, _, hx => by cases hx
  | y :: rest, x, init, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init (f x)) (foldl_max_ge f rest _)
    · exact foldl_max_mem f (Nat.max init (f y)) hmem

private theorem get?_none_of_ge_maxKeyNatMap {α : Type} {m : NatMap α} {k : Nat}
    (hk : maxKeyNatMap m ≤ k) : m.get? k = none := by
  cases hget : m.get? k with
  | none => rfl
  | some x =>
    have hmem : (k, x) ∈ m.toList := NatMap.mem_toList hget
    have hle : k + 1 ≤ maxKeyNatMap m := foldl_max_mem (fun e : Nat × α => e.1 + 1) 0 hmem
    omega

private theorem lt_maxExportBound_of_mem {exports : List FunId} {f : FunId}
    (hf : f ∈ exports) : f < maxExportBound exports := by
  have hle : f + 1 ≤ maxExportBound exports := foldl_max_mem (fun x : FunId => x + 1) 0 hf
  exact Nat.lt_of_succ_le hle

private theorem maxCallCode_le_cloneBase {F : Program} {f : FunId} {fd : Fun}
    (hfd : F.fun? f = some fd) : maxCallCode fd.body ≤ cloneBase F := by
  have hmem : (f, fd) ∈ F.funs.toList := NatMap.mem_toList hfd
  have hle : maxCallCode fd.body ≤ maxCallProg F :=
    foldl_max_mem (fun e : Nat × Fun => maxCallCode e.2.body) 0 hmem
  exact Nat.le_trans hle (Nat.le_max_right _ _)

private theorem get?_none_of_ge_cloneBase {F : Program} {f : FunId}
    (hf : cloneBase F ≤ f) : F.fun? f = none := by
  apply get?_none_of_ge_maxKeyNatMap
  have hle : maxKeyNatMap F.funs ≤ cloneBase F := by
    unfold cloneBase
    exact Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  exact Nat.le_trans hle hf

theorem lt_cloneBase_of_lt_size {F : Program} {f : FunId} (hf : f < F.size) :
    f < cloneBase F := by
  have hle : F.size ≤ cloneBase F := by
    unfold cloneBase
    exact Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  exact Nat.lt_of_lt_of_le hf hle

theorem lt_cloneBase_of_mem_exports {F : Program} {f : FunId} (hf : f ∈ F.exports) :
    f < cloneBase F := by
  have h := lt_maxExportBound_of_mem hf
  have hle : maxExportBound F.exports ≤ cloneBase F := by
    unfold cloneBase
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  exact Nat.lt_of_lt_of_le h hle

private theorem buildOrigMapAux_insertClonesAux_spec (F : Program) (origMap : NatMap FunId)
    (base : Nat) :
    ∀ (cs : List (FunId × NatMap FunId)) (idx : Nat) (accO : NatMap FunId) (accF : NatMap Fun),
      (∀ g, g < base → accO.get? g = none) →
      (∀ g, base + idx ≤ g → accO.get? g = none ∧ accF.get? g = none) →
      (∀ g, base ≤ g →
        (accO.get? g = none ∧ accF.get? g = none) ∨
        (∃ origId fd sm, accO.get? g = some origId ∧ origId < base ∧ F.fun? origId = some fd ∧
          accF.get? g = some { fd with body := (rewriteCallsCode origMap sm 0 fd.body).1 })) →
      (∀ g, g < base → (buildOrigMapAux F base idx cs accO).get? g = none ∧
        (insertClonesAux F origMap base idx cs accF).get? g = accF.get? g) ∧
      (∀ g, base ≤ g →
        ((buildOrigMapAux F base idx cs accO).get? g = none ∧
         (insertClonesAux F origMap base idx cs accF).get? g = none) ∨
        (∃ origId fd sm, (buildOrigMapAux F base idx cs accO).get? g = some origId ∧
          origId < base ∧ F.fun? origId = some fd ∧
          (insertClonesAux F origMap base idx cs accF).get? g =
            some { fd with body := (rewriteCallsCode origMap sm 0 fd.body).1 }))
  | [], _, accO, accF, hlt, _, hge =>
    ⟨fun g hg => ⟨hlt g hg, rfl⟩, hge⟩
  | (origId, sm) :: rest, idx, accO, accF, hlt, hhi, hge => by
    simp only [buildOrigMapAux, insertClonesAux]
    have hstep :
        let accO' := if origId < base && (F.fun? origId).isSome then accO.insert (base + idx) origId else accO
        let accF' := if origId < base then match F.fun? origId with
          | some fd => accF.insert (base + idx) { fd with body := (rewriteCallsCode origMap sm 0 fd.body).1 }
          | none => accF else accF
        (∀ g, g < base → accO'.get? g = none ∧ accF'.get? g = accF.get? g) ∧
        (∀ g, base + (idx + 1) ≤ g → accO'.get? g = none ∧ accF'.get? g = none) ∧
        (∀ g, base ≤ g →
          (accO'.get? g = none ∧ accF'.get? g = none) ∨
          (∃ oid fd s, accO'.get? g = some oid ∧ oid < base ∧ F.fun? oid = some fd ∧
            accF'.get? g = some { fd with body := (rewriteCallsCode origMap s 0 fd.body).1 })) := by
      dsimp only
      by_cases ho : origId < base
      · have hdec : (decide (origId < base)) = true := decide_eq_true ho
        cases hfd : F.fun? origId with
        | none =>
          simp only [hdec, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          simp only [ho, ↓reduceIte]
          exact ⟨fun g hg => ⟨hlt g hg, trivial⟩, fun g hg => hhi g (by omega), hge⟩
        | some fd =>
          simp only [hdec, Option.isSome_some, Bool.and_true, ↓reduceIte]
          simp only [ho, ↓reduceIte]
          refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩
          · have hne : g ≠ base + idx := by omega
            rw [NatMap.get?_insert_ne _ _ hne, NatMap.get?_insert_ne _ _ hne]
            exact ⟨hlt g hg, rfl⟩
          · have hne : g ≠ base + idx := by omega
            rw [NatMap.get?_insert_ne _ _ hne, NatMap.get?_insert_ne _ _ hne]
            exact hhi g (by omega)
          · by_cases heq : g = base + idx
            · subst heq
              right
              exact ⟨origId, fd, sm, NatMap.get?_insert_self _ _ _, ho, hfd,
                NatMap.get?_insert_self _ _ _⟩
            · rw [NatMap.get?_insert_ne _ _ heq, NatMap.get?_insert_ne _ _ heq]
              exact hge g hg
      · have hdec : (decide (origId < base)) = false := decide_eq_false ho
        simp only [hdec, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simp only [ho, ↓reduceIte]
        exact ⟨fun g hg => ⟨hlt g hg, trivial⟩, fun g hg => hhi g (by omega), hge⟩
    obtain ⟨h1, h2, h3⟩ := hstep
    obtain ⟨ihLt, ihGe⟩ := buildOrigMapAux_insertClonesAux_spec F origMap base rest (idx + 1) _ _
      (fun g hg => (h1 g hg).1) h2 h3
    refine ⟨fun g hg => ?_, ihGe⟩
    obtain ⟨a, b⟩ := ihLt g hg
    exact ⟨a, b.trans (h1 g hg).2⟩

mutual

private inductive CodeOrigRel (origMap : NatMap FunId) : Code → Code → Prop
  | bindCall {x : Var} {g g' : FunId} {as : List Arg} {k k' : Code} :
      origOf origMap g' = g → CodeOrigRel origMap k k' →
      CodeOrigRel origMap (.bind x (.call g as) k) (.bind x (.call g' as) k')
  | bindOther {x : Var} {r : Rhs} {k k' : Code} :
      (∀ g as, r ≠ .call g as) → CodeOrigRel origMap k k' →
      CodeOrigRel origMap (.bind x r k) (.bind x r k')
  | jp {j : JoinId} {ps : List Var} {isRec : Bool} {b b' k k' : Code} :
      CodeOrigRel origMap b b' → CodeOrigRel origMap k k' →
      CodeOrigRel origMap (.jp j ps isRec b k) (.jp j ps isRec b' k')
  | jmp {j : JoinId} {as : List Arg} :
      CodeOrigRel origMap (.jmp j as) (.jmp j as)
  | case {x : Var} {alts alts' : List Alt} {d d' : Option Code} :
      AltsOrigRel origMap alts alts' →
      OptOrigRel origMap d d' →
      CodeOrigRel origMap (.case x alts d) (.case x alts' d')
  | ret {a : Arg} : CodeOrigRel origMap (.ret a) (.ret a)
  | tcall {g g' : FunId} {as : List Arg} :
      origOf origMap g' = g → CodeOrigRel origMap (.tcall g as) (.tcall g' as)
  | trap : CodeOrigRel origMap .trap .trap

private inductive AltsOrigRel (origMap : NatMap FunId) : List Alt → List Alt → Prop
  | nil : AltsOrigRel origMap [] []
  | cons {k : IxCC.Key.CtorKey} {b b' : Code} {rest rest' : List Alt} :
      CodeOrigRel origMap b b' → AltsOrigRel origMap rest rest' →
      AltsOrigRel origMap (.mk k b :: rest) (.mk k b' :: rest')

private inductive OptOrigRel (origMap : NatMap FunId) : Option Code → Option Code → Prop
  | none : OptOrigRel origMap none none
  | some {c c' : Code} : CodeOrigRel origMap c c' → OptOrigRel origMap (some c) (some c')

end

private theorem codeOrigRel_refl {origMap : NatMap FunId} {base : Nat}
    (hLt : ∀ g, g < base → origMap.get? g = none) :
    ∀ (c : Code), maxCallCode c ≤ base → CodeOrigRel origMap c c
  | .bind x r k, hb => by
    cases r with
    | call g as =>
      simp only [maxCallCode, Nat.max_le] at hb
      exact .bindCall (by simp [origOf, hLt g hb.1]) (codeOrigRel_refl hLt k hb.2)
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      simp only [maxCallCode] at hb
      exact .bindOther (by intro _ _ h; cases h) (codeOrigRel_refl hLt k hb)
  | .jp _ _ _ b k, hb => by
    simp only [maxCallCode, Nat.max_le] at hb
    exact .jp (codeOrigRel_refl hLt b hb.1) (codeOrigRel_refl hLt k hb.2)
  | .jmp _ _, _ => .jmp
  | .case _ alts d, hb => by
    simp only [maxCallCode, Nat.max_le] at hb
    refine .case (altsRefl alts hb.1) ?_
    cases d with
    | none => exact .none
    | some dc => exact .some (codeOrigRel_refl hLt dc hb.2)
  | .ret _, _ => .ret
  | .tcall g _, hb => by
    simp only [maxCallCode] at hb
    exact .tcall (by simp [origOf, hLt g hb])
  | .trap, _ => .trap
where
  altsRefl : ∀ (as' : List Alt), maxCallAlts as' ≤ base → AltsOrigRel origMap as' as'
    | [], _ => .nil
    | .mk _ b :: rest, hb => by
      simp only [maxCallAlts, Nat.max_le] at hb
      exact .cons (codeOrigRel_refl hLt b hb.1) (altsRefl rest hb.2)

private theorem origOf_checkedRedirect {origMap : NatMap FunId} {base : Nat}
    (hLt : ∀ g, g < base → origMap.get? g = none) (sm : NatMap FunId) (idx : Nat)
    {g : FunId} (hg : g < base) :
    origOf origMap (checkedRedirect origMap sm idx g) = g := by
  unfold checkedRedirect
  cases sm.get? idx with
  | none => simp [origOf, hLt g hg]
  | some g' =>
    dsimp only
    by_cases h : (origOf origMap g' == g) = true
    · simp only [h, ↓reduceIte]; exact beq_iff_eq.mp h
    · have hf : (origOf origMap g' == g) = false := Bool.eq_false_iff.mpr h
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, origOf, hLt g hg]; rfl

private theorem codeOrigRel_rewriteCallsCode {origMap : NatMap FunId} {base : Nat}
    (hLt : ∀ g, g < base → origMap.get? g = none) (sm : NatMap FunId) :
    ∀ (idx : Nat) (c : Code), maxCallCode c ≤ base →
      CodeOrigRel origMap c (rewriteCallsCode origMap sm idx c).1
  | idx, .bind x r k, hb => by
    cases r with
    | call g as =>
      simp only [maxCallCode, Nat.max_le] at hb
      simp only [rewriteCallsCode]
      exact .bindCall (origOf_checkedRedirect hLt sm idx hb.1)
        (codeOrigRel_rewriteCallsCode hLt sm (idx + 1) k hb.2)
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      simp only [maxCallCode] at hb
      simp only [rewriteCallsCode]
      exact .bindOther (by intro _ _ h; cases h) (codeOrigRel_rewriteCallsCode hLt sm idx k hb)
  | idx, .jp _ _ _ b k, hb => by
    simp only [maxCallCode, Nat.max_le] at hb
    simp only [rewriteCallsCode]
    exact .jp (codeOrigRel_rewriteCallsCode hLt sm idx b hb.1)
      (codeOrigRel_rewriteCallsCode hLt sm (rewriteCallsCode origMap sm idx b).2 k hb.2)
  | _, .jmp _ _, _ => .jmp
  | idx, .case _ alts d, hb => by
    simp only [maxCallCode, Nat.max_le] at hb
    simp only [rewriteCallsCode]
    refine .case (altsRel idx alts hb.1) ?_
    cases d with
    | none => exact .none
    | some dc =>
      exact .some (codeOrigRel_rewriteCallsCode hLt sm (rewriteCallsAlts origMap sm idx alts).2 dc hb.2)
  | _, .ret _, _ => .ret
  | idx, .tcall g _, hb => by
    simp only [maxCallCode] at hb
    simp only [rewriteCallsCode]
    exact .tcall (origOf_checkedRedirect hLt sm idx hb)
  | _, .trap, _ => .trap
where
  altsRel : ∀ (idx : Nat) (as' : List Alt), maxCallAlts as' ≤ base →
      AltsOrigRel origMap as' (rewriteCallsAlts origMap sm idx as').1
    | _, [], _ => .nil
    | idx, .mk _ b :: rest, hb => by
      simp only [maxCallAlts, Nat.max_le] at hb
      simp only [rewriteCallsAlts]
      exact .cons (codeOrigRel_rewriteCallsCode hLt sm idx b hb.1)
        (altsRel (rewriteCallsCode origMap sm idx b).2 rest hb.2)

private inductive JStackCloneRel (origMap : NatMap FunId) : List JEntry → List JEntry → Prop
  | nil : JStackCloneRel origMap [] []
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      JStackCloneRel origMap r₁ r₂ →
      e₁.id = e₂.id →
      e₁.charged = e₂.charged →
      e₁.env = e₂.env →
      e₁.params = e₂.params →
      e₁.isRec = e₂.isRec →
      CodeOrigRel origMap e₁.body e₂.body →
      JStackCloneRel origMap (e₁ :: r₁) (e₂ :: r₂)

private theorem JStackCloneRel.lookupJ_eq {origMap : NatMap FunId} :
    ∀ {J₁ J₂ : List JEntry}, JStackCloneRel origMap J₁ J₂ → ∀ (j : JoinId),
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      (∃ e₁ r₁ e₂ r₂,
        lookupJ j J₁ = some (e₁, r₁) ∧
        lookupJ j J₂ = some (e₂, r₂) ∧
        e₁.charged = e₂.charged ∧
        e₁.env = e₂.env ∧
        e₁.params = e₂.params ∧
        CodeOrigRel origMap e₁.body e₂.body ∧
        JStackCloneRel origMap (e₁.after r₁) (e₂.after r₂))
  | _, _, .nil, _ => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons (e₁ := e₁) (e₂ := e₂) (r₁ := r₁) (r₂ := r₂)
      htail hid hch henv hps hrec hbody, j => by
    by_cases hje : e₁.id = j
    · have hje2 : e₂.id = j := hid.symm.trans hje
      right
      refine ⟨e₁, r₁, e₂, r₂, by simp [lookupJ, hje], by simp [lookupJ, hje2],
        hch, henv, hps, hbody, ?_⟩
      cases hrec1 : e₁.isRec with
      | false =>
        have hrec2 : e₂.isRec = false := hrec.symm.trans hrec1
        simp only [JEntry.after, hrec1, hrec2, Bool.false_eq_true, ↓reduceIte]
        exact htail
      | true =>
        have hrec2 : e₂.isRec = true := hrec.symm.trans hrec1
        simp only [JEntry.after, hrec1, hrec2, ↓reduceIte]
        exact .cons htail hid rfl henv hps rfl hbody
    · have hje2 : e₂.id ≠ j := fun h => hje (hid.trans h)
      rcases htail.lookupJ_eq j with ⟨h1, h2⟩ | ⟨e₁', r₁', e₂', r₂', hl1, hl2, hch', henv', hps',
        hbody', hJ'⟩
      · exact Or.inl ⟨by simp [lookupJ, hje, h1], by simp [lookupJ, hje2, h2]⟩
      · exact Or.inr ⟨e₁', r₁', e₂', r₂', by simp [lookupJ, hje, hl1], by simp [lookupJ, hje2, hl2],
          hch', henv', hps', hbody', hJ'⟩

private theorem eval_applyClonePlan_eq_step (F : Program) (plan : ClonePlan)
    (origMap : NatMap FunId) (k : Nat)
    (hCall : ∀ g vs, evalCall (applyClonePlan F plan) k g vs = evalCall F k (origOf origMap g) vs)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (ρ : Env) (J₁ J₂ : List JEntry) (c₁ c₂ : Code),
      CodeOrigRel origMap c₁ c₂ →
      JStackCloneRel origMap J₁ J₂ →
      eval (applyClonePlan F plan) k0 ρ J₂ c₂ = eval F k0 ρ J₁ c₁) :
    ∀ (m : Nat) (c₁ c₂ : Code) (ρ : Env) (J₁ J₂ : List JEntry),
      c₁.size + jweight J₁ ≤ m →
      CodeOrigRel origMap c₁ c₂ →
      JStackCloneRel origMap J₁ J₂ →
      eval (applyClonePlan F plan) k ρ J₂ c₂ = eval F k ρ J₁ c₁ := by
  intro m; induction m with
  | zero => intro c₁ _ _ J₁ _ hm; cases c₁ <;> simp [Code.size] at hm
  | succ m ih =>
    intro c₁ c₂ ρ J₁ J₂ hm hrel hJ
    cases hrel with
    | bindCall horig hk =>
      rw [eval_bindCall, eval_bindCall]
      cases evalArgs ρ _ with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok, hCall, horig]
        cases evalCall F k _ vs with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih _ _ (ρ.insert _ v) J₁ J₂ (by simp [Code.size] at hm; omega) hk hJ
        | timeout | resource _ | trap | stuck => rfl
    | bindOther hne hk =>
      rw [eval_bindRhs (applyClonePlan F plan) k ρ J₂ _ _ _ hne,
        eval_bindRhs F k ρ J₁ _ _ _ hne, applyClonePlan_evalRhs]
      cases evalRhs F ρ _ with
      | ok v =>
        simp only [Result.bind_ok]
        exact ih _ _ (ρ.insert _ v) J₁ J₂ (by simp [Code.size] at hm; omega) hk hJ
      | timeout | resource _ | trap | stuck => rfl
    | jp hb hk =>
      rw [eval_jp, eval_jp]
      exact ih _ _ ρ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hk
        (.cons hJ rfl rfl rfl rfl rfl hb)
    | jmp =>
      rename_i j as
      rw [eval_jmp, eval_jmp]
      rcases hJ.lookupJ_eq j with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, hl1, hl2, hch, henv, hps, hbody, hJafter⟩
      · rw [h1, h2]; rfl
      · rw [hl1, hl2]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo, ← hps, ← henv, ← hch]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            cases hc : e₁.charged with
            | true =>
              simp only [ite_true]
              cases k with
              | zero => rfl
              | succ k0 =>
                simp only [IxCC.Sem.later]
                exact hSmall k0 rfl (bindAll e₁.env e₁.params vs) (e₁.after r₁) (e₂.after r₂)
                  e₁.body e₂.body hbody hJafter
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hw := lookupJ_weight j hl1
              have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
              exact ih e₁.body e₂.body (bindAll e₁.env e₁.params vs) (e₁.after r₁) (e₂.after r₂)
                (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hbody hJafter
          · simp [hlen]
    | case halts hd =>
      rename_i x alts alts' d d'
      rw [eval_case, eval_case, applyClonePlan_known]
      cases ρ.get? x with
      | none => rfl
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        change (match v.asCtor F.known with | some (key, _) => _ | none => (.stuck : Result Val)) = _
        cases v.asCtor F.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          have hAlts : ∀ (as₁ as₂ : List Alt),
              AltsOrigRel origMap as₁ as₂ →
              Code.altsSize as₁ + Code.optSize d + jweight J₁ ≤ m →
              evalAlts (applyClonePlan F plan) k ρ J₂ key as₂ d' =
                evalAlts F k ρ J₁ key as₁ d := by
            intro as₁; induction as₁ with
            | nil =>
              intro as₂ hfa hsz
              cases hfa
              cases hd with
              | none => rw [evalAlts_nil, evalAlts_nil]
              | some hrelD =>
                rw [evalAlts_nil, evalAlts_nil]
                exact ih _ _ ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hrelD hJ
            | cons a₁ rest₁ ihA =>
              intro as₂ hfa hsz
              cases hfa with
              | cons hbodyRel hrestRel =>
                rename_i ak ab₁ ab₂ rest₂
                rw [evalAlts_cons, evalAlts_cons]
                by_cases hkm : ak = key
                · simp only [hkm, ↓reduceIte]
                  exact ih ab₁ ab₂ ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hbodyRel hJ
                · simp only [hkm, ↓reduceIte]
                  exact ihA rest₂ hrestRel (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts alts' halts (by simp [Code.size] at hm; omega)
    | ret => rw [eval_ret, eval_ret]
    | tcall horig =>
      rename_i g g' as
      rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs => simp only [Result.ofOption, Result.bind_ok, hCall, horig]
    | trap => rw [eval_trap, eval_trap]

private theorem applyClonePlan_fun?_rel (F : Program) (plan : ClonePlan)
    (hne : plan.clones.isEmpty = false) :
    let origMap := buildOrigMapAux F (cloneBase F) 0 plan.clones .leaf
    (∀ g, g < cloneBase F → origMap.get? g = none) ∧
    (∀ g,
      (F.fun? (origOf origMap g) = none ∧ (applyClonePlan F plan).fun? g = none) ∨
      (∃ fd fd', F.fun? (origOf origMap g) = some fd ∧
        (applyClonePlan F plan).fun? g = some fd' ∧
        fd'.params = fd.params ∧
        CodeOrigRel origMap fd.body fd'.body)) := by
  let base := cloneBase F
  let origMap := buildOrigMapAux F base 0 plan.clones .leaf
  let funsOrig := natMapMapWithKey
    (fun f fd =>
      match plan.rewrites.get? f with
      | some sm => { fd with body := (rewriteCallsCode origMap sm 0 fd.body).1 }
      | none => fd)
    F.funs
  have hBaseFuns : ∀ g, base ≤ g → funsOrig.get? g = none := by
    intro g hg
    dsimp only [funsOrig]
    rw [natMapMapWithKey_get?]
    have hnone : F.funs.get? g = none := get?_none_of_ge_cloneBase hg
    simp [hnone]
  obtain ⟨hLt, hGe⟩ := buildOrigMapAux_insertClonesAux_spec F origMap base plan.clones 0 .leaf funsOrig
    (fun _ _ => rfl)
    (fun g hg => ⟨rfl, hBaseFuns g (by omega)⟩)
    (fun g hg => Or.inl ⟨rfl, hBaseFuns g hg⟩)
  have hOrigLt : ∀ g, g < base → origMap.get? g = none := fun g hg => (hLt g hg).1
  refine ⟨hOrigLt, fun g => ?_⟩
  have hFunEq : (applyClonePlan F plan).fun? g =
      (insertClonesAux F origMap base 0 plan.clones funsOrig).get? g := by
    simp only [applyClonePlan, hne, Bool.false_eq_true, ↓reduceIte, Program.fun?]
    rfl
  rw [hFunEq]
  by_cases hg : g < base
  · have horig : origOf origMap g = g := by simp [origOf, hOrigLt g hg]
    rw [horig, (hLt g hg).2]
    dsimp only [funsOrig]
    rw [natMapMapWithKey_get?]
    cases hfd : F.fun? g with
    | none =>
      have hfnone : F.funs.get? g = none := hfd
      exact Or.inl ⟨rfl, by simp [hfnone]⟩
    | some fd =>
      have hfsome : F.funs.get? g = some fd := hfd
      rw [hfsome, Option.map_some]
      right
      have hmc := maxCallCode_le_cloneBase hfd
      cases hsm : plan.rewrites.get? g with
      | none => exact ⟨fd, fd, rfl, rfl, rfl, codeOrigRel_refl hOrigLt fd.body hmc⟩
      | some sm =>
        exact ⟨fd, { fd with body := (rewriteCallsCode origMap sm 0 fd.body).1 },
          rfl, rfl, rfl, codeOrigRel_rewriteCallsCode hOrigLt sm 0 fd.body hmc⟩
  · have hgGe : base ≤ g := Nat.le_of_not_lt hg
    rcases hGe g hgGe with ⟨hO, hF⟩ | ⟨origId, fd, sm, hO, _, hfd, hF⟩
    · have horig : origOf origMap g = g := by simp only [origOf, origMap, hO]; rfl
      exact Or.inl ⟨by rw [horig]; exact get?_none_of_ge_cloneBase hgGe, hF⟩
    · have horig : origOf origMap g = origId := by simp only [origOf, origMap, hO]; rfl
      right
      exact ⟨fd, { fd with body := (rewriteCallsCode origMap sm 0 fd.body).1 },
        by rw [horig]; exact hfd, hF, rfl,
        codeOrigRel_rewriteCallsCode hOrigLt sm 0 fd.body (maxCallCode_le_cloneBase hfd)⟩

private theorem applyClonePlan_joint_eq (F : Program) (plan : ClonePlan)
    (hne : plan.clones.isEmpty = false) :
    let origMap := buildOrigMapAux F (cloneBase F) 0 plan.clones .leaf
    ∀ (k : Nat),
      (∀ g vs, evalCall (applyClonePlan F plan) k g vs = evalCall F k (origOf origMap g) vs) ∧
      (∀ (ρ : Env) (J₁ J₂ : List JEntry) (c₁ c₂ : Code),
        CodeOrigRel origMap c₁ c₂ →
        JStackCloneRel origMap J₁ J₂ →
        eval (applyClonePlan F plan) k ρ J₂ c₂ = eval F k ρ J₁ c₁) := by
  dsimp only
  let origMap := buildOrigMapAux F (cloneBase F) 0 plan.clones .leaf
  obtain ⟨_, hRel⟩ := applyClonePlan_fun?_rel F plan hne
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, evalCall (applyClonePlan F plan) 0 g vs =
        evalCall F 0 (origOf origMap g) vs := by
      intro g vs
      rw [evalCall_eq, evalCall_eq]
      rcases hRel g with ⟨h1, h2⟩ | ⟨fd, fd', h1, h2, hps, _⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        simp only [Result.ofOption, Result.bind_ok, callFun, hps]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
    exact ⟨hCall,
      fun ρ J₁ J₂ c₁ c₂ hcr hJ =>
        eval_applyClonePlan_eq_step F plan origMap 0 hCall (fun _ h => nomatch h)
          (c₁.size + jweight J₁) c₁ c₂ ρ J₁ J₂ (Nat.le_refl _) hcr hJ⟩
  | succ k ih =>
    obtain ⟨_, ihEval⟩ := ih
    have hCall : ∀ g vs, evalCall (applyClonePlan F plan) (k + 1) g vs =
        evalCall F (k + 1) (origOf origMap g) vs := by
      intro g vs
      rw [evalCall_eq, evalCall_eq]
      rcases hRel g with ⟨h1, h2⟩ | ⟨fd, fd', h1, h2, hps, hbody⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        simp only [Result.ofOption, Result.bind_ok, callFun, hps]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, IxCC.Sem.later]
          exact ihEval (bindAll .leaf (fd.params.map (·.1)) vs) [] [] fd.body fd'.body hbody .nil
        · simp [hlen]
    exact ⟨hCall,
      fun ρ J₁ J₂ c₁ c₂ hcr hJ =>
        eval_applyClonePlan_eq_step F plan origMap (k + 1) hCall (fun k0 hk => by cases hk; exact ihEval)
          (c₁.size + jweight J₁) c₁ c₂ ρ J₁ J₂ (Nat.le_refl _) hcr hJ⟩

/-- **Exact Semantic Equivalence of `applyClonePlan`** for every original `FunId < cloneBase F`
(including every `f < F.size`, every `f ∈ F.exports`, and every `f` with `F.fun? f ≠ none`). -/
theorem applyClonePlan_evalCall_of_lt_base (F : Program) (plan : ClonePlan)
    (k : Nat) (f : FunId) (vs : List Val) (hf : f < cloneBase F) :
    evalCall (applyClonePlan F plan) k f vs = evalCall F k f vs := by
  cases hne : plan.clones.isEmpty with
  | true => simp [applyClonePlan, hne]
  | false =>
    obtain ⟨hOrigLt, _⟩ := applyClonePlan_fun?_rel F plan hne
    have h := (applyClonePlan_joint_eq F plan hne k).1 f vs
    have horig : origOf (buildOrigMapAux F (cloneBase F) 0 plan.clones .leaf) f = f := by
      simp [origOf, hOrigLt f hf]
    rwa [horig] at h

/-- **Exact Semantic Equivalence of `applyClonePlan`** for every `f < F.size`. -/
theorem applyClonePlan_evalCall_eq (F : Program) (plan : ClonePlan)
    (k : Nat) (f : FunId) (vs : List Val) (hf : f < F.size) :
    evalCall (applyClonePlan F plan) k f vs = evalCall F k f vs :=
  applyClonePlan_evalCall_of_lt_base F plan k f vs (lt_cloneBase_of_lt_size hf)

theorem applyClonePlan_fun?_params_length_of_lt_base (F : Program) (plan : ClonePlan)
    {f : FunId} (hf : f < cloneBase F) :
    ((applyClonePlan F plan).fun? f).map (·.params.length) = (F.fun? f).map (·.params.length) := by
  cases hne : plan.clones.isEmpty with
  | true => simp [applyClonePlan, hne]
  | false =>
    obtain ⟨hOrigLt, hRel⟩ := applyClonePlan_fun?_rel F plan hne
    have horig : origOf (buildOrigMapAux F (cloneBase F) 0 plan.clones .leaf) f = f := by
      simp [origOf, hOrigLt f hf]
    rcases hRel f with ⟨h1, h2⟩ | ⟨fd, fd', h1, h2, hps, _⟩
    · rw [horig] at h1; rw [h1, h2]
    · rw [horig] at h1; rw [h1, h2, Option.map_some, Option.map_some, hps]

end ApplyClonePlanExact

/-! ### Untrusted Compact Poly-Specialization Planner (`planCompactPolyClones`) -/

section CompactPolyPlanner

private def polySrcCid? : IxCC.Key.CtorKey → Option Nat
  | .src c => some c
  | _ => none

private structure PolyTagUF where
  parent : Array Nat := #[]
  /-- `some 0` = Nat; `some (c + 1)` = ctor family `c`; `some 999999999` = mixed/conflict. -/
  tag : Array (Option Nat) := #[]
  isList : Array Bool := #[]
  isOpt : Array Bool := #[]
  isArr : Array Bool := #[]
  isProd : Array Bool := #[]
  child0 : Array (Option Nat) := #[]
  child1 : Array (Option Nat) := #[]

private def PolyTagUF.add (u : PolyTagUF) : Nat × PolyTagUF :=
  let id := u.parent.size
  (id, {
    parent := u.parent.push id
    tag := u.tag.push none
    isList := u.isList.push false
    isOpt := u.isOpt.push false
    isArr := u.isArr.push false
    isProd := u.isProd.push false
    child0 := u.child0.push none
    child1 := u.child1.push none
  })

private def PolyTagUF.addMany (u : PolyTagUF) (n : Nat) : Nat × PolyTagUF := Id.run do
  let start := u.parent.size
  let mut par := u.parent
  let mut tg := u.tag
  let mut iL := u.isList
  let mut iO := u.isOpt
  let mut iA := u.isArr
  let mut iP := u.isProd
  let mut c0 := u.child0
  let mut c1 := u.child1
  for i in [:n] do
    par := par.push (start + i)
    tg := tg.push none
    iL := iL.push false
    iO := iO.push false
    iA := iA.push false
    iP := iP.push false
    c0 := c0.push none
    c1 := c1.push none
  return (start, { parent := par, tag := tg, isList := iL, isOpt := iO, isArr := iA, isProd := iP, child0 := c0, child1 := c1 })

private def PolyTagUF.findFuel : Nat → PolyTagUF → Nat → Nat × PolyTagUF
  | 0, u, x => (x, u)
  | fuel + 1, u, x =>
    let p := u.parent.getD x x
    if p == x then (x, u)
    else
      let (r, u1) := PolyTagUF.findFuel fuel u p
      (r, { u1 with parent := u1.parent.set! x r })

private def PolyTagUF.find (u : PolyTagUF) (x : Nat) : Nat × PolyTagUF :=
  PolyTagUF.findFuel (u.parent.size + 1) u x

private def PolyTagUF.findRoFuel : Nat → Array Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, par, x =>
    let p := par.getD x x
    if p == x then x else PolyTagUF.findRoFuel fuel par p

private def PolyTagUF.findRo (u : PolyTagUF) (x : Nat) : Nat :=
  PolyTagUF.findRoFuel (u.parent.size + 1) u.parent x

private def polyMergeTag : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => if a == b then some a else some 999999999

private def PolyTagUF.unionFuel : Nat → PolyTagUF → Nat → Nat → Nat × PolyTagUF
  | 0, u, a, _ => (a, u)
  | fuel + 1, u, a, b =>
    let (ra, u1) := u.find a
    let (rb, u2) := u1.find b
    if ra == rb then (ra, u2)
    else
      let tagM := polyMergeTag (u2.tag.getD ra none) (u2.tag.getD rb none)
      let c0a := u2.child0.getD ra none
      let c0b := u2.child0.getD rb none
      let c1a := u2.child1.getD ra none
      let c1b := u2.child1.getD rb none
      let u3 : PolyTagUF := {
        parent := u2.parent.set! rb ra
        tag := u2.tag.set! ra tagM
        isList := u2.isList.set! ra (u2.isList.getD ra false || u2.isList.getD rb false)
        isOpt := u2.isOpt.set! ra (u2.isOpt.getD ra false || u2.isOpt.getD rb false)
        isArr := u2.isArr.set! ra (u2.isArr.getD ra false || u2.isArr.getD rb false)
        isProd := u2.isProd.set! ra (u2.isProd.getD ra false || u2.isProd.getD rb false)
        child0 := u2.child0.set! ra (c0a.orElse fun () => c0b)
        child1 := u2.child1.set! ra (c1a.orElse fun () => c1b)
      }
      let u4 := match c0a, c0b with
        | some x, some y => (PolyTagUF.unionFuel fuel u3 x y).2
        | _, _ => u3
      let u5 := match c1a, c1b with
        | some x, some y => (PolyTagUF.unionFuel fuel u4 x y).2
        | _, _ => u4
      (ra, u5)

private def PolyTagUF.union (u : PolyTagUF) (a b : Nat) : Nat × PolyTagUF :=
  PolyTagUF.unionFuel 10 u a b

private def PolyTagUF.getChild0 (u : PolyTagUF) (x : Nat) : Nat × PolyTagUF :=
  let (r, u1) := u.find x
  match u1.child0.getD r none with
  | some c => (c, u1)
  | none =>
    let (c, u2) := u1.add
    (c, { u2 with child0 := u2.child0.set! r (some c) })

private def PolyTagUF.getChild1 (u : PolyTagUF) (x : Nat) : Nat × PolyTagUF :=
  let (r, u1) := u.find x
  match u1.child1.getD r none with
  | some c => (c, u1)
  | none =>
    let (c, u2) := u1.add
    (c, { u2 with child1 := u2.child1.set! r (some c) })

private def PolyTagUF.markNat (u : PolyTagUF) (x : Nat) : PolyTagUF :=
  let (r, u1) := u.find x
  { u1 with tag := u1.tag.set! r (polyMergeTag (u1.tag.getD r none) (some 0)) }

private def PolyTagUF.markTag (u : PolyTagUF) (x : Nat) (k : Nat) : PolyTagUF :=
  let (r, u1) := u.find x
  { u1 with tag := u1.tag.set! r (polyMergeTag (u1.tag.getD r none) (some (k + 1))) }

private def PolyTagUF.markList (u : PolyTagUF) (x : Nat) : PolyTagUF :=
  let (r, u1) := u.find x
  { u1 with isList := u1.isList.set! r true }

private def PolyTagUF.markOpt (u : PolyTagUF) (x : Nat) : PolyTagUF :=
  let (r, u1) := u.find x
  { u1 with isOpt := u1.isOpt.set! r true }

private def PolyTagUF.markArr (u : PolyTagUF) (x : Nat) : PolyTagUF :=
  let (r, u1) := u.find x
  { u1 with isArr := u1.isArr.set! r true }

private def PolyTagUF.markProd (u : PolyTagUF) (x : Nat) : PolyTagUF :=
  let (r, u1) := u.find x
  { u1 with isProd := u1.isProd.set! r true }

private def PolyTagUF.render (u : PolyTagUF) : Nat → Nat → String
  | 0, _ => "*"
  | depth + 1, x =>
    let r := u.findRo x
    if u.isList.getD r false then
      let es := match u.child0.getD r none with | some c => u.render depth c | none => "?"
      s!"L({es})"
    else if u.isArr.getD r false then
      let es := match u.child0.getD r none with | some c => u.render depth c | none => "?"
      s!"A({es})"
    else if u.isOpt.getD r false then
      let es := match u.child0.getD r none with | some c => u.render depth c | none => "?"
      s!"O({es})"
    else if u.isProd.getD r false then
      let s0 := match u.child0.getD r none with | some c => u.render depth c | none => "?"
      let s1 := match u.child1.getD r none with | some c => u.render depth c | none => "?"
      s!"P({s0},{s1})"
    else
      match u.tag.getD r none with
      | some 0 => "N"
      | some 999999999 => "!"
      | some c => s!"C{c - 1}"
      | none => "?"

private structure PolyCtorScanState where
  ckIds : Std.HashMap Nat Nat := {}
  idToCk : Array Nat := #[]
  par : Array Nat := #[]

private def PolyCtorScanState.getCk (st : PolyCtorScanState) (c : Nat) : Nat × PolyCtorScanState :=
  match st.ckIds[c]? with
  | some i => (i, st)
  | none =>
    let i := st.idToCk.size
    (i, { ckIds := st.ckIds.insert c i, idToCk := st.idToCk.push c, par := st.par.push i })

private def polyFindParFuel : Nat → Array Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, par, x =>
    let p := par.getD x x
    if p == x then x else polyFindParFuel fuel par p

mutual

private def polyScanCasesCode : Code → PolyCtorScanState → PolyCtorScanState
  | .bind _ (.ctor ci _) k, st =>
    let st1 := match polySrcCid? ci.key with | some c => (st.getCk c).2 | none => st
    polyScanCasesCode k st1
  | .bind _ (.proj _ ck _) k, st =>
    let st1 := match polySrcCid? ck with | some c => (st.getCk c).2 | none => st
    polyScanCasesCode k st1
  | .bind _ _ k, st => polyScanCasesCode k st
  | .jp _ _ _ b k, st => polyScanCasesCode k (polyScanCasesCode b st)
  | .case _ alts d, st =>
    let (ids, st1) := alts.foldl (init := (([] : List Nat), st)) fun (is, s) (.mk ck _) =>
      match polySrcCid? ck with
      | some c => let (i, s') := s.getCk c; (i :: is, s')
      | none => (is, s)
    let st2 := match ids with
      | i0 :: rest =>
        let par' := rest.foldl (init := st1.par) fun p i =>
          let r0 := polyFindParFuel (p.size + 1) p i0
          let ri := polyFindParFuel (p.size + 1) p i
          if r0 == ri then p else p.set! ri r0
        { st1 with par := par' }
      | [] => st1
    polyScanCasesOpt d (polyScanCasesAlts alts st2)
  | _, st => st

private def polyScanCasesAlts : List Alt → PolyCtorScanState → PolyCtorScanState
  | [], st => st
  | .mk _ b :: rest, st => polyScanCasesAlts rest (polyScanCasesCode b st)

private def polyScanCasesOpt : Option Code → PolyCtorScanState → PolyCtorScanState
  | none, st => st
  | some c, st => polyScanCasesCode c st

end

private structure PolyCtorFamInfo where
  famMap : Std.HashMap Nat Nat
  famSize : Std.HashMap Nat Nat
  nilCid? : Option Nat
  consCid? : Option Nat
  natZeroCid? : Option Nat
  natSuccCid? : Option Nat
  boolFalseCid? : Option Nat
  boolTrueCid? : Option Nat
  optNones : Std.HashSet Nat
  optSomes : Std.HashSet Nat
  prodCtors : Std.HashSet Nat

private def polyBuildCtorFamInfo (P : Program) : PolyCtorFamInfo := Id.run do
  let mut st : PolyCtorScanState := {}
  for (_, fd) in P.funList do
    st := polyScanCasesCode fd.body st
  let mut arityMap : Std.HashMap Nat Nat := {}
  for c in P.ctors do
    if let some cid := polySrcCid? c.key then
      arityMap := arityMap.insert cid c.arity
  let mut groups : Std.HashMap Nat (List Nat) := {}
  for i in [:st.idToCk.size] do
    let r := polyFindParFuel (st.par.size + 1) st.par i
    let cid := st.idToCk.getD i 0
    groups := groups.insert r (cid :: groups.getD r [])
  let natZeroCid? := P.known.natZero.bind polySrcCid?
  let natSuccCid? := P.known.natSucc.bind polySrcCid?
  let mut famMap : Std.HashMap Nat Nat := {}
  let mut famSize : Std.HashMap Nat Nat := {}
  let mut optNones : Std.HashSet Nat := {}
  let mut optSomes : Std.HashSet Nat := {}
  let mut prodCtors : Std.HashSet Nat := {}
  for (_, cids) in groups.toList do
    if let c0 :: _ := cids then
      let canon := cids.foldl (init := c0) fun acc c => if c < acc then c else acc
      famSize := famSize.insert canon cids.length
      for c in cids do famMap := famMap.insert c canon
      let isNatFam := cids.any fun c => some c == natZeroCid? || some c == natSuccCid?
      if !isNatFam && cids.length == 2 then
        let c1 := cids.getD 1 c0
        let a0 := arityMap.getD c0 99
        let a1 := arityMap.getD c1 99
        if a0 == 0 && a1 == 1 then
          optNones := optNones.insert c0
          optSomes := optSomes.insert c1
        else if a0 == 1 && a1 == 0 then
          optNones := optNones.insert c1
          optSomes := optSomes.insert c0
      if cids.length == 1 && arityMap.getD c0 99 == 2 then
        prodCtors := prodCtors.insert c0
  return {
    famMap
    famSize
    nilCid? := P.known.listNil.bind polySrcCid?
    consCid? := P.known.listCons.bind polySrcCid?
    natZeroCid?
    natSuccCid?
    boolFalseCid? := P.known.boolFalse.bind polySrcCid?
    boolTrueCid? := P.known.boolTrue.bind polySrcCid?
    optNones
    optSomes
    prodCtors
  }

private def PolyCtorFamInfo.isBasic (fi : PolyCtorFamInfo) (ck : IxCC.Key.CtorKey) : Bool :=
  match polySrcCid? ck with
  | none => false
  | some c =>
    some c == fi.nilCid? || some c == fi.consCid? ||
    some c == fi.natZeroCid? || some c == fi.natSuccCid? ||
    some c == fi.boolFalseCid? || some c == fi.boolTrueCid? ||
    fi.optNones.contains c || fi.optSomes.contains c

private def PolyCtorFamInfo.isSafeFieldCtor (fi : PolyCtorFamInfo) (cid arity : Nat) : Bool :=
  if some cid == fi.nilCid? || some cid == fi.consCid? ||
     some cid == fi.natZeroCid? || some cid == fi.natSuccCid? ||
     some cid == fi.boolFalseCid? || some cid == fi.boolTrueCid? ||
     fi.optNones.contains cid || fi.optSomes.contains cid ||
     fi.prodCtors.contains cid then false
  else
    let fsz := fi.famSize.getD (fi.famMap.getD cid cid) 1
    arity ≥ 3 || fsz ≥ 3

private structure PolyPureScan where
  casedList : Bool := false
  onlyBasic : Bool := true
  hdVars : Std.HashSet Var := {}
  hdInspected : Bool := false
  listVars : Std.HashSet Var := {}
  optVars : Std.HashSet Var := {}
  retList : Bool := false
  retOptHd : Bool := false
  callees : List FunId := []

mutual

private def polyScanPureCode (fi : PolyCtorFamInfo) : Code → PolyPureScan → PolyPureScan
  | .bind x r k, s0 =>
    let s1 := match r with
      | .arg (.var y) =>
        let hv := if s0.hdVars.contains y then s0.hdVars.insert x else s0.hdVars
        let lv := if s0.listVars.contains y then s0.listVars.insert x else s0.listVars
        let ov := if s0.optVars.contains y then s0.optVars.insert x else s0.optVars
        { s0 with hdVars := hv, listVars := lv, optVars := ov }
      | .ctor ci as =>
        let ok := s0.onlyBasic && fi.isBasic ci.key
        let cid? := polySrcCid? ci.key
        let isCons := cid?.isSome && cid? == fi.consCid?
        let isNil := cid?.isSome && cid? == fi.nilCid?
        let isOptSome := match cid? with | some c => fi.optSomes.contains c | none => false
        let badCons := isCons && match as with | [.lit _, _] => true | _ => false
        let lv := if isCons || isNil then s0.listVars.insert x else s0.listVars
        let ov := if isOptSome && as.any (fun | .var v => s0.hdVars.contains v | _ => false) then
          s0.optVars.insert x else s0.optVars
        { s0 with onlyBasic := ok && !badCons, listVars := lv, optVars := ov }
      | .proj y ck i =>
        let ok := s0.onlyBasic && fi.isBasic ck
        let isCons := match polySrcCid? ck with | some c => some c == fi.consCid? | none => false
        if isCons && i == 0 then
          { s0 with onlyBasic := ok, hdVars := s0.hdVars.insert x, listVars := s0.listVars.insert y }
        else if isCons && i == 1 then
          { s0 with onlyBasic := ok, listVars := (s0.listVars.insert y).insert x }
        else
          let insp := s0.hdInspected || s0.hdVars.contains y
          { s0 with onlyBasic := ok, hdInspected := insp }
      | .prim _ as =>
        let insp := s0.hdInspected || as.any fun | .var v => s0.hdVars.contains v | _ => false
        { s0 with hdInspected := insp }
      | .call g _ => { s0 with callees := g :: s0.callees }
      | _ => s0
    polyScanPureCode fi k s1
  | .jp _ _ _ b k, s0 => polyScanPureCode fi k (polyScanPureCode fi b s0)
  | .case x alts d, s0 =>
    let isListCase := alts.any fun (.mk ck _) =>
      match polySrcCid? ck with | some c => some c == fi.nilCid? || some c == fi.consCid? | none => false
    let insp := s0.hdInspected || s0.hdVars.contains x
    let lv := if isListCase then s0.listVars.insert x else s0.listVars
    polyScanPureOpt fi d
      (polyScanPureAlts fi alts
        { s0 with casedList := s0.casedList || isListCase, hdInspected := insp, listVars := lv })
  | .ret (.var v), s0 =>
    { s0 with retList := s0.retList || s0.listVars.contains v, retOptHd := s0.retOptHd || s0.optVars.contains v }
  | .tcall g _, s0 => { s0 with callees := g :: s0.callees }
  | _, s0 => s0

private def polyScanPureAlts (fi : PolyCtorFamInfo) : List Alt → PolyPureScan → PolyPureScan
  | [], s => s
  | .mk ck b :: rest, s =>
    let ok := s.onlyBasic && fi.isBasic ck
    polyScanPureAlts fi rest (polyScanPureCode fi b { s with onlyBasic := ok })

private def polyScanPureOpt (fi : PolyCtorFamInfo) : Option Code → PolyPureScan → PolyPureScan
  | none, s => s
  | some c, s => polyScanPureCode fi c s

end

private structure PolyCandSummary where
  listParamIdxs : List Nat
  retIsSameList : Bool
  retIsOptElem : Bool

private def polyDetectSmallListHelpers (P : Program) (fi : PolyCtorFamInfo) :
    Std.HashSet FunId × Std.HashMap FunId PolyCandSummary := Id.run do
  let mut baseCands : Std.HashSet FunId := {}
  let mut allScans : Std.HashMap FunId PolyPureScan := {}
  for (f, fd) in P.funList do
    if fd.vars ≤ 24 then
      let sc := polyScanPureCode fi fd.body {}
      allScans := allScans.insert f sc
      let hasListParam := fd.params.any fun (p, _) => sc.listVars.contains p
      if sc.casedList && sc.onlyBasic && !sc.hdInspected && hasListParam then
        baseCands := baseCands.insert f
  let mut cands := baseCands
  for _ in [0:8] do
    let mut changed := false
    for (f, fd) in P.funList do
      if !cands.contains f && fd.vars ≤ 12 then
        if let some sc := allScans[f]? then
          let cs := sc.callees.eraseDups.filter (· != f)
          if sc.onlyBasic && !sc.hdInspected && !cs.isEmpty && cs.all (fun g => cands.contains g) then
            cands := cands.insert f
            changed := true
    if !changed then break
  for _ in [0:16] do
    let mut changed := false
    let mut next : Std.HashSet FunId := {}
    for f in cands.toList do
      if let some sc := allScans[f]? then
        if sc.callees.all (fun g => cands.contains g) then
          next := next.insert f
        else
          changed := true
    cands := next
    if !changed then break
  let mut summaries : Std.HashMap FunId PolyCandSummary := {}
  for f in cands.toList do
    if let (some fd, some sc) := (P.fun? f, allScans[f]?) then
      let idxs := fd.params.zipIdx.filterMap fun ((p, _), idx) =>
        if sc.listVars.contains p then some idx else none
      summaries := summaries.insert f {
        listParamIdxs := if idxs.isEmpty then [0] else idxs
        retIsSameList := sc.retList
        retIsOptElem := sc.retOptHd
      }
  for _ in [0:4] do
    for f in cands.toList do
      if let (some sc, some cur) := (allScans[f]?, summaries[f]?) then
        let mut rSame := cur.retIsSameList
        let mut rOpt := cur.retIsOptElem
        for h in sc.callees do
          if h != f then
            if let some hs := summaries[h]? then
              rSame := rSame || hs.retIsSameList
              rOpt := rOpt || hs.retIsOptElem
        summaries := summaries.insert f { cur with retIsSameList := rSame, retIsOptElem := rOpt }
  return (cands, summaries)

private structure PolyTagState where
  /-- Flat O(1) slot base per `f < funBase.size` (`funBase[f] = startSlot`, `funLim[f] = vars`). -/
  funBase : Array Nat := #[]
  funLim : Array Nat := #[]
  rSlotArr : Array Nat := #[]
  extraVSlot : Std.HashMap (FunId × Var) Nat := {}
  extraRSlot : Std.HashMap FunId Nat := {}
  fieldSlot : Std.HashMap (Nat × Nat) Nat := {}
  uf : PolyTagUF := {}

private def PolyTagState.getV (st : PolyTagState) (f : FunId) (v : Var) : Nat × PolyTagState :=
  if h : f < st.funBase.size then
    let lim := st.funLim.getD f 0
    if v < lim then (st.funBase[f] + v, st)
    else
      match st.extraVSlot[(f, v)]? with
      | some s => (s, st)
      | none =>
        let (s, uf') := st.uf.add
        (s, { st with extraVSlot := st.extraVSlot.insert (f, v) s, uf := uf' })
  else
    match st.extraVSlot[(f, v)]? with
    | some s => (s, st)
    | none =>
      let (s, uf') := st.uf.add
      (s, { st with extraVSlot := st.extraVSlot.insert (f, v) s, uf := uf' })

private def PolyTagState.getVRo (st : PolyTagState) (f : FunId) (v : Var) : Option Nat :=
  if h : f < st.funBase.size then
    if v < st.funLim.getD f 0 then some (st.funBase[f] + v)
    else st.extraVSlot[(f, v)]?
  else st.extraVSlot[(f, v)]?

private def PolyTagState.getR? (st : PolyTagState) (f : FunId) : Option Nat :=
  if h : f < st.rSlotArr.size then
    let s := st.rSlotArr[f]
    if s == 0 then st.extraRSlot[f]? else some (s - 1)
  else st.extraRSlot[f]?

private def PolyTagState.getField (st : PolyTagState) (cid fi : Nat) : Nat × PolyTagState :=
  match st.fieldSlot[(cid, fi)]? with
  | some s => (s, st)
  | none =>
    let (s, uf') := st.uf.add
    (s, { st with fieldSlot := st.fieldSlot.insert (cid, fi) s, uf := uf' })

mutual

private def polyAddTagCode (P : Program) (fi : PolyCtorFamInfo) (cands : Std.HashSet FunId)
    (summaries : Std.HashMap FunId PolyCandSummary)
    (qParams : Std.HashSet (FunId × Nat))
    (f : FunId) (jps : Std.HashMap JoinId (List Var)) : Code → PolyTagState → PolyTagState
  | .bind x r k, st0 =>
    let (sx, st1) := st0.getV f x
    let st2 := match r with
      | .arg (.var y) =>
        let (sy, st') := st1.getV f y
        { st' with uf := (st'.uf.union sx sy).2 }
      | .arg (.lit _) => { st1 with uf := st1.uf.markNat sx }
      | .arg .erased => st1
      | .ctor ci as =>
        match polySrcCid? ci.key with
        | none => st1
        | some cid =>
          if some cid == fi.natZeroCid? || some cid == fi.natSuccCid? then
            { st1 with uf := st1.uf.markNat sx }
          else if some cid == fi.nilCid? then { st1 with uf := st1.uf.markList sx }
          else if some cid == fi.consCid? then
            let u1 := st1.uf.markList sx
            match as with
            | [hd, tl] =>
              let (c0, u2) := u1.getChild0 sx
              let stA : PolyTagState := match hd with
                | .var v =>
                  let (sv, st') := PolyTagState.getV { st1 with uf := u2 } f v
                  { st' with uf := (st'.uf.union c0 sv).2 }
                | .lit _ => { st1 with uf := u2.markNat c0 }
                | .erased => { st1 with uf := u2 }
              match tl with
              | .var v =>
                let (sv, st') := stA.getV f v
                { st' with uf := (st'.uf.union sx sv).2 }
              | _ => stA
            | _ => { st1 with uf := u1 }
          else if fi.optNones.contains cid then
            { st1 with uf := st1.uf.markOpt sx }
          else if fi.optSomes.contains cid then
            let u1 := st1.uf.markOpt sx
            match as with
            | [a0] =>
              let (c0, u2) := u1.getChild0 sx
              match a0 with
              | .var v =>
                let (sv, st') := PolyTagState.getV { st1 with uf := u2 } f v
                { st' with uf := (st'.uf.union c0 sv).2 }
              | .lit _ => { st1 with uf := u2.markNat c0 }
              | .erased => { st1 with uf := u2 }
            | _ => { st1 with uf := u1 }
          else if fi.prodCtors.contains cid then
            let u1 := st1.uf.markProd sx
            match as with
            | [a0, a1] =>
              let (c0, u2) := u1.getChild0 sx
              let (c1, u3) := u2.getChild1 sx
              let stA : PolyTagState := match a0 with
                | .var v =>
                  let (sv, st') := PolyTagState.getV { st1 with uf := u3 } f v
                  { st' with uf := (st'.uf.union c0 sv).2 }
                | .lit _ => { st1 with uf := u3.markNat c0 }
                | .erased => { st1 with uf := u3 }
              match a1 with
              | .var v =>
                let (sv, st') := stA.getV f v
                { st' with uf := (st'.uf.union c1 sv).2 }
              | .lit _ => { stA with uf := stA.uf.markNat c1 }
              | .erased => stA
            | _ => { st1 with uf := u1 }
          else
            let stT : PolyTagState := { st1 with uf := st1.uf.markTag sx (fi.famMap.getD cid cid) }
            if fi.isSafeFieldCtor cid as.length then
              as.zipIdx.foldl (init := stT) fun s (a, idx) =>
                let (sf, s1) := s.getField cid idx
                match a with
                | .var v => let (sv, s2) := s1.getV f v; { s2 with uf := (s2.uf.union sf sv).2 }
                | .lit _ => { s1 with uf := s1.uf.markNat sf }
                | .erased => s1
            else stT
      | .proj y ck i =>
        let (sy, st') := st1.getV f y
        match polySrcCid? ck with
        | none => st'
        | some cid =>
          if some cid == fi.natSuccCid? then
            { st' with uf := (st'.uf.markNat sy).markNat sx }
          else if some cid == fi.consCid? then
            let u1 := st'.uf.markList sy
            if i == 0 then
              let (c0, u2) := u1.getChild0 sy
              { st' with uf := (u2.union c0 sx).2 }
            else if i == 1 then { st' with uf := (u1.union sy sx).2 }
            else { st' with uf := u1 }
          else if fi.optSomes.contains cid && i == 0 then
            let u1 := st'.uf.markOpt sy
            let (c0, u2) := u1.getChild0 sy
            { st' with uf := (u2.union c0 sx).2 }
          else if fi.prodCtors.contains cid && (i == 0 || i == 1) then
            let u1 := st'.uf.markProd sy
            let (ci, u2) := if i == 0 then u1.getChild0 sy else u1.getChild1 sy
            { st' with uf := (u2.union ci sx).2 }
          else
            let stT : PolyTagState := { st' with uf := st'.uf.markTag sy (fi.famMap.getD cid cid) }
            match stT.fieldSlot[(cid, i)]? with
            | some sf => { stT with uf := (stT.uf.union sf sx).2 }
            | none => stT
      | .prim (.arr aop) as =>
        match aop, as with
        | .empty, _ => { st1 with uf := st1.uf.markArr sx }
        | .replicate, [_, a] =>
          let u1 := st1.uf.markArr sx
          let (c0, u2) := u1.getChild0 sx
          match a with
          | .var v =>
            let (sv, st') := PolyTagState.getV { st1 with uf := u2 } f v
            { st' with uf := (st'.uf.union c0 sv).2 }
          | .lit _ => { st1 with uf := u2.markNat c0 }
          | .erased => { st1 with uf := u2 }
        | .get, [.var a, _] =>
          let (sa, st') := st1.getV f a
          let u1 := st'.uf.markArr sa
          let (c0, u2) := u1.getChild0 sa
          { st' with uf := (u2.union c0 sx).2 }
        | .set, [.var a, _, val] | .push, [.var a, val] =>
          let (sa, st') := st1.getV f a
          let u1 := ((st'.uf.markArr sa).union sx sa).2
          let (c0, u2) := u1.getChild0 sa
          match val with
          | .var v =>
            let (sv, st'') := PolyTagState.getV { st' with uf := u2 } f v
            { st'' with uf := (st''.uf.union c0 sv).2 }
          | .lit _ => { st' with uf := u2.markNat c0 }
          | .erased => { st' with uf := u2 }
        | .ofList, [.var l] =>
          let (sl, st') := st1.getV f l
          let u1 := (st'.uf.markArr sx).markList sl
          let (ca, u2) := u1.getChild0 sx
          let (cl, u3) := u2.getChild0 sl
          { st' with uf := (u3.union ca cl).2 }
        | .toList, [.var a] =>
          let (sa, st') := st1.getV f a
          let u1 := (st'.uf.markList sx).markArr sa
          let (cl, u2) := u1.getChild0 sx
          let (ca, u3) := u2.getChild0 sa
          { st' with uf := (u3.union cl ca).2 }
        | .toLimbs, _ =>
          let u1 := st1.uf.markArr sx
          let (c0, u2) := u1.getChild0 sx
          { st1 with uf := u2.markNat c0 }
        | .size, _ | .ofLimbs, _ => { st1 with uf := st1.uf.markNat sx }
        | _, _ => st1
      | .prim _ _ => { st1 with uf := st1.uf.markNat sx }
      | .call g as =>
        if cands.contains g then
          match summaries[g]? with
          | none => st1
          | some cs =>
            let (lslots, stA) := cs.listParamIdxs.foldl (init := (([] : List Nat), st1)) fun (ls, s) idx =>
              match (as[idx]? : Option Arg) with
              | some (Arg.var v) => let (sv, s') := s.getV f v; (sv :: ls, s')
              | _ => (ls, s)
            match lslots with
            | [] => stA
            | l0 :: lrest =>
              let u1 := lrest.foldl (init := stA.uf.markList l0) fun um l => (um.union l0 l).2
              let u2 := if cs.retIsSameList then (u1.union l0 sx).2
                else if cs.retIsOptElem then
                  let u1a := u1.markOpt sx
                  let (ce, u1b) := u1a.getChild0 l0
                  let (co, u1c) := u1b.getChild0 sx
                  (u1c.union ce co).2
                else u1
              { stA with uf := u2 }
        else
          match P.fun? g with
          | none => st1
          | some gfd =>
            let stA := ((gfd.params.zip as).zipIdx).foldl (init := st1) fun s (((p, _), a), idx) =>
              if qParams.contains (g, idx) then s
              else
                let (sp, s1) := s.getV g p
                match a with
                | .var v => let (sv, s2) := s1.getV f v; { s2 with uf := (s2.uf.union sp sv).2 }
                | .lit _ => { s1 with uf := s1.uf.markNat sp }
                | .erased => s1
            match stA.getR? g with
            | some rg => { stA with uf := (stA.uf.union sx rg).2 }
            | none => stA
    polyAddTagCode P fi cands summaries qParams f jps k st2
  | .jp j ps _ b k, st0 =>
    let jps' := jps.insert j ps
    polyAddTagCode P fi cands summaries qParams f jps' k
      (polyAddTagCode P fi cands summaries qParams f jps' b st0)
  | .jmp j as, st0 =>
    match jps[j]? with
    | none => st0
    | some ps =>
      (ps.zip as).foldl (init := st0) fun s (p, a) =>
        let (sp, s1) := s.getV f p
        match a with
        | .var v => let (sv, s2) := s1.getV f v; { s2 with uf := (s2.uf.union sp sv).2 }
        | .lit _ => { s1 with uf := s1.uf.markNat sp }
        | .erased => s1
  | .case x alts d, st0 =>
    let (sx, st1) := st0.getV f x
    let u1 := alts.foldl (init := st1.uf) fun um (.mk ck _) =>
      match polySrcCid? ck with
      | none => um
      | some cid =>
        if some cid == fi.natZeroCid? || some cid == fi.natSuccCid? then um.markNat sx
        else if some cid == fi.nilCid? || some cid == fi.consCid? then um.markList sx
        else if fi.optNones.contains cid || fi.optSomes.contains cid then um.markOpt sx
        else if fi.prodCtors.contains cid then um.markProd sx
        else um.markTag sx (fi.famMap.getD cid cid)
    polyAddTagOpt P fi cands summaries qParams f jps d
      (polyAddTagAlts P fi cands summaries qParams f jps alts { st1 with uf := u1 })
  | .ret a, st0 =>
    match st0.getR? f with
    | none => st0
    | some rf =>
      match a with
      | .var v => let (sv, st1) := st0.getV f v; { st1 with uf := (st1.uf.union rf sv).2 }
      | .lit _ => { st0 with uf := st0.uf.markNat rf }
      | .erased => st0
  | .tcall g as, st0 =>
    if cands.contains g then
      match summaries[g]? with
      | none => st0
      | some cs =>
        let (lslots, stA) := cs.listParamIdxs.foldl (init := (([] : List Nat), st0)) fun (ls, s) idx =>
          match (as[idx]? : Option Arg) with
          | some (Arg.var v) => let (sv, s') := s.getV f v; (sv :: ls, s')
          | _ => (ls, s)
        match lslots, stA.getR? f with
        | l0 :: lrest, some rf =>
          let u1 := lrest.foldl (init := stA.uf.markList l0) fun um l => (um.union l0 l).2
          let u2 := if cs.retIsSameList then (u1.union l0 rf).2
            else if cs.retIsOptElem then
              let u1a := u1.markOpt rf
              let (ce, u1b) := u1a.getChild0 l0
              let (co, u1c) := u1b.getChild0 rf
              (u1c.union ce co).2
            else u1
          { stA with uf := u2 }
        | _, _ => stA
    else
      match P.fun? g with
      | none => st0
      | some gfd =>
        let stA := ((gfd.params.zip as).zipIdx).foldl (init := st0) fun s (((p, _), a), idx) =>
          if qParams.contains (g, idx) then s
          else
            let (sp, s1) := s.getV g p
            match a with
            | .var v => let (sv, s2) := s1.getV f v; { s2 with uf := (s2.uf.union sp sv).2 }
            | .lit _ => { s1 with uf := s1.uf.markNat sp }
            | .erased => s1
        match stA.getR? f, stA.getR? g with
        | some rf, some rg => { stA with uf := (stA.uf.union rf rg).2 }
        | _, _ => stA
  | .trap, st0 => st0

private def polyAddTagAlts (P : Program) (fi : PolyCtorFamInfo) (cands : Std.HashSet FunId)
    (summaries : Std.HashMap FunId PolyCandSummary)
    (qParams : Std.HashSet (FunId × Nat))
    (f : FunId) (jps : Std.HashMap JoinId (List Var)) : List Alt → PolyTagState → PolyTagState
  | [], st => st
  | .mk _ b :: rest, st =>
    polyAddTagAlts P fi cands summaries qParams f jps rest
      (polyAddTagCode P fi cands summaries qParams f jps b st)

private def polyAddTagOpt (P : Program) (fi : PolyCtorFamInfo) (cands : Std.HashSet FunId)
    (summaries : Std.HashMap FunId PolyCandSummary)
    (qParams : Std.HashSet (FunId × Nat))
    (f : FunId) (jps : Std.HashMap JoinId (List Var)) : Option Code → PolyTagState → PolyTagState
  | none, st => st
  | some c, st => polyAddTagCode P fi cands summaries qParams f jps c st

end

private def polyCallListSig (st : PolyTagState) (summaries : Std.HashMap FunId PolyCandSummary)
    (f g : FunId) (as : List Arg) : String :=
  let idxs := match summaries[g]? with | some cs => cs.listParamIdxs | none => [0]
  let parts := idxs.filterMap fun i =>
    match (as[i]? : Option Arg) with
    | some (Arg.var v) =>
      match st.getVRo f v with
      | some s =>
        let r := st.uf.render 3 s
        if r == "?" || r == "L(?)" || r == "L(!)" || r == "!" || r == "L(L(L(*)))" then none
        else some r
      | none => none
    | _ => none
  match parts with
  | s0 :: _ => s0
  | [] =>
    match (as[idxs.headD 0]? : Option Arg) with
    | some (Arg.var v) =>
      match st.getVRo f v with
      | some s => s!"u{st.uf.findRo s}"
      | none => s!"f{f}v{v}"
    | _ => s!"f{f}"

private def polyConcreteValTag? (st : PolyTagState) (f : FunId) (a : Arg) : Option String :=
  match a with
  | .lit _ => some "N"
  | .erased => none
  | .var v =>
    match st.getVRo f v with
    | none => none
    | some s =>
      let r := st.uf.render 2 s
      if r == "?" || r == "!" || r == "L(?)" || r == "L(!)" || r == "O(?)" || r == "O(!)" ||
         r == "A(?)" || r == "A(!)" || r == "P(?,?)" then none
      else some r

mutual

private def polyCountListCallsCode (st : PolyTagState) (cands : Std.HashSet FunId)
    (summaries : Std.HashMap FunId PolyCandSummary) (f : FunId) :
    Code → Std.HashMap (FunId × String) Nat → Std.HashMap (FunId × String) Nat
  | .bind _ (.call g as) k, m =>
    let m1 := if cands.contains g then
      let sig := polyCallListSig st summaries f g as
      m.insert (g, sig) (m.getD (g, sig) 0 + 1)
    else m
    polyCountListCallsCode st cands summaries f k m1
  | .bind _ _ k, m => polyCountListCallsCode st cands summaries f k m
  | .jp _ _ _ b k, m =>
    polyCountListCallsCode st cands summaries f k (polyCountListCallsCode st cands summaries f b m)
  | .case _ alts d, m =>
    polyCountListCallsOpt st cands summaries f d (polyCountListCallsAlts st cands summaries f alts m)
  | .tcall g as, m =>
    if cands.contains g then
      let sig := polyCallListSig st summaries f g as
      m.insert (g, sig) (m.getD (g, sig) 0 + 1)
    else m
  | _, m => m

private def polyCountListCallsAlts (st : PolyTagState) (cands : Std.HashSet FunId)
    (summaries : Std.HashMap FunId PolyCandSummary) (f : FunId) :
    List Alt → Std.HashMap (FunId × String) Nat → Std.HashMap (FunId × String) Nat
  | [], m => m
  | .mk _ b :: rest, m =>
    polyCountListCallsAlts st cands summaries f rest (polyCountListCallsCode st cands summaries f b m)

private def polyCountListCallsOpt (st : PolyTagState) (cands : Std.HashSet FunId)
    (summaries : Std.HashMap FunId PolyCandSummary) (f : FunId) :
    Option Code → Std.HashMap (FunId × String) Nat → Std.HashMap (FunId × String) Nat
  | none, m => m
  | some c, m => polyCountListCallsCode st cands summaries f c m

end

mutual

private def polyCollectCalleesCode : Code → List (FunId × List Arg) → List (FunId × List Arg)
  | .bind _ (.call g as) k, acc => polyCollectCalleesCode k ((g, as) :: acc)
  | .bind _ _ k, acc => polyCollectCalleesCode k acc
  | .jp _ _ _ b k, acc => polyCollectCalleesCode k (polyCollectCalleesCode b acc)
  | .case _ alts d, acc => polyCollectCalleesOpt d (polyCollectCalleesAlts alts acc)
  | .tcall g as, acc => (g, as) :: acc
  | _, acc => acc

private def polyCollectCalleesAlts : List Alt → List (FunId × List Arg) → List (FunId × List Arg)
  | [], acc => acc
  | .mk _ b :: rest, acc => polyCollectCalleesAlts rest (polyCollectCalleesCode b acc)

private def polyCollectCalleesOpt : Option Code → List (FunId × List Arg) → List (FunId × List Arg)
  | none, acc => acc
  | some c, acc => polyCollectCalleesCode c acc

end

private structure PolyOpaqueScan where
  usedDirect : Std.HashSet Var := {}
  storedInCtor : Std.HashSet Var := {}
  copyPairs : List (Var × Var) := []
  constructedFams : Std.HashSet Nat := {}
  casedFams : Std.HashSet Nat := {}
  returnsOpt : Bool := false

mutual

private def polyScanOpaqueCode (fi : PolyCtorFamInfo) : Code → PolyOpaqueScan → PolyOpaqueScan
  | .bind x r k, s0 =>
    let s1 := match r with
      | .arg (.var y) => { s0 with copyPairs := (x, y) :: s0.copyPairs }
      | .ctor ci as =>
        let sc1 := as.foldl (init := s0.storedInCtor) fun u a =>
          match a with | .var v => u.insert v | _ => u
        match polySrcCid? ci.key with
        | some cid =>
          let cf :=
            if some cid == fi.nilCid? || some cid == fi.consCid? ||
               some cid == fi.natZeroCid? || some cid == fi.natSuccCid? ||
               some cid == fi.boolFalseCid? || some cid == fi.boolTrueCid? ||
               fi.optNones.contains cid || fi.optSomes.contains cid ||
               fi.prodCtors.contains cid then s0.constructedFams
            else s0.constructedFams.insert (fi.famMap.getD cid cid)
          let ro := s0.returnsOpt || fi.optSomes.contains cid
          { s0 with storedInCtor := sc1, constructedFams := cf, returnsOpt := ro }
        | none => { s0 with storedInCtor := sc1 }
      | .proj y _ _ => { s0 with usedDirect := s0.usedDirect.insert y }
      | .prim _ as =>
        let ud := as.foldl (init := s0.usedDirect) fun u a =>
          match a with | .var v => u.insert v | _ => u
        { s0 with usedDirect := ud }
      | _ => s0
    polyScanOpaqueCode fi k s1
  | .jp _ _ _ b k, s0 => polyScanOpaqueCode fi k (polyScanOpaqueCode fi b s0)
  | .case x alts d, s0 =>
    let cf := alts.foldl (init := s0.casedFams) fun acc (.mk ck _) =>
      match polySrcCid? ck with
      | some cid =>
        if some cid == fi.nilCid? || some cid == fi.consCid? ||
           some cid == fi.natZeroCid? || some cid == fi.natSuccCid? ||
           some cid == fi.boolFalseCid? || some cid == fi.boolTrueCid? ||
           fi.optNones.contains cid || fi.optSomes.contains cid ||
           fi.prodCtors.contains cid then acc
        else acc.insert (fi.famMap.getD cid cid)
      | none => acc
    polyScanOpaqueOpt fi d
      (polyScanOpaqueAlts fi alts { s0 with usedDirect := s0.usedDirect.insert x, casedFams := cf })
  | _, s0 => s0

private def polyScanOpaqueAlts (fi : PolyCtorFamInfo) : List Alt → PolyOpaqueScan → PolyOpaqueScan
  | [], s => s
  | .mk _ b :: rest, s => polyScanOpaqueAlts fi rest (polyScanOpaqueCode fi b s)

private def polyScanOpaqueOpt (fi : PolyCtorFamInfo) : Option Code → PolyOpaqueScan → PolyOpaqueScan
  | none, s => s
  | some c, s => polyScanOpaqueCode fi c s

end

/-- Returns `(allOpaqueParamIdxs, storedInCtorOpaqueParamIdxs)` for `fd`. -/
private def polyOpaqueParamInfo (fd : Fun) (sc : PolyOpaqueScan) : List Nat × List Nat := Id.run do
  let mut allOp : List Nat := []
  let mut storedOp : List Nat := []
  for ((p, _), i) in fd.params.zipIdx do
    let mut reach : Std.HashSet Var := ({} : Std.HashSet Var).insert p
    for _ in [0:4] do
      let mut ch := false
      for (dst, src) in sc.copyPairs do
        if reach.contains src && !reach.contains dst then
          reach := reach.insert dst; ch := true
      if !ch then break
    let mut ok := true
    let mut stored := false
    for v in reach.toList do
      if sc.usedDirect.contains v then ok := false
      if sc.storedInCtor.contains v then stored := true
    if ok then
      allOp := i :: allOp
      if stored then storedOp := i :: storedOp
  return (allOp.reverse, storedOp.reverse)

-- Build a DFS call-site redirect `NatMap FunId` in the exact traversal order of `rewriteCallsCode`.
mutual

private def polyBuildRedirectCode (choose : FunId → List Arg → Option FunId)
    (idx : Nat) (acc : NatMap FunId) : Code → NatMap FunId × Nat
  | .bind _ (.call g as) k =>
    let acc1 := match choose g as with
      | some g' => if g' == g then acc else acc.insert idx g'
      | none => acc
    polyBuildRedirectCode choose (idx + 1) acc1 k
  | .bind _ _ k => polyBuildRedirectCode choose idx acc k
  | .jp _ _ _ b k =>
    let (acc1, idx1) := polyBuildRedirectCode choose idx acc b
    polyBuildRedirectCode choose idx1 acc1 k
  | .case _ alts d =>
    let (acc1, idx1) := polyBuildRedirectAlts choose idx acc alts
    polyBuildRedirectOpt choose idx1 acc1 d
  | .tcall g as =>
    let acc1 := match choose g as with
      | some g' => if g' == g then acc else acc.insert idx g'
      | none => acc
    (acc1, idx + 1)
  | .jmp _ _ | .ret _ | .trap => (acc, idx)

private def polyBuildRedirectAlts (choose : FunId → List Arg → Option FunId)
    (idx : Nat) (acc : NatMap FunId) : List Alt → NatMap FunId × Nat
  | [] => (acc, idx)
  | .mk _ b :: rest =>
    let (acc1, idx1) := polyBuildRedirectCode choose idx acc b
    polyBuildRedirectAlts choose idx1 acc1 rest

private def polyBuildRedirectOpt (choose : FunId → List Arg → Option FunId)
    (idx : Nat) (acc : NatMap FunId) : Option Code → NatMap FunId × Nat
  | none => (acc, idx)
  | some c => polyBuildRedirectCode choose idx acc c

end

end CompactPolyPlanner

/-- Untrusted compact poly-specialization planner (ZERO TCB: every clone and call-site redirect
is validated by `applyClonePlan`).
1. **Phase A (Small Pure Parametric `List` Helpers, `vars ≤ 24`):** detects closed call-graph
   parametric container helpers (`List.append`, `List.reverse`, `List.reverseAux`, `List.length`,
   `List.drop`, `List.take`, `List.get?Internal`, etc.) and groups call sites by pre-split
   `PolyTagUF` element-type signatures (keeping the majority group on the original `FunId`).
2. **Phase B (Medium Opaque-Value Container Families, `vars ≤ 260`):** detects polymorphic
   container builders whose opaque value parameter receives 2–4 distinct concrete tags across
   callers (e.g., `KeyTrie`/`RoleTrie`/`AddrTrie` for `ConstantInfo` vs `PUnit`) and clones the
   container insert/lookup family once per minority value tag.
Enforces a strict total budget (`maxNewFuns := 120`) and returns `{}` by `rfl` when `F.size ≤ 1`. -/
def planCompactPolyClones (F : Program) : ClonePlan :=
  if F.size ≤ 1 then {}
  else Id.run do
    let maxNewFuns : Nat := 120
    let base := cloneBase F
    let fi := polyBuildCtorFamInfo F
    let (candsA, summariesA) := polyDetectSmallListHelpers F fi
    -- Pre-scan opaque stored-in-ctor parameters (plus wrappers forwarding them) to quarantine in PolyTagUF.
    let mut opScans : Std.HashMap FunId PolyOpaqueScan := {}
    let mut allOpaqueParams : Std.HashMap FunId (List Nat) := {}
    let mut storedParams : Std.HashSet (FunId × Nat) := {}
    let mut allCalls : Std.HashMap FunId (List (FunId × List Arg)) := {}
    for (f, fd) in F.funList do
      let cs := polyCollectCalleesCode fd.body []
      allCalls := allCalls.insert f cs
      if !candsA.contains f && fd.vars ≤ 300 then
        let sc := polyScanOpaqueCode fi fd.body {}
        opScans := opScans.insert f sc
        let (allOp, stOp) := polyOpaqueParamInfo fd sc
        if !allOp.isEmpty then
          allOpaqueParams := allOpaqueParams.insert f allOp
        for i in stOp do
          storedParams := storedParams.insert (f, i)
    -- Propagate stored-in-ctor property backward through opaque forwarding params (e.g. RoleTrie.insertKeyNode -> insertKeyNodeGo).
    for _ in [0:4] do
      let mut ch := false
      for (f, fd) in F.funList do
        if let some ops := allOpaqueParams[f]? then
          if let some cs := allCalls[f]? then
            for i in ops do
              if !storedParams.contains (f, i) then
                if let some (p, _) := fd.params[i]? then
                  let forwards := cs.any fun (g, as) =>
                    g != f && (as.zipIdx.any fun (a, j) =>
                      match a with
                      | .var v => v == p && storedParams.contains (g, j)
                      | _ => false)
                  if forwards then
                    storedParams := storedParams.insert (f, i); ch := true
      if !ch then break
    let mut opaqueParams : Std.HashMap FunId (List Nat) := {}
    let mut qParams : Std.HashSet (FunId × Nat) := {}
    for (f, ops) in allOpaqueParams.toList do
      let stOps := ops.filter fun i => storedParams.contains (f, i)
      if !stOps.isEmpty then
        opaqueParams := opaqueParams.insert f stOps
        for i in stOps do
          qParams := qParams.insert (f, i)
    -- Build flat O(1) PolyTagState over all functions in F.
    let mut uf : PolyTagUF := {}
    let mut funBase : Array Nat := Array.replicate F.size 0
    let mut funLim : Array Nat := Array.replicate F.size 0
    let mut rSlotArr : Array Nat := Array.replicate F.size 0
    let mut extraRSlot : Std.HashMap FunId Nat := {}
    for (f, fd) in F.funList do
      let (rs, u1) := uf.add
      let (vs, u2) := u1.addMany fd.vars
      uf := u2
      if f < F.size then
        funBase := funBase.set! f vs
        funLim := funLim.set! f fd.vars
        rSlotArr := rSlotArr.set! f (rs + 1)
      else
        extraRSlot := extraRSlot.insert f rs
    let mut st : PolyTagState := { funBase, funLim, rSlotArr, extraRSlot, uf }
    -- Two passes over non-Phase-A functions so non-container ctor fieldSlots propagate to projections.
    for _ in [0:2] do
      for (f, fd) in F.funList do
        if !candsA.contains f then
          st := polyAddTagCode F fi candsA summariesA qParams f {} fd.body st
    -- Phase A: group call sites to pure parametric small List helpers by element-type signature.
    let mut sigCountsA : Std.HashMap (FunId × String) Nat := {}
    for (f, fd) in F.funList do
      if !candsA.contains f then
        sigCountsA := polyCountListCallsCode st candsA summariesA f fd.body sigCountsA
    let mut groupsA : Std.HashMap FunId (List (String × Nat)) := {}
    for ((g, sig), cnt) in sigCountsA.toList do
      groupsA := groupsA.insert g ((sig, cnt) :: groupsA.getD g [])
    -- Propagate wrapper → worker signatures (e.g. List.reverse → List.reverseAux, List.length → loop).
    for _ in [0:4] do
      for (g, sigs) in groupsA.toList do
        if let some gfd := F.fun? g then
          let callees := (polyCollectCalleesCode gfd.body []).map (·.1) |>.eraseDups
            |>.filter fun h => h != g && candsA.contains h
          for h in callees do
            let mut hsigs := groupsA.getD h []
            for (sig, _) in sigs do
              if !hsigs.any (·.1 == sig) then
                hsigs := (sig, 1) :: hsigs
            groupsA := groupsA.insert h hsigs
    let mut budget := maxNewFuns
    let mut nextIdx : Nat := 0
    let mut sigToFidA : Std.HashMap (FunId × String) FunId := {}
    let mut origSigA : Std.HashMap FunId String := {}
    -- (cloneIdx, origId, isPhaseA, sigOrTag)
    let mut cloneMetaA : Array (FunId × FunId × String) := #[]
    let candOrderA := groupsA.toList.toArray.qsort fun a b => a.1 < b.1
    for (g, sigs) in candOrderA.toList do
      let sorted := sigs.toArray.qsort fun a b =>
        if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
      for ((sig, _), idx) in sorted.toList.zipIdx do
        if idx == 0 then
          sigToFidA := sigToFidA.insert (g, sig) g
          origSigA := origSigA.insert g sig
        else if budget > 0 then
          let newId := base + nextIdx
          sigToFidA := sigToFidA.insert (g, sig) newId
          cloneMetaA := cloneMetaA.push (newId, g, sig)
          nextIdx := nextIdx + 1
          budget := budget - 1
        else
          sigToFidA := sigToFidA.insert (g, sig) g
    -- Phase B: detect medium opaque-value polymorphic container helpers (2..4 distinct concrete tags).
    -- Collect per-(g, paramIdx) concrete value tags from non-self callers.
    let mut paramTagCallers : Std.HashMap (FunId × Nat) (Std.HashMap String (Nat × Std.HashSet FunId)) := {}
    for (f, _) in F.funList do
      if let some cs := allCalls[f]? then
        for (g, as) in cs do
          if g != f then
            if let some ops := opaqueParams[g]? then
              for i in ops do
                if let some a := (as[i]? : Option Arg) then
                  if let some tg := polyConcreteValTag? st f a then
                    let m := paramTagCallers.getD (g, i) {}
                    let (cnt, fset) := m.getD tg (0, {})
                    paramTagCallers := paramTagCallers.insert (g, i) (m.insert tg (cnt + 1, fset.insert f))
    -- Find Phase B seeds: `g ∉ candsA`, `vars ≤ 260`, opaque param with 2..4 distinct concrete tags.
    let mut seedParam : Std.HashMap FunId Nat := {}
    let mut tagCountsGlobal : Std.HashMap String Nat := {}
    let mut minTagCallers : Std.HashMap String (Std.HashSet FunId) := {}
    let mut seedTags : Std.HashMap FunId (List (String × Nat × Std.HashSet FunId)) := {}
    for (g, fd) in F.funList do
      if !candsA.contains g && fd.vars ≤ 260 then
        if let some ops := opaqueParams[g]? then
          for i in ops do
            if !seedParam.contains g then
              let m := paramTagCallers.getD (g, i) {}
              if m.size ≥ 2 && m.size ≤ 4 then
                seedParam := seedParam.insert g i
                let items := m.toList.toArray.qsort fun a b =>
                  if a.2.1 != b.2.1 then a.2.1 > b.2.1 else a.1 < b.1
                seedTags := seedTags.insert g (items.toList.map fun (t, c, fs) => (t, c, fs))
                for (t, c, _) in items.toList do
                  tagCountsGlobal := tagCountsGlobal.insert t (tagCountsGlobal.getD t 0 + c)
    -- Determine global majority vs minority value tags across Phase B seeds so the whole family agrees.
    let globalSorted := tagCountsGlobal.toList.toArray.qsort fun a b =>
      if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
    let majTag? := globalSorted[0]?.map (·.1)
    let mut minTags : Std.HashSet String := {}
    let mut seedMinCallers : Std.HashMap String (Std.HashSet FunId) := {}
    let mut seedFunsForTag : Std.HashMap String (Std.HashSet FunId) := {}
    for (g, items) in seedTags.toList do
      for (t, _, fs) in items do
        if some t != majTag? then
          minTags := minTags.insert t
          let curFs := seedMinCallers.getD t {}
          let nextFs := fs.fold (init := curFs) fun acc fid => acc.insert fid
          seedMinCallers := seedMinCallers.insert t nextFs
          seedFunsForTag := seedFunsForTag.insert t ((seedFunsForTag.getD t {}).insert g)
    let _ := minTagCallers
    -- Build caller sets per callee (for lookup sibling detection).
    let mut callersOf : Std.HashMap FunId (Std.HashSet FunId) := {}
    for (f, cs) in allCalls.toList do
      for (g, _) in cs do
        if g != f then
          callersOf := callersOf.insert g ((callersOf.getD g {}).insert f)
    -- Allocate Phase B clones per minority tag (atomic budget check per tag family).
    let mut famMapB : Std.HashMap (String × FunId) FunId := {}
    let mut famSetB : Std.HashMap String (Std.HashSet FunId) := {}
    let mut lookupSibsB : Std.HashMap String (Std.HashSet FunId) := {}
    let mut cloneMetaB : Array (FunId × FunId × String) := #[]
    let minTagOrder := minTags.toList.toArray.qsort fun a b => a < b
    for t in minTagOrder.toList do
      let minFs := seedMinCallers.getD t {}
      -- Expand family from seeds through transitive callees with opaque params (`vars ≤ 300`).
      let mut fam := seedFunsForTag.getD t {}
      for _ in [0:6] do
        let mut ch := false
        for g in fam.toList do
          if let some cs := allCalls[g]? then
            for (h, _) in cs do
              if !fam.contains h && !candsA.contains h && opaqueParams.contains h then
                fam := fam.insert h; ch := true
        if !ch then break
      -- Collect container ctor families constructed by `fam` (e.g. RoleTrie, AddrTrie, KeyNode).
      let mut builtFams : Std.HashSet Nat := {}
      for g in fam.toList do
        if let some sc := opScans[g]? then
          builtFams := sc.constructedFams.fold (init := builtFams) fun acc cf => acc.insert cf
      -- Also include lookup siblings called by BOTH `minFs` and non-`minFs` (`vars ≤ 160`).
      let mut sibs : Std.HashSet FunId := {}
      for f in minFs.toList do
        if let some cs := allCalls[f]? then
          for (h, _) in cs do
            if !fam.contains h && !candsA.contains h then
              if let some hfd := F.fun? h then
                if hfd.vars ≤ 160 then
                  let hCallers := callersOf.getD h {}
                  let hasOtherCaller := hCallers.toList.any fun c => !minFs.contains c
                  if hasOtherCaller then
                    let sc := match opScans[h]? with
                      | some s => s
                      | none => polyScanOpaqueCode fi hfd.body {}
                    let matchesBuilt := sc.casedFams.toList.any fun cf => builtFams.contains cf
                    let smallOptLookup := hfd.vars ≤ 24 && sc.returnsOpt && sc.casedFams.isEmpty
                    if matchesBuilt || smallOptLookup then
                      sibs := sibs.insert h
      let fullFam := sibs.fold (init := fam) fun acc h => acc.insert h
      let fullSorted := fullFam.toList.toArray.qsort fun a b => a < b
      if !fullSorted.isEmpty && fullSorted.size ≤ budget then
        famSetB := famSetB.insert t fullFam
        lookupSibsB := lookupSibsB.insert t sibs
        for h in fullSorted.toList do
          let newId := base + nextIdx
          famMapB := famMapB.insert (t, h) newId
          cloneMetaB := cloneMetaB.push (newId, h, t)
          nextIdx := nextIdx + 1
          budget := budget - 1
    if cloneMetaA.isEmpty && cloneMetaB.isEmpty then
      return {}
    -- Build caller→minorityTag index for Phase B lookup siblings.
    let mut callerToMinTag : Std.HashMap FunId String := {}
    for t in minTagOrder.toList do
      if famSetB.contains t then
        for f in (seedMinCallers.getD t {}).toList do
          if !callerToMinTag.contains f then
            callerToMinTag := callerToMinTag.insert f t
    -- Build redirect maps for all original functions.
    let mut rewrites : NatMap (NatMap FunId) := .leaf
    for (f, fd) in F.funList do
      let choose : FunId → List Arg → Option FunId :=
        if candsA.contains f then
          match origSigA[f]? with
          | some sig0 => fun h _ =>
            if h == f then none
            else if candsA.contains h then sigToFidA[(h, sig0)]?
            else none
          | none => fun _ _ => none
        else
          fun g as =>
            if candsA.contains g then
              let sig := polyCallListSig st summariesA f g as
              sigToFidA[(g, sig)]?
            else
              match opaqueParams[g]? with
              | some ops =>
                let picked := ops.findSome? fun pidx =>
                  match (as[pidx]? : Option Arg) with
                  | some a =>
                    match polyConcreteValTag? st f a with
                    | some tg => famMapB[(tg, g)]?
                    | none => none
                  | none => none
                match picked with
                | some g' => some g'
                | none =>
                  match callerToMinTag[f]? with
                  | some tg =>
                    if (lookupSibsB.getD tg {}).contains g then famMapB[(tg, g)]? else none
                  | none => none
              | none =>
                match callerToMinTag[f]? with
                | some tg =>
                  if (lookupSibsB.getD tg {}).contains g then famMapB[(tg, g)]? else none
                | none => none
      let (sm, _) := polyBuildRedirectCode choose 0 .leaf fd.body
      match sm with
      | .leaf => pure ()
      | _ => rewrites := rewrites.insert f sm
    -- Build clone entries in exact allocation order: Phase A clones followed by Phase B clones.
    let mut clones : List (FunId × NatMap FunId) := []
    for (newId, origId, sig) in cloneMetaA.toList do
      let sm := match F.fun? origId with
        | some fd =>
          let choose : FunId → List Arg → Option FunId := fun h _ =>
            if h == origId then some newId
            else if candsA.contains h then sigToFidA[(h, sig)]?
            else none
          (polyBuildRedirectCode choose 0 .leaf fd.body).1
        | none => .leaf
      clones := (origId, sm) :: clones
    for (_, origId, tg) in cloneMetaB.toList do
      let sm := match F.fun? origId with
        | some fd =>
          let choose : FunId → List Arg → Option FunId := fun h as =>
            match famMapB[(tg, h)]? with
            | some h' => some h'
            | none =>
              if candsA.contains h then
                let sig := polyCallListSig st summariesA origId h as
                sigToFidA[(h, sig)]?
              else none
          (polyBuildRedirectCode choose 0 .leaf fd.body).1
        | none => .leaf
      clones := (origId, sm) :: clones
    return { clones := clones.reverse, rewrites }

/-- Certified compact polymorphic function specialization pass on `IxCC.Fir.Program`. -/
def clonePolyFunsFir (F : Program) : Program :=
  applyClonePlan F (planCompactPolyClones F)

@[simp] theorem clonePolyFunsFir_exports (F : Program) :
    (clonePolyFunsFir F).exports = F.exports := applyClonePlan_exports F _

@[simp] theorem clonePolyFunsFir_ctors (F : Program) :
    (clonePolyFunsFir F).ctors = F.ctors := applyClonePlan_ctors F _

@[simp] theorem clonePolyFunsFir_known (F : Program) :
    (clonePolyFunsFir F).known = F.known := applyClonePlan_known F _

theorem clonePolyFunsFir_size_le (F : Program) :
    F.size ≤ (clonePolyFunsFir F).size := applyClonePlan_size_le F _

theorem clonePolyFunsFir_evalCall_of_lt_base (F : Program) (k : Nat) (f : FunId) (vs : List Val)
    (hf : f < cloneBase F) :
    evalCall (clonePolyFunsFir F) k f vs = evalCall F k f vs :=
  applyClonePlan_evalCall_of_lt_base F _ k f vs hf

/-- **Exact Semantic Equivalence of `clonePolyFunsFir`** for all `f < F.size`. -/
theorem clonePolyFunsFir_evalCall_eq (F : Program) (k : Nat) (f : FunId) (vs : List Val)
    (hf : f < F.size) :
    evalCall (clonePolyFunsFir F) k f vs = evalCall F k f vs :=
  applyClonePlan_evalCall_eq F _ k f vs hf

/-- **Backward Soundness of `clonePolyFunsFir`** for all `f < F.size`. -/
theorem clonePolyFunsFir_evalCall_backward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {v : Val} (hf : f < F.size)
    (h : evalCall (clonePolyFunsFir F) k f vs = .ok v) :
    evalCall F k f vs = .ok v := by
  rwa [clonePolyFunsFir_evalCall_eq F k f vs hf] at h

/-! ## 6. Composed STARK-Friendly FIR Optimization Pipeline (`starkFirOpt`) -/

/-- Certified STARK-friendly FIR optimization pipeline for Mutable Aiur (`v3`):
1. `DeadJpErase.eraseProgram` (bottom-up dead join-point elimination)
2. `copyPropFir` (copy/lit/erased propagation, dominated `.proj` CSE, local ctor-proj
   deforestation, in-range word identity folding, extended dead copy/ctor elimination)
3. `dcePurePrimFir` (dead pure `Nat`/`Bool` primitive elimination including dead `Nat.pow 2 64`)
4. `sinkTotalCtorFir` (total constructor allocation sinking into unique `case` arms + safe
   `arrSet`/`arrGet` reordering)
5. `dcePurePrimFir ∘ copyPropFir` (cleanup of second-order dead bindings / newly-local ctor-projs)
6. `DeadJpErase.eraseProgram` (final dead join-point cleanup)
7. `unshareArrEmptyFir` (materialize fresh `Array.empty` per use site for polymorphic arrays)
8. `clonePolyFunsFir` (certified compact polymorphic function specialization via `applyClonePlan`)
9. `IxCC.Own.Plain.AlphaRename.run` (dense `0 .. vars - 1` variable compaction & shadowing removal)
10. `alphaRenameJpsFir` (fresh pairwise-distinct lexical `JoinId` alpha-renaming) -/
def starkFirOpt (F : Program) : Program :=
  let F1 := (IxCC.AiurBackend.DeadJpErase.eraseProgram F).1
  let F2 := copyPropFir F1
  let F3 := dcePurePrimFir F2
  let F4 := sinkTotalCtorFir F3
  let F5 := dcePurePrimFir (copyPropFir F4)
  let F6 := (IxCC.AiurBackend.DeadJpErase.eraseProgram F5).1
  let F7 := unshareArrEmptyFir F6
  let F8 := clonePolyFunsFir F7
  let F9 := IxCC.Own.Plain.AlphaRename.run F8
  alphaRenameJpsFir F9

@[simp] theorem starkFirOpt_exports (F : Program) : (starkFirOpt F).exports = F.exports := by
  unfold starkFirOpt
  change (clonePolyFunsFir _).exports = F.exports
  rw [clonePolyFunsFir_exports]; rfl

theorem starkFirOpt_size_le (F : Program) : F.size ≤ (starkFirOpt F).size := by
  unfold starkFirOpt
  change (unshareArrEmptyFir (IxCC.AiurBackend.DeadJpErase.eraseProgram
      (dcePurePrimFir (copyPropFir (sinkTotalCtorFir (dcePurePrimFir
        (copyPropFir (IxCC.AiurBackend.DeadJpErase.eraseProgram F).1)))))).1).size ≤
    (clonePolyFunsFir _).size
  exact clonePolyFunsFir_size_le _

@[simp] theorem starkFirOpt_ctors (F : Program) : (starkFirOpt F).ctors = F.ctors := by
  unfold starkFirOpt
  change (clonePolyFunsFir _).ctors = F.ctors
  rw [clonePolyFunsFir_ctors]; rfl

@[simp] theorem starkFirOpt_known (F : Program) : (starkFirOpt F).known = F.known := by
  unfold starkFirOpt
  change (clonePolyFunsFir _).known = F.known
  rw [clonePolyFunsFir_known]; rfl

private theorem starkFirOpt_fun?_params_length_of_mem_exports (F : Program) {f : FunId}
    (hf : f ∈ F.exports) :
    ((starkFirOpt F).fun? f).map (·.params.length) = (F.fun? f).map (·.params.length) := by
  unfold starkFirOpt
  rw [alphaRenameJpsFir_fun?]
  have hmap : ∀ (o : Option Fun),
      (o.map alphaRenameJpsFun).map (·.params.length) = o.map (·.params.length) := by
    intro o; cases o <;> rfl
  rw [hmap, alphaRename_fun?_params_length]
  have hfBase : f < cloneBase
      (unshareArrEmptyFir (IxCC.AiurBackend.DeadJpErase.eraseProgram
        (dcePurePrimFir (copyPropFir (sinkTotalCtorFir (dcePurePrimFir
          (copyPropFir (IxCC.AiurBackend.DeadJpErase.eraseProgram F).1)))))).1) :=
    lt_cloneBase_of_mem_exports hf
  rw [clonePolyFunsFir, applyClonePlan_fun?_params_length_of_lt_base _ _ hfBase]
  rw [unshareArrEmptyFir_fun?, IxCC.AiurBackend.DeadJpErase.eraseProgram_fun?,
    dcePurePrimFir_fun?, copyPropFir_fun?, sinkTotalCtorFir_fun?, dcePurePrimFir_fun?,
    copyPropFir_fun?, IxCC.AiurBackend.DeadJpErase.eraseProgram_fun?]
  cases F.fun? f with
  | none => rfl
  | some fd => rfl

/-- Every function in `starkFirOpt F` has pairwise distinct `.jp` `JoinId`s. -/
theorem starkFirOpt_definedJps_nodup (F : Program) (f : FunId) (fd : Fun)
    (h : (starkFirOpt F).fun? f = some fd) :
    (definedJpsCode fd.body).Nodup := by
  unfold starkFirOpt at h
  rw [alphaRenameJpsFir_fun?] at h
  cases h0 : (IxCC.Own.Plain.AlphaRename.run _).fun? f with
  | none => rw [h0] at h; cases h
  | some fd0 =>
    rw [h0] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact alphaRenameJpsFun_definedJps_nodup fd0

/-- Every `.jp` `JoinId` in any function of `starkFirOpt F` is strictly `< fd.joins`. -/
theorem starkFirOpt_definedJps_lt_joins (F : Program) (f : FunId) (fd : Fun)
    (h : (starkFirOpt F).fun? f = some fd)
    {j : JoinId} (hj : j ∈ definedJpsCode fd.body) :
    j < fd.joins := by
  unfold starkFirOpt at h
  rw [alphaRenameJpsFir_fun?] at h
  cases h0 : (IxCC.Own.Plain.AlphaRename.run _).fun? f with
  | none => rw [h0] at h; cases h
  | some fd0 =>
    rw [h0] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact alphaRenameJpsFun_definedJps_lt_joins fd0 hj

/-- **Exact Semantic Equivalence of `starkFirOpt` for every exported `FunId`**. -/
theorem starkFirOpt_evalCall_of_mem_exports (F : Program) (k : Nat) (f : FunId) (vs : List Val)
    (hf : f ∈ F.exports) :
    evalCall (starkFirOpt F) k f vs = evalCall F k f vs := by
  unfold starkFirOpt
  have hfBase : f < cloneBase
      (unshareArrEmptyFir (IxCC.AiurBackend.DeadJpErase.eraseProgram
        (dcePurePrimFir (copyPropFir (sinkTotalCtorFir (dcePurePrimFir
          (copyPropFir (IxCC.AiurBackend.DeadJpErase.eraseProgram F).1)))))).1) :=
    lt_cloneBase_of_mem_exports hf
  rw [alphaRenameJpsFir_evalCall_eq,
    alphaRename_evalCall_eq,
    clonePolyFunsFir_evalCall_of_lt_base _ k f vs hfBase,
    unshareArrEmptyFir_evalCall_eq,
    IxCC.AiurBackend.DeadJpErase.evalCall_eraseProgram,
    dcePurePrimFir_evalCall_eq,
    copyPropFir_evalCall_eq,
    sinkTotalCtorFir_evalCall_eq,
    dcePurePrimFir_evalCall_eq,
    copyPropFir_evalCall_eq,
    IxCC.AiurBackend.DeadJpErase.evalCall_eraseProgram]

/-- **Headline Exact Semantic Equivalence of `starkFirOpt`**:
for every `IxCC.Fir.Program`, clock `k`, original function id `f < F.size`, and arguments `vs`,
`starkFirOpt F` produces the exact same `Fir.evalCall` outcome as `F` with ZERO WF hypotheses. -/
theorem starkFirOpt_evalCall_eq (F : Program) (k : Nat) (f : FunId) (vs : List Val)
    (hf : f < F.size) :
    evalCall (starkFirOpt F) k f vs = evalCall F k f vs := by
  unfold starkFirOpt
  have hfPre : f <
      (unshareArrEmptyFir (IxCC.AiurBackend.DeadJpErase.eraseProgram
        (dcePurePrimFir (copyPropFir (sinkTotalCtorFir (dcePurePrimFir
          (copyPropFir (IxCC.AiurBackend.DeadJpErase.eraseProgram F).1)))))).1).size := hf
  rw [alphaRenameJpsFir_evalCall_eq,
    alphaRename_evalCall_eq,
    clonePolyFunsFir_evalCall_eq _ k f vs hfPre,
    unshareArrEmptyFir_evalCall_eq,
    IxCC.AiurBackend.DeadJpErase.evalCall_eraseProgram,
    dcePurePrimFir_evalCall_eq,
    copyPropFir_evalCall_eq,
    sinkTotalCtorFir_evalCall_eq,
    dcePurePrimFir_evalCall_eq,
    copyPropFir_evalCall_eq,
    IxCC.AiurBackend.DeadJpErase.evalCall_eraseProgram]

/-- **Headline Backward Soundness of `starkFirOpt`**:
any successful `evalCall` on an original `f < F.size` in `starkFirOpt F` witnesses the exact same
successful `evalCall` in `F` at the exact same clock `k` (zero `.stuck` disjunct, zero WF hypotheses). -/
theorem starkFirOpt_evalCall_backward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {v : Val} (hf : f < F.size)
    (h : evalCall (starkFirOpt F) k f vs = .ok v) :
    evalCall F k f vs = .ok v := by
  rwa [starkFirOpt_evalCall_eq F k f vs hf] at h

/-- **Headline Forward Completeness of `starkFirOpt`**:
any successful `evalCall` on `f < F.size` in `F` succeeds identically in `starkFirOpt F`. -/
theorem starkFirOpt_evalCall_forward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {v : Val} (hf : f < F.size)
    (h : evalCall F k f vs = .ok v) :
    evalCall (starkFirOpt F) k f vs = .ok v := by
  rwa [starkFirOpt_evalCall_eq F k f vs hf]

/-- Exact equivalence for `IxCC.Fir.run` on original `f < F.size`. -/
theorem starkFirOpt_run_eq (F : Program) (k : Nat) (f : FunId) (args : List Val)
    (hf : f < F.size) :
    run (starkFirOpt F) k f args = run F k f args :=
  starkFirOpt_evalCall_eq F k f args hf

/-- Backward soundness for `IxCC.Fir.run` on original `f < F.size`. -/
theorem starkFirOpt_run_backward {F : Program} {k : Nat} {f : FunId}
    {args : List Val} {v : Val} (hf : f < F.size)
    (h : run (starkFirOpt F) k f args = .ok v) :
    run F k f args = .ok v :=
  starkFirOpt_evalCall_backward hf h

/-- **Exact Equivalence for `IxCC.Fir.firRun`** (unconditional, zero hypotheses). -/
theorem starkFirOpt_firRun_eq (F : Program) (i : Nat × List Nat) (k : Nat) :
    firRun (starkFirOpt F) i k = firRun F i k := by
  obtain ⟨r, ns⟩ := i
  unfold firRun
  rw [starkFirOpt_exports]
  cases hexp : F.exports[r]? with
  | none => rfl
  | some f =>
    dsimp only
    have hfMem : f ∈ F.exports := List.mem_of_getElem? hexp
    have hplen := starkFirOpt_fun?_params_length_of_mem_exports F hfMem
    cases h1 : (starkFirOpt F).fun? f with
    | none =>
      rw [h1] at hplen
      cases h2 : F.fun? f with
      | none => rfl
      | some _ => rw [h2] at hplen; cases hplen
    | some fd' =>
      rw [h1] at hplen
      cases h2 : F.fun? f with
      | none => rw [h2] at hplen; cases hplen
      | some fd =>
        rw [h2] at hplen
        simp only [Option.map_some, Option.some.injEq] at hplen
        have hrunEq : (fun ms k' => run (starkFirOpt F) k' f (litArgs ms)) =
            (fun ms k' => run F k' f (litArgs ms)) := by
          funext ms k'
          exact starkFirOpt_evalCall_of_mem_exports F k' f (litArgs ms) hfMem
        simp only [hplen, hrunEq]

/-- **Backward Soundness for `IxCC.Fir.firRun`** (unconditional, zero hypotheses). -/
theorem starkFirOpt_firRun_backward {F : Program} {i : Nat × List Nat} {k : Nat} {v : Val}
    (h : firRun (starkFirOpt F) i k = .ok v) :
    firRun F i k = .ok v := by
  rwa [starkFirOpt_firRun_eq] at h

/-! ## 7. Concrete `#guard` Smoke Tests & Axiom Locks -/

section SmokeTests

private def sfoPairCtor : CtorInfo :=
  { key := .src 10, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

private def sfoAltA : IxCC.Key.CtorKey := .src 1
private def sfoAltB : IxCC.Key.CtorKey := .src 2

private def mkSfoFun (params : List Var) (body : Code) : Fun :=
  { key := default, params := params.map (·, .tobj), body }

private def mkSfoProg (funs : List (FunId × Fun)) (exports : List FunId := [0]) : Program :=
  { funs := funs.foldl (init := .leaf) fun m (f, fd) => m.insert f fd
    size := funs.length
    exports
    ctors := [{ key := .src 10, tag := 0, arity := 2 }]
    known := {} }

private def resultValBeq : Result Val → Result Val → Bool
  | .ok a, .ok b => a == b
  | .timeout, .timeout => true
  | .resource a, .resource b => a == b
  | .trap, .trap => true
  | .stuck, .stuck => true
  | _, _ => false

-- 1. Copy chain `let a := arg p0; let b := arg a; ret b` collapses to `ret p0`.
private def copyChainProg : Program :=
  mkSfoProg [(0, mkSfoFun [5]
    (.bind 10 (.arg (.var 5))
      (.bind 11 (.arg (.var 10))
        (.ret (.var 11)))))]

example : ((copyPropFir copyChainProg).fun? 0).map (·.body) = some (.ret (.var 5)) := rfl
example : ((starkFirOpt copyChainProg).fun? 0).map (·.body) = some (.ret (.var 0)) := rfl
#guard resultValBeq (evalCall (starkFirOpt copyChainProg) 10 0 [.lit (.nat 42)]) (.ok (.lit (.nat 42)))

-- 2. Dead ctor allocation + dead `Nat.pow 2 64` + dead JP are ALL eliminated.
private def deadAllProg : Program :=
  mkSfoProg [(0, mkSfoFun [0, 1]
    (.jp 0 [2] false (.ret (.var 2))
      (.bind 3 (.ctor sfoPairCtor [.var 0, .var 1])
        (.bind 4 (.arg (.lit (.nat 2)))
          (.bind 5 (.arg (.lit (.nat 64)))
            (.bind 6 (.prim .natPow [.var 4, .var 5])
              (.ret (.var 0))))))))]

example : ((starkFirOpt deadAllProg).fun? 0).map (·.body) = some (.ret (.var 0)) := rfl
#guard resultValBeq (evalCall (starkFirOpt deadAllProg) 10 0 [.lit (.nat 13), .lit (.nat 99)]) (.ok (.lit (.nat 13)))

-- 3a. Shadowing edge case (live old copy + dead shadow):
-- `let a := arg p0; let p0 := lit 99; let c := natAdd a p0; ret c`
-- MUST keep `a` holding original `p0` and NOT substitute `99` for `a`!
private def shadowLiveProg : Program :=
  mkSfoProg [(0, mkSfoFun [0]
    (.bind 1 (.arg (.var 0))
      (.bind 0 (.arg (.lit (.nat 99)))
        (.bind 2 (.prim .natAdd [.var 1, .var 0])
          (.ret (.var 2))))))]

example : ((copyPropFir shadowLiveProg).fun? 0).map (·.body) =
  some (.bind 1 (.arg (.var 0))
    (.bind 2 (.prim .natAdd [.var 1, .lit (.nat 99)])
      (.ret (.var 2)))) := rfl
#guard resultValBeq (evalCall (starkFirOpt shadowLiveProg) 10 0 [.lit (.nat 7)]) (.ok (.lit (.nat 106)))

-- 3b. Shadowing edge case (live old copy + opaque call rebinding `p0`):
-- `let a := arg p0; let p0 := call 1 []; ret a`
-- MUST NOT rewrite `ret a` to `ret p0`!
private def shadowOpaqueProg : Program :=
  mkSfoProg
    [ (0, mkSfoFun [0]
        (.bind 1 (.arg (.var 0))
          (.bind 0 (.call 1 [])
            (.ret (.var 1)))))
    , (1, mkSfoFun [] (.ret (.lit (.nat 99)))) ]

example : ((copyPropFir shadowOpaqueProg).fun? 0).map (·.body) =
  some (.bind 1 (.arg (.var 0))
    (.bind 0 (.call 1 [])
      (.ret (.var 1)))) := rfl
#guard resultValBeq (evalCall (starkFirOpt shadowOpaqueProg) 10 0 [.lit (.nat 7)]) (.ok (.lit (.nat 7)))

-- 4. Adversarial unbound-variable edge case: `let a := arg 99; ret 42` MUST NOT drop `a`.
private def unboundCopyProg : Program :=
  mkSfoProg [(0, mkSfoFun [0] (.bind 1 (.arg (.var 99)) (.ret (.lit (.nat 42)))))]

example : ((copyPropFir unboundCopyProg).fun? 0).map (·.body) =
  some (.bind 1 (.arg (.var 99)) (.ret (.lit (.nat 42)))) := rfl
#guard resultValBeq (evalCall (starkFirOpt unboundCopyProg) 10 0 [.lit (.nat 0)]) .stuck

-- 5. Local constructor-projection deforestation:
-- `let p := ctor Pair [p0, p1]; let x := proj p Pair 0; let y := proj p Pair 1; natAdd x y`
-- eliminates BOTH projections AND the now-dead constructor allocation!
private def deforestProg : Program :=
  mkSfoProg [(0, mkSfoFun [0, 1]
    (.bind 2 (.ctor sfoPairCtor [.var 0, .var 1])
      (.bind 3 (.proj 2 sfoPairCtor.key 0)
        (.bind 4 (.proj 2 sfoPairCtor.key 1)
          (.bind 5 (.prim .natAdd [.var 3, .var 4])
            (.ret (.var 5)))))))]

example : ((copyPropFir deforestProg).fun? 0).map (·.body) =
  some (.bind 5 (.prim .natAdd [.var 0, .var 1]) (.ret (.var 5))) := rfl
#guard resultValBeq (evalCall (starkFirOpt deforestProg) 10 0 [.lit (.nat 11), .lit (.nat 31)]) (.ok (.lit (.nat 42)))

-- 6. Dominated `.proj` CSE: second identical projection collapses to the first.
private def projCseProg : Program :=
  mkSfoProg [(0, mkSfoFun [0]
    (.bind 1 (.proj 0 sfoPairCtor.key 0)
      (.bind 2 (.proj 0 sfoPairCtor.key 0)
        (.bind 3 (.prim .natAdd [.var 1, .var 2])
          (.ret (.var 3))))))]

example : ((copyPropFir projCseProg).fun? 0).map (·.body) =
  some (.bind 1 (.proj 0 sfoPairCtor.key 0)
    (.bind 3 (.prim .natAdd [.var 1, .var 1])
      (.ret (.var 3)))) := rfl

-- 7. Certified in-range `word .w32 .toNat` elimination (positive) vs unknown-width (negative).
private def wordToNatOkProg : Program :=
  mkSfoProg [(0, mkSfoFun [0]
    (.bind 1 (.prim (.word .w32 .ofNat) [.var 0])
      (.bind 2 (.prim (.word .w32 .toNat) [.var 1])
        (.ret (.var 2)))))]

example : ((copyPropFir wordToNatOkProg).fun? 0).map (·.body) =
  some (.bind 1 (.prim (.word .w32 .ofNat) [.var 0]) (.ret (.var 1))) := rfl
#guard resultValBeq (evalCall (starkFirOpt wordToNatOkProg) 10 0 [.lit (.nat 123)]) (.ok (.lit (.nat 123)))

private def wordToNatUnknownProg : Program :=
  mkSfoProg [(0, mkSfoFun [0]
    (.bind 1 (.prim (.word .w32 .toNat) [.var 0])
      (.ret (.var 1))))]

example : ((copyPropFir wordToNatUnknownProg).fun? 0).map (·.body) =
  some (.bind 1 (.prim (.word .w32 .toNat) [.var 0]) (.ret (.var 1))) := rfl
#guard resultValBeq (evalCall (starkFirOpt wordToNatUnknownProg) 10 0 [.lit (.nat (2 ^ 40))]) .stuck

-- 8. Total constructor sinking into unique `case` arm (positive) vs unbound ctor (negative).
private def sinkTotalOkProg : Program :=
  mkSfoProg [(0, mkSfoFun [0, 1, 2]
    (.bind 3 (.ctor sfoPairCtor [.var 1, .var 2])
      (.case 0
        [ .mk sfoAltA (.ret (.lit (.nat 0)))
        , .mk sfoAltB (.ret (.var 3)) ]
        none)))]

example : ((sinkTotalCtorFir sinkTotalOkProg).fun? 0).map (·.body) =
  some (.case 0
    [ .mk sfoAltA (.ret (.lit (.nat 0)))
    , .mk sfoAltB (.bind 3 (.ctor sfoPairCtor [.var 1, .var 2]) (.ret (.var 3))) ]
    none) := rfl

private def sinkUnboundProg : Program :=
  mkSfoProg [(0, mkSfoFun [0, 1]
    (.bind 3 (.ctor sfoPairCtor [.var 99, .var 1])
      (.case 0
        [ .mk sfoAltA (.ret (.lit (.nat 0)))
        , .mk sfoAltB (.ret (.var 3)) ]
        none)))]

example : ((sinkTotalCtorFir sinkUnboundProg).fun? 0).map (·.body) =
  some (.bind 3 (.ctor sfoPairCtor [.var 99, .var 1])
    (.case 0
      [ .mk sfoAltA (.ret (.lit (.nat 0)))
      , .mk sfoAltB (.ret (.var 3)) ]
      none)) := rfl

-- 9. Safe `arrSet`/`arrGet` reordering when `val` is bound vs unbound.
private def arrSetGetOkProg : Program :=
  mkSfoProg [(0, mkSfoFun [0, 1, 2]
    (.bind 3 (.prim (.arr .set) [.var 0, .var 1, .var 2])
      (.bind 4 (.prim (.arr .get) [.var 0, .var 1])
        (.bind 5 (.ctor sfoPairCtor [.var 3, .var 4])
          (.ret (.var 5))))))]

example : ((sinkTotalCtorFir arrSetGetOkProg).fun? 0).map (·.body) =
  some (.bind 4 (.prim (.arr .get) [.var 0, .var 1])
    (.bind 3 (.prim (.arr .set) [.var 0, .var 1, .var 2])
      (.bind 5 (.ctor sfoPairCtor [.var 3, .var 4])
        (.ret (.var 5))))) := rfl

private def arrSetGetUnboundValProg : Program :=
  mkSfoProg [(0, mkSfoFun [0, 1]
    (.bind 3 (.prim (.arr .set) [.var 0, .var 1, .var 99])
      (.bind 4 (.prim (.arr .get) [.var 0, .var 1])
        (.ret (.var 4)))))]

example : ((sinkTotalCtorFir arrSetGetUnboundValProg).fun? 0).map (·.body) =
  some (.bind 3 (.prim (.arr .set) [.var 0, .var 1, .var 99])
    (.bind 4 (.prim (.arr .get) [.var 0, .var 1])
      (.ret (.var 4)))) := rfl

-- 10. Sibling duplicate `JoinId`s (e.g. `f277` pattern): both `jp 25` bindings get distinct IDs `0, 1`.
private def siblingDupJpProg : Program :=
  mkSfoProg [(0, mkSfoFun [0, 1]
    (.case 0
      [ .mk sfoAltA (.jp 25 [2] false (.ret (.var 2)) (.jmp 25 [.var 1]))
      , .mk sfoAltB (.jp 25 [3] false (.bind 4 (.prim .natAdd [.var 3, .lit (.nat 1)]) (.ret (.var 4)))
          (.jmp 25 [.var 1])) ]
      none))]

example : ((alphaRenameJpsFir siblingDupJpProg).fun? 0).map (fun fd => definedJpsCode fd.body) =
  some [0, 1] := rfl
example : ((alphaRenameJpsFir siblingDupJpProg).fun? 0).map (·.joins) = some 2 := rfl
example : ((starkFirOpt siblingDupJpProg).fun? 0).map (fun fd => definedJpsCode fd.body) =
  some [0, 1] := rfl

-- 11. Nested shadowed non-recursive `.jp 0` whose body jumps to outer `.jp 0`!
private def shadowNonRecJpProg : Program :=
  mkSfoProg [(0, mkSfoFun [0]
    (.jp 0 [1] false (.ret (.var 1))
      (.jp 0 [2] false (.jmp 0 [.var 2])
        (.jmp 0 [.var 0]))))]

example : ((alphaRenameJpsFir shadowNonRecJpProg).fun? 0).map (·.body) =
  some (.jp 0 [1] false (.ret (.var 1))
    (.jp 1 [2] false (.jmp 0 [.var 2])
      (.jmp 1 [.var 0]))) := rfl
#guard resultValBeq (evalCall (alphaRenameJpsFir shadowNonRecJpProg) 10 0 [.lit (.nat 77)]) (.ok (.lit (.nat 77)))
#guard resultValBeq (evalCall (starkFirOpt shadowNonRecJpProg) 10 0 [.lit (.nat 77)]) (.ok (.lit (.nat 77)))

-- 12. Recursive `.jp` loop gets freshly numbered to `0` and self-jumps to `0`.
private def recJpProg : Program :=
  mkSfoProg [(0, mkSfoFun [0]
    (.jp 7 [1] true
      (.bind 2 (.prim .natBeq [.var 1, .lit (.nat 0)])
        (.case 2
          [ .mk (.src 0) (.bind 3 (.prim .natSub [.var 1, .lit (.nat 1)]) (.jmp 7 [.var 3])) ]
          (some (.ret (.lit (.nat 99))))))
      (.jmp 7 [.var 0])))]

example : ((alphaRenameJpsFir recJpProg).fun? 0).map (fun fd => definedJpsCode fd.body) =
  some [0] := rfl
example : ((starkFirOpt recJpProg).fun? 0).map (fun fd => definedJpsCode fd.body) =
  some [0] := rfl

-- 13. Adversarial unbound `.jmp 0 []` inside `.jp 10`: MUST NOT be captured by newly allocated ID!
private def unboundJpCaptureProg : Program :=
  mkSfoProg [(0, mkSfoFun [0]
    (.jp 10 [] false (.ret (.lit (.nat 1)))
      (.jmp 0 [])))]

example : ((alphaRenameJpsFir unboundJpCaptureProg).fun? 0).map (·.body) =
  some (.jp 1 [] false (.ret (.lit (.nat 1))) (.jmp 0 [])) := rfl
#guard resultValBeq (evalCall unboundJpCaptureProg 10 0 [.lit (.nat 0)]) .stuck
#guard resultValBeq (evalCall (alphaRenameJpsFir unboundJpCaptureProg) 10 0 [.lit (.nat 0)]) .stuck
#guard resultValBeq (evalCall (starkFirOpt unboundJpCaptureProg) 10 0 [.lit (.nat 0)]) .stuck

-- 14. Positive + adversarial smoke tests for `unshareArrEmptyFir`.
-- Shared literal-cap `Array.empty` used in two places is unshared into fresh per-use bindings.
private def sharedArrEmptyProg : Program :=
  mkSfoProg [(0, mkSfoFun [0]
    (.bind 1 (.prim (.arr .empty) [.lit (.nat 4)])
      (.bind 2 (.prim (.arr .push) [.var 1, .lit (.nat 10)])
        (.bind 3 (.prim (.arr .push) [.var 1, .lit (.nat 20)])
          (.bind 4 (.prim (.arr .size) [.var 2])
            (.bind 5 (.prim (.arr .size) [.var 3])
              (.bind 6 (.prim .natAdd [.var 4, .var 5])
                (.ret (.var 6)))))))))]

#guard resultValBeq (evalCall sharedArrEmptyProg 20 0 [.lit (.nat 0)]) (.ok (.lit (.nat 2)))
#guard resultValBeq (evalCall (unshareArrEmptyFir sharedArrEmptyProg) 20 0 [.lit (.nat 0)]) (.ok (.lit (.nat 2)))
#guard resultValBeq (evalCall (starkFirOpt sharedArrEmptyProg) 20 0 [.lit (.nat 0)]) (.ok (.lit (.nat 2)))

-- Adversarial non-literal cap `.prim (.arr .empty) [.var 0]`: MUST stay `.stuck` on erased arg!
private def badCapArrEmptyProg : Program :=
  mkSfoProg [(0, mkSfoFun [0]
    (.bind 1 (.prim (.arr .empty) [.var 0])
      (.bind 2 (.prim (.arr .size) [.var 1])
        (.bind 3 (.prim (.arr .size) [.var 1])
          (.bind 4 (.prim .natAdd [.var 2, .var 3])
            (.ret (.var 4)))))))]

#guard resultValBeq (evalCall badCapArrEmptyProg 20 0 [.erased]) .stuck
#guard resultValBeq (evalCall (unshareArrEmptyFir badCapArrEmptyProg) 20 0 [.erased]) .stuck
#guard resultValBeq (evalCall (starkFirOpt badCapArrEmptyProg) 20 0 [.erased]) .stuck
#guard resultValBeq (evalCall (unshareArrEmptyFir badCapArrEmptyProg) 20 0 [.lit (.nat 8)]) (.ok (.lit (.nat 0)))

-- 15. Positive + adversarial smoke tests for `applyClonePlan` / `clonePolyFunsFir`.
-- Positive: cloning callee `1` and redirecting caller `0`'s call preserves exact result.
private def clonePositiveProg : Program :=
  mkSfoProg
    [ (0, mkSfoFun [0] (.tcall 1 [.var 0]))
    , (1, mkSfoFun [0] (.bind 1 (.prim .natAdd [.var 0, .lit (.nat 7)]) (.ret (.var 1)))) ]

private def clonePositivePlan : ClonePlan :=
  { clones := [(1, .leaf)]
  , rewrites := (NatMap.leaf.insert 0 (NatMap.leaf.insert 0 2)) }

#guard (applyClonePlan clonePositiveProg clonePositivePlan).size == 3
#guard resultValBeq (evalCall clonePositiveProg 20 0 [.lit (.nat 5)]) (.ok (.lit (.nat 12)))
#guard resultValBeq (evalCall (applyClonePlan clonePositiveProg clonePositivePlan) 20 0 [.lit (.nat 5)]) (.ok (.lit (.nat 12)))

-- Adversarial 1: bogus redirect (pointing call to `1` toward unrelated `0`) is rejected by `checkedRedirect`!
private def cloneBadRedirectPlan : ClonePlan :=
  { clones := [(1, .leaf)]
  , rewrites := (NatMap.leaf.insert 0 (NatMap.leaf.insert 0 0)) }

#guard resultValBeq (evalCall (applyClonePlan clonePositiveProg cloneBadRedirectPlan) 20 0 [.lit (.nat 5)]) (.ok (.lit (.nat 12)))

-- Adversarial 2: unbound `.tcall 2 [.var 0]` MUST NOT be captured by a newly allocated clone!
private def cloneUnboundCallProg : Program :=
  mkSfoProg
    [ (0, mkSfoFun [0] (.tcall 2 [.var 0]))
    , (1, mkSfoFun [0] (.ret (.lit (.nat 99)))) ]

private def cloneUnboundPlan : ClonePlan :=
  { clones := [(1, .leaf)], rewrites := .leaf }

#guard cloneBase cloneUnboundCallProg ≥ 3
#guard resultValBeq (evalCall cloneUnboundCallProg 20 0 [.lit (.nat 5)]) .stuck
#guard resultValBeq (evalCall (applyClonePlan cloneUnboundCallProg cloneUnboundPlan) 20 0 [.lit (.nat 5)]) .stuck

/-! ### Axiom Locks (strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCCAiur.Mutable.unshareArrEmptyFir_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unshareArrEmptyFir_evalCall_eq

/-- info: 'IxCCAiur.Mutable.applyClonePlan_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms applyClonePlan_evalCall_eq

/-- info: 'IxCCAiur.Mutable.clonePolyFunsFir_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clonePolyFunsFir_evalCall_eq

/-- info: 'IxCCAiur.Mutable.copyPropFir_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms copyPropFir_evalCall_eq

/-- info: 'IxCCAiur.Mutable.copyPropFir_evalCall_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms copyPropFir_evalCall_backward

/-- info: 'IxCCAiur.Mutable.sinkTotalCtorFir_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinkTotalCtorFir_evalCall_eq

/-- info: 'IxCCAiur.Mutable.sinkTotalCtorFir_evalCall_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinkTotalCtorFir_evalCall_backward

/-- info: 'IxCCAiur.Mutable.alphaRename_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms alphaRename_evalCall_eq

/-- info: 'IxCCAiur.Mutable.alphaRenameJpsFir_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms alphaRenameJpsFir_evalCall_eq

/-- info: 'IxCCAiur.Mutable.alphaRenameJpsFir_evalCall_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms alphaRenameJpsFir_evalCall_backward

/-- info: 'IxCCAiur.Mutable.alphaRenameJpsFun_definedJps_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms alphaRenameJpsFun_definedJps_nodup

/-- info: 'IxCCAiur.Mutable.starkFirOpt_definedJps_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkFirOpt_definedJps_nodup

/-- info: 'IxCCAiur.Mutable.starkFirOpt_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkFirOpt_evalCall_eq

/-- info: 'IxCCAiur.Mutable.starkFirOpt_evalCall_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkFirOpt_evalCall_backward

/-- info: 'IxCCAiur.Mutable.starkFirOpt_firRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkFirOpt_firRun_eq

/-- info: 'IxCCAiur.Mutable.starkFirOpt_firRun_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms starkFirOpt_firRun_backward

end SmokeTests

end IxCCAiur.Mutable
