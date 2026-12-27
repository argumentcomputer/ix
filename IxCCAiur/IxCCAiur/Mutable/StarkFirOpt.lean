import IxCCAiur.Mutable.Pass
import IxCCAiur.DeadJpEraseProof
import IxCC.Own.Plain.AlphaRename
import IxCC.Fir.Proof.Lang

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
7. **`IxCC.Own.Plain.AlphaRename.run`** — monotone variable compaction (`0 .. vars - 1`) and
   shadowing elimination for `Own.Plain.checkOwnedAuto`.

## Soundness Guarantees
Every pass and the full composed pipeline `starkFirOpt` satisfy **unconditional exact two-way
big-step equivalence** with **zero** well-formedness, `ValCanonical`, fuel, or `.stuck`-disjunct
hypotheses, using strictly standard axioms `[propext, Classical.choice, Quot.sound]`:
- `copyPropFir_evalCall_eq` / `copyPropFir_evalCall_backward`
- `sinkTotalCtorFir_evalCall_eq` / `sinkTotalCtorFir_evalCall_backward`
- `alphaRename_evalCall_eq` / `alphaRename_evalCall_backward`
- `starkFirOpt_evalCall_eq` / `starkFirOpt_evalCall_backward` / `starkFirOpt_evalCall_forward`
- `starkFirOpt_run_eq` / `starkFirOpt_run_backward`
- `starkFirOpt_firRun_eq` / `starkFirOpt_firRun_backward`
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
    simp only [mapWithKeyAux, NatMap.get?]
    split
    · next hk =>
      have hk0 : k = 0 := beq_iff_eq.mp hk
      subst hk0; simp
    · next hk =>
      have hne : k ≠ 0 := fun h => hk (beq_iff_eq.mpr h)
      split
      · next hev =>
        have hmod : k % 2 = 0 := beq_iff_eq.mp hev
        rw [mapWithKeyAux_get?_sfo f z base (2 * step) (k / 2)]
        have hmul : k / 2 * (2 * step) = k * step := by
          have : k / 2 * 2 = k := by omega
          rw [← Nat.mul_assoc, this]
        rw [hmul]
      · next hodd =>
        have hmod : k % 2 = 1 := by
          have : k % 2 ≠ 0 := fun h => hodd (beq_iff_eq.mpr h)
          omega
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

/-! ## 5. Composed STARK-Friendly FIR Optimization Pipeline (`starkFirOpt`) -/

/-- Certified STARK-friendly FIR optimization pipeline for Mutable Aiur (`v3`):
1. `DeadJpErase.eraseProgram` (bottom-up dead join-point elimination)
2. `copyPropFir` (copy/lit/erased propagation, dominated `.proj` CSE, local ctor-proj
   deforestation, in-range word identity folding, extended dead copy/ctor elimination)
3. `dcePurePrimFir` (dead pure `Nat`/`Bool` primitive elimination including dead `Nat.pow 2 64`)
4. `sinkTotalCtorFir` (total constructor allocation sinking into unique `case` arms + safe
   `arrSet`/`arrGet` reordering)
5. `dcePurePrimFir ∘ copyPropFir` (cleanup of second-order dead bindings / newly-local ctor-projs)
6. `DeadJpErase.eraseProgram` (final dead join-point cleanup)
7. `IxCC.Own.Plain.AlphaRename.run` (dense `0 .. vars - 1` variable compaction & shadowing removal) -/
def starkFirOpt (F : Program) : Program :=
  let F1 := (IxCC.AiurBackend.DeadJpErase.eraseProgram F).1
  let F2 := copyPropFir F1
  let F3 := dcePurePrimFir F2
  let F4 := sinkTotalCtorFir F3
  let F5 := dcePurePrimFir (copyPropFir F4)
  let F6 := (IxCC.AiurBackend.DeadJpErase.eraseProgram F5).1
  IxCC.Own.Plain.AlphaRename.run F6

@[simp] theorem starkFirOpt_exports (F : Program) : (starkFirOpt F).exports = F.exports := rfl
@[simp] theorem starkFirOpt_size (F : Program) : (starkFirOpt F).size = F.size := rfl
@[simp] theorem starkFirOpt_ctors (F : Program) : (starkFirOpt F).ctors = F.ctors := rfl
@[simp] theorem starkFirOpt_known (F : Program) : (starkFirOpt F).known = F.known := rfl

theorem starkFirOpt_fun?_params_length (F : Program) (f : FunId) :
    ((starkFirOpt F).fun? f).map (·.params.length) = (F.fun? f).map (·.params.length) := by
  unfold starkFirOpt
  rw [alphaRename_fun?_params_length]
  rw [IxCC.AiurBackend.DeadJpErase.eraseProgram_fun?, dcePurePrimFir_fun?, copyPropFir_fun?,
    sinkTotalCtorFir_fun?, dcePurePrimFir_fun?, copyPropFir_fun?,
    IxCC.AiurBackend.DeadJpErase.eraseProgram_fun?]
  cases F.fun? f with
  | none => rfl
  | some fd => rfl

/-- **Headline Exact Semantic Equivalence of `starkFirOpt`**:
for every `IxCC.Fir.Program`, clock `k`, function id `f`, and arguments `vs`,
`starkFirOpt F` produces the exact same `Fir.evalCall` outcome as `F` with ZERO hypotheses. -/
theorem starkFirOpt_evalCall_eq (F : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall (starkFirOpt F) k f vs = evalCall F k f vs := by
  unfold starkFirOpt
  rw [alphaRename_evalCall_eq,
    IxCC.AiurBackend.DeadJpErase.evalCall_eraseProgram,
    dcePurePrimFir_evalCall_eq,
    copyPropFir_evalCall_eq,
    sinkTotalCtorFir_evalCall_eq,
    dcePurePrimFir_evalCall_eq,
    copyPropFir_evalCall_eq,
    IxCC.AiurBackend.DeadJpErase.evalCall_eraseProgram]

/-- **Headline Backward Soundness of `starkFirOpt`**:
any successful `evalCall` in `starkFirOpt F` witnesses the exact same successful `evalCall` in
the original `F` at the exact same clock `k` (zero `.stuck` disjunct, zero hypotheses). -/
theorem starkFirOpt_evalCall_backward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {v : Val}
    (h : evalCall (starkFirOpt F) k f vs = .ok v) :
    evalCall F k f vs = .ok v := by
  rwa [starkFirOpt_evalCall_eq] at h

/-- **Headline Forward Completeness of `starkFirOpt`**:
any successful `evalCall` in `F` succeeds identically in `starkFirOpt F`. -/
theorem starkFirOpt_evalCall_forward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {v : Val}
    (h : evalCall F k f vs = .ok v) :
    evalCall (starkFirOpt F) k f vs = .ok v := by
  rwa [starkFirOpt_evalCall_eq]

/-- Exact equivalence for `IxCC.Fir.run`. -/
theorem starkFirOpt_run_eq (F : Program) (k : Nat) (f : FunId) (args : List Val) :
    run (starkFirOpt F) k f args = run F k f args :=
  starkFirOpt_evalCall_eq F k f args

/-- Backward soundness for `IxCC.Fir.run`. -/
theorem starkFirOpt_run_backward {F : Program} {k : Nat} {f : FunId}
    {args : List Val} {v : Val}
    (h : run (starkFirOpt F) k f args = .ok v) :
    run F k f args = .ok v :=
  starkFirOpt_evalCall_backward h

/-- **Exact Equivalence for `IxCC.Fir.firRun`** (export-indexed whole-program entry runs). -/
theorem starkFirOpt_firRun_eq (F : Program) (i : Nat × List Nat) (k : Nat) :
    firRun (starkFirOpt F) i k = firRun F i k := by
  obtain ⟨r, ns⟩ := i
  unfold firRun
  rw [starkFirOpt_exports]
  cases F.exports[r]? with
  | none => rfl
  | some f =>
    dsimp only
    have hplen := starkFirOpt_fun?_params_length F f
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
          exact starkFirOpt_run_eq F k' f (litArgs ms)
        simp only [hplen, hrunEq]

/-- **Backward Soundness for `IxCC.Fir.firRun`**. -/
theorem starkFirOpt_firRun_backward {F : Program} {i : Nat × List Nat} {k : Nat} {v : Val}
    (h : firRun (starkFirOpt F) i k = .ok v) :
    firRun F i k = .ok v := by
  rwa [starkFirOpt_firRun_eq] at h

/-! ## 6. Concrete `#guard` Smoke Tests & Axiom Locks -/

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

/-! ### Axiom Locks (strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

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
