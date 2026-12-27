import IxCC.Fir.Proof.Unfold
import IxCC.Fir.Proof.Mono
import IxCC.Src.Proof.NatMap

/-! # Certified Dead Pure-Primitive Elimination on `IxCC.Fir` (`IxCCAiur.Mutable.Pass`)

Eliminates dead pure `Nat` / literal bindings from `IxCC.Fir.Program` before Perceus ownership
checking (`selectOwnedCandidate` / `checkOwnedAuto`), in particular dead `let _ := Nat.pow 2 64`
bindings left behind by `UInt64.size` erasure that would otherwise trap strict 64-bit `p_pow`
before being discarded.

## Design
1. **Free-variable analysis (`varFreeInCode`):**
   Exact lexical free-variable check across `Fir.Code`, `Fir.Alt`, `Option Fir.Code`, `Fir.Rhs`,
   and `Fir.Arg`, respecting shadowing on `bind` and `jp` parameters.
2. **Known-`Nat` tracking + dead pure-binding elimination (`dcePurePrimCode`, `dcePurePrimFir`):**
   Tracks `natVars : IxCC.Src.NatSet` of variables statically known to hold `.lit (.nat _)` in the
   current environment (updated on `bind` and erased on rebinding / `jp` parameter shadowing),
   without ever evaluating large constants such as `2 ^ 64` inside the kernel.
   Drops any `.bind x r k'` when `x` is not free in `k'` and `r` is guaranteed total in `Fir.evalRhs`:
   - `.arg (.lit _)` or `.arg .erased` or `.arg (.var y)` with `y ∈ natVars`;
   - `.prim op args` where `op` is a total `Nat`-returning primitive (`natAdd..natShr`, `natPred`,
     `word _ .ofNat`) or (when `boolVal F true/false` exist) a total `Bool`-returning `Nat`
     primitive (`natBeq`, `natBle`, `natBlt`), saturated and with every argument a `Nat` literal
     or variable in `natVars`.
3. **Unconditional Semantic Equivalence (`dcePurePrimFir_evalCall_eq`, `dcePurePrimFir_evalCall_backward`):**
   Proved for ALL `F : IxCC.Fir.Program`, clocks `k`, function ids `f`, and arguments `vs` with
   ZERO well-formedness hypotheses and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCCAiur.Mutable

open IxCC.Fir
open IxCC.Src (NatMap NatSet)
open IxCC.Sem (Result)

/-! ## 1. Free-Variable Analysis on `IxCC.Fir` -/

/-- Whether variable `y` occurs in argument `a`. -/
def varFreeInArg (y : Var) : Arg → Bool
  | .var z => y == z
  | .lit _ => false
  | .erased => false

/-- Whether variable `y` occurs in any argument in `as`. -/
def varFreeInArgs (y : Var) (as : List Arg) : Bool :=
  as.any (varFreeInArg y)

/-- Whether variable `y` occurs free in right-hand side `r`. -/
def varFreeInRhs (y : Var) : Rhs → Bool
  | .arg a => varFreeInArg y a
  | .ctor _ as => varFreeInArgs y as
  | .proj z _ _ => y == z
  | .prim _ as => varFreeInArgs y as
  | .call _ as => varFreeInArgs y as

mutual

/-- Whether variable `y` occurs free in `Fir.Code` `c` (respecting shadowing by `bind` and `jp`). -/
def varFreeInCode (y : Var) : Code → Bool
  | .bind x r k => varFreeInRhs y r || (y != x && varFreeInCode y k)
  | .jp _ ps _ b k => (!ps.contains y && varFreeInCode y b) || varFreeInCode y k
  | .jmp _ as => varFreeInArgs y as
  | .case x alts d => (y == x) || varFreeInAlts y alts || varFreeInOpt y d
  | .ret a => varFreeInArg y a
  | .tcall _ as => varFreeInArgs y as
  | .trap => false

def varFreeInAlts (y : Var) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => varFreeInCode y b || varFreeInAlts y rest

def varFreeInOpt (y : Var) : Option Code → Bool
  | none => false
  | some c => varFreeInCode y c

end

/-! ## 2. Total Pure Primitives & Dead-Binding Elimination -/

/-- Primitives that are unconditionally total on any `Nat` arguments of matching arity and always
return a `Nat` literal (never touching `Program.known` or `Program.ctors` and never trapping). -/
def isTotalNatPrim : IxCC.Lam.Prim → Bool
  | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natPow | .natGcd
  | .natLand | .natLor | .natXor | .natShl | .natShr | .natPred => true
  | .word _ .ofNat => true
  | _ => false

/-- `Bool`-returning `Nat` comparison primitives that are total on any two `Nat` arguments whenever
`Program.known` and `Program.ctors` provide both `Bool` constructors. -/
def isTotalBoolPrim : IxCC.Lam.Prim → Bool
  | .natBeq | .natBle | .natBlt => true
  | _ => false

/-- Whether `F` defines both pinned `Bool` constructors for `IxCC.Fir.boolVal`. -/
def hasKnownBools (F : Program) : Bool :=
  (boolVal F true).isSome && (boolVal F false).isSome

/-- Whether argument `a` is statically known to evaluate to `.lit (.nat _)` under `natVars`. -/
def isKnownNatArg (natVars : NatSet) : Arg → Bool
  | .lit (.nat _) => true
  | .var x => natVars.contains x
  | _ => false

/-- Whether right-hand side `r` is statically guaranteed to succeed with `.ok (.lit (.nat _))`
under any environment satisfying `natVars`. -/
def rhsProducesNat (natVars : NatSet) : Rhs → Bool
  | .arg a => isKnownNatArg natVars a
  | .prim op args =>
    isTotalNatPrim op && args.length == op.arity && args.all (isKnownNatArg natVars)
  | _ => false

/-- Whether right-hand side `r` is pure and statically guaranteed to return `.ok _` (never stuck,
trap, or call) under any environment satisfying `natVars` (and `hasBools`). -/
def rhsCanDrop (hasBools : Bool) (natVars : NatSet) : Rhs → Bool
  | .arg (.lit _) => true
  | .arg .erased => true
  | .arg (.var x) => natVars.contains x
  | .prim op args =>
    if isTotalNatPrim op then
      args.length == op.arity && args.all (isKnownNatArg natVars)
    else if hasBools && isTotalBoolPrim op then
      args.length == op.arity && args.all (isKnownNatArg natVars)
    else
      false
  | _ => false

/-- Erase every variable in `xs` from `s`. -/
def eraseList (s : NatSet) : List Var → NatSet
  | [] => s
  | x :: xs => eraseList (s.erase x) xs

mutual

/-- Certified dead pure-primitive & dead constant-binding elimination on `IxCC.Fir.Code`.
Tracks `natVars` top-down (for chains such as `let a := 2; let b := 64; let _ := natPow a b`)
and eliminates dead total bindings bottom-up in a single pass. -/
def dcePurePrimCode (hasBools : Bool) (natVars : NatSet) : Code → Code
  | .bind x r k =>
    let natVarsK :=
      if rhsProducesNat natVars r then natVars.insert x
      else natVars.erase x
    let k' := dcePurePrimCode hasBools natVarsK k
    if rhsCanDrop hasBools natVars r && !varFreeInCode x k' then
      k'
    else
      .bind x r k'
  | .jp j ps isRec b k =>
    .jp j ps isRec
      (dcePurePrimCode hasBools (eraseList natVars ps) b)
      (dcePurePrimCode hasBools natVars k)
  | .jmp j as => .jmp j as
  | .case x alts d =>
    .case x (dcePurePrimAlts hasBools natVars alts) (dcePurePrimOpt hasBools natVars d)
  | .ret a => .ret a
  | .tcall f as => .tcall f as
  | .trap => .trap

def dcePurePrimAlts (hasBools : Bool) (natVars : NatSet) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest =>
    .mk key (dcePurePrimCode hasBools natVars b) :: dcePurePrimAlts hasBools natVars rest

def dcePurePrimOpt (hasBools : Bool) (natVars : NatSet) : Option Code → Option Code
  | none => none
  | some c => some (dcePurePrimCode hasBools natVars c)

end

/-- Apply `dcePurePrimCode` to a single `Fir.Fun`, preserving all metadata. -/
def dcePurePrimFun (hasBools : Bool) (fd : Fun) : Fun :=
  { fd with body := dcePurePrimCode hasBools .leaf fd.body }

/-- Certified dead pure-primitive elimination pass on `IxCC.Fir.Program`. -/
def dcePurePrimFir (F : Program) : Program :=
  { F with funs := F.funs.map (dcePurePrimFun (hasKnownBools F)) }

/-! ## 3. Structural Preservation Lemmas -/

private theorem natMap_get?_map {α β : Type} (f : α → β) :
    ∀ (m : NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [NatMap.map, NatMap.get?]
    split
    · rfl
    · split
      · exact natMap_get?_map f z (k / 2)
      · exact natMap_get?_map f o (k / 2)

private theorem natMap_get?_erase {α : Type} (m : NatMap α) (k k' : Nat) :
    (m.erase k).get? k' = if k' = k then none else m.get? k' :=
  NatMap.get?_setF (k + 1) m k none k' (Nat.lt_succ_self k)

private theorem natSet_contains_insert (s : NatSet) (k k' : Nat) :
    (s.insert k).contains k' = (k' == k || s.contains k') := by
  simp only [NatMap.contains, NatSet.insert, NatMap.get?_insert]
  by_cases h : k' = k
  · simp [h]
  · simp [h]

private theorem natSet_contains_erase (s : NatSet) (k k' : Nat) :
    (s.erase k).contains k' = (k' != k && s.contains k') := by
  simp only [NatMap.contains, natMap_get?_erase]
  by_cases h : k' = k
  · simp [h]
  · simp [h]

private theorem eraseList_contains (s : NatSet) (ps : List Var) (v : Var) :
    (eraseList s ps).contains v = true → v ∉ ps ∧ s.contains v = true := by
  induction ps generalizing s with
  | nil =>
    intro h
    exact ⟨by simp, h⟩
  | cons p ps ih =>
    intro h
    obtain ⟨hnot, hcontain⟩ := ih (s.erase p) h
    rw [natSet_contains_erase] at hcontain
    simp only [Bool.and_eq_true, bne_iff_ne] at hcontain
    exact ⟨by simp [hcontain.1, hnot], hcontain.2⟩

@[simp] theorem dcePurePrimFir_exports (F : Program) :
    (dcePurePrimFir F).exports = F.exports := rfl

@[simp] theorem dcePurePrimFir_size (F : Program) :
    (dcePurePrimFir F).size = F.size := rfl

@[simp] theorem dcePurePrimFir_ctors (F : Program) :
    (dcePurePrimFir F).ctors = F.ctors := rfl

@[simp] theorem dcePurePrimFir_known (F : Program) :
    (dcePurePrimFir F).known = F.known := rfl

theorem dcePurePrimFir_fun? (F : Program) (f : FunId) :
    (dcePurePrimFir F).fun? f = (F.fun? f).map (dcePurePrimFun (hasKnownBools F)) :=
  natMap_get?_map (dcePurePrimFun (hasKnownBools F)) F.funs f

@[simp] theorem dcePurePrimFun_params (hasBools : Bool) (fd : Fun) :
    (dcePurePrimFun hasBools fd).params = fd.params := rfl

@[simp] theorem dcePurePrimFun_key (hasBools : Bool) (fd : Fun) :
    (dcePurePrimFun hasBools fd).key = fd.key := rfl

@[simp] theorem dcePurePrimFir_boolVal (F : Program) (b : Bool) :
    boolVal (dcePurePrimFir F) b = boolVal F b := rfl

@[simp] theorem dcePurePrimFir_primResult (F : Program) (op : IxCC.Lam.Prim) (vs : List Val) :
    primResult (dcePurePrimFir F) op vs = primResult F op vs := rfl

@[simp] theorem dcePurePrimFir_evalRhs (F : Program) (ρ : Env) (r : Rhs) :
    evalRhs (dcePurePrimFir F) ρ r = evalRhs F ρ r := by
  cases r <;> rfl

/-! ## 4. Environment, Primitivity, and Binding Lemmas -/

/-- Every variable in `natVars` is bound in `ρ` to a `Nat` literal. -/
private def EnvNatOk (natVars : NatSet) (ρ : Env) : Prop :=
  ∀ v, natVars.contains v = true → ∃ n, ρ.get? v = some (.lit (.nat n))

/-- Environments `ρ` and `ρ'` agree on every free variable of `c'`. -/
private def EnvAgreeOn (c' : Code) (ρ ρ' : Env) : Prop :=
  ∀ v, varFreeInCode v c' = true → ρ.get? v = ρ'.get? v

private theorem envNatOk_leaf (ρ : Env) : EnvNatOk .leaf ρ := by
  intro v h
  simp [NatMap.contains, NatMap.get?] at h

private theorem envNatOk_insert {natVars : NatSet} {ρ : Env} {x n : Nat}
    (h : EnvNatOk natVars ρ) :
    EnvNatOk (natVars.insert x) (ρ.insert x (.lit (.nat n))) := by
  intro v hv
  rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with rfl | hv
  · exact ⟨n, by simp [NatMap.get?_insert_self]⟩
  · by_cases hvx : v = x
    · subst hvx; exact ⟨n, by simp [NatMap.get?_insert_self]⟩
    · rw [NatMap.get?_insert_ne _ _ hvx]; exact h v hv

private theorem envNatOk_erase {natVars : NatSet} {ρ : Env} {x : Var} {w : Val}
    (h : EnvNatOk natVars ρ) :
    EnvNatOk (natVars.erase x) (ρ.insert x w) := by
  intro v hv
  rw [natSet_contains_erase, Bool.and_eq_true, bne_iff_ne] at hv
  rw [NatMap.get?_insert_ne _ _ hv.1]
  exact h v hv.2

private theorem bindAll_get?_of_not_mem {ρ : Env} {x : Var} :
    ∀ {xs : List Var} {vs : List Val}, x ∉ xs → (bindAll ρ xs vs).get? x = ρ.get? x
  | [], _, _ => by cases ‹List Val› <;> rfl
  | _ :: _, [], _ => rfl
  | y :: xs, v :: vs, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [bindAll]
    rw [bindAll_get?_of_not_mem hx.2, NatMap.get?_insert_ne _ _ hx.1]

private theorem bindAll_get?_of_mem {ρ₁ ρ₂ : Env} {x : Var} :
    ∀ {xs : List Var} {vs : List Val}, xs.length = vs.length → x ∈ xs →
      (bindAll ρ₁ xs vs).get? x = (bindAll ρ₂ xs vs).get? x
  | [], _, _, hx => by cases hx
  | _ :: _, [], hlen, _ => by simp at hlen
  | y :: xs, v :: vs, hlen, hx => by
    have hlen' : xs.length = vs.length := by simpa using hlen
    simp only [bindAll]
    by_cases hmem : x ∈ xs
    · exact bindAll_get?_of_mem hlen' hmem
    · simp only [List.mem_cons] at hx
      have hxy : x = y := by
        rcases hx with rfl | h
        · rfl
        · exact absurd h hmem
      subst hxy
      rw [bindAll_get?_of_not_mem hmem, bindAll_get?_of_not_mem hmem,
        NatMap.get?_insert_self, NatMap.get?_insert_self]

private theorem envNatOk_bindAll {natVars : NatSet} {ρ : Env} {ps : List Var} {vs : List Val}
    (h : EnvNatOk natVars ρ) :
    EnvNatOk (eraseList natVars ps) (bindAll ρ ps vs) := by
  intro v hv
  obtain ⟨hnot, hmem⟩ := eraseList_contains natVars ps v hv
  rw [bindAll_get?_of_not_mem hnot]
  exact h v hmem

private theorem arg_eval_eq_of_agree {ρ ρ' : Env} {a : Arg}
    (h : ∀ v, varFreeInArg v a = true → ρ.get? v = ρ'.get? v) :
    a.eval ρ = a.eval ρ' := by
  cases a with
  | var x => exact h x (by simp [varFreeInArg])
  | lit _ | erased => rfl

private theorem evalArgs_eq_of_agree {ρ ρ' : Env} :
    ∀ {as : List Arg},
      (∀ v, varFreeInArgs v as = true → ρ.get? v = ρ'.get? v) →
      evalArgs ρ as = evalArgs ρ' as
  | [], _ => rfl
  | a :: as, h => by
    rw [evalArgs_cons, evalArgs_cons]
    have ha : a.eval ρ = a.eval ρ' := arg_eval_eq_of_agree fun v hv =>
      h v (by simp [varFreeInArgs, hv])
    have has : evalArgs ρ as = evalArgs ρ' as := evalArgs_eq_of_agree fun v hv =>
      h v (by simp [varFreeInArgs] at hv ⊢; exact Or.inr hv)
    rw [ha, has]

private theorem evalRhs_eq_of_agree {F : Program} {ρ ρ' : Env} {r : Rhs}
    (h : ∀ v, varFreeInRhs v r = true → ρ.get? v = ρ'.get? v) :
    evalRhs F ρ r = evalRhs F ρ' r := by
  cases r with
  | arg a =>
    simp only [evalRhs_arg]
    rw [arg_eval_eq_of_agree h]
  | ctor ci as =>
    simp only [evalRhs_ctor]
    rw [evalArgs_eq_of_agree h]
  | proj x ci i =>
    simp only [evalRhs_proj]
    rw [h x (by simp [varFreeInRhs])]
  | prim op as =>
    simp only [evalRhs_prim]
    rw [evalArgs_eq_of_agree h]
  | call _ _ => rfl

private theorem knownNatArg_eval {natVars : NatSet} {ρ : Env} {a : Arg}
    (hok : EnvNatOk natVars ρ) (ha : isKnownNatArg natVars a = true) :
    ∃ n, a.eval ρ = some (.lit (.nat n)) := by
  cases a with
  | var x =>
    simp only [isKnownNatArg] at ha
    exact hok x ha
  | lit l =>
    cases l with
    | nat n => exact ⟨n, rfl⟩
    | str _ => simp [isKnownNatArg] at ha
  | erased => simp [isKnownNatArg] at ha

private theorem knownNatArgs_eval {natVars : NatSet} {ρ : Env} :
    ∀ {as : List Arg}, EnvNatOk natVars ρ → as.all (isKnownNatArg natVars) = true →
      ∃ vs ns, evalArgs ρ as = some vs ∧ natArgs vs = some ns ∧ ns.length = as.length
  | [], _, _ => ⟨[], [], rfl, rfl, rfl⟩
  | a :: as, hok, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨n, hn⟩ := knownNatArg_eval hok hall.1
    obtain ⟨vs, ns, hvs, hns, hlen⟩ := knownNatArgs_eval hok hall.2
    refine ⟨.lit (.nat n) :: vs, n :: ns, ?_, ?_, by simp [hlen]⟩
    · rw [evalArgs_cons, hn, hvs]; rfl
    · simp [natArgs, hns]

private theorem totalNatPrim_sem {op : IxCC.Lam.Prim} {ns : List Nat}
    (hop : isTotalNatPrim op = true) (hlen : ns.length = op.arity) :
    ∃ n, op.sem ns = some (.nat n) := by
  cases op with
  | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
  | natLand | natLor | natXor | natShl | natShr =>
    match ns, hlen with
    | [a, b], _ => exact ⟨_, rfl⟩
  | natPred =>
    match ns, hlen with
    | [a], _ => exact ⟨_, rfl⟩
  | word w wop =>
    cases wop with
    | ofNat =>
      match ns, hlen with
      | [a], _ =>
        exact ⟨(IxCC.Src.WordOp.ofNat.eval w a 0).val, by
          simp [IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
            IxCC.Src.WordOp.isDecision]⟩
    | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight
    | complement | neg | decEq | decLt | decLe | toNat | convert _
    | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
    | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
      simp [isTotalNatPrim] at hop
  | natBeq | natBle | natBlt | arr _ =>
    simp [isTotalNatPrim] at hop

private theorem totalBoolPrim_sem {op : IxCC.Lam.Prim} {ns : List Nat}
    (hop : isTotalBoolPrim op = true) (hlen : ns.length = op.arity) :
    ∃ b, op.sem ns = some (.bool b) := by
  cases op with
  | natBeq | natBle | natBlt =>
    match ns, hlen with
    | [a, b], _ => exact ⟨_, rfl⟩
  | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
  | natLand | natLor | natXor | natShl | natShr | natPred | word _ _ | arr _ =>
    simp [isTotalBoolPrim] at hop

private theorem rhsProducesNat_eval {F : Program} {natVars : NatSet} {ρ : Env} {r : Rhs}
    (hok : EnvNatOk natVars ρ) (hp : rhsProducesNat natVars r = true) :
    ∃ n, evalRhs F ρ r = .ok (.lit (.nat n)) := by
  cases r with
  | arg a =>
    obtain ⟨n, hn⟩ := knownNatArg_eval hok hp
    exact ⟨n, by simp [evalRhs_arg, hn, Result.ofOption]⟩
  | prim op as =>
    simp only [rhsProducesNat, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨hop, hlen⟩, hall⟩ := hp
    obtain ⟨vs, ns, hvs, hns, hnsLen⟩ := knownNatArgs_eval hok hall
    obtain ⟨n, hsem⟩ := totalNatPrim_sem hop (hnsLen.trans hlen)
    exact ⟨n, by simp [evalRhs_prim, hvs, primResult, hns, hsem, Result.ofOption]⟩
  | ctor _ _ | proj _ _ _ | call _ _ =>
    simp [rhsProducesNat] at hp

private theorem rhsCanDrop_eval {F : Program} {natVars : NatSet} {ρ : Env} {r : Rhs}
    (hok : EnvNatOk natVars ρ) (hd : rhsCanDrop (hasKnownBools F) natVars r = true) :
    ∃ v, evalRhs F ρ r = .ok v := by
  cases r with
  | arg a =>
    cases a with
    | lit l => exact ⟨.lit l, rfl⟩
    | erased => exact ⟨.erased, rfl⟩
    | var x =>
      simp only [rhsCanDrop] at hd
      obtain ⟨n, hn⟩ := hok x hd
      exact ⟨.lit (.nat n), by simp [evalRhs_arg, Arg.eval, hn, Result.ofOption]⟩
  | prim op as =>
    simp only [rhsCanDrop] at hd
    by_cases hnat : isTotalNatPrim op = true
    · simp only [hnat, ite_true, Bool.and_eq_true, beq_iff_eq] at hd
      obtain ⟨vs, ns, hvs, hns, hnsLen⟩ := knownNatArgs_eval hok hd.2
      obtain ⟨n, hsem⟩ := totalNatPrim_sem hnat (hnsLen.trans hd.1)
      exact ⟨.lit (.nat n), by simp [evalRhs_prim, hvs, primResult, hns, hsem, Result.ofOption]⟩
    · simp only [hnat, Bool.false_eq_true, ite_false] at hd
      by_cases hbool : (hasKnownBools F && isTotalBoolPrim op) = true
      · simp only [hbool, ite_true, Bool.and_eq_true, beq_iff_eq] at hd
        simp only [Bool.and_eq_true, hasKnownBools] at hbool
        obtain ⟨vs, ns, hvs, hns, hnsLen⟩ := knownNatArgs_eval hok hd.2
        obtain ⟨b, hsem⟩ := totalBoolPrim_sem hbool.2 (hnsLen.trans hd.1)
        have hbv : (boolVal F b).isSome = true := by
          cases b
          · exact hbool.1.2
          · exact hbool.1.1
        cases hval : boolVal F b with
        | none => simp [hval] at hbv
        | some bv =>
          exact ⟨bv, by simp [evalRhs_prim, hvs, primResult, hns, hsem, hval, Result.ofOption]⟩
      · simp [hbool] at hd
  | ctor _ _ | proj _ _ _ | call _ _ =>
    simp [rhsCanDrop] at hd

private theorem rhsCanDrop_ne_call {hasBools : Bool} {natVars : NatSet} {r : Rhs}
    (hd : rhsCanDrop hasBools natVars r = true) : ∀ f as, r ≠ .call f as := by
  intro f as heq
  subst heq
  simp [rhsCanDrop] at hd

/-! ## 5. Join-Stack Simulation Relation & Main Equivalence Theorem -/

/-- Pairwise relation between a join-point entry in `F` and its transformed counterpart in
`dcePurePrimFir F`. -/
private def JEntryRel (hasBools : Bool) (e e' : JEntry) : Prop :=
  e.id = e'.id ∧
  e.charged = e'.charged ∧
  e.params = e'.params ∧
  e.isRec = e'.isRec ∧
  ∃ natVars,
    e'.body = dcePurePrimCode hasBools (eraseList natVars e.params) e.body ∧
    EnvNatOk natVars e.env ∧
    (∀ v, v ∉ e.params → varFreeInCode v e'.body = true →
      e.env.get? v = e'.env.get? v)

/-- Lockstep join-point stack relation. -/
private inductive JStackRel (hasBools : Bool) : List JEntry → List JEntry → Prop where
  | nil : JStackRel hasBools [] []
  | cons {e e' : JEntry} {J J' : List JEntry} :
      JEntryRel hasBools e e' → JStackRel hasBools J J' →
      JStackRel hasBools (e :: J) (e' :: J')

private theorem jStackRel_lookupJ {hasBools : Bool} {J J' : List JEntry}
    (hrel : JStackRel hasBools J J') (j : JoinId) :
    (lookupJ j J = none ∧ lookupJ j J' = none) ∨
    (∃ e rest e' rest',
      lookupJ j J = some (e, rest) ∧
      lookupJ j J' = some (e', rest') ∧
      JEntryRel hasBools e e' ∧
      JStackRel hasBools rest rest') := by
  induction hrel with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons e e' J J' he hrest ih =>
    simp only [lookupJ, he.1]
    by_cases hid : e'.id = j
    · simp only [hid, ite_true]
      exact Or.inr ⟨e, J, e', J', rfl, rfl, he, hrest⟩
    · simp only [hid, ite_false]
      exact ih

private theorem jStackRel_after {hasBools : Bool} {e e' : JEntry} {rest rest' : List JEntry}
    (he : JEntryRel hasBools e e') (hrest : JStackRel hasBools rest rest') :
    JStackRel hasBools (e.after rest) (e'.after rest') := by
  obtain ⟨hid, _, hps, hrec, natVars, hbody, hnat, hagree⟩ := he
  unfold JEntry.after
  rw [hrec]
  cases h : e'.isRec with
  | false => exact hrest
  | true => exact .cons ⟨hid, rfl, hps, rfl, natVars, hbody, hnat, hagree⟩ hrest

private theorem evalCall_eq_of_lt {F : Program} {k : Nat}
    (ih : ∀ j < k, ∀ natVars ρ ρ' J J' c,
      EnvNatOk natVars ρ →
      EnvAgreeOn (dcePurePrimCode (hasKnownBools F) natVars c) ρ ρ' →
      JStackRel (hasKnownBools F) J J' →
      eval (dcePurePrimFir F) j ρ' J' (dcePurePrimCode (hasKnownBools F) natVars c) =
        eval F j ρ J c)
    (f : FunId) (vs : List Val) :
    evalCall (dcePurePrimFir F) k f vs = evalCall F k f vs := by
  rw [evalCall_eq, evalCall_eq, dcePurePrimFir_fun?]
  cases hfun : F.fun? f with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, dcePurePrimFun_params]
    by_cases hlen : vs.length = fd.params.length
    · simp only [hlen, ite_true]
      cases k with
      | zero => rfl
      | succ j =>
        simp only [IxCC.Sem.later, dcePurePrimFun]
        exact ih j (Nat.lt_succ_self j) .leaf _ _ [] [] fd.body
          (envNatOk_leaf _) (fun _ _ => rfl) .nil
    · simp only [hlen, ite_false]

private theorem dcePurePrimFir_eval_eq_aux (F : Program) :
    ∀ (k : Nat) (natVars : NatSet) (ρ ρ' : Env) (J J' : List JEntry) (c : Code),
      EnvNatOk natVars ρ →
      EnvAgreeOn (dcePurePrimCode (hasKnownBools F) natVars c) ρ ρ' →
      JStackRel (hasKnownBools F) J J' →
      eval (dcePurePrimFir F) k ρ' J' (dcePurePrimCode (hasKnownBools F) natVars c) =
        eval F k ρ J c := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    have hcall : ∀ f vs, evalCall (dcePurePrimFir F) k f vs = evalCall F k f vs :=
      evalCall_eq_of_lt ihK
    intro natVars ρ ρ' J J' c
    -- Inner strong induction on the evaluator measure `m = c.size + jweight J`.
    suffices hmeas : ∀ (m : Nat) (natVars : NatSet) (ρ ρ' : Env) (J J' : List JEntry) (c : Code),
        c.size + jweight J ≤ m →
        EnvNatOk natVars ρ →
        EnvAgreeOn (dcePurePrimCode (hasKnownBools F) natVars c) ρ ρ' →
        JStackRel (hasKnownBools F) J J' →
        eval (dcePurePrimFir F) k ρ' J' (dcePurePrimCode (hasKnownBools F) natVars c) =
          eval F k ρ J c from
      hmeas (c.size + jweight J) natVars ρ ρ' J J' c (Nat.le_refl _)
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihM =>
      intro natVars ρ ρ' J J' c hm hnat hagree hjrel
      cases c with
      | bind x r body =>
        let natVarsK :=
          if rhsProducesNat natVars r then natVars.insert x else natVars.erase x
        let body' := dcePurePrimCode (hasKnownBools F) natVarsK body
        have hstepDef : dcePurePrimCode (hasKnownBools F) natVars (.bind x r body) =
            if rhsCanDrop (hasKnownBools F) natVars r && !varFreeInCode x body' then body'
            else .bind x r body' := rfl
        rw [hstepDef] at hagree ⊢
        by_cases hdrop : (rhsCanDrop (hasKnownBools F) natVars r && !varFreeInCode x body') = true
        · -- Dead pure binding eliminated!
          simp only [hdrop, ite_true] at hagree ⊢
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          obtain ⟨hcanDrop, hnotFree⟩ := hdrop
          obtain ⟨v, hv⟩ := rhsCanDrop_eval (F := F) hnat hcanDrop
          rw [eval_bindRhs F k ρ J x r body (rhsCanDrop_ne_call hcanDrop), hv, Result.bind_ok]
          have hnatK : EnvNatOk natVarsK (ρ.insert x v) := by
            dsimp only [natVarsK]
            by_cases hp : rhsProducesNat natVars r = true
            · simp only [hp, ite_true]
              obtain ⟨n, hn⟩ := rhsProducesNat_eval (F := F) hnat hp
              rw [hv] at hn
              cases hn
              exact envNatOk_insert hnat
            · simp only [hp, Bool.false_eq_true, ite_false]
              exact envNatOk_erase hnat
          have hagreeK : EnvAgreeOn body' (ρ.insert x v) ρ' := by
            intro z hz
            have hzx : z ≠ x := by
              intro heq; subst heq; rw [hnotFree] at hz; cases hz
            rw [NatMap.get?_insert_ne _ _ hzx]
            exact hagree z hz
          have hlt : body.size + jweight J < m := by
            simp only [Code.size] at hm; omega
          exact ihM (body.size + jweight J) hlt natVarsK (ρ.insert x v) ρ' J J' body
            (Nat.le_refl _) hnatK hagreeK hjrel
        · -- Binding kept!
          simp only [hdrop, Bool.false_eq_true, ite_false] at hagree ⊢
          have hagreeRhs : ∀ z, varFreeInRhs z r = true → ρ.get? z = ρ'.get? z :=
            fun z hz => hagree z (by simp [varFreeInCode, hz])
          have hagreeBody : ∀ v, EnvAgreeOn body' (ρ.insert x v) (ρ'.insert x v) := by
            intro v z hz
            by_cases hzx : z = x
            · subst hzx; simp [NatMap.get?_insert_self]
            · rw [NatMap.get?_insert_ne _ _ hzx, NatMap.get?_insert_ne _ _ hzx]
              exact hagree z (by simp [varFreeInCode, hzx, hz])
          have hlt : body.size + jweight J < m := by
            simp only [Code.size] at hm; omega
          have hnonCall : (∀ f as, r ≠ .call f as) →
              eval (dcePurePrimFir F) k ρ' J' (.bind x r body') =
                eval F k ρ J (.bind x r body) := by
            intro hne
            rw [eval_bindRhs (dcePurePrimFir F) k ρ' J' x r body' hne,
              eval_bindRhs F k ρ J x r body hne,
              dcePurePrimFir_evalRhs,
              ← evalRhs_eq_of_agree hagreeRhs]
            cases hr : evalRhs F ρ r with
            | ok v =>
              simp only [Result.bind_ok]
              have hnatK : EnvNatOk natVarsK (ρ.insert x v) := by
                dsimp only [natVarsK]
                by_cases hp : rhsProducesNat natVars r = true
                · simp only [hp, ite_true]
                  obtain ⟨n, hn⟩ := rhsProducesNat_eval (F := F) hnat hp
                  rw [hr] at hn
                  cases hn
                  exact envNatOk_insert hnat
                · simp only [hp, Bool.false_eq_true, ite_false]
                  exact envNatOk_erase hnat
              exact ihM (body.size + jweight J) hlt natVarsK (ρ.insert x v) (ρ'.insert x v)
                J J' body (Nat.le_refl _) hnatK (hagreeBody v) hjrel
            | timeout | resource _ | trap | stuck => rfl
          cases r with
          | call f as =>
            rw [eval_bindCall, eval_bindCall]
            have hasEq : evalArgs ρ' as = evalArgs ρ as :=
              (evalArgs_eq_of_agree hagreeRhs).symm
            rw [hasEq]
            cases evalArgs ρ as with
            | none => rfl
            | some vs =>
              simp only [Result.ofOption, Result.bind_ok, hcall]
              cases evalCall F k f vs with
              | ok v =>
                simp only [Result.bind_ok]
                have hnatK : EnvNatOk natVarsK (ρ.insert x v) := by
                  simp only [natVarsK, rhsProducesNat, Bool.false_eq_true, ite_false]
                  exact envNatOk_erase hnat
                exact ihM (body.size + jweight J) hlt natVarsK (ρ.insert x v) (ρ'.insert x v)
                  J J' body (Nat.le_refl _) hnatK (hagreeBody v) hjrel
              | timeout | resource _ | trap | stuck => rfl
          | arg _ => exact hnonCall (by intro _ _ h; cases h)
          | ctor _ _ => exact hnonCall (by intro _ _ h; cases h)
          | proj _ _ _ => exact hnonCall (by intro _ _ h; cases h)
          | prim _ _ => exact hnonCall (by intro _ _ h; cases h)
      | jp j ps isRec b body =>
        simp only [dcePurePrimCode] at hagree ⊢
        rw [eval_jp, eval_jp]
        let e : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec }
        let e' : JEntry := {
          id := j, charged := false, env := ρ', params := ps,
          body := dcePurePrimCode (hasKnownBools F) (eraseList natVars ps) b,
          isRec := isRec }
        have heRel : JEntryRel (hasKnownBools F) e e' :=
          ⟨rfl, rfl, rfl, rfl, natVars, rfl, hnat, fun v hvNot hvFree =>
            hagree v (by simp [varFreeInCode]; exact Or.inl ⟨hvNot, hvFree⟩)⟩
        have hagreeBody : EnvAgreeOn (dcePurePrimCode (hasKnownBools F) natVars body) ρ ρ' :=
          fun v hv => hagree v (by simp [varFreeInCode, hv])
        have hlt : body.size + jweight (e :: J) < m := by
          simp only [Code.size, jweight, JEntry.weight, e, Bool.false_eq_true, ite_false] at hm ⊢
          omega
        exact ihM (body.size + jweight (e :: J)) hlt natVars ρ ρ' (e :: J) (e' :: J') body
          (Nat.le_refl _) hnat hagreeBody (.cons heRel hjrel)
      | jmp j as =>
        simp only [dcePurePrimCode] at hagree ⊢
        rw [eval_jmp, eval_jmp]
        rcases jStackRel_lookupJ hjrel j with ⟨hl, hl'⟩ | ⟨e, rest, e', rest', hl, hl', heRel, hrestRel⟩
        · rw [hl, hl']; rfl
        · rw [hl, hl']
          simp only [Result.ofOption, Result.bind_ok]
          have hasEq : evalArgs ρ' as = evalArgs ρ as :=
            (evalArgs_eq_of_agree fun v hv => hagree v (by simpa [varFreeInCode] using hv)).symm
          rw [hasEq]
          cases evalArgs ρ as with
          | none => rfl
          | some vs =>
            simp only [Result.bind_ok, jumpTo]
            obtain ⟨hid, hchg, hps, hrec, natVarsE, hbodyE, hnatE, hagreeE⟩ := heRel
            rw [← hps, ← hchg]
            by_cases hlen : vs.length = e.params.length
            · simp only [hlen, ite_true]
              have hnatBind : EnvNatOk (eraseList natVarsE e.params) (bindAll e.env e.params vs) :=
                envNatOk_bindAll hnatE
              have hagreeBind : EnvAgreeOn e'.body (bindAll e.env e.params vs)
                  (bindAll e'.env e.params vs) := by
                intro v hv
                by_cases hmem : v ∈ e.params
                · exact bindAll_get?_of_mem hlen.symm hmem
                · rw [bindAll_get?_of_not_mem hmem, bindAll_get?_of_not_mem hmem]
                  exact hagreeE v hmem hv
              have hafterRel : JStackRel (hasKnownBools F) (e.after rest) (e'.after rest') :=
                jStackRel_after ⟨hid, hchg, hps, hrec, natVarsE, hbodyE, hnatE, hagreeE⟩ hrestRel
              cases hc : e.charged with
              | true =>
                simp only [ite_true]
                cases k with
                | zero => rfl
                | succ j' =>
                  simp only [IxCC.Sem.later]
                  rw [hbodyE] at hagreeBind ⊢
                  exact ihK j' (Nat.lt_succ_self j') (eraseList natVarsE e.params)
                    (bindAll e.env e.params vs) (bindAll e'.env e.params vs)
                    (e.after rest) (e'.after rest') e.body hnatBind hagreeBind hafterRel
              | false =>
                simp only [Bool.false_eq_true, ite_false]
                have hlt : e.body.size + jweight (e.after rest) < m := by
                  have hjm := jump_measure hl hc
                  simp only [Code.size] at hjm hm
                  omega
                rw [hbodyE] at hagreeBind ⊢
                exact ihM (e.body.size + jweight (e.after rest)) hlt
                  (eraseList natVarsE e.params) (bindAll e.env e.params vs)
                  (bindAll e'.env e.params vs) (e.after rest) (e'.after rest') e.body
                  (Nat.le_refl _) hnatBind hagreeBind hafterRel
            · simp [hlen]
      | case x alts d =>
        simp only [dcePurePrimCode] at hagree ⊢
        rw [eval_case, eval_case, dcePurePrimFir_known]
        have hxEq : ρ'.get? x = ρ.get? x := (hagree x (by simp [varFreeInCode])).symm
        rw [hxEq]
        cases ρ.get? x with
        | none => rfl
        | some v =>
          simp only [Result.ofOption, Result.bind_ok]
          cases v.asCtor F.known with
          | none => rfl
          | some p =>
            obtain ⟨key, _⟩ := p
            have hagreeAlts : ∀ v, varFreeInAlts v (dcePurePrimAlts (hasKnownBools F) natVars alts) = true →
                ρ.get? v = ρ'.get? v :=
              fun v hv => hagree v (by simp [varFreeInCode, hv])
            have hagreeOpt : ∀ v, varFreeInOpt v (dcePurePrimOpt (hasKnownBools F) natVars d) = true →
                ρ.get? v = ρ'.get? v :=
              fun v hv => hagree v (by simp [varFreeInCode, hv])
            have hmAlts : Code.altsSize alts + Code.optSize d + jweight J < m := by
              simp only [Code.size] at hm; omega
            clear hm hagree hxEq
            induction alts with
            | nil =>
              simp only [dcePurePrimAlts]
              rw [evalAlts_nil, evalAlts_nil]
              cases d with
              | none => rfl
              | some dc =>
                simp only [dcePurePrimOpt] at hagreeOpt ⊢
                have hlt : dc.size + jweight J < m := by
                  simp only [Code.altsSize, Code.optSize] at hmAlts; omega
                exact ihM (dc.size + jweight J) hlt natVars ρ ρ' J J' dc
                  (Nat.le_refl _) hnat hagreeOpt hjrel
            | cons alt rest ihA =>
              cases alt with
              | mk key' arm =>
                simp only [dcePurePrimAlts] at hagreeAlts ⊢
                rw [evalAlts_cons, evalAlts_cons]
                by_cases hkey : key' = key
                · simp only [hkey, ite_true]
                  have hlt : arm.size + jweight J < m := by
                    simp only [Code.altsSize] at hmAlts; omega
                  have hagreeArm : EnvAgreeOn (dcePurePrimCode (hasKnownBools F) natVars arm) ρ ρ' :=
                    fun v hv => hagreeAlts v (by simp [varFreeInAlts, hv])
                  exact ihM (arm.size + jweight J) hlt natVars ρ ρ' J J' arm
                    (Nat.le_refl _) hnat hagreeArm hjrel
                · simp only [hkey, ite_false]
                  have hagreeRest : ∀ v, varFreeInAlts v (dcePurePrimAlts (hasKnownBools F) natVars rest) = true →
                      ρ.get? v = ρ'.get? v :=
                    fun v hv => hagreeAlts v (by simp [varFreeInAlts, hv])
                  have hmRest : Code.altsSize rest + Code.optSize d + jweight J < m := by
                    simp only [Code.altsSize] at hmAlts; omega
                  exact ihA hagreeRest hmRest
      | ret a =>
        simp only [dcePurePrimCode] at hagree ⊢
        rw [eval_ret, eval_ret]
        rw [arg_eval_eq_of_agree (fun v hv => (hagree v (by simpa [varFreeInCode] using hv)).symm)]
      | tcall f as =>
        simp only [dcePurePrimCode] at hagree ⊢
        rw [eval_tcall, eval_tcall]
        have hasEq : evalArgs ρ' as = evalArgs ρ as :=
          (evalArgs_eq_of_agree fun v hv => hagree v (by simpa [varFreeInCode] using hv)).symm
        rw [hasEq]
        cases evalArgs ρ as with
        | none => rfl
        | some vs => simp only [Result.ofOption, Result.bind_ok, hcall]
      | trap =>
        simp only [dcePurePrimCode]
        rw [eval_trap, eval_trap]

/-- **Exact Semantic Equivalence of `dcePurePrimFir`**:
for every `IxCC.Fir.Program`, clock `k`, function id `f`, and arguments `vs`,
`dcePurePrimFir F` evaluates to the exact same `Result Val` as `F`. -/
theorem dcePurePrimFir_evalCall_eq (F : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall (dcePurePrimFir F) k f vs = evalCall F k f vs :=
  evalCall_eq_of_lt (fun j _ => dcePurePrimFir_eval_eq_aux F j) f vs

/-- **Backward Soundness of `dcePurePrimFir`** (one-line bridge for `Backward.lean`):
any successful call in `dcePurePrimFir F` witnesses an identical successful call in `F`. -/
theorem dcePurePrimFir_evalCall_backward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {w : Val}
    (h : evalCall (dcePurePrimFir F) k f vs = .ok w) :
    ∃ k', evalCall F k' f vs = .ok w :=
  ⟨k, by rwa [← dcePurePrimFir_evalCall_eq F k f vs]⟩

/-- **Forward Completeness of `dcePurePrimFir`**:
any successful call in `F` succeeds with the exact same value and clock in `dcePurePrimFir F`. -/
theorem dcePurePrimFir_evalCall_forward {F : Program} {k : Nat} {f : FunId}
    {vs : List Val} {w : Val}
    (h : evalCall F k f vs = .ok w) :
    evalCall (dcePurePrimFir F) k f vs = .ok w := by
  rwa [dcePurePrimFir_evalCall_eq]

/-- Exact equivalence for `IxCC.Fir.run`. -/
theorem dcePurePrimFir_run_eq (F : Program) (k : Nat) (f : FunId) (args : List Val) :
    run (dcePurePrimFir F) k f args = run F k f args :=
  dcePurePrimFir_evalCall_eq F k f args

/-- Backward soundness for `IxCC.Fir.run`. -/
theorem dcePurePrimFir_run_backward {F : Program} {k : Nat} {f : FunId}
    {args : List Val} {w : Val}
    (h : run (dcePurePrimFir F) k f args = .ok w) :
    ∃ k', run F k' f args = .ok w :=
  dcePurePrimFir_evalCall_backward h

/-! ## 6. Reduction Sanity Checks (`rfl` — zero `native_decide`) -/

/-- Direct dead `let _ := Nat.pow 2 64` is eliminated cleanly without evaluating `2 ^ 64`. -/
example :
    dcePurePrimCode false .leaf
      (.bind 0 (.prim .natPow [.lit (.nat 2), .lit (.nat 64)]) (.ret (.lit (.nat 42)))) =
    .ret (.lit (.nat 42)) := rfl

/-- Chained dead `let a := 2; let b := 64; let _ := Nat.pow a b` is eliminated in one pass. -/
example :
    dcePurePrimCode false .leaf
      (.bind 0 (.arg (.lit (.nat 2)))
        (.bind 1 (.arg (.lit (.nat 64)))
          (.bind 2 (.prim .natPow [.var 0, .var 1])
            (.ret (.lit (.nat 42)))))) =
    .ret (.lit (.nat 42)) := rfl

/-- A live `Nat.pow` binding is preserved. -/
example :
    dcePurePrimCode false .leaf
      (.bind 0 (.prim .natPow [.lit (.nat 2), .lit (.nat 8)]) (.ret (.var 0))) =
    .bind 0 (.prim .natPow [.lit (.nat 2), .lit (.nat 8)]) (.ret (.var 0)) := rfl

end IxCCAiur.Mutable
