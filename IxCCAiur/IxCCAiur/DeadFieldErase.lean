import IxCC.Fir.Proof.Mono
import IxCC.Src.Proof.NatMap
import Std.Data.HashSet

/-! # Certified Dead-Field / `Squash` Erasure (`IxCCAiur.DeadFieldErase`)

Zero-TCB certified FIR-to-FIR pass that erases constructor fields that are never
projected anywhere in a `Fir.Program` (such as `Squash BinderDisplay` in
`Ix.Kernel.BinderMeta`, `Squash Name` in `Ix.Kernel.LetMeta`, and other unread
metadata fields), replacing them with `Arg.erased` (`Shape.irr`, 0 field words!).

## Architecture (Zero TCB)

1. **Certified syntactic checker & rewriter (`eraseProgram?`)**:
   Given any untrusted dead-field predicate `isDead : Key.CtorKey → Nat → Bool`,
   `eraseProgram? P isDead` verifies fail-closed that:
   * No `.proj _ c i` anywhere in `P` projects a field with `isDead c i = true`.
   * No `.prim op _` in `P` is an array primitive (`op.isArr = false`).
   * Every `.var v` replaced by `.erased` at a dead field of `.ctor c as` is in
     scope (`bound.contains v = true`), so original evaluation of `as` cannot get
     stuck on an unbound variable.

2. **Machine-checked backward simulation (`evalCall_deadFieldErase`)**:
   Under the structural value relation `ValRel isDead`, any successful evaluation
   `Fir.evalCall P' k f vs' = .ok v'` on related inputs `ValListRel isDead vs' vs`
   implies `∃ v, Fir.evalCall P k f vs = .ok v ∧ ValRel isDead v' v`.
   For flat return values (`.lit l`, `.erased`, or nullary `.ctor c []` such as `Bool`),
   `ValRel isDead v' v` collapses immediately to exact equality `v' = v`
   (`evalCall_deadFieldErase_lit`, `evalCall_deadFieldErase_nullary`).

3. **Untrusted planner (`planDeadFields`, `runDeadFieldErase`)**:
   Scans `P` for all live `.proj` sites, collects constructed non-pinned `(CtorKey, fieldIdx)`
   pairs with zero projections, and validates the resulting rewrite fail-closed through
   `eraseProgram?`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.DeadFieldErase

open IxCC.Fir
open IxCC.Key (CtorKey)
open IxCC.Sem (Result later)

/-! ## 1. Certified Rewriter (`eraseProgram?`) -/

/-- Erase dead fields in a constructor argument list, checking every erased
variable is in `bound`. -/
def eraseCtorArgs? (isDead : CtorKey → Nat → Bool) (bound : List Var)
    (key : CtorKey) : Nat → List Arg → Option (List Arg)
  | _, [] => some []
  | i, a :: rest => do
    let rest' ← eraseCtorArgs? isDead bound key (i + 1) rest
    if isDead key i then
      match a with
      | .var x => if bound.contains x then some (.erased :: rest') else none
      | .lit _ | .erased => some (.erased :: rest')
    else
      some (a :: rest')

/-- Check and rewrite one FIR right-hand side. -/
def eraseRhs? (isDead : CtorKey → Nat → Bool) (bound : List Var) : Rhs → Option Rhs
  | .arg a => some (.arg a)
  | .ctor c as => (eraseCtorArgs? isDead bound c.key 0 as).map (.ctor c)
  | .proj x c i => if isDead c i then none else some (.proj x c i)
  | .prim op as => if op.isArr then none else some (.prim op as)
  | .call f as => some (.call f as)

mutual

/-- Check and rewrite a FIR `Code` block, tracking in-scope variables `bound`. -/
def eraseCode? (isDead : CtorKey → Nat → Bool) (bound : List Var) : Code → Option Code
  | .bind x r k => do
    let r' ← eraseRhs? isDead bound r
    let k' ← eraseCode? isDead (x :: bound) k
    some (.bind x r' k')
  | .jp j ps isRec b k => do
    let b' ← eraseCode? isDead (ps ++ bound) b
    let k' ← eraseCode? isDead bound k
    some (.jp j ps isRec b' k')
  | .jmp j as => some (.jmp j as)
  | .case x alts d => do
    let alts' ← eraseAlts? isDead bound alts
    let d' ← eraseOpt? isDead bound d
    some (.case x alts' d')
  | .ret a => some (.ret a)
  | .tcall f as => some (.tcall f as)
  | .trap => some .trap

def eraseAlts? (isDead : CtorKey → Nat → Bool) (bound : List Var) :
    List Alt → Option (List Alt)
  | [] => some []
  | .mk k b :: rest => do
    let b' ← eraseCode? isDead bound b
    let rest' ← eraseAlts? isDead bound rest
    some (.mk k b' :: rest')

def eraseOpt? (isDead : CtorKey → Nat → Bool) (bound : List Var) :
    Option Code → Option (Option Code)
  | none => some none
  | some c => (eraseCode? isDead bound c).map some

end

/-- Rewrite one FIR function. -/
def eraseFun? (isDead : CtorKey → Nat → Bool) (fd : Fun) : Option Fun :=
  (eraseCode? isDead (fd.params.map Prod.fst) fd.body).map fun body' => { fd with body := body' }

private def eraseFunList? (isDead : CtorKey → Nat → Bool) :
    List (FunId × Fun) → Option (Src.NatMap Fun)
  | [] => some .leaf
  | (f, fd) :: rest => do
    let fd' ← eraseFun? isDead fd
    let m ← eraseFunList? isDead rest
    some (m.insert f fd')

/-- Certified whole-program dead-field erasure. Returns `some P'` only if every
function passes the fail-closed projection/scope/array-free checks. -/
def eraseProgram? (P : Program) (isDead : CtorKey → Nat → Bool) : Option Program := do
  let funs' ← eraseFunList? isDead P.funList
  some { P with funs := funs' }

/-! ## 2. Structural Properties of `eraseProgram?` -/

theorem eraseCtorArgs?_length {isDead : CtorKey → Nat → Bool} {bound : List Var} {key : CtorKey} :
    ∀ {idx : Nat} {as as' : List Arg},
      eraseCtorArgs? isDead bound key idx as = some as' → as'.length = as.length
  | _, [], _, h => by simp [eraseCtorArgs?] at h; subst h; rfl
  | idx, a :: rest, as', h => by
    unfold eraseCtorArgs? at h
    cases hr : eraseCtorArgs? isDead bound key (idx + 1) rest with
    | none => simp [hr] at h
    | some rest' =>
      simp only [hr, bind, Option.bind] at h
      have ih := eraseCtorArgs?_length hr
      by_cases hd : isDead key idx = true
      · simp only [hd, ↓reduceIte] at h
        cases a with
        | var x =>
          by_cases hmem : bound.contains x = true
          · simp only [hmem, ↓reduceIte, Option.some.injEq] at h; subst h; simp [ih]
          · have hmf : bound.contains x = false := Bool.eq_false_iff.mpr hmem
            simp only [hmf, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | lit _ | erased =>
          simp only [Option.some.injEq] at h; subst h; simp [ih]
      · have hdf : isDead key idx = false := Bool.eq_false_iff.mpr hd
        simp only [hdf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [ih]

mutual

theorem eraseCode?_size {isDead : CtorKey → Nat → Bool} :
    ∀ {bound : List Var} {c c' : Code}, eraseCode? isDead bound c = some c' → c'.size = c.size
  | bound, .bind x r k, c', h => by
    unfold eraseCode? at h
    cases hr : eraseRhs? isDead bound r with
    | none => simp [hr] at h
    | some r' =>
      simp only [hr, bind, Option.bind] at h
      cases hk : eraseCode? isDead (x :: bound) k with
      | none => simp [hk] at h
      | some k' =>
        simp only [hk, Option.some.injEq] at h; subst h
        simp [Code.size, eraseCode?_size hk]
  | bound, .jp j ps isRec b k, c', h => by
    unfold eraseCode? at h
    cases hb : eraseCode? isDead (ps ++ bound) b with
    | none => simp [hb] at h
    | some b' =>
      simp only [hb, bind, Option.bind] at h
      cases hk : eraseCode? isDead bound k with
      | none => simp [hk] at h
      | some k' =>
        simp only [hk, Option.some.injEq] at h; subst h
        simp [Code.size, eraseCode?_size hb, eraseCode?_size hk]
  | _, .jmp _ _, _, h => by simp [eraseCode?] at h; subst h; rfl
  | bound, .case x alts d, c', h => by
    unfold eraseCode? at h
    cases ha : eraseAlts? isDead bound alts with
    | none => simp [ha] at h
    | some alts' =>
      simp only [ha, bind, Option.bind] at h
      cases hd : eraseOpt? isDead bound d with
      | none => simp [hd] at h
      | some d' =>
        simp only [hd, Option.some.injEq] at h; subst h
        simp [Code.size, eraseAlts?_size ha, eraseOpt?_size hd]
  | _, .ret _, _, h => by simp [eraseCode?] at h; subst h; rfl
  | _, .tcall _ _, _, h => by simp [eraseCode?] at h; subst h; rfl
  | _, .trap, _, h => by simp [eraseCode?] at h; subst h; rfl

theorem eraseAlts?_size {isDead : CtorKey → Nat → Bool} :
    ∀ {bound : List Var} {alts alts' : List Alt},
      eraseAlts? isDead bound alts = some alts' → Code.altsSize alts' = Code.altsSize alts
  | _, [], _, h => by simp [eraseAlts?] at h; subst h; rfl
  | bound, .mk k b :: rest, alts', h => by
    unfold eraseAlts? at h
    cases hb : eraseCode? isDead bound b with
    | none => simp [hb] at h
    | some b' =>
      simp only [hb, bind, Option.bind] at h
      cases hr : eraseAlts? isDead bound rest with
      | none => simp [hr] at h
      | some rest' =>
        simp only [hr, Option.some.injEq] at h; subst h
        simp [Code.altsSize, eraseCode?_size hb, eraseAlts?_size hr]

theorem eraseOpt?_size {isDead : CtorKey → Nat → Bool} :
    ∀ {bound : List Var} {d d' : Option Code},
      eraseOpt? isDead bound d = some d' → Code.optSize d' = Code.optSize d
  | _, none, _, h => by simp [eraseOpt?] at h; subst h; rfl
  | bound, some c, d', h => by
    unfold eraseOpt? at h
    cases hc : eraseCode? isDead bound c with
    | none => simp [hc] at h
    | some c' =>
      simp only [hc, Option.map_some, Option.some.injEq] at h; subst h
      simp [Code.optSize, eraseCode?_size hc]

end

private theorem eraseFunList?_get? {isDead : CtorKey → Nat → Bool} :
    ∀ {xs : List (FunId × Fun)} {m : Src.NatMap Fun} {f : FunId} {fd' : Fun},
      eraseFunList? isDead xs = some m →
      m.get? f = some fd' →
      ∃ fd, (f, fd) ∈ xs ∧ eraseFun? isDead fd = some fd'
  | [], m, f, fd', h, hget => by
    simp only [eraseFunList?, Option.some.injEq] at h
    subst h; simp [Src.NatMap.get?] at hget
  | (g, gd) :: rest, m, f, fd', h, hget => by
    unfold eraseFunList? at h
    cases hgd : eraseFun? isDead gd with
    | none => simp [hgd] at h
    | some gd' =>
      simp only [hgd, bind, Option.bind] at h
      cases hrest : eraseFunList? isDead rest with
      | none => simp [hrest] at h
      | some mRest =>
        simp only [hrest, Option.some.injEq] at h
        subst h
        rw [Src.NatMap.get?_insert] at hget
        by_cases hfg : f = g
        · subst hfg
          simp only [↓reduceIte, Option.some.injEq] at hget
          subst hget
          exact ⟨gd, List.mem_cons_self, hgd⟩
        · simp only [hfg, ↓reduceIte] at hget
          obtain ⟨fd, hmem, he⟩ := eraseFunList?_get? hrest hget
          exact ⟨fd, List.mem_cons_of_mem _ hmem, he⟩

theorem eraseProgram?_spec {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (h : eraseProgram? P isDead = some P') :
    P'.known = P.known ∧
    P'.ctors = P.ctors ∧
    P'.exports = P.exports ∧
    P'.size = P.size ∧
    ∀ f fd', P'.fun? f = some fd' → ∃ fd, P.fun? f = some fd ∧ eraseFun? isDead fd = some fd' := by
  unfold eraseProgram? at h
  cases hm : eraseFunList? isDead P.funList with
  | none => simp [hm] at h
  | some funs' =>
    simp only [hm, bind, Option.bind, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, fun f fd' hget => ?_⟩
    obtain ⟨fd, hmem, he⟩ := eraseFunList?_get? hm hget
    simp only [Program.funList, List.mem_filterMap, List.mem_range] at hmem
    obtain ⟨g, _, hpf⟩ := hmem
    cases hpg : P.fun? g with
    | none => simp [hpg] at hpf
    | some gd =>
      simp only [hpg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpf
      obtain ⟨rfl, rfl⟩ := hpf
      exact ⟨gd, hpg, he⟩

/-! ## 3. Value, Environment, and Join-Stack Simulation Relations -/

mutual

/-- Structural value simulation: related values have identical literals, identical
constructors, and equal field counts where each field is either erased at a dead
index (`isDead c.key i = true`) or recursively related. -/
inductive ValRel (isDead : CtorKey → Nat → Bool) : Val → Val → Prop where
  | lit (l : Lam.Lit) : ValRel isDead (.lit l) (.lit l)
  | erased : ValRel isDead .erased .erased
  | ctor (c : CtorInfo) (fs' fs : List Val)
      (hfields : FieldListRel isDead c.key 0 fs' fs) :
      ValRel isDead (.ctor c fs') (.ctor c fs)

/-- Positional constructor-field relation starting at field index `idx`. -/
inductive FieldListRel (isDead : CtorKey → Nat → Bool) :
    CtorKey → Nat → List Val → List Val → Prop where
  | nil (key : CtorKey) (idx : Nat) : FieldListRel isDead key idx [] []
  | consDead {key : CtorKey} {idx : Nat} {v : Val} {tl' tl : List Val}
      (hd : isDead key idx = true)
      (htl : FieldListRel isDead key (idx + 1) tl' tl) :
      FieldListRel isDead key idx (.erased :: tl') (v :: tl)
  | consRel {key : CtorKey} {idx : Nat} {v' v : Val} {tl' tl : List Val}
      (hv : ValRel isDead v' v)
      (htl : FieldListRel isDead key (idx + 1) tl' tl) :
      FieldListRel isDead key idx (v' :: tl') (v :: tl)

end

mutual

theorem ValRel.refl (isDead : CtorKey → Nat → Bool) : ∀ v : Val, ValRel isDead v v
  | .lit l => .lit l
  | .erased => .erased
  | .ctor c fs => .ctor c fs fs (FieldListRel.refl isDead c.key 0 fs)

theorem FieldListRel.refl (isDead : CtorKey → Nat → Bool) (key : CtorKey) :
    ∀ (idx : Nat) (fs : List Val), FieldListRel isDead key idx fs fs
  | idx, [] => .nil key idx
  | idx, v :: vs => .consRel (ValRel.refl isDead v) (FieldListRel.refl isDead key (idx + 1) vs)

end

theorem FieldListRel.length_eq {isDead : CtorKey → Nat → Bool} {key : CtorKey} :
    ∀ {idx : Nat} {fs' fs : List Val}, FieldListRel isDead key idx fs' fs → fs'.length = fs.length
  | _, _, _, .nil _ _ => rfl
  | _, _, _, .consDead _ htl => congrArg Nat.succ htl.length_eq
  | _, _, _, .consRel _ htl => congrArg Nat.succ htl.length_eq

theorem FieldListRel.getElem?_rel {isDead : CtorKey → Nat → Bool} {key : CtorKey} :
    ∀ {idx i : Nat} {fs' fs : List Val} {fv' : Val},
      FieldListRel isDead key idx fs' fs →
      fs'[i]? = some fv' →
      isDead key (idx + i) = false →
      ∃ fv, fs[i]? = some fv ∧ ValRel isDead fv' fv
  | _, _, _, _, _, .nil _ _, hgi, _ => by cases hgi
  | idx, 0, _, _, _, .consDead hd _, _, hnd => by simp [hd] at hnd
  | idx, i + 1, _, _, _, .consDead _ htl, hgi, hnd => by
    simp only [List.getElem?_cons_succ] at hgi ⊢
    exact htl.getElem?_rel hgi (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hnd)
  | _, 0, _, _, _, .consRel hv _, hgi, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi
    subst hgi
    exact ⟨_, rfl, hv⟩
  | idx, i + 1, _, _, _, .consRel _ htl, hgi, hnd => by
    simp only [List.getElem?_cons_succ] at hgi ⊢
    exact htl.getElem?_rel hgi (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hnd)

/-- Elementwise `ValRel` relation on argument lists. -/
inductive ValListRel (isDead : CtorKey → Nat → Bool) : List Val → List Val → Prop where
  | nil : ValListRel isDead [] []
  | cons {v' v : Val} {vs' vs : List Val} :
      ValRel isDead v' v → ValListRel isDead vs' vs → ValListRel isDead (v' :: vs') (v :: vs)

theorem ValListRel.length_eq {isDead : CtorKey → Nat → Bool} :
    ∀ {vs' vs : List Val}, ValListRel isDead vs' vs → vs'.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ htl => congrArg Nat.succ htl.length_eq

theorem ValListRel.refl (isDead : CtorKey → Nat → Bool) :
    ∀ vs : List Val, ValListRel isDead vs vs
  | [] => .nil
  | v :: vs => .cons (ValRel.refl isDead v) (ValListRel.refl isDead vs)

theorem ValRel.eq_of_lit {isDead : CtorKey → Nat → Bool} {l : Lam.Lit} {v : Val}
    (h : ValRel isDead (.lit l) v) : v = .lit l := by
  cases h; rfl

theorem ValRel.eq_of_erased {isDead : CtorKey → Nat → Bool} {v : Val}
    (h : ValRel isDead .erased v) : v = .erased := by
  cases h; rfl

theorem ValRel.eq_of_nullary {isDead : CtorKey → Nat → Bool} {c : CtorInfo} {v : Val}
    (h : ValRel isDead (.ctor c []) v) : v = .ctor c [] := by
  cases h with
  | ctor _ _ fs hfields =>
    cases hfields; rfl

/-- Environment relation: every bound variable has a value in `ρ`, and every variable
defined in `ρ'` is also defined in `ρ` with a `ValRel`-related value. -/
def EnvRel (isDead : CtorKey → Nat → Bool) (bound : List Var) (ρ' ρ : Env) : Prop :=
  (∀ x, x ∈ bound → ∃ v, ρ.get? x = some v) ∧
  (∀ x v', ρ'.get? x = some v' → ∃ v, ρ.get? x = some v ∧ ValRel isDead v' v)

theorem EnvRel.insert {isDead : CtorKey → Nat → Bool} {bound : List Var} {ρ' ρ : Env}
    (h : EnvRel isDead bound ρ' ρ) (x : Var) {v' v : Val} (hv : ValRel isDead v' v) :
    EnvRel isDead (x :: bound) (ρ'.insert x v') (ρ.insert x v) := by
  refine ⟨fun y hy => ?_, fun y w' hget => ?_⟩
  · rw [Src.NatMap.get?_insert]
    by_cases hyx : y = x
    · subst hyx; exact ⟨v, by simp⟩
    · simp only [hyx, ↓reduceIte]
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact absurd rfl hyx
      · exact h.1 y hmem
  · rw [Src.NatMap.get?_insert] at hget ⊢
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, Option.some.injEq] at hget ⊢
      subst hget
      exact ⟨v, rfl, hv⟩
    · simp only [hyx, ↓reduceIte] at hget ⊢
      exact h.2 y w' hget

theorem EnvRel.bindAll {isDead : CtorKey → Nat → Bool} :
    ∀ {bound : List Var} {ps : List Var} {vs' vs : List Val} {ρ' ρ : Env},
      EnvRel isDead bound ρ' ρ →
      ValListRel isDead vs' vs →
      vs'.length = ps.length →
      EnvRel isDead (ps ++ bound) (Fir.bindAll ρ' ps vs') (Fir.bindAll ρ ps vs)
  | _, [], [], [], _, _, h, _, _ => h
  | _, [], _ :: _, _, _, _, _, _, hlen => by simp at hlen
  | _, _ :: _, [], _, _, _, _, _, hlen => by simp at hlen
  | bound, p :: ps, v' :: vs', v :: vs, ρ', ρ, h, hrel, hlen => by
    cases hrel with
    | cons hv htl =>
      have hlen' : vs'.length = ps.length := by simpa using hlen
      have h1 := EnvRel.bindAll (h.insert p hv) htl hlen'
      refine ⟨fun x hx => h1.1 x ?_, h1.2⟩
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with (rfl | hps) | hb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hps
      · exact Or.inr (Or.inr hb)

theorem EnvRel.empty (isDead : CtorKey → Nat → Bool) :
    EnvRel isDead [] .leaf .leaf :=
  ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- Join-stack relation: matching entries have identical ids, `charged`, `params`,
`isRec`, `eraseCode?`-related bodies, and `EnvRel`-related closure environments. -/
inductive JStackRel (isDead : CtorKey → Nat → Bool) :
    List JEntry → List JEntry → Prop where
  | nil : JStackRel isDead [] []
  | cons {e' e : JEntry} {J' J : List JEntry} {bound : List Var}
      (hid : e'.id = e.id)
      (hch : e'.charged = e.charged)
      (hps : e'.params = e.params)
      (hrec : e'.isRec = e.isRec)
      (henv : EnvRel isDead bound e'.env e.env)
      (hbody : eraseCode? isDead (e.params ++ bound) e.body = some e'.body)
      (hrest : JStackRel isDead J' J) :
      JStackRel isDead (e' :: J') (e :: J)

theorem JStackRel.jweight_eq {isDead : CtorKey → Nat → Bool} :
    ∀ {J' J : List JEntry}, JStackRel isDead J' J → jweight J' = jweight J
  | [], [], .nil => rfl
  | e' :: _, e :: _, .cons _ hch _ _ _ hbody hrest => by
    simp only [jweight, JEntry.weight, hch, eraseCode?_size hbody, hrest.jweight_eq]

private theorem lookupJ_rel {isDead : CtorKey → Nat → Bool} {j : JoinId} :
    ∀ {J' J : List JEntry} {e' : JEntry} {rest' : List JEntry},
      JStackRel isDead J' J →
      lookupJ j J' = some (e', rest') →
      ∃ e rest bound,
        lookupJ j J = some (e, rest) ∧
        e'.id = e.id ∧ e'.charged = e.charged ∧ e'.params = e.params ∧ e'.isRec = e.isRec ∧
        EnvRel isDead bound e'.env e.env ∧
        eraseCode? isDead (e.params ++ bound) e.body = some e'.body ∧
        JStackRel isDead rest' rest
  | [], [], _, _, .nil, h => by simp [lookupJ] at h
  | e' :: J', e :: J, _, _, .cons hid hch hps hrec henv hbody hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e, J, _, rfl, hid, hch, hps, hrec, henv, hbody, hrest⟩
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_rel hrest h

/-! ## 4. Helper Lemmas for Arguments, Primitives, and Right-Hand Sides -/

private theorem evalArg_rel {isDead : CtorKey → Nat → Bool} {bound : List Var} {ρ' ρ : Env}
    (henv : EnvRel isDead bound ρ' ρ) {a : Arg} {v' : Val}
    (he : a.eval ρ' = some v') :
    ∃ v, a.eval ρ = some v ∧ ValRel isDead v' v := by
  cases a with
  | var x => exact henv.2 x v' he
  | lit l =>
    simp only [Arg.eval, Option.some.injEq] at he; subst he
    exact ⟨.lit l, rfl, .lit l⟩
  | erased =>
    simp only [Arg.eval, Option.some.injEq] at he; subst he
    exact ⟨.erased, rfl, .erased⟩

private theorem evalArgs_rel {isDead : CtorKey → Nat → Bool} {bound : List Var} {ρ' ρ : Env}
    (henv : EnvRel isDead bound ρ' ρ) :
    ∀ {as : List Arg} {vs' : List Val},
      evalArgs ρ' as = some vs' →
      ∃ vs, evalArgs ρ as = some vs ∧ ValListRel isDead vs' vs
  | [], vs', h => by
    simp only [evalArgs, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil⟩
  | a :: as, vs', h => by
    unfold evalArgs at h
    cases ha : a.eval ρ' with
    | none => simp [ha] at h
    | some v' =>
      simp only [ha] at h
      cases htl : evalArgs ρ' as with
      | none => simp [htl] at h
      | some tl' =>
        simp only [htl, Option.some.injEq] at h; subst h
        obtain ⟨v, hav, hvr⟩ := evalArg_rel henv ha
        obtain ⟨tl, htlv, htlr⟩ := evalArgs_rel henv htl
        exact ⟨v :: tl, by simp [evalArgs, hav, htlv], .cons hvr htlr⟩

private theorem evalArgs_eraseCtorArgs? {isDead : CtorKey → Nat → Bool} {bound : List Var}
    {ρ' ρ : Env} (henv : EnvRel isDead bound ρ' ρ) {key : CtorKey} :
    ∀ {idx : Nat} {as as' : List Arg} {vs' : List Val},
      eraseCtorArgs? isDead bound key idx as = some as' →
      evalArgs ρ' as' = some vs' →
      ∃ vs, evalArgs ρ as = some vs ∧ FieldListRel isDead key idx vs' vs
  | idx, [], _, vs', h, hev => by
    simp only [eraseCtorArgs?, Option.some.injEq] at h; subst h
    simp only [evalArgs, Option.some.injEq] at hev; subst hev
    exact ⟨[], rfl, .nil key idx⟩
  | idx, a :: rest, as', vs', h, hev => by
    unfold eraseCtorArgs? at h
    cases hr : eraseCtorArgs? isDead bound key (idx + 1) rest with
    | none => simp [hr] at h
    | some rest' =>
      simp only [hr, bind, Option.bind] at h
      by_cases hd : isDead key idx = true
      · simp only [hd, ↓reduceIte] at h
        have ⟨haExist, has'Eq⟩ : (∃ v, a.eval ρ = some v) ∧ as' = .erased :: rest' := by
          cases a with
          | var x =>
            by_cases hmem : bound.contains x = true
            · simp only [hmem, ↓reduceIte, Option.some.injEq] at h
              exact ⟨henv.1 x (List.contains_iff_mem.mp hmem), h.symm⟩
            · have hmf : bound.contains x = false := Bool.eq_false_iff.mpr hmem
              simp only [hmf, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | lit l =>
            simp only [Option.some.injEq] at h
            exact ⟨⟨.lit l, rfl⟩, h.symm⟩
          | erased =>
            simp only [Option.some.injEq] at h
            exact ⟨⟨.erased, rfl⟩, h.symm⟩
        subst has'Eq
        unfold evalArgs at hev
        simp only [Arg.eval] at hev
        cases htl : evalArgs ρ' rest' with
        | none => simp [htl] at hev
        | some tl' =>
          simp only [htl, Option.some.injEq] at hev; subst hev
          obtain ⟨v, hav⟩ := haExist
          obtain ⟨tl, htlv, hfields⟩ := evalArgs_eraseCtorArgs? henv hr htl
          exact ⟨v :: tl, by simp [evalArgs, hav, htlv], .consDead hd hfields⟩
      · have hdf : isDead key idx = false := Bool.eq_false_iff.mpr hd
        simp only [hdf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        unfold evalArgs at hev
        cases ha : a.eval ρ' with
        | none => simp [ha] at hev
        | some v' =>
          simp only [ha] at hev
          cases htl : evalArgs ρ' rest' with
          | none => simp [htl] at hev
          | some tl' =>
            simp only [htl, Option.some.injEq] at hev; subst hev
            obtain ⟨v, hav, hvr⟩ := evalArg_rel henv ha
            obtain ⟨tl, htlv, hfields⟩ := evalArgs_eraseCtorArgs? henv hr htl
            exact ⟨v :: tl, by simp [evalArgs, hav, htlv], .consRel hvr hfields⟩

private theorem natArgs_of_valRel {isDead : CtorKey → Nat → Bool} :
    ∀ {vs' vs : List Val} {ns : List Nat},
      ValListRel isDead vs' vs →
      natArgs vs' = some ns →
      natArgs vs = some ns
  | [], [], ns, .nil, h => h
  | v' :: vs', v :: vs, ns, .cons hv htl, h => by
    cases v' with
    | lit l =>
      cases l with
      | nat n =>
        obtain rfl := hv.eq_of_lit
        simp only [natArgs] at h ⊢
        cases hrest : natArgs vs' with
        | none => simp [hrest] at h
        | some ms =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h
          rw [natArgs_of_valRel htl hrest]
          simp only [Option.map_some, h]
      | str _ => simp [natArgs] at h
    | ctor _ _ | erased => simp [natArgs] at h

private theorem evalRhs_rel {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hknown : P'.known = P.known) (hctors : P'.ctors = P.ctors)
    {bound : List Var} {ρ' ρ : Env} (henv : EnvRel isDead bound ρ' ρ)
    {r r' : Rhs} {v' : Val}
    (hr : eraseRhs? isDead bound r = some r')
    (hev : evalRhs P' ρ' r' = .ok v') :
    ∃ v, evalRhs P ρ r = .ok v ∧ ValRel isDead v' v := by
  cases r with
  | arg a =>
    simp only [eraseRhs?, Option.some.injEq] at hr; subst hr
    simp only [evalRhs] at hev ⊢
    cases ha : a.eval ρ' with
    | none => simp [ha, Result.ofOption] at hev
    | some w' =>
      simp only [ha, Result.ofOption, Result.ok.injEq] at hev; subst hev
      obtain ⟨w, haw, hwr⟩ := evalArg_rel henv ha
      exact ⟨w, by simp [haw, Result.ofOption], hwr⟩
  | ctor c as =>
    unfold eraseRhs? at hr
    cases ha : eraseCtorArgs? isDead bound c.key 0 as with
    | none => simp [ha] at hr
    | some as' =>
      simp only [ha, Option.map_some, Option.some.injEq] at hr; subst hr
      simp only [evalRhs] at hev ⊢
      cases hvs' : evalArgs ρ' as' with
      | none => simp [hvs'] at hev
      | some vs' =>
        simp only [hvs'] at hev
        split at hev
        · rename_i hlen
          simp only [Result.ok.injEq] at hev; subst hev
          obtain ⟨vs, hvs, hfields⟩ := evalArgs_eraseCtorArgs? henv ha hvs'
          have hveq := hfields.length_eq
          simp only [hvs, show vs.length = c.arity by omega, ↓reduceIte]
          exact ⟨.ctor c vs, rfl, .ctor c vs' vs hfields⟩
        · cases hev
  | proj x c i =>
    cases hnd : isDead c i with
    | true => simp [eraseRhs?, hnd] at hr
    | false =>
      simp only [eraseRhs?, hnd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr; subst hr
      simp only [evalRhs, hknown] at hev ⊢
      cases hx : ρ'.get? x with
      | none => simp [hx] at hev
      | some xv' =>
        simp only [hx] at hev
        obtain ⟨xv, hxv, hxrel⟩ := henv.2 x xv' hx
        simp only [hxv]
        cases hxrel with
        | lit _ => exact ⟨v', hev, ValRel.refl isDead v'⟩
        | erased => simp [Val.asCtor] at hev
        | ctor ci fs' fs hfields =>
          simp only [Val.asCtor] at hev ⊢
          split at hev
          · rename_i hkey
            simp only [hkey, ↓reduceIte]
            cases hgi : fs'[i]? with
            | none => simp [hgi, Result.ofOption] at hev
            | some fv' =>
              simp only [hgi, Result.ofOption, Result.ok.injEq] at hev; subst hev
              obtain ⟨fv, hfv, hrel⟩ := hfields.getElem?_rel hgi (by simpa [hkey] using hnd)
              simp only [hfv, Result.ofOption]
              exact ⟨fv, rfl, hrel⟩
          · cases hev
  | prim op as =>
    cases hna : op.isArr with
    | true => simp [eraseRhs?, hna] at hr
    | false =>
      simp only [eraseRhs?, hna, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr; subst hr
      simp only [evalRhs] at hev ⊢
      cases hvs' : evalArgs ρ' as with
      | none => simp [hvs'] at hev
      | some vs' =>
        simp only [hvs'] at hev
        obtain ⟨vs, hvs, hrel⟩ := evalArgs_rel henv hvs'
        simp only [hvs]
        unfold primResult at hev ⊢
        cases hna' : natArgs vs' with
        | none =>
          rw [hna', arrResult_of_not_arr hna] at hev; cases hev
        | some ns =>
          simp only [hna'] at hev
          simp only [natArgs_of_valRel hrel hna']
          cases hsem : op.sem ns with
          | none =>
            simp only [hsem, arrResult_of_not_arr hna] at hev; cases hev
          | some r =>
            simp only [hsem] at hev ⊢
            cases r with
            | nat n =>
              simp only [Result.ok.injEq] at hev; subst hev
              exact ⟨.lit (.nat n), rfl, .lit (.nat n)⟩
            | bool b =>
              dsimp only at hev ⊢
              have hbv : boolVal P' b = boolVal P b := by
                simp [boolVal, Program.ctorInfo?, hknown, hctors]
              rw [hbv] at hev
              exact ⟨v', hev, ValRel.refl isDead v'⟩
  | call _ _ =>
    simp only [eraseRhs?, Option.some.injEq] at hr; subst hr
    simp [evalRhs] at hev

/-! ## 5. Main Backward Simulation Theorem -/

private theorem result_bind_ok_inv {α β : Type} {r : Result α} {f : α → Result β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | timeout | resource _ | trap | stuck => cases h

private theorem result_ofOption_ok_inv {α : Type} {o : Option α} {a : α}
    (h : Result.ofOption o = .ok a) : o = some a := by
  cases o with
  | some x => simp only [Result.ofOption, Result.ok.injEq] at h; subst h; rfl
  | none => cases h

private abbrev SimIH (P P' : Program) (isDead : CtorKey → Nat → Bool) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f vs' vs v',
      ValListRel isDead vs' vs →
      evalCall P' j f vs' = .ok v' →
      ∃ v, evalCall P j f vs = .ok v ∧ ValRel isDead v' v) ∧
    (∀ bound ρ' ρ J' J c c' v',
      eraseCode? isDead bound c = some c' →
      EnvRel isDead bound ρ' ρ →
      JStackRel isDead J' J →
      eval P' j ρ' J' c' = .ok v' →
      ∃ v, eval P j ρ J c = .ok v ∧ ValRel isDead v' v)

private theorem evalCall_step {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    {k : Nat} (ih : SimIH P P' isDead k)
    {f : FunId} {vs' vs : List Val} {v' : Val}
    (hvs : ValListRel isDead vs' vs)
    (heval : evalCall P' k f vs' = .ok v') :
    ∃ v, evalCall P k f vs = .ok v ∧ ValRel isDead v' v := by
  rw [evalCall_eq] at heval
  cases hPf' : P'.fun? f with
  | none => rw [hPf'] at heval; cases heval
  | some fd' =>
    rw [hPf'] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨_, _, _, _, hfunSpec⟩ := eraseProgram?_spec hProg
    obtain ⟨fd, hPf, hEf⟩ := hfunSpec f fd' hPf'
    unfold eraseFun? at hEf
    cases hbody : eraseCode? isDead (fd.params.map Prod.fst) fd.body with
    | none => simp [hbody] at hEf
    | some body' =>
      simp only [hbody, Option.map_some, Option.some.injEq] at hEf
      subst hEf
      rw [evalCall_of P k hPf]
      unfold callFun
      split at heval
      · rename_i hlen
        have hlen2 : vs.length = fd.params.length := by
          rw [← hvs.length_eq]; exact hlen
        simp only [hlen2, ↓reduceIte]
        cases k with
        | zero => simp [later] at heval
        | succ j =>
          simp only [later] at heval ⊢
          have env0 : EnvRel isDead (fd.params.map Prod.fst ++ [])
              (bindAll .leaf (fd.params.map Prod.fst) vs')
              (bindAll .leaf (fd.params.map Prod.fst) vs) :=
            EnvRel.bindAll (EnvRel.empty isDead) hvs (by simpa using hlen)
          simp only [List.append_nil] at env0
          exact (ih j (by omega)).2 _ _ _ [] [] fd.body body' v' hbody env0 .nil heval
      · cases heval

private theorem evalAlts_rel {P P' : Program} {isDead : CtorKey → Nat → Bool}
    {k : Nat} {bound : List Var} {ρ' ρ : Env} {J' J : List JEntry} :
    ∀ {alts alts' : List Alt} {d d' : Option Code} {key : CtorKey} {v' : Val},
      (∀ (b b' : Code) (w' : Val),
        b.size < Code.altsSize alts + Code.optSize d + 2 →
        eraseCode? isDead bound b = some b' →
        eval P' k ρ' J' b' = .ok w' →
        ∃ w, eval P k ρ J b = .ok w ∧ ValRel isDead w' w) →
      eraseAlts? isDead bound alts = some alts' →
      eraseOpt? isDead bound d = some d' →
      evalAlts P' k ρ' J' key alts' d' = .ok v' →
      ∃ v, evalAlts P k ρ J key alts d = .ok v ∧ ValRel isDead v' v
  | [], alts', d, d', key, v', hEval, ha, hd, hev => by
    simp only [eraseAlts?, Option.some.injEq] at ha; subst ha
    cases d with
    | none =>
      simp only [eraseOpt?, Option.some.injEq] at hd; subst hd
      rw [evalAlts_nil] at hev; cases hev
    | some c =>
      unfold eraseOpt? at hd
      cases hc : eraseCode? isDead bound c with
      | none => simp [hc] at hd
      | some c' =>
        simp only [hc, Option.map_some, Option.some.injEq] at hd; subst hd
        rw [evalAlts_nil] at hev ⊢
        exact hEval c c' v' (by simp [Code.altsSize, Code.optSize]) hc hev
  | .mk ak ab :: rest, alts', d, d', key, v', hEval, ha, hd, hev => by
    unfold eraseAlts? at ha
    cases hb : eraseCode? isDead bound ab with
    | none => simp [hb] at ha
    | some ab' =>
      simp only [hb, bind, Option.bind] at ha
      cases hrest : eraseAlts? isDead bound rest with
      | none => simp [hrest] at ha
      | some rest' =>
        simp only [hrest, Option.some.injEq] at ha; subst ha
        rw [evalAlts_cons] at hev ⊢
        split at hev
        · rename_i heq
          simp only [heq, ↓reduceIte]
          exact hEval ab ab' v' (by simp [Code.altsSize]; omega) hb hev
        · rename_i hne
          simp only [hne, ↓reduceIte]
          exact evalAlts_rel
            (fun b b' w' hsz => hEval b b' w' (by simp [Code.altsSize]; omega))
            hrest hd hev

private theorem eraseRhs?_ne_call {isDead : CtorKey → Nat → Bool} {bound : List Var}
    {r r' : Rhs} (hr : eraseRhs? isDead bound r = some r')
    (hnc : ∀ f as, r ≠ .call f as) : ∀ f as, r' ≠ .call f as := by
  intro f as heq
  cases r with
  | call _ _ => exact hnc _ _ rfl
  | arg _ => simp only [eraseRhs?, Option.some.injEq] at hr; subst hr; cases heq
  | ctor c cas =>
    unfold eraseRhs? at hr
    cases h1 : eraseCtorArgs? isDead bound c.key 0 cas with
    | none => simp [h1] at hr
    | some _ => simp only [h1, Option.map_some, Option.some.injEq] at hr; subst hr; cases heq
  | proj _ c i =>
    unfold eraseRhs? at hr
    cases h1 : isDead c i with
    | true => simp [h1] at hr
    | false => simp only [h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr; subst hr; cases heq
  | prim op _ =>
    unfold eraseRhs? at hr
    cases h1 : op.isArr with
    | true => simp [h1] at hr
    | false => simp only [h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr; subst hr; cases heq

private theorem eval_step {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    {k : Nat} (ih : SimIH P P' isDead k) :
    ∀ (bound : List Var) (ρ' ρ : Env) (J' J : List JEntry) (c c' : Code) (v' : Val),
      eraseCode? isDead bound c = some c' →
      EnvRel isDead bound ρ' ρ →
      JStackRel isDead J' J →
      eval P' k ρ' J' c' = .ok v' →
      ∃ v, eval P k ρ J c = .ok v ∧ ValRel isDead v' v
  | bound, ρ', ρ, J', J, .bind x r rest, c', v', her, henv, hJ, heval => by
      obtain ⟨hknown, hctors, _, _, _⟩ := eraseProgram?_spec hProg
      unfold eraseCode? at her
      cases hr : eraseRhs? isDead bound r with
      | none => simp [hr] at her
      | some r' =>
        simp only [hr, bind, Option.bind] at her
        cases hrest : eraseCode? isDead (x :: bound) rest with
        | none => simp [hrest] at her
        | some rest' =>
          simp only [hrest, Option.some.injEq] at her; subst her
          cases r with
          | call f as =>
            simp only [eraseRhs?, Option.some.injEq] at hr; subst hr
            rw [eval_bindCall] at heval ⊢
            obtain ⟨vs', hvs'O, hcallCont⟩ := result_bind_ok_inv heval
            have hvs' := result_ofOption_ok_inv hvs'O
            obtain ⟨val', hval', hcont⟩ := result_bind_ok_inv hcallCont
            obtain ⟨vs, hvs, hvsRel⟩ := evalArgs_rel henv hvs'
            obtain ⟨val, hval, hvalRel⟩ := evalCall_step hProg ih hvsRel hval'
            rw [hvs]
            simp only [Result.ofOption, Result.bind_ok, hval]
            exact eval_step hProg ih (x :: bound) (ρ'.insert x val') (ρ.insert x val) J' J
              rest rest' v' hrest (henv.insert x hvalRel) hJ hcont
          | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
            have hnc' := eraseRhs?_ne_call hr (fun _ _ h => by cases h)
            rw [eval_bindRhs P' k ρ' J' x r' rest' hnc'] at heval
            obtain ⟨val', hval', hcont⟩ := result_bind_ok_inv heval
            obtain ⟨val, hval, hvalRel⟩ := evalRhs_rel hknown hctors henv hr hval'
            obtain ⟨v, hres, hvRel⟩ :=
              eval_step hProg ih (x :: bound) (ρ'.insert x val') (ρ.insert x val) J' J
                rest rest' v' hrest (henv.insert x hvalRel) hJ hcont
            refine ⟨v, ?_, hvRel⟩
            rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h), hval]
            simp only [Result.bind_ok]
            exact hres
  | bound, ρ', ρ, J', J, .jp j ps isRec b rest, c', v', her, henv, hJ, heval => by
      unfold eraseCode? at her
      cases hb : eraseCode? isDead (ps ++ bound) b with
      | none => simp [hb] at her
      | some b' =>
        simp only [hb, bind, Option.bind] at her
        cases hrest : eraseCode? isDead bound rest with
        | none => simp [hrest] at her
        | some rest' =>
          simp only [hrest, Option.some.injEq] at her; subst her
          rw [eval_jp] at heval ⊢
          exact eval_step hProg ih bound ρ' ρ
            ({ id := j, charged := false, env := ρ', params := ps, body := b', isRec } :: J')
            ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J)
            rest rest' v' hrest henv (.cons rfl rfl rfl rfl henv hb hJ) heval
  | bound, ρ', ρ, J', J, .jmp j as, c', v', her, henv, hJ, heval => by
      simp only [eraseCode?, Option.some.injEq] at her; subst her
      rw [eval_jmp] at heval
      obtain ⟨⟨e', rest'⟩, hlu'O, hev1⟩ := result_bind_ok_inv heval
      have hlu' := result_ofOption_ok_inv hlu'O
      obtain ⟨vs', hvs'O, hev2⟩ := result_bind_ok_inv hev1
      have hvs' := result_ofOption_ok_inv hvs'O
      obtain ⟨e, rest, bndE, hlu, hid, hch, hps, hrec, henvE, hbodyE, hrestRel⟩ :=
        lookupJ_rel hJ hlu'
      obtain ⟨vs, hvs, hvsRel⟩ := evalArgs_rel henv hvs'
      rw [eval_jmp_of P k ρ J hlu hvs]
      unfold jumpTo at hev2 ⊢
      split at hev2
      · rename_i hlen
        have hlen2 : vs.length = e.params.length := by
          rw [← hvsRel.length_eq, ← hps]; exact hlen
        simp only [hlen2, ↓reduceIte]
        have hAfter : JStackRel isDead (e'.after rest') (e.after rest) := by
          unfold JEntry.after
          rw [hrec]
          split
          · exact .cons hid rfl hps rfl henvE hbodyE hrestRel
          · exact hrestRel
        have hEnvBind : EnvRel isDead (e.params ++ bndE)
            (bindAll e'.env e'.params vs') (bindAll e.env e.params vs) := by
          rw [hps]
          exact EnvRel.bindAll henvE hvsRel (by rw [← hps]; exact hlen)
        cases hce : e.charged with
        | true =>
          rw [hch, hce] at hev2
          simp only [↓reduceIte] at hev2 ⊢
          cases k with
          | zero => simp [later] at hev2
          | succ k' =>
            simp only [later] at hev2 ⊢
            exact (ih k' (by omega)).2 _ _ _ _ _ e.body e'.body v' hbodyE hEnvBind hAfter hev2
        | false =>
          rw [hch, hce] at hev2
          simp only [Bool.false_eq_true, ↓reduceIte] at hev2 ⊢
          have hw : e.body.size + jweight (e.after rest) < Code.size (.jmp j as) + jweight J := by
            have hlw := lookupJ_weight j hlu
            rw [JEntry.jweight_after]
            simp only [Code.size, JEntry.weight, hce, Bool.false_eq_true, ↓reduceIte] at hlw ⊢
            omega
          exact eval_step hProg ih _ _ _ _ _ e.body e'.body v' hbodyE hEnvBind hAfter hev2
      · cases hev2
  | bound, ρ', ρ, J', J, .case x alts d, c', v', her, henv, hJ, heval => by
      obtain ⟨hknown, _, _, _, _⟩ := eraseProgram?_spec hProg
      unfold eraseCode? at her
      cases ha : eraseAlts? isDead bound alts with
      | none => simp [ha] at her
      | some alts' =>
        simp only [ha, bind, Option.bind] at her
        cases hd : eraseOpt? isDead bound d with
        | none => simp [hd] at her
        | some d' =>
          simp only [hd, Option.some.injEq] at her; subst her
          rw [eval_case] at heval ⊢
          obtain ⟨xv', hxO, hev1⟩ := result_bind_ok_inv heval
          have hx := result_ofOption_ok_inv hxO
          obtain ⟨xv, hxv, hxrel⟩ := henv.2 x xv' hx
          rw [hxv]
          simp only [Result.ofOption, Result.bind_ok]
          rw [hknown] at hev1
          have hkeyEq : ∀ key fs', xv'.asCtor P.known = some (key, fs') →
              ∃ fs, xv.asCtor P.known = some (key, fs) := by
            intro key fs' hct
            cases hxrel with
            | lit _ => exact ⟨fs', hct⟩
            | erased => simp [Val.asCtor] at hct
            | ctor ci _ fs _ =>
              simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hct ⊢
              exact ⟨fs, hct.1, rfl⟩
          cases hct' : xv'.asCtor P.known with
          | none => simp [hct'] at hev1
          | some pair =>
            rcases pair with ⟨key, fs'⟩
            simp only [hct'] at hev1
            obtain ⟨fs, hct⟩ := hkeyEq key fs' hct'
            simp only [hct]
            exact evalAlts_rel
              (fun b b' w' hsz hb hevB =>
                eval_step hProg ih bound ρ' ρ J' J b b' w' hb henv hJ hevB)
              ha hd hev1
  | _, _, _, _, _, .ret a, c', v', her, henv, _, heval => by
      simp only [eraseCode?, Option.some.injEq] at her; subst her
      rw [eval_ret] at heval ⊢
      have ha' := result_ofOption_ok_inv heval
      obtain ⟨v, hav, hvRel⟩ := evalArg_rel henv ha'
      exact ⟨v, by simp [hav, Result.ofOption], hvRel⟩
  | _, _, _, _, _, .tcall f as, c', v', her, henv, _, heval => by
      simp only [eraseCode?, Option.some.injEq] at her; subst her
      rw [eval_tcall] at heval ⊢
      obtain ⟨vs', hvs'O, hcall⟩ := result_bind_ok_inv heval
      have hvs' := result_ofOption_ok_inv hvs'O
      obtain ⟨vs, hvs, hvsRel⟩ := evalArgs_rel henv hvs'
      rw [hvs]
      simp only [Result.ofOption, Result.bind_ok]
      exact evalCall_step hProg ih hvsRel hcall
  | _, _, _, _, _, .trap, c', _, her, _, _, heval => by
      simp only [eraseCode?, Option.some.injEq] at her; subst her
      rw [eval_trap] at heval; cases heval
termination_by _ _ _ _ J c _ _ _ _ _ _ => c.size + jweight J
decreasing_by
  all_goals first
    | exact hw
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem sim_strong {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P') :
    ∀ k, SimIH P P' isDead k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk
    have ihJ : SimIH P P' isDead j := ih j hjk
    exact ⟨fun _ _ _ _ hvs hev => evalCall_step hProg ihJ hvs hev,
           fun bnd ρ' ρ J' J c c' v' her henv hJ hev =>
             eval_step hProg ihJ bnd ρ' ρ J' J c c' v' her henv hJ hev⟩

/-- **Main Backward Soundness Theorem for Dead-Field Erasure**:
if `eraseProgram? P isDead = some P'` and `P'` evaluates `f vs'` to `.ok v'`, then
for any `ValRel`-related inputs `vs`, the original program `P` evaluates `f vs` to
`.ok v` with `ValRel isDead v' v`. -/
theorem evalCall_deadFieldErase {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    {k : Nat} {f : FunId} {vs' vs : List Val} {v' : Val}
    (hvs : ValListRel isDead vs' vs)
    (heval : evalCall P' k f vs' = .ok v') :
    ∃ v, evalCall P k f vs = .ok v ∧ ValRel isDead v' v :=
  evalCall_step hProg (sim_strong hProg k) hvs heval

/-- Exact backward soundness on literal results (e.g. `Nat` / `String` outputs) and
identical inputs: `evalCall P' k f vs = .ok (.lit l) → evalCall P k f vs = .ok (.lit l)`. -/
theorem evalCall_deadFieldErase_lit {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    {k : Nat} {f : FunId} {vs : List Val} {l : Lam.Lit}
    (heval : evalCall P' k f vs = .ok (.lit l)) :
    evalCall P k f vs = .ok (.lit l) := by
  obtain ⟨v, hv, hrel⟩ := evalCall_deadFieldErase hProg (ValListRel.refl isDead vs) heval
  rwa [hrel.eq_of_lit] at hv

/-- Exact backward soundness on nullary constructor results (e.g. `Bool.true` / `Bool.false`)
and identical inputs: `evalCall P' k f vs = .ok (.ctor c []) → evalCall P k f vs = .ok (.ctor c [])`. -/
theorem evalCall_deadFieldErase_nullary {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    {k : Nat} {f : FunId} {vs : List Val} {c : CtorInfo}
    (heval : evalCall P' k f vs = .ok (.ctor c [])) :
    evalCall P k f vs = .ok (.ctor c []) := by
  obtain ⟨v, hv, hrel⟩ := evalCall_deadFieldErase hProg (ValListRel.refl isDead vs) heval
  rwa [hrel.eq_of_nullary] at hv

/-! ## 6. Untrusted Dead-Field Planner & Fail-Closed Runner -/

private structure ScanAcc where
  live : Std.HashSet (Nat × Nat) := {}
  ctors : Std.HashSet (Nat × Nat) := {}

mutual

private def scanCodeFields (acc : ScanAcc) : Code → ScanAcc
  | .bind _ r k =>
    let acc1 := match r with
      | .proj _ (.src cid) i => { acc with live := acc.live.insert (cid, i) }
      | .ctor c as =>
        match c.key with
        | .src cid =>
          let ctors' := (List.range as.length).foldl
            (fun s i => s.insert (cid, i)) acc.ctors
          { acc with ctors := ctors' }
        | _ => acc
      | _ => acc
    scanCodeFields acc1 k
  | .jp _ _ _ b k => scanCodeFields (scanCodeFields acc b) k
  | .case _ alts d => scanOptFields (scanAltsFields acc alts) d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => acc

private def scanAltsFields (acc : ScanAcc) : List Alt → ScanAcc
  | [] => acc
  | .mk _ b :: rest => scanAltsFields (scanCodeFields acc b) rest

private def scanOptFields (acc : ScanAcc) : Option Code → ScanAcc
  | none => acc
  | some c => scanCodeFields acc c

end

private def isPinnedSrcCtor (K : Lam.Known) (cid : Nat) : Bool :=
  let k : CtorKey := .src cid
  K.natZero == some k ||
  K.natSucc == some k ||
  K.boolTrue == some k ||
  K.boolFalse == some k

private def isFlatArg (flatVars : Std.HashSet Var) : Arg → Bool
  | .lit _ | .erased => true
  | .var x => flatVars.contains x

mutual

private def codeReturnsFlat (flatFns : Std.HashSet FunId) (flatVars : Std.HashSet Var) : Code → Bool
  | .bind x r k =>
    let isFlat := match r with
      | .arg a => isFlatArg flatVars a
      | .ctor c _ => c.arity == 0
      | .prim op _ => !op.isArr
      | .call g _ => flatFns.contains g
      | .proj _ _ _ => false
    let fv' := if isFlat then flatVars.insert x else flatVars
    codeReturnsFlat flatFns fv' k
  | .jp _ _ _ b k =>
    codeReturnsFlat flatFns flatVars b && codeReturnsFlat flatFns flatVars k
  | .case _ alts d =>
    altsReturnFlat flatFns flatVars alts && optReturnsFlat flatFns flatVars d
  | .jmp _ _ | .trap => true
  | .ret a => isFlatArg flatVars a
  | .tcall g _ => flatFns.contains g

private def altsReturnFlat (flatFns : Std.HashSet FunId) (flatVars : Std.HashSet Var) :
    List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeReturnsFlat flatFns flatVars b && altsReturnFlat flatFns flatVars rest

private def optReturnsFlat (flatFns : Std.HashSet FunId) (flatVars : Std.HashSet Var) :
    Option Code → Bool
  | none => true
  | some c => codeReturnsFlat flatFns flatVars c

end

/-- Greatest-fixed-point check that every exported function in `P` only returns
flat values (literals, erased values, or nullary constructors such as `Bool` / `Unit`),
so `evalCall_deadFieldErase_lit` / `evalCall_deadFieldErase_nullary` give exact
output equality with zero readback divergence. -/
private def exportsAreFlat (P : Program) : Bool := Id.run do
  let mut flatFns : Std.HashSet FunId := {}
  for (f, _) in P.funList do
    flatFns := flatFns.insert f
  for _ in [0:16] do
    let mut changed := false
    let mut next : Std.HashSet FunId := {}
    for (f, fd) in P.funList do
      if flatFns.contains f then
        if codeReturnsFlat flatFns {} fd.body then
          next := next.insert f
        else
          changed := true
    flatFns := next
    if !changed then break
  return P.exports.all flatFns.contains

private def insertAll (dst src : Std.HashSet Nat) : Std.HashSet Nat :=
  src.fold (init := dst) fun s x => s.insert x

private def argCtors (varCtors : Std.HashMap Var (Std.HashSet Nat)) : Arg → Std.HashSet Nat
  | .var x => varCtors[x]?.getD {}
  | _ => {}

private structure EscState where
  retCtors : Std.HashMap FunId (Std.HashSet Nat) := {}
  ctorSub : Std.HashMap Nat (Std.HashSet Nat) := {}
  protParams : Std.HashSet (FunId × Nat) := {}
  escCtors : Std.HashSet Nat := {}

mutual

private def scanEscCode (curFid : FunId) (paramIdx : Std.HashMap Var Nat)
    (varCtors : Std.HashMap Var (Std.HashSet Nat)) (st : EscState) :
    Code → EscState
  | .bind x r k =>
    let (xCtors, st1) : Std.HashSet Nat × EscState := match r with
      | .arg a => (argCtors varCtors a, st)
      | .ctor c as =>
        match c.key with
        | .src cid =>
          let sub0 := st.ctorSub[cid]?.getD {}
          let sub1 := as.foldl (init := sub0) fun acc a => insertAll acc (argCtors varCtors a)
          (({} : Std.HashSet Nat).insert cid, { st with ctorSub := st.ctorSub.insert cid sub1 })
        | _ => ({}, st)
      | .proj y (.src cid) _ =>
        let fromC := st.ctorSub[cid]?.getD {}
        let fromY := (varCtors[y]?.getD {}).fold (init := fromC) fun acc c =>
          insertAll acc (st.ctorSub[c]?.getD {})
        (fromY, st)
      | .proj _ _ _ | .prim _ _ => ({}, st)
      | .call g as =>
        let st' := (as.zipIdx).foldl (init := st) fun s (a, idx) =>
          if s.protParams.contains (g, idx) then
            let esc' := insertAll s.escCtors (argCtors varCtors a)
            let pp' := match a with
              | .var v => match paramIdx[v]? with
                | some pIdx => s.protParams.insert (curFid, pIdx)
                | none => s.protParams
              | _ => s.protParams
            { s with escCtors := esc', protParams := pp' }
          else s
        (st'.retCtors[g]?.getD {}, st')
    let vc' := if xCtors.isEmpty then varCtors else varCtors.insert x xCtors
    scanEscCode curFid paramIdx vc' st1 k
  | .jp _ _ _ b k =>
    let st1 := scanEscCode curFid paramIdx varCtors st b
    scanEscCode curFid paramIdx varCtors st1 k
  | .case _ alts d =>
    let st1 := scanEscAlts curFid paramIdx varCtors st alts
    scanEscOpt curFid paramIdx varCtors st1 d
  | .ret a =>
    let rc := insertAll (st.retCtors[curFid]?.getD {}) (argCtors varCtors a)
    { st with retCtors := st.retCtors.insert curFid rc }
  | .tcall g as =>
    let st1 := (as.zipIdx).foldl (init := st) fun s (a, idx) =>
      if s.protParams.contains (g, idx) then
        let esc' := insertAll s.escCtors (argCtors varCtors a)
        let pp' := match a with
          | .var v => match paramIdx[v]? with
            | some pIdx => s.protParams.insert (curFid, pIdx)
            | none => s.protParams
          | _ => s.protParams
        { s with escCtors := esc', protParams := pp' }
      else s
    let rc := insertAll (st1.retCtors[curFid]?.getD {}) (st1.retCtors[g]?.getD {})
    { st1 with retCtors := st1.retCtors.insert curFid rc }
  | .jmp _ _ | .trap => st

private def scanEscAlts (curFid : FunId) (paramIdx : Std.HashMap Var Nat)
    (varCtors : Std.HashMap Var (Std.HashSet Nat)) (st : EscState) :
    List Alt → EscState
  | [] => st
  | .mk _ b :: rest =>
    scanEscAlts curFid paramIdx varCtors (scanEscCode curFid paramIdx varCtors st b) rest

private def scanEscOpt (curFid : FunId) (paramIdx : Std.HashMap Var Nat)
    (varCtors : Std.HashMap Var (Std.HashSet Nat)) (st : EscState) :
    Option Code → EscState
  | none => st
  | some c => scanEscCode curFid paramIdx varCtors st c

end

private def collectProtectedCtors (P : Program) (protectedFuns : Std.HashSet FunId) :
    Std.HashSet Nat := Id.run do
  if protectedFuns.isEmpty then return {}
  let mut st : EscState := {}
  for (f, fd) in P.funList do
    if protectedFuns.contains f then
      for idx in List.range fd.params.length do
        st := { st with protParams := st.protParams.insert (f, idx) }
  for _ in [0:8] do
    let prevEsc := st.escCtors.size
    let prevPP := st.protParams.size
    for (f, fd) in P.funList do
      let pMap : Std.HashMap Var Nat :=
        fd.params.zipIdx.foldl (init := {}) fun m ((v, _), i) => m.insert v i
      st := scanEscCode f pMap {} st fd.body
    if st.escCtors.size == prevEsc && st.protParams.size == prevPP then break
  -- Transitive closure through constructor fields so sub-structures passed to
  -- intrinsics (e.g. `ByteList` / `DigestWords`) stay intact.
  let mut esc := st.escCtors
  for _ in [0:8] do
    let prev := esc.size
    esc := esc.fold (init := esc) fun acc cid =>
      insertAll acc (st.ctorSub[cid]?.getD {})
    if esc.size == prev then break
  return esc

/-- Discover all non-pinned, non-intrinsic-escaping source constructor fields
`(cid, fieldIdx)` constructed in `P` that have zero `.proj` sites anywhere in `P`. -/
def planDeadFields (P : Program) (protectedFuns : Std.HashSet FunId := {}) :
    Std.HashSet (Nat × Nat) :=
  let acc := P.funList.foldl (init := ({} : ScanAcc)) fun a (_, fd) => scanCodeFields a fd.body
  let escCtors := collectProtectedCtors P protectedFuns
  acc.ctors.fold (init := ({} : Std.HashSet (Nat × Nat))) fun dead pair =>
    if !isPinnedSrcCtor P.known pair.1 && !escCtors.contains pair.1 && !acc.live.contains pair then
      dead.insert pair
    else dead

/-- Run untrusted dead-field discovery and validate fail-closed through `eraseProgram?`.
Skips automatically if any exported function can return a non-flat value, and protects
any constructor reaching an intrinsic function in `protectedFuns`.
Returns `(P', numDeadFields)` (falling back cleanly to `(P, 0)` if nothing can be erased). -/
def runDeadFieldErase (P : Program) (protectedFuns : Std.HashSet FunId := {}) :
    Program × Nat :=
  if !exportsAreFlat P then (P, 0)
  else
    let dead := planDeadFields P protectedFuns
    if dead.isEmpty then (P, 0)
    else
      let isDead : CtorKey → Nat → Bool := fun k i =>
        match k with
        | .src cid => dead.contains (cid, i)
        | _ => false
      match eraseProgram? P isDead with
      | some P' => (P', dead.size)
      | none => (P, 0)

end IxCC.AiurBackend.DeadFieldErase
