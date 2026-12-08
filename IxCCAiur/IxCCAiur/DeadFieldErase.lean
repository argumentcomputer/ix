import IxCC.Fir.Proof.Mono
import IxCC.Fir.Proof.Correct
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

2. **Machine-checked backward & forward simulation (`evalCall_deadFieldErase`,
   `evalCall_deadFieldErase_fwd`)**:
   Under the structural value relation `ValRel isDead`, any successful evaluation
   `Fir.evalCall P' k f vs' = .ok v'` on related inputs `ValListRel isDead vs' vs`
   implies `∃ v, Fir.evalCall P k f vs = .ok v ∧ ValRel isDead v' v`, and symmetrically
   forward under domain closure `∀ f fd, P.fun? f = some fd → f < P.size`.
   For flat return values (`.lit l`, `.erased`, or nullary `.ctor c []` such as `Bool`),
   `ValRel isDead v' v` collapses immediately to exact equality `v' = v`
   (`evalCall_deadFieldErase_lit`, `evalCall_deadFieldErase_nullary`,
   `evalCall_deadFieldErase_fwd_lit`, `evalCall_deadFieldErase_fwd_nullary`).

3. **Certified structured dead-free return analysis (`exportsDeadFree`,
   `eraseProgramDeadFree?`)**:
   Verifies as a certified fixed point that no constructor with a dead field can be
   returned by any exported function, collapsing `ValRel isDead v' v` to exact equality
   `v' = v` and preserving `Fir.obsV v' = Fir.obsV v` on structured constructor returns
   (`valRel_eq_of_noDeadFields`, `evalCall_deadFieldErase_eq_of_exportsDeadFree`,
   `evalCall_deadFieldErase_fwd_eq`).

4. **Untrusted planner (`planDeadFields`, `runDeadFieldErase`)**:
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

/-! ## 5b. Forward Simulation Theorem (`evalCall_deadFieldErase_fwd`) -/

private theorem eraseFunList?_mem_get? {isDead : CtorKey → Nat → Bool} :
    ∀ {xs : List (FunId × Fun)} {m : Src.NatMap Fun} {f : FunId} {fd : Fun},
      (∀ g gd₁ gd₂, (g, gd₁) ∈ xs → (g, gd₂) ∈ xs → gd₁ = gd₂) →
      eraseFunList? isDead xs = some m →
      (f, fd) ∈ xs →
      ∃ fd', m.get? f = some fd' ∧ eraseFun? isDead fd = some fd'
  | [], _, _, _, _, _, hmem => by cases hmem
  | (g, gd) :: rest, m, f, fd, huniq, h, hmem => by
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
        rw [Src.NatMap.get?_insert]
        by_cases hfg : f = g
        · subst hfg
          have hfdEq : fd = gd := huniq f fd gd hmem List.mem_cons_self
          subst hfdEq
          exact ⟨gd', by simp, hgd⟩
        · simp only [hfg, ↓reduceIte]
          rcases List.mem_cons.mp hmem with hhead | htail
          · exact absurd (Prod.mk.inj hhead).1 hfg
          · exact eraseFunList?_mem_get?
              (fun g' gd₁ gd₂ h1 h2 =>
                huniq g' gd₁ gd₂ (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2))
              hrest htail

/-- Forward program specification of `eraseProgram?`: every function in `P` within
`[0, P.size)` has an `eraseFun?`-related counterpart in `P'`. -/
theorem eraseProgram?_spec_fwd {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (h : eraseProgram? P isDead = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size) :
    ∀ f fd, P.fun? f = some fd → ∃ fd', P'.fun? f = some fd' ∧ eraseFun? isDead fd = some fd' := by
  unfold eraseProgram? at h
  cases hm : eraseFunList? isDead P.funList with
  | none => simp [hm] at h
  | some funs' =>
    simp only [hm, bind, Option.bind, Option.some.injEq] at h
    subst h
    intro f fd hPf
    have huniq : ∀ g gd₁ gd₂, (g, gd₁) ∈ P.funList → (g, gd₂) ∈ P.funList → gd₁ = gd₂ := by
      intro g gd₁ gd₂ h1 h2
      simp only [Program.funList, List.mem_filterMap, List.mem_range] at h1 h2
      obtain ⟨g1, _, hp1⟩ := h1
      obtain ⟨g2, _, hp2⟩ := h2
      cases hg1 : P.fun? g1 with
      | none => simp [hg1] at hp1
      | some d1 =>
        simp only [hg1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp1
        obtain ⟨rfl, rfl⟩ := hp1
        cases hg2 : P.fun? g2 with
        | none => simp [hg2] at hp2
        | some d2 =>
          simp only [hg2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp2
          obtain ⟨rfl, rfl⟩ := hp2
          rw [hg1] at hg2
          exact Option.some.inj hg2
    have hmem : (f, fd) ∈ P.funList := by
      simp only [Program.funList, List.mem_filterMap, List.mem_range]
      exact ⟨f, hdom f fd hPf, by simp [hPf]⟩
    exact eraseFunList?_mem_get? huniq hm hmem

theorem ValRel.eq_of_lit_right {isDead : CtorKey → Nat → Bool} {l : Lam.Lit} {v' : Val}
    (h : ValRel isDead v' (.lit l)) : v' = .lit l := by
  cases h; rfl

theorem ValRel.eq_of_erased_right {isDead : CtorKey → Nat → Bool} {v' : Val}
    (h : ValRel isDead v' .erased) : v' = .erased := by
  cases h; rfl

theorem ValRel.eq_of_nullary_right {isDead : CtorKey → Nat → Bool} {c : CtorInfo} {v' : Val}
    (h : ValRel isDead v' (.ctor c [])) : v' = .ctor c [] := by
  cases h with
  | ctor _ _ _ hfields =>
    cases hfields; rfl

theorem FieldListRel.getElem?_rel_fwd {isDead : CtorKey → Nat → Bool} {key : CtorKey} :
    ∀ {idx i : Nat} {fs' fs : List Val} {fv : Val},
      FieldListRel isDead key idx fs' fs →
      fs[i]? = some fv →
      isDead key (idx + i) = false →
      ∃ fv', fs'[i]? = some fv' ∧ ValRel isDead fv' fv
  | _, _, _, _, _, .nil _ _, hgi, _ => by cases hgi
  | idx, 0, _, _, _, .consDead hd _, _, hnd => by simp [hd] at hnd
  | idx, i + 1, _, _, _, .consDead _ htl, hgi, hnd => by
    simp only [List.getElem?_cons_succ] at hgi ⊢
    exact htl.getElem?_rel_fwd hgi (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hnd)
  | _, 0, _, _, _, .consRel hv _, hgi, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi
    subst hgi
    exact ⟨_, rfl, hv⟩
  | idx, i + 1, _, _, _, .consRel _ htl, hgi, hnd => by
    simp only [List.getElem?_cons_succ] at hgi ⊢
    exact htl.getElem?_rel_fwd hgi (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hnd)

/-- Forward environment relation: every variable defined in `ρ` is also defined in `ρ'`
with a `ValRel`-related value. -/
def EnvRelFwd (isDead : CtorKey → Nat → Bool) (ρ' ρ : Env) : Prop :=
  ∀ x v, ρ.get? x = some v → ∃ v', ρ'.get? x = some v' ∧ ValRel isDead v' v

theorem EnvRelFwd.insert {isDead : CtorKey → Nat → Bool} {ρ' ρ : Env}
    (h : EnvRelFwd isDead ρ' ρ) (x : Var) {v' v : Val} (hv : ValRel isDead v' v) :
    EnvRelFwd isDead (ρ'.insert x v') (ρ.insert x v) := by
  intro y w hget
  rw [Src.NatMap.get?_insert] at hget ⊢
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, Option.some.injEq] at hget ⊢
    subst hget
    exact ⟨v', rfl, hv⟩
  · simp only [hyx, ↓reduceIte] at hget ⊢
    exact h y w hget

theorem EnvRelFwd.bindAll {isDead : CtorKey → Nat → Bool}
    {ps : List Var} {vs' vs : List Val} {ρ' ρ : Env}
    (h : EnvRelFwd isDead ρ' ρ)
    (hrel : ValListRel isDead vs' vs)
    (hlen : vs.length = ps.length) :
    EnvRelFwd isDead (Fir.bindAll ρ' ps vs') (Fir.bindAll ρ ps vs) := by
  induction hrel generalizing ps ρ' ρ with
  | nil =>
    cases ps with
    | nil => exact h
    | cons _ _ => simp at hlen
  | cons hv _ ih =>
    cases ps with
    | nil => simp at hlen
    | cons p ps => exact ih (h.insert p hv) (by simpa using hlen)

theorem EnvRelFwd.empty (isDead : CtorKey → Nat → Bool) :
    EnvRelFwd isDead .leaf .leaf :=
  fun _ _ h => by cases h

/-- Forward join-stack relation mirroring `JStackRel` with `EnvRelFwd`. -/
inductive JStackRelFwd (isDead : CtorKey → Nat → Bool) :
    List JEntry → List JEntry → Prop where
  | nil : JStackRelFwd isDead [] []
  | cons {e' e : JEntry} {J' J : List JEntry} {bound : List Var}
      (hid : e'.id = e.id)
      (hch : e'.charged = e.charged)
      (hps : e'.params = e.params)
      (hrec : e'.isRec = e.isRec)
      (henv : EnvRelFwd isDead e'.env e.env)
      (hbody : eraseCode? isDead (e.params ++ bound) e.body = some e'.body)
      (hrest : JStackRelFwd isDead J' J) :
      JStackRelFwd isDead (e' :: J') (e :: J)

private theorem lookupJ_rel_fwd {isDead : CtorKey → Nat → Bool} {j : JoinId} :
    ∀ {J' J : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackRelFwd isDead J' J →
      lookupJ j J = some (e, rest) →
      ∃ e' rest' bound,
        lookupJ j J' = some (e', rest') ∧
        e'.id = e.id ∧ e'.charged = e.charged ∧ e'.params = e.params ∧ e'.isRec = e.isRec ∧
        EnvRelFwd isDead e'.env e.env ∧
        eraseCode? isDead (e.params ++ bound) e.body = some e'.body ∧
        JStackRelFwd isDead rest' rest
  | [], [], _, _, .nil, h => by simp [lookupJ] at h
  | e' :: J', e :: J, _, _, .cons hid hch hps hrec henv hbody hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e', J', _, rfl, hid, hch, hps, hrec, henv, hbody, hrest⟩
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_rel_fwd hrest h

private theorem evalArg_rel_fwd {isDead : CtorKey → Nat → Bool} {ρ' ρ : Env}
    (henv : EnvRelFwd isDead ρ' ρ) {a : Arg} {v : Val}
    (he : a.eval ρ = some v) :
    ∃ v', a.eval ρ' = some v' ∧ ValRel isDead v' v := by
  cases a with
  | var x => exact henv x v he
  | lit l =>
    simp only [Arg.eval, Option.some.injEq] at he; subst he
    exact ⟨.lit l, rfl, .lit l⟩
  | erased =>
    simp only [Arg.eval, Option.some.injEq] at he; subst he
    exact ⟨.erased, rfl, .erased⟩

private theorem evalArgs_rel_fwd {isDead : CtorKey → Nat → Bool} {ρ' ρ : Env}
    (henv : EnvRelFwd isDead ρ' ρ) :
    ∀ {as : List Arg} {vs : List Val},
      evalArgs ρ as = some vs →
      ∃ vs', evalArgs ρ' as = some vs' ∧ ValListRel isDead vs' vs
  | [], vs, h => by
    simp only [evalArgs, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, .nil⟩
  | a :: as, vs, h => by
    unfold evalArgs at h
    cases ha : a.eval ρ with
    | none => simp [ha] at h
    | some v =>
      simp only [ha] at h
      cases htl : evalArgs ρ as with
      | none => simp [htl] at h
      | some tl =>
        simp only [htl, Option.some.injEq] at h; subst h
        obtain ⟨v', hav', hvr⟩ := evalArg_rel_fwd henv ha
        obtain ⟨tl', htlv', htlr⟩ := evalArgs_rel_fwd henv htl
        exact ⟨v' :: tl', by simp [evalArgs, hav', htlv'], .cons hvr htlr⟩

private theorem evalArgs_eraseCtorArgs?_fwd {isDead : CtorKey → Nat → Bool} {bound : List Var}
    {ρ' ρ : Env} (henv : EnvRelFwd isDead ρ' ρ) {key : CtorKey} :
    ∀ {idx : Nat} {as as' : List Arg} {vs : List Val},
      eraseCtorArgs? isDead bound key idx as = some as' →
      evalArgs ρ as = some vs →
      ∃ vs', evalArgs ρ' as' = some vs' ∧ FieldListRel isDead key idx vs' vs
  | idx, [], _, vs, h, hev => by
    simp only [eraseCtorArgs?, Option.some.injEq] at h; subst h
    simp only [evalArgs, Option.some.injEq] at hev; subst hev
    exact ⟨[], rfl, .nil key idx⟩
  | idx, a :: rest, as', vs, h, hev => by
    unfold eraseCtorArgs? at h
    cases hr : eraseCtorArgs? isDead bound key (idx + 1) rest with
    | none => simp [hr] at h
    | some rest' =>
      simp only [hr, bind, Option.bind] at h
      unfold evalArgs at hev
      cases ha : a.eval ρ with
      | none => simp [ha] at hev
      | some v =>
        simp only [ha] at hev
        cases htl : evalArgs ρ rest with
        | none => simp [htl] at hev
        | some tl =>
          simp only [htl, Option.some.injEq] at hev; subst hev
          obtain ⟨tl', htlv', hfields⟩ := evalArgs_eraseCtorArgs?_fwd henv hr htl
          by_cases hd : isDead key idx = true
          · simp only [hd, ↓reduceIte] at h
            have has'Eq : as' = .erased :: rest' := by
              cases a with
              | var x =>
                by_cases hmem : bound.contains x = true
                · simp only [hmem, ↓reduceIte, Option.some.injEq] at h; exact h.symm
                · have hmf : bound.contains x = false := Bool.eq_false_iff.mpr hmem
                  simp only [hmf, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | lit _ | erased =>
                simp only [Option.some.injEq] at h; exact h.symm
            subst has'Eq
            exact ⟨.erased :: tl', by simp [evalArgs, Arg.eval, htlv'], .consDead hd hfields⟩
          · have hdf : isDead key idx = false := Bool.eq_false_iff.mpr hd
            simp only [hdf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            obtain ⟨v', hav', hvr⟩ := evalArg_rel_fwd henv ha
            exact ⟨v' :: tl', by simp [evalArgs, hav', htlv'], .consRel hvr hfields⟩

private theorem natArgs_of_valRel_fwd {isDead : CtorKey → Nat → Bool} :
    ∀ {vs' vs : List Val} {ns : List Nat},
      ValListRel isDead vs' vs →
      natArgs vs = some ns →
      natArgs vs' = some ns
  | [], [], ns, .nil, h => h
  | v' :: vs', v :: vs, ns, .cons hv htl, h => by
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        obtain rfl := hv.eq_of_lit_right
        simp only [natArgs] at h ⊢
        cases hrest : natArgs vs with
        | none => simp [hrest] at h
        | some ms =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h
          rw [natArgs_of_valRel_fwd htl hrest]
          simp only [Option.map_some, h]
      | str _ => simp [natArgs] at h
    | ctor _ _ | erased => simp [natArgs] at h

private theorem evalRhs_rel_fwd {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hknown : P'.known = P.known) (hctors : P'.ctors = P.ctors)
    {bound : List Var} {ρ' ρ : Env} (henv : EnvRelFwd isDead ρ' ρ)
    {r r' : Rhs} {v : Val}
    (hr : eraseRhs? isDead bound r = some r')
    (hev : evalRhs P ρ r = .ok v) :
    ∃ v', evalRhs P' ρ' r' = .ok v' ∧ ValRel isDead v' v := by
  cases r with
  | arg a =>
    simp only [eraseRhs?, Option.some.injEq] at hr; subst hr
    simp only [evalRhs] at hev ⊢
    cases ha : a.eval ρ with
    | none => simp [ha, Result.ofOption] at hev
    | some w =>
      simp only [ha, Result.ofOption, Result.ok.injEq] at hev; subst hev
      obtain ⟨w', haw', hwr⟩ := evalArg_rel_fwd henv ha
      exact ⟨w', by simp [haw', Result.ofOption], hwr⟩
  | ctor c as =>
    unfold eraseRhs? at hr
    cases ha : eraseCtorArgs? isDead bound c.key 0 as with
    | none => simp [ha] at hr
    | some as' =>
      simp only [ha, Option.map_some, Option.some.injEq] at hr; subst hr
      simp only [evalRhs] at hev ⊢
      cases hvs : evalArgs ρ as with
      | none => simp [hvs] at hev
      | some vs =>
        simp only [hvs] at hev
        split at hev
        · rename_i hlen
          simp only [Result.ok.injEq] at hev; subst hev
          obtain ⟨vs', hvs', hfields⟩ := evalArgs_eraseCtorArgs?_fwd henv ha hvs
          have hveq := hfields.length_eq
          simp only [hvs', show vs'.length = c.arity by omega, ↓reduceIte]
          exact ⟨.ctor c vs', rfl, .ctor c vs' vs hfields⟩
        · cases hev
  | proj x c i =>
    cases hnd : isDead c i with
    | true => simp [eraseRhs?, hnd] at hr
    | false =>
      simp only [eraseRhs?, hnd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr; subst hr
      simp only [evalRhs, hknown] at hev ⊢
      cases hx : ρ.get? x with
      | none => simp [hx] at hev
      | some xv =>
        simp only [hx] at hev
        obtain ⟨xv', hxv', hxrel⟩ := henv x xv hx
        simp only [hxv']
        cases hxrel with
        | lit _ => exact ⟨v, hev, ValRel.refl isDead v⟩
        | erased => simp [Val.asCtor] at hev
        | ctor ci fs' fs hfields =>
          simp only [Val.asCtor] at hev ⊢
          split at hev
          · rename_i hkey
            simp only [hkey, ↓reduceIte]
            cases hgi : fs[i]? with
            | none => simp [hgi, Result.ofOption] at hev
            | some fv =>
              simp only [hgi, Result.ofOption, Result.ok.injEq] at hev; subst hev
              obtain ⟨fv', hfv', hrel⟩ := hfields.getElem?_rel_fwd hgi (by simpa [hkey] using hnd)
              simp only [hfv', Result.ofOption]
              exact ⟨fv', rfl, hrel⟩
          · cases hev
  | prim op as =>
    cases hna : op.isArr with
    | true => simp [eraseRhs?, hna] at hr
    | false =>
      simp only [eraseRhs?, hna, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr; subst hr
      simp only [evalRhs] at hev ⊢
      cases hvs : evalArgs ρ as with
      | none => simp [hvs] at hev
      | some vs =>
        simp only [hvs] at hev
        obtain ⟨vs', hvs', hrel⟩ := evalArgs_rel_fwd henv hvs
        simp only [hvs']
        unfold primResult at hev ⊢
        cases hna0 : natArgs vs with
        | none =>
          rw [hna0, arrResult_of_not_arr hna] at hev; cases hev
        | some ns =>
          simp only [hna0] at hev
          simp only [natArgs_of_valRel_fwd hrel hna0]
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
              rw [hbv]
              exact ⟨v, hev, ValRel.refl isDead v⟩
  | call _ _ =>
    simp only [eraseRhs?, Option.some.injEq] at hr; subst hr
    simp [evalRhs] at hev

private abbrev SimIHFwd (P P' : Program) (isDead : CtorKey → Nat → Bool) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f vs' vs v,
      ValListRel isDead vs' vs →
      evalCall P j f vs = .ok v →
      ∃ v', evalCall P' j f vs' = .ok v' ∧ ValRel isDead v' v) ∧
    (∀ bound ρ' ρ J' J c c' v,
      eraseCode? isDead bound c = some c' →
      EnvRelFwd isDead ρ' ρ →
      JStackRelFwd isDead J' J →
      eval P j ρ J c = .ok v →
      ∃ v', eval P' j ρ' J' c' = .ok v' ∧ ValRel isDead v' v)

private theorem evalCall_step_fwd {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (ih : SimIHFwd P P' isDead k)
    {f : FunId} {vs' vs : List Val} {v : Val}
    (hvs : ValListRel isDead vs' vs)
    (heval : evalCall P k f vs = .ok v) :
    ∃ v', evalCall P' k f vs' = .ok v' ∧ ValRel isDead v' v := by
  rw [evalCall_eq] at heval
  cases hPf : P.fun? f with
  | none => rw [hPf] at heval; cases heval
  | some fd =>
    rw [hPf] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨fd', hPf', hEf⟩ := eraseProgram?_spec_fwd hProg hdom f fd hPf
    unfold eraseFun? at hEf
    cases hbody : eraseCode? isDead (fd.params.map Prod.fst) fd.body with
    | none => simp [hbody] at hEf
    | some body' =>
      simp only [hbody, Option.map_some, Option.some.injEq] at hEf
      subst hEf
      rw [evalCall_of P' k hPf']
      unfold callFun
      split at heval
      · rename_i hlen
        have hlen2 : vs'.length = fd.params.length := by
          rw [hvs.length_eq]; exact hlen
        simp only [hlen2, ↓reduceIte]
        cases k with
        | zero => simp [later] at heval
        | succ j =>
          simp only [later] at heval ⊢
          have env0 : EnvRelFwd isDead
              (bindAll .leaf (fd.params.map Prod.fst) vs')
              (bindAll .leaf (fd.params.map Prod.fst) vs) :=
            EnvRelFwd.bindAll (EnvRelFwd.empty isDead) hvs (by simpa using hlen)
          exact (ih j (by omega)).2 _ _ _ [] [] fd.body body' v hbody env0 .nil heval
      · cases heval

private theorem evalAlts_rel_fwd {P P' : Program} {isDead : CtorKey → Nat → Bool}
    {k : Nat} {bound : List Var} {ρ' ρ : Env} {J' J : List JEntry} :
    ∀ {alts alts' : List Alt} {d d' : Option Code} {key : CtorKey} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b.size < Code.altsSize alts + Code.optSize d + 2 →
        eraseCode? isDead bound b = some b' →
        eval P k ρ J b = .ok w →
        ∃ w', eval P' k ρ' J' b' = .ok w' ∧ ValRel isDead w' w) →
      eraseAlts? isDead bound alts = some alts' →
      eraseOpt? isDead bound d = some d' →
      evalAlts P k ρ J key alts d = .ok v →
      ∃ v', evalAlts P' k ρ' J' key alts' d' = .ok v' ∧ ValRel isDead v' v
  | [], alts', d, d', key, v, hEval, ha, hd, hev => by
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
        exact hEval c c' v (by simp [Code.altsSize, Code.optSize]) hc hev
  | .mk ak ab :: rest, alts', d, d', key, v, hEval, ha, hd, hev => by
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
          exact hEval ab ab' v (by simp [Code.altsSize]; omega) hb hev
        · rename_i hne
          simp only [hne, ↓reduceIte]
          exact evalAlts_rel_fwd
            (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
            hrest hd hev

private theorem eval_step_fwd {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (ih : SimIHFwd P P' isDead k) :
    ∀ (bound : List Var) (ρ' ρ : Env) (J' J : List JEntry) (c c' : Code) (v : Val),
      eraseCode? isDead bound c = some c' →
      EnvRelFwd isDead ρ' ρ →
      JStackRelFwd isDead J' J →
      eval P k ρ J c = .ok v →
      ∃ v', eval P' k ρ' J' c' = .ok v' ∧ ValRel isDead v' v
  | bound, ρ', ρ, J', J, .bind x r rest, c', v, her, henv, hJ, heval => by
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
            obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
            have hvs := result_ofOption_ok_inv hvsO
            obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
            obtain ⟨vs', hvs', hvsRel⟩ := evalArgs_rel_fwd henv hvs
            obtain ⟨val', hval', hvalRel⟩ := evalCall_step_fwd hProg hdom ih hvsRel hval
            rw [hvs']
            simp only [Result.ofOption, Result.bind_ok, hval']
            exact eval_step_fwd hProg hdom ih (x :: bound) (ρ'.insert x val') (ρ.insert x val) J' J
              rest rest' v hrest (henv.insert x hvalRel) hJ hcont
          | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
            have hnc' := eraseRhs?_ne_call hr (fun _ _ h => by cases h)
            rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)] at heval
            obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
            obtain ⟨val', hval', hvalRel⟩ := evalRhs_rel_fwd hknown hctors henv hr hval
            obtain ⟨v', hres, hvRel⟩ :=
              eval_step_fwd hProg hdom ih (x :: bound) (ρ'.insert x val') (ρ.insert x val) J' J
                rest rest' v hrest (henv.insert x hvalRel) hJ hcont
            refine ⟨v', ?_, hvRel⟩
            rw [eval_bindRhs P' k ρ' J' x r' rest' hnc', hval']
            simp only [Result.bind_ok]
            exact hres
  | bound, ρ', ρ, J', J, .jp j ps isRec b rest, c', v, her, henv, hJ, heval => by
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
          exact eval_step_fwd hProg hdom ih bound ρ' ρ
            ({ id := j, charged := false, env := ρ', params := ps, body := b', isRec } :: J')
            ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J)
            rest rest' v hrest henv (.cons rfl rfl rfl rfl henv hb hJ) heval
  | bound, ρ', ρ, J', J, .jmp j as, c', v, her, henv, hJ, heval => by
      simp only [eraseCode?, Option.some.injEq] at her; subst her
      rw [eval_jmp] at heval
      obtain ⟨⟨e, rest⟩, hluO, hev1⟩ := result_bind_ok_inv heval
      have hlu := result_ofOption_ok_inv hluO
      obtain ⟨vs, hvsO, hev2⟩ := result_bind_ok_inv hev1
      have hvs := result_ofOption_ok_inv hvsO
      obtain ⟨e', rest', _, hlu', hid, hch, hps, hrec, henvE, hbodyE, hrestRel⟩ :=
        lookupJ_rel_fwd hJ hlu
      obtain ⟨vs', hvs', hvsRel⟩ := evalArgs_rel_fwd henv hvs
      rw [eval_jmp_of P' k ρ' J' hlu' hvs']
      unfold jumpTo at hev2 ⊢
      split at hev2
      · rename_i hlen
        have hlen2 : vs'.length = e'.params.length := by
          rw [hvsRel.length_eq, hps]; exact hlen
        simp only [hlen2, ↓reduceIte]
        have hAfter : JStackRelFwd isDead (e'.after rest') (e.after rest) := by
          unfold JEntry.after
          rw [hrec]
          split
          · exact .cons hid rfl hps rfl henvE hbodyE hrestRel
          · exact hrestRel
        have hEnvBind : EnvRelFwd isDead
            (bindAll e'.env e'.params vs') (bindAll e.env e.params vs) := by
          rw [hps]
          exact EnvRelFwd.bindAll henvE hvsRel hlen
        cases hce : e.charged with
        | true =>
          rw [hce] at hev2
          rw [hch, hce]
          simp only [↓reduceIte] at hev2 ⊢
          cases k with
          | zero => simp [later] at hev2
          | succ k' =>
            simp only [later] at hev2 ⊢
            exact (ih k' (by omega)).2 _ _ _ _ _ e.body e'.body v hbodyE hEnvBind hAfter hev2
        | false =>
          rw [hce] at hev2
          rw [hch, hce]
          simp only [Bool.false_eq_true, ↓reduceIte] at hev2 ⊢
          have hw : e.body.size + jweight (e.after rest) < Code.size (.jmp j as) + jweight J := by
            have hlw := lookupJ_weight j hlu
            rw [JEntry.jweight_after]
            simp only [Code.size, JEntry.weight, hce, Bool.false_eq_true, ↓reduceIte] at hlw ⊢
            omega
          exact eval_step_fwd hProg hdom ih _ _ _ _ _ e.body e'.body v hbodyE hEnvBind hAfter hev2
      · cases hev2
  | bound, ρ', ρ, J', J, .case x alts d, c', v, her, henv, hJ, heval => by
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
          obtain ⟨xv, hxO, hev1⟩ := result_bind_ok_inv heval
          have hx := result_ofOption_ok_inv hxO
          obtain ⟨xv', hxv', hxrel⟩ := henv x xv hx
          rw [hxv']
          simp only [Result.ofOption, Result.bind_ok, hknown]
          have hkeyEq : ∀ key fs, xv.asCtor P.known = some (key, fs) →
              ∃ fs', xv'.asCtor P.known = some (key, fs') := by
            intro key fs hct
            cases hxrel with
            | lit _ => exact ⟨fs, hct⟩
            | erased => simp [Val.asCtor] at hct
            | ctor ci fs' _ _ =>
              simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hct ⊢
              exact ⟨fs', hct.1, rfl⟩
          cases hct : xv.asCtor P.known with
          | none => simp [hct] at hev1
          | some pair =>
            rcases pair with ⟨key, fs⟩
            simp only [hct] at hev1
            obtain ⟨fs', hct'⟩ := hkeyEq key fs hct
            simp only [hct']
            exact evalAlts_rel_fwd
              (fun b b' w hsz hb hevB =>
                eval_step_fwd hProg hdom ih bound ρ' ρ J' J b b' w hb henv hJ hevB)
              ha hd hev1
  | _, _, _, _, _, .ret a, c', v, her, henv, _, heval => by
      simp only [eraseCode?, Option.some.injEq] at her; subst her
      rw [eval_ret] at heval ⊢
      have ha := result_ofOption_ok_inv heval
      obtain ⟨v', hav', hvRel⟩ := evalArg_rel_fwd henv ha
      exact ⟨v', by simp [hav', Result.ofOption], hvRel⟩
  | _, _, _, _, _, .tcall f as, c', v, her, henv, _, heval => by
      simp only [eraseCode?, Option.some.injEq] at her; subst her
      rw [eval_tcall] at heval ⊢
      obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
      have hvs := result_ofOption_ok_inv hvsO
      obtain ⟨vs', hvs', hvsRel⟩ := evalArgs_rel_fwd henv hvs
      rw [hvs']
      simp only [Result.ofOption, Result.bind_ok]
      exact evalCall_step_fwd hProg hdom ih hvsRel hcall
  | _, _, _, _, _, .trap, c', _, her, _, _, heval => by
      simp only [eraseCode?, Option.some.injEq] at her; subst her
      rw [eval_trap] at heval; cases heval
termination_by _ _ _ _ J c _ _ _ _ _ _ => c.size + jweight J
decreasing_by
  all_goals first
    | exact hw
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem sim_strong_fwd {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size) :
    ∀ k, SimIHFwd P P' isDead k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk
    have ihJ : SimIHFwd P P' isDead j := ih j hjk
    exact ⟨fun _ _ _ _ hvs hev => evalCall_step_fwd hProg hdom ihJ hvs hev,
           fun bnd ρ' ρ J' J c c' v her henv hJ hev =>
             eval_step_fwd hProg hdom ihJ bnd ρ' ρ J' J c c' v her henv hJ hev⟩

/-- **Main Forward Simulation Theorem for Dead-Field Erasure**:
if `eraseProgram? P isDead = some P'`, all functions in `P` lie below `P.size`, and
`P` evaluates `f vs` to `.ok v`, then for any `ValRel`-related inputs `vs'`, the erased
program `P'` evaluates `f vs'` to `.ok v'` with `ValRel isDead v' v`. -/
theorem evalCall_deadFieldErase_fwd {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} {f : FunId} {vs' vs : List Val} {v : Val}
    (hvs : ValListRel isDead vs' vs)
    (heval : evalCall P k f vs = .ok v) :
    ∃ v', evalCall P' k f vs' = .ok v' ∧ ValRel isDead v' v :=
  evalCall_step_fwd hProg hdom (sim_strong_fwd hProg hdom k) hvs heval

/-- Exact forward soundness on literal results and identical inputs:
`evalCall P k f vs = .ok (.lit l) → evalCall P' k f vs = .ok (.lit l)`. -/
theorem evalCall_deadFieldErase_fwd_lit {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} {f : FunId} {vs : List Val} {l : Lam.Lit}
    (heval : evalCall P k f vs = .ok (.lit l)) :
    evalCall P' k f vs = .ok (.lit l) := by
  obtain ⟨v', hv', hrel⟩ :=
    evalCall_deadFieldErase_fwd hProg hdom (ValListRel.refl isDead vs) heval
  rwa [hrel.eq_of_lit_right] at hv'

/-- Exact forward soundness on nullary constructor results and identical inputs:
`evalCall P k f vs = .ok (.ctor c []) → evalCall P' k f vs = .ok (.ctor c [])`. -/
theorem evalCall_deadFieldErase_fwd_nullary {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} {f : FunId} {vs : List Val} {c : CtorInfo}
    (heval : evalCall P k f vs = .ok (.ctor c [])) :
    evalCall P' k f vs = .ok (.ctor c []) := by
  obtain ⟨v', hv', hrel⟩ :=
    evalCall_deadFieldErase_fwd hProg hdom (ValListRel.refl isDead vs) heval
  rwa [hrel.eq_of_nullary_right] at hv'

/-! ## 5c. Certified `NoDeadFields` / `exportsDeadFree` & Exact Equality on Structured Returns -/

mutual

/-- Structural predicate stating that no constructor anywhere inside `v` has a dead field
under `isDead`. For any such value, `ValRel isDead v' v` collapses to exact equality `v' = v`
(and hence `Fir.obsV v' = Fir.obsV v`). -/
inductive NoDeadFields (isDead : CtorKey → Nat → Bool) : Val → Prop where
  | lit (l : Lam.Lit) : NoDeadFields isDead (.lit l)
  | erased : NoDeadFields isDead .erased
  | ctor (c : CtorInfo) (fs : List Val)
      (hnoDead : ∀ i < fs.length, isDead c.key i = false)
      (hfields : NoDeadFieldsList isDead fs) :
      NoDeadFields isDead (.ctor c fs)

/-- Elementwise `NoDeadFields` predicate on lists of values. -/
inductive NoDeadFieldsList (isDead : CtorKey → Nat → Bool) : List Val → Prop where
  | nil : NoDeadFieldsList isDead []
  | cons {v : Val} {vs : List Val} :
      NoDeadFields isDead v → NoDeadFieldsList isDead vs → NoDeadFieldsList isDead (v :: vs)

end

theorem noDeadFields_nullary (isDead : CtorKey → Nat → Bool) (c : CtorInfo) :
    NoDeadFields isDead (.ctor c []) :=
  .ctor c [] (fun _ h => by cases h) .nil

theorem noDeadFieldsList_litArgs (isDead : CtorKey → Nat → Bool) :
    ∀ ns : List Nat, NoDeadFieldsList isDead (ns.map fun n => .lit (.nat n))
  | [] => .nil
  | _ :: ns => .cons (.lit _) (noDeadFieldsList_litArgs isDead ns)

theorem NoDeadFieldsList.getElem? {isDead : CtorKey → Nat → Bool} :
    ∀ {i : Nat} {fs : List Val} {v : Val},
      NoDeadFieldsList isDead fs → fs[i]? = some v → NoDeadFields isDead v
  | _, _, _, .nil, h => by cases h
  | 0, _, _, .cons hv _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hv
  | i + 1, _, _, .cons _ htl, h => by
    simp only [List.getElem?_cons_succ] at h
    exact htl.getElem? h

mutual

/-- If `ValRel isDead v' v` and no constructor inside `v` has a dead field, then `v' = v`. -/
theorem valRel_eq_of_noDeadFields {isDead : CtorKey → Nat → Bool} :
    ∀ {v' v : Val}, ValRel isDead v' v → NoDeadFields isDead v → v' = v
  | _, _, .lit _, _ => rfl
  | _, _, .erased, _ => rfl
  | _, _, .ctor c fs' fs hfields, .ctor _ _ hnoDead hndList => by
    congr 1
    exact fieldListRel_eq_of_noDeadFields hfields (by simpa using hnoDead) hndList

/-- Positional helper for `valRel_eq_of_noDeadFields`. -/
theorem fieldListRel_eq_of_noDeadFields {isDead : CtorKey → Nat → Bool} {key : CtorKey} :
    ∀ {idx : Nat} {fs' fs : List Val},
      FieldListRel isDead key idx fs' fs →
      (∀ i < fs.length, isDead key (idx + i) = false) →
      NoDeadFieldsList isDead fs →
      fs' = fs
  | _, _, _, .nil _ _, _, _ => rfl
  | idx, _, _, .consDead hd _, hnoDead, _ => by
    have h0 := hnoDead 0 (by simp)
    simp [hd] at h0
  | idx, _, _, .consRel hv htl, hnoDead, .cons hndV hndTl => by
    congr 1
    · exact valRel_eq_of_noDeadFields hv hndV
    · exact fieldListRel_eq_of_noDeadFields htl
        (fun i hi => by
          have := hnoDead (i + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
        hndTl

end

mutual

/-- Symmetric variant: if `ValRel isDead v' v` and `NoDeadFields isDead v'`, then `v' = v`. -/
theorem valRel_eq_of_noDeadFields_left {isDead : CtorKey → Nat → Bool} :
    ∀ {v' v : Val}, ValRel isDead v' v → NoDeadFields isDead v' → v' = v
  | _, _, .lit _, _ => rfl
  | _, _, .erased, _ => rfl
  | _, _, .ctor c fs' fs hfields, .ctor _ _ hnoDead hndList => by
    congr 1
    exact fieldListRel_eq_of_noDeadFields_left hfields (by simpa using hnoDead) hndList

/-- Positional helper for `valRel_eq_of_noDeadFields_left`. -/
theorem fieldListRel_eq_of_noDeadFields_left {isDead : CtorKey → Nat → Bool} {key : CtorKey} :
    ∀ {idx : Nat} {fs' fs : List Val},
      FieldListRel isDead key idx fs' fs →
      (∀ i < fs'.length, isDead key (idx + i) = false) →
      NoDeadFieldsList isDead fs' →
      fs' = fs
  | _, _, _, .nil _ _, _, _ => rfl
  | idx, _, _, .consDead hd _, hnoDead, _ => by
    have h0 := hnoDead 0 (by simp)
    simp [hd] at h0
  | idx, _, _, .consRel hv htl, hnoDead, .cons hndV hndTl => by
    congr 1
    · exact valRel_eq_of_noDeadFields_left hv hndV
    · exact fieldListRel_eq_of_noDeadFields_left htl
        (fun i hi => by
          have := hnoDead (i + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
        hndTl

end

/-- Exact `Fir.obsV` preservation on `NoDeadFields` values related by `ValRel`. -/
theorem valRel_obsV_eq_of_noDeadFields {isDead : CtorKey → Nat → Bool} {v' v : Val}
    (hrel : ValRel isDead v' v) (hnd : NoDeadFields isDead v) :
    Fir.obsV v' = Fir.obsV v := by
  rw [valRel_eq_of_noDeadFields hrel hnd]

theorem valListRel_eq_of_noDeadFields {isDead : CtorKey → Nat → Bool} :
    ∀ {vs' vs : List Val},
      ValListRel isDead vs' vs → NoDeadFieldsList isDead vs → vs' = vs
  | _, _, .nil, .nil => rfl
  | _, _, .cons hv htl, .cons hndV hndTl => by
    congr 1
    · exact valRel_eq_of_noDeadFields hv hndV
    · exact valListRel_eq_of_noDeadFields htl hndTl

/-- `true` iff constructor `c` has at least one dead field index `i < c.arity`. -/
def ctorHasDeadField (isDead : CtorKey → Nat → Bool) (c : CtorInfo) : Bool :=
  (List.range c.arity).any (fun i => isDead c.key i)

private theorem ctorHasDeadField_eq_false {isDead : CtorKey → Nat → Bool} {c : CtorInfo}
    (h : ctorHasDeadField isDead c = false) :
    ∀ i < c.arity, isDead c.key i = false := by
  intro i hi
  unfold ctorHasDeadField at h
  cases hd : isDead c.key i with
  | false => rfl
  | true =>
    have hany : (List.range c.arity).any (fun j => isDead c.key j) = true :=
      List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, hd⟩
    rw [hany] at h; cases h

/-- `true` iff operand `a` is guaranteed to hold a `NoDeadFields` value when all variables
in `dfVars` hold `NoDeadFields` values. -/
def isDeadFreeArg (dfVars : List Var) : Arg → Bool
  | .lit _ | .erased => true
  | .var x => dfVars.contains x

/-- `true` iff a FIR right-hand side is guaranteed to produce a `NoDeadFields` value
given unconditional dead-free functions `dfFns`, input-preserving dead-free functions
`dfPresFns`, and dead-free variables `dfVars`. -/
def rhsIsDeadFree (isDead : CtorKey → Nat → Bool)
    (dfFns dfPresFns : List FunId) (dfVars : List Var) : Rhs → Bool
  | .arg a => isDeadFreeArg dfVars a
  | .ctor c as => !ctorHasDeadField isDead c && as.all (isDeadFreeArg dfVars)
  | .proj x _ _ => dfVars.contains x
  | .prim op _ => !op.isArr
  | .call g as => dfFns.contains g || (dfPresFns.contains g && as.all (isDeadFreeArg dfVars))

mutual

/-- Certified syntactic checker verifying that every value returned by a `Code` block
satisfies `NoDeadFields isDead`. Handles variable shadowing on `.bind`, parameter
shadowing and dead-free-parameter tracking on `.jp`, join-id shadowing on nested `.jp`,
and both unconditional (`dfFns`) and input-preserving (`dfPresFns`) function calls. -/
def codeReturnsDeadFree (isDead : CtorKey → Nat → Bool)
    (dfFns dfPresFns : List FunId) (dfJps : List JoinId) (dfVars : List Var) : Code → Bool
  | .bind x r k =>
    let isDF := rhsIsDeadFree isDead dfFns dfPresFns dfVars r
    let dfv' := if isDF then x :: dfVars else dfVars.filter (· != x)
    codeReturnsDeadFree isDead dfFns dfPresFns dfJps dfv' k
  | .jp j ps isRec b k =>
    let dfJpsWithout := dfJps.filter (· != j)
    let dfJpsBWithout := if isRec then dfJpsWithout else dfJps
    let dfvBWithout := dfVars.filter (fun v => !ps.contains v)
    if codeReturnsDeadFree isDead dfFns dfPresFns dfJpsBWithout dfvBWithout b then
      codeReturnsDeadFree isDead dfFns dfPresFns dfJpsWithout dfVars k
    else if !ps.isEmpty then
      let dfJpsWith := j :: dfJps
      let dfJpsBWith := if isRec then dfJpsWith else dfJps
      codeReturnsDeadFree isDead dfFns dfPresFns dfJpsBWith (ps ++ dfVars) b &&
      codeReturnsDeadFree isDead dfFns dfPresFns dfJpsWith dfVars k
    else
      false
  | .jmp j as =>
    if dfJps.contains j then as.all (isDeadFreeArg dfVars) else true
  | .case _ alts d =>
    altsReturnDeadFree isDead dfFns dfPresFns dfJps dfVars alts &&
    optReturnsDeadFree isDead dfFns dfPresFns dfJps dfVars d
  | .ret a => isDeadFreeArg dfVars a
  | .tcall g as =>
    dfFns.contains g || (dfPresFns.contains g && as.all (isDeadFreeArg dfVars))
  | .trap => true

def altsReturnDeadFree (isDead : CtorKey → Nat → Bool)
    (dfFns dfPresFns : List FunId) (dfJps : List JoinId) (dfVars : List Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    codeReturnsDeadFree isDead dfFns dfPresFns dfJps dfVars b &&
    altsReturnDeadFree isDead dfFns dfPresFns dfJps dfVars rest

def optReturnsDeadFree (isDead : CtorKey → Nat → Bool)
    (dfFns dfPresFns : List FunId) (dfJps : List JoinId) (dfVars : List Var) : Option Code → Bool
  | none => true
  | some c => codeReturnsDeadFree isDead dfFns dfPresFns dfJps dfVars c

end

/-- Pure certified post-fixed-point validator for `(dfFns, dfPresFns)`: checks that every
witnessed function exists in `P.funList`, satisfies `codeReturnsDeadFree` as a true fixed
point, and covers every exported function in `P.exports`. -/
def checkDeadFreeFuns (P : Program) (isDead : CtorKey → Nat → Bool)
    (dfFns dfPresFns : List FunId) : Bool :=
  dfFns.all (fun f => P.funList.any (fun p => p.1 == f)) &&
  dfPresFns.all (fun f => P.funList.any (fun p => p.1 == f)) &&
  P.funList.all (fun (f, fd) =>
    (!dfFns.contains f || codeReturnsDeadFree isDead dfFns dfPresFns [] [] fd.body) &&
    (!dfPresFns.contains f ||
      codeReturnsDeadFree isDead dfFns dfPresFns [] (fd.params.map Prod.fst) fd.body)) &&
  P.exports.all (fun f => dfFns.contains f || dfPresFns.contains f)

private def computeDeadFreeLoop (P : Program) (isDead : CtorKey → Nat → Bool) :
    Nat → List FunId → List FunId → Option (List FunId × List FunId)
  | 0, _, _ => none
  | fuel + 1, dfFns, dfPresFns =>
    let nextDF := P.funList.filterMap fun (f, fd) =>
      if dfFns.contains f && codeReturnsDeadFree isDead dfFns dfPresFns [] [] fd.body then
        some f
      else none
    let nextPres := P.funList.filterMap fun (f, fd) =>
      if dfPresFns.contains f &&
          codeReturnsDeadFree isDead dfFns dfPresFns [] (fd.params.map Prod.fst) fd.body then
        some f
      else none
    if nextDF.length == dfFns.length && nextPres.length == dfPresFns.length then
      some (nextDF, nextPres)
    else
      computeDeadFreeLoop P isDead fuel nextDF nextPres

/-- Certified decidable check that every exported function in `P` only returns values
satisfying `NoDeadFields isDead` (either flat or structured constructors whose reachable
fields are all live), computed as a greatest fixed point over `P.funList` with up to
`2 * P.size + 1` iterations and validated fail-closed by `checkDeadFreeFuns`. -/
def exportsDeadFree (P : Program) (isDead : CtorKey → Nat → Bool) : Bool :=
  let initFns := P.funList.map Prod.fst
  match computeDeadFreeLoop P isDead (2 * P.size + 1) initFns initFns with
  | none => false
  | some (dfFns, dfPresFns) => checkDeadFreeFuns P isDead dfFns dfPresFns

/-- Certified whole-program dead-field erasure gated by `exportsDeadFree`: returns
`some P'` only if `exportsDeadFree P isDead = true` AND `eraseProgram? P isDead = some P'`. -/
def eraseProgramDeadFree? (P : Program) (isDead : CtorKey → Nat → Bool) : Option Program :=
  if exportsDeadFree P isDead then eraseProgram? P isDead else none

theorem eraseProgramDeadFree?_spec {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (h : eraseProgramDeadFree? P isDead = some P') :
    exportsDeadFree P isDead = true ∧ eraseProgram? P isDead = some P' := by
  unfold eraseProgramDeadFree? at h
  cases hdf : exportsDeadFree P isDead with
  | false => simp [hdf] at h
  | true => simp only [hdf, ↓reduceIte] at h; exact ⟨rfl, h⟩

private def EnvDF (isDead : CtorKey → Nat → Bool) (dfVars : List Var) (ρ : Env) : Prop :=
  ∀ x, x ∈ dfVars → ∀ v, ρ.get? x = some v → NoDeadFields isDead v

private theorem EnvDF.empty (isDead : CtorKey → Nat → Bool) (ρ : Env) :
    EnvDF isDead [] ρ :=
  fun _ h => by cases h

private theorem EnvDF.insert {isDead : CtorKey → Nat → Bool} {dfVars : List Var} {ρ : Env}
    (h : EnvDF isDead dfVars ρ) (x : Var) {v : Val} (hv : NoDeadFields isDead v) :
    EnvDF isDead (x :: dfVars) (ρ.insert x v) := by
  intro y hy w hget
  rw [Src.NatMap.get?_insert] at hget
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, Option.some.injEq] at hget
    subst hget; exact hv
  · simp only [hyx, ↓reduceIte] at hget
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact absurd rfl hyx
    · exact h y hmem w hget

private theorem EnvDF.erase {isDead : CtorKey → Nat → Bool} {dfVars : List Var} {ρ : Env}
    (h : EnvDF isDead dfVars ρ) (x : Var) (v : Val) :
    EnvDF isDead (dfVars.filter (· != x)) (ρ.insert x v) := by
  intro y hy w hget
  simp only [List.mem_filter, bne_iff_ne] at hy
  rw [Src.NatMap.get?_insert] at hget
  simp only [hy.2, ↓reduceIte] at hget
  exact h y hy.1 w hget

private theorem EnvDF.bindAll_df {isDead : CtorKey → Nat → Bool}
    {dfVars ps : List Var} {vs : List Val} {ρ : Env}
    (h : EnvDF isDead dfVars ρ)
    (hvs : NoDeadFieldsList isDead vs)
    (hlen : vs.length = ps.length) :
    EnvDF isDead (ps ++ dfVars) (Fir.bindAll ρ ps vs) := by
  induction ps generalizing dfVars vs ρ with
  | nil =>
    cases hvs with
    | nil => exact h
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases hvs with
    | nil => simp at hlen
    | cons hv htl =>
      have h1 := ih (h.insert p hv) htl (by simpa using hlen)
      intro x hx w hget
      apply h1 x _ w hget
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with (rfl | hps) | hdf
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hps
      · exact Or.inr (Or.inr hdf)

private theorem EnvDF.bindAll_erase {isDead : CtorKey → Nat → Bool} :
    ∀ {dfVars ps : List Var} {vs : List Val} {ρ : Env},
      EnvDF isDead dfVars ρ →
      EnvDF isDead (dfVars.filter (fun x => !ps.contains x)) (Fir.bindAll ρ ps vs) := by
  intro dfVars ps
  induction ps generalizing dfVars with
  | nil =>
    intro vs ρ h x hx w hget
    simp only [List.mem_filter, List.contains_nil, Bool.not_false, and_true] at hx
    exact h x hx w hget
  | cons p ps ih =>
    intro vs ρ h
    cases vs with
    | nil =>
      intro x hx w hget
      simp only [List.mem_filter] at hx
      exact h x hx.1 w hget
    | cons v vs =>
      have h1 := ih (vs := vs) (h.erase p v)
      intro x hx w hget
      apply h1 x _ w hget
      simp only [List.mem_filter, Bool.not_eq_true'] at hx ⊢
      have hnotMem : x ∉ p :: ps := by
        intro hmem
        have hc : (p :: ps).contains x = true := List.contains_iff_mem.mpr hmem
        rw [hc] at hx; cases hx.2
      have hne : x ≠ p := fun heq => hnotMem (heq ▸ List.mem_cons_self)
      have hnotTail : ps.contains x = false := by
        cases htc : ps.contains x with
        | false => rfl
        | true =>
          exact absurd (List.mem_cons_of_mem p (List.contains_iff_mem.mp htc)) hnotMem
      exact ⟨⟨hx.1, bne_iff_ne.mpr hne⟩, hnotTail⟩

private inductive JStackDF (isDead : CtorKey → Nat → Bool) (dfFns dfPresFns : List FunId) :
    List JoinId → List JEntry → Prop where
  | nil : JStackDF isDead dfFns dfPresFns [] []
  | consWithout {e : JEntry} {J : List JEntry} {dfJps dfJpsE : List JoinId} {dfVarsE : List Var}
      (hJ : JStackDF isDead dfFns dfPresFns dfJpsE J)
      (henv : EnvDF isDead dfVarsE e.env)
      (hbody : codeReturnsDeadFree isDead dfFns dfPresFns
                 (if e.isRec then dfJpsE.filter (· != e.id) else dfJpsE)
                 (dfVarsE.filter (fun v => !e.params.contains v)) e.body = true)
      (hjps : ∀ j, j ∈ dfJps ↔ j ∈ dfJpsE ∧ j ≠ e.id) :
      JStackDF isDead dfFns dfPresFns dfJps (e :: J)
  | consWith {e : JEntry} {J : List JEntry} {dfJps dfJpsE : List JoinId} {dfVarsE : List Var}
      (hJ : JStackDF isDead dfFns dfPresFns dfJpsE J)
      (henv : EnvDF isDead dfVarsE e.env)
      (hbody : codeReturnsDeadFree isDead dfFns dfPresFns
                 (if e.isRec then e.id :: dfJpsE else dfJpsE)
                 (e.params ++ dfVarsE) e.body = true)
      (hjps : ∀ j, j ∈ dfJps ↔ j = e.id ∨ j ∈ dfJpsE) :
      JStackDF isDead dfFns dfPresFns dfJps (e :: J)

private theorem lookupJ_df {isDead : CtorKey → Nat → Bool} {dfFns dfPresFns : List FunId}
    {j : JoinId} :
    ∀ {dfJps : List JoinId} {J : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackDF isDead dfFns dfPresFns dfJps J →
      lookupJ j J = some (e, rest) →
      ∃ dfJpsB dfVarsB,
        codeReturnsDeadFree isDead dfFns dfPresFns dfJpsB dfVarsB e.body = true ∧
        JStackDF isDead dfFns dfPresFns dfJpsB (e.after rest) ∧
        (∀ vs, vs.length = e.params.length →
          (j ∈ dfJps → NoDeadFieldsList isDead vs) →
          EnvDF isDead dfVarsB (Fir.bindAll e.env e.params vs))
  | _, _, _, _, .nil, h => by simp [lookupJ] at h
  | _, e :: _, _, _, .consWithout hJ henv hbody hjps, h => by
    simp only [lookupJ] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨if e.isRec then _ else _, _, hbody, ?_, fun vs _ _ => EnvDF.bindAll_erase henv⟩
      unfold JEntry.after
      cases hr : e.isRec with
      | true =>
        simp only [↓reduceIte]
        exact .consWithout hJ henv (by simpa [hr] using hbody) (by intro j'; simp [List.mem_filter, bne_iff_ne])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hJ
    · rename_i hne
      obtain ⟨dfJpsB, dfVarsB, hb, hJ', hEnv⟩ := lookupJ_df hJ h
      refine ⟨dfJpsB, dfVarsB, hb, hJ', fun vs hlen himp => hEnv vs hlen fun hjE => ?_⟩
      exact himp ((hjps j).mpr ⟨hjE, Ne.symm hne⟩)
  | _, e :: _, _, _, .consWith hJ henv hbody hjps, h => by
    simp only [lookupJ] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨if e.isRec then _ else _, _, hbody, ?_, fun vs hlen himp => ?_⟩
      · unfold JEntry.after
        cases hr : e.isRec with
        | true =>
          simp only [↓reduceIte]
          exact .consWith hJ henv (by simpa [hr] using hbody) (by intro j'; simp)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hJ
      · have hjIn : j ∈ _ := (hjps j).mpr (Or.inl heq.symm)
        exact EnvDF.bindAll_df henv (himp hjIn) hlen
    · rename_i hne
      obtain ⟨dfJpsB, dfVarsB, hb, hJ', hEnv⟩ := lookupJ_df hJ h
      refine ⟨dfJpsB, dfVarsB, hb, hJ', fun vs hlen himp => hEnv vs hlen fun hjE => ?_⟩
      exact himp ((hjps j).mpr (Or.inr hjE))

private theorem evalArg_noDeadFields {isDead : CtorKey → Nat → Bool} {dfVars : List Var} {ρ : Env}
    (henv : EnvDF isDead dfVars ρ) {a : Arg} {v : Val}
    (ha : isDeadFreeArg dfVars a = true) (hev : a.eval ρ = some v) :
    NoDeadFields isDead v := by
  cases a with
  | var x =>
    simp only [isDeadFreeArg] at ha
    exact henv x (List.contains_iff_mem.mp ha) v hev
  | lit l =>
    simp only [Arg.eval, Option.some.injEq] at hev; subst hev
    exact .lit l
  | erased =>
    simp only [Arg.eval, Option.some.injEq] at hev; subst hev
    exact .erased

private theorem evalArgs_noDeadFields {isDead : CtorKey → Nat → Bool} {dfVars : List Var} {ρ : Env}
    (henv : EnvDF isDead dfVars ρ) :
    ∀ {as : List Arg} {vs : List Val},
      as.all (isDeadFreeArg dfVars) = true →
      evalArgs ρ as = some vs →
      NoDeadFieldsList isDead vs
  | [], vs, _, hev => by
    simp only [evalArgs, Option.some.injEq] at hev; subst hev
    exact .nil
  | a :: as, vs, hall, hev => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold evalArgs at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some v =>
      simp only [ha] at hev
      cases htl : evalArgs ρ as with
      | none => simp [htl] at hev
      | some tl =>
        simp only [htl, Option.some.injEq] at hev; subst hev
        exact .cons (evalArg_noDeadFields henv hall.1 ha) (evalArgs_noDeadFields henv hall.2 htl)

private theorem evalRhs_noDeadFields {P : Program} {isDead : CtorKey → Nat → Bool}
    {dfFns dfPresFns : List FunId} {dfVars : List Var} {ρ : Env}
    (henv : EnvDF isDead dfVars ρ) {r : Rhs} {v : Val}
    (hr : rhsIsDeadFree isDead dfFns dfPresFns dfVars r = true)
    (hev : evalRhs P ρ r = .ok v) :
    NoDeadFields isDead v := by
  cases r with
  | arg a =>
    simp only [rhsIsDeadFree] at hr
    simp only [evalRhs] at hev
    exact evalArg_noDeadFields henv hr (result_ofOption_ok_inv hev)
  | ctor c as =>
    simp only [rhsIsDeadFree, Bool.and_eq_true, Bool.not_eq_true'] at hr
    simp only [evalRhs] at hev
    cases hvs : evalArgs ρ as with
    | none => simp [hvs] at hev
    | some vs =>
      simp only [hvs] at hev
      split at hev
      · rename_i hlen
        simp only [Result.ok.injEq] at hev; subst hev
        have hnoDead := ctorHasDeadField_eq_false hr.1
        refine .ctor c vs (fun i hi => hnoDead i (by omega)) ?_
        exact evalArgs_noDeadFields henv hr.2 hvs
      · cases hev
  | proj x c i =>
    simp only [rhsIsDeadFree] at hr
    simp only [evalRhs] at hev
    cases hx : ρ.get? x with
    | none => simp [hx] at hev
    | some xv =>
      simp only [hx] at hev
      have hxvDF : NoDeadFields isDead xv := henv x (List.contains_iff_mem.mp hr) xv hx
      cases hxvDF with
      | lit l =>
        cases l with
        | nat n =>
          cases n with
          | zero =>
            simp only [Val.asCtor] at hev
            cases hnz : P.known.natZero with
            | none => simp [hnz] at hev
            | some k =>
              simp only [hnz, Option.map_some] at hev
              split at hev <;> simp [Result.ofOption] at hev
          | succ m =>
            simp only [Val.asCtor] at hev
            cases hns : P.known.natSucc with
            | none => simp [hns] at hev
            | some k =>
              simp only [hns, Option.map_some] at hev
              split at hev
              · have hgi := result_ofOption_ok_inv hev
                cases i with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi
                  subst hgi; exact .lit (.nat m)
                | succ i' => simp at hgi
              · cases hev
        | str _ => simp [Val.asCtor] at hev
      | erased => simp [Val.asCtor] at hev
      | ctor ci fs _ hfs =>
        simp only [Val.asCtor] at hev
        split at hev
        · have hgi := result_ofOption_ok_inv hev
          exact hfs.getElem? hgi
        · cases hev
  | prim op as =>
    simp only [rhsIsDeadFree, Bool.not_eq_true'] at hr
    simp only [evalRhs] at hev
    cases hvs : evalArgs ρ as with
    | none => simp [hvs] at hev
    | some vs =>
      simp only [hvs] at hev
      unfold primResult at hev
      cases hna : natArgs vs with
      | none => rw [hna, arrResult_of_not_arr hr] at hev; cases hev
      | some ns =>
        simp only [hna] at hev
        cases hsem : op.sem ns with
        | none => simp only [hsem, arrResult_of_not_arr hr] at hev; cases hev
        | some r =>
          simp only [hsem] at hev
          cases r with
          | nat n =>
            simp only [Result.ok.injEq] at hev; subst hev
            exact .lit (.nat n)
          | bool b =>
            have hbv := result_ofOption_ok_inv hev
            unfold boolVal at hbv
            cases hbk : (if b then P.known.boolTrue else P.known.boolFalse) with
            | none => simp [hbk] at hbv
            | some ck =>
              simp only [hbk] at hbv
              cases hci : P.ctorInfo? ck with
              | none => simp [hci] at hbv
              | some ci =>
                simp only [hci, Option.map_some, Option.some.injEq] at hbv
                subst hbv
                exact noDeadFields_nullary isDead ci
  | call _ _ => simp [evalRhs] at hev

private theorem checkDeadFreeFuns_spec {P : Program} {isDead : CtorKey → Nat → Bool}
    {dfFns dfPresFns : List FunId}
    (h : checkDeadFreeFuns P isDead dfFns dfPresFns = true) :
    (∀ f fd, f ∈ dfFns → P.fun? f = some fd →
      codeReturnsDeadFree isDead dfFns dfPresFns [] [] fd.body = true) ∧
    (∀ f fd, f ∈ dfPresFns → P.fun? f = some fd →
      codeReturnsDeadFree isDead dfFns dfPresFns [] (fd.params.map Prod.fst) fd.body = true) ∧
    (∀ f, f ∈ P.exports → f ∈ dfFns ∨ f ∈ dfPresFns) := by
  unfold checkDeadFreeFuns at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hDFin, hPresIn⟩, hBodies⟩, hExps⟩ := h
  have mem_funList : ∀ {f : FunId} {fd : Fun},
      P.funList.any (fun p => p.1 == f) = true → P.fun? f = some fd → (f, fd) ∈ P.funList := by
    intro f fd hany hPf
    obtain ⟨⟨g, gd⟩, hmem, hgf⟩ := List.any_eq_true.mp hany
    have hgfEq : g = f := beq_iff_eq.mp hgf
    subst hgfEq
    have hmem2 := hmem
    simp only [Program.funList, List.mem_filterMap, List.mem_range] at hmem2
    obtain ⟨g', _, hp⟩ := hmem2
    cases hg' : P.fun? g' with
    | none => simp [hg'] at hp
    | some d' =>
      simp only [hg', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [hPf] at hg'
      obtain rfl := Option.some.inj hg'
      exact hmem
  refine ⟨?_, ?_, ?_⟩
  · intro f fd hf hPf
    have hmem := mem_funList (hDFin f hf) hPf
    have hb := (hBodies (f, fd) hmem).1
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hb
    rcases hb with hfalse | hok
    · rw [List.contains_iff_mem.mpr hf] at hfalse; cases hfalse
    · exact hok
  · intro f fd hf hPf
    have hmem := mem_funList (hPresIn f hf) hPf
    have hb := (hBodies (f, fd) hmem).2
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hb
    rcases hb with hfalse | hok
    · rw [List.contains_iff_mem.mpr hf] at hfalse; cases hfalse
    · exact hok
  · intro f hf
    have he := hExps f hf
    simp only [Bool.or_eq_true] at he
    exact he.imp List.contains_iff_mem.mp List.contains_iff_mem.mp

private abbrev DFSimIH (P : Program) (isDead : CtorKey → Nat → Bool)
    (dfFns dfPresFns : List FunId) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f vs v, f ∈ dfFns → evalCall P j f vs = .ok v → NoDeadFields isDead v) ∧
    (∀ f vs v, f ∈ dfPresFns → NoDeadFieldsList isDead vs →
      evalCall P j f vs = .ok v → NoDeadFields isDead v) ∧
    (∀ dfJps dfVars ρ J c v,
      codeReturnsDeadFree isDead dfFns dfPresFns dfJps dfVars c = true →
      EnvDF isDead dfVars ρ →
      JStackDF isDead dfFns dfPresFns dfJps J →
      eval P j ρ J c = .ok v →
      NoDeadFields isDead v)

private theorem evalCall_df_step_uncond {P : Program} {isDead : CtorKey → Nat → Bool}
    {dfFns dfPresFns : List FunId}
    (hChk : checkDeadFreeFuns P isDead dfFns dfPresFns = true)
    {k : Nat} (ih : DFSimIH P isDead dfFns dfPresFns k)
    {f : FunId} {vs : List Val} {v : Val}
    (hf : f ∈ dfFns)
    (heval : evalCall P k f vs = .ok v) :
    NoDeadFields isDead v := by
  rw [evalCall_eq] at heval
  cases hPf : P.fun? f with
  | none => rw [hPf] at heval; cases heval
  | some fd =>
    rw [hPf] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    split at heval
    · cases k with
      | zero => simp [later] at heval
      | succ j =>
        simp only [later] at heval
        have hbody := (checkDeadFreeFuns_spec hChk).1 f fd hf hPf
        exact (ih j (by omega)).2.2 [] [] _ [] fd.body v hbody (EnvDF.empty isDead _) .nil heval
    · cases heval

private theorem evalCall_df_step_pres {P : Program} {isDead : CtorKey → Nat → Bool}
    {dfFns dfPresFns : List FunId}
    (hChk : checkDeadFreeFuns P isDead dfFns dfPresFns = true)
    {k : Nat} (ih : DFSimIH P isDead dfFns dfPresFns k)
    {f : FunId} {vs : List Val} {v : Val}
    (hf : f ∈ dfPresFns)
    (hvs : NoDeadFieldsList isDead vs)
    (heval : evalCall P k f vs = .ok v) :
    NoDeadFields isDead v := by
  rw [evalCall_eq] at heval
  cases hPf : P.fun? f with
  | none => rw [hPf] at heval; cases heval
  | some fd =>
    rw [hPf] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    split at heval
    · rename_i hlen
      cases k with
      | zero => simp [later] at heval
      | succ j =>
        simp only [later] at heval
        have hbody := (checkDeadFreeFuns_spec hChk).2.1 f fd hf hPf
        have henv : EnvDF isDead (fd.params.map Prod.fst ++ [])
            (Fir.bindAll .leaf (fd.params.map Prod.fst) vs) :=
          EnvDF.bindAll_df (EnvDF.empty isDead _) hvs (by simpa using hlen)
        simp only [List.append_nil] at henv
        exact (ih j (by omega)).2.2 [] _ _ [] fd.body v hbody henv .nil heval
    · cases heval

private theorem evalAlts_df_step {P : Program} {isDead : CtorKey → Nat → Bool}
    {dfFns dfPresFns : List FunId} {k : Nat} {dfJps : List JoinId} {dfVars : List Var}
    {ρ : Env} {J : List JEntry} :
    ∀ {alts : List Alt} {d : Option Code} {key : CtorKey} {v : Val},
      (∀ (b : Code) (w : Val),
        b.size < Code.altsSize alts + Code.optSize d + 2 →
        codeReturnsDeadFree isDead dfFns dfPresFns dfJps dfVars b = true →
        eval P k ρ J b = .ok w →
        NoDeadFields isDead w) →
      altsReturnDeadFree isDead dfFns dfPresFns dfJps dfVars alts = true →
      optReturnsDeadFree isDead dfFns dfPresFns dfJps dfVars d = true →
      evalAlts P k ρ J key alts d = .ok v →
      NoDeadFields isDead v
  | [], d, key, v, hEval, _, hd, hev => by
    cases d with
    | none => rw [evalAlts_nil] at hev; cases hev
    | some c =>
      rw [evalAlts_nil] at hev
      exact hEval c v (by simp [Code.altsSize, Code.optSize]) hd hev
  | .mk ak ab :: rest, d, key, v, hEval, ha, hd, hev => by
    unfold altsReturnDeadFree at ha
    simp only [Bool.and_eq_true] at ha
    rw [evalAlts_cons] at hev
    split at hev
    · exact hEval ab v (by simp [Code.altsSize]; omega) ha.1 hev
    · exact evalAlts_df_step
        (fun b w hsz => hEval b w (by simp [Code.altsSize]; omega))
        ha.2 hd hev

private theorem eval_df_step {P : Program} {isDead : CtorKey → Nat → Bool}
    {dfFns dfPresFns : List FunId}
    (hChk : checkDeadFreeFuns P isDead dfFns dfPresFns = true)
    {k : Nat} (ih : DFSimIH P isDead dfFns dfPresFns k) :
    ∀ (dfJps : List JoinId) (dfVars : List Var) (ρ : Env) (J : List JEntry) (c : Code) (v : Val),
      codeReturnsDeadFree isDead dfFns dfPresFns dfJps dfVars c = true →
      EnvDF isDead dfVars ρ →
      JStackDF isDead dfFns dfPresFns dfJps J →
      eval P k ρ J c = .ok v →
      NoDeadFields isDead v
  | dfJps, dfVars, ρ, J, .bind x r rest, v, hcheck, henv, hJ, heval => by
      unfold codeReturnsDeadFree at hcheck
      dsimp only at hcheck
      by_cases hcall : ∃ g as, r = .call g as
      · obtain ⟨g, as, rfl⟩ := hcall
        rw [eval_bindCall] at heval
        obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
        have hvs := result_ofOption_ok_inv hvsO
        obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
        cases hisDF : rhsIsDeadFree isDead dfFns dfPresFns dfVars (.call g as) with
        | true =>
          simp only [hisDF, ↓reduceIte] at hcheck
          simp only [rhsIsDeadFree, Bool.or_eq_true, Bool.and_eq_true] at hisDF
          have hvalDF : NoDeadFields isDead val := by
            rcases hisDF with hUncond | ⟨hPres, hArgs⟩
            · exact evalCall_df_step_uncond hChk ih (List.contains_iff_mem.mp hUncond) hval
            · exact evalCall_df_step_pres hChk ih (List.contains_iff_mem.mp hPres)
                (evalArgs_noDeadFields henv hArgs hvs) hval
          exact eval_df_step hChk ih dfJps (x :: dfVars) (ρ.insert x val) J rest v
            hcheck (henv.insert x hvalDF) hJ hcont
        | false =>
          simp only [hisDF, Bool.false_eq_true, ↓reduceIte] at hcheck
          exact eval_df_step hChk ih dfJps (dfVars.filter (· != x)) (ρ.insert x val) J rest v
            hcheck (henv.erase x val) hJ hcont
      · have hnc : ∀ g as, r ≠ .call g as := fun g as heq => hcall ⟨g, as, heq⟩
        rw [eval_bindRhs P k ρ J x r rest hnc] at heval
        obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
        cases hisDF : rhsIsDeadFree isDead dfFns dfPresFns dfVars r with
        | true =>
          simp only [hisDF, ↓reduceIte] at hcheck
          have hvalDF := evalRhs_noDeadFields henv hisDF hval
          exact eval_df_step hChk ih dfJps (x :: dfVars) (ρ.insert x val) J rest v
            hcheck (henv.insert x hvalDF) hJ hcont
        | false =>
          simp only [hisDF, Bool.false_eq_true, ↓reduceIte] at hcheck
          exact eval_df_step hChk ih dfJps (dfVars.filter (· != x)) (ρ.insert x val) J rest v
            hcheck (henv.erase x val) hJ hcont
  | dfJps, dfVars, ρ, J, .jp j ps isRec b rest, v, hcheck, henv, hJ, heval => by
      unfold codeReturnsDeadFree at hcheck
      dsimp only at hcheck
      rw [eval_jp] at heval
      cases hb1 : codeReturnsDeadFree isDead dfFns dfPresFns
          (if isRec then dfJps.filter (· != j) else dfJps)
          (dfVars.filter (fun u => !ps.contains u)) b with
      | true =>
        simp only [hb1, ↓reduceIte] at hcheck
        have hJ' : JStackDF isDead dfFns dfPresFns (dfJps.filter (· != j))
            ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J) :=
          .consWithout hJ henv hb1 (by intro j'; simp [List.mem_filter, bne_iff_ne])
        exact eval_df_step hChk ih _ dfVars ρ _ rest v hcheck henv hJ' heval
      | false =>
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hcheck
        cases hne : ps.isEmpty with
        | true => simp [hne] at hcheck
        | false =>
          simp only [hne, Bool.not_false, ↓reduceIte, Bool.and_eq_true] at hcheck
          have hJ' : JStackDF isDead dfFns dfPresFns (j :: dfJps)
              ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J) :=
            .consWith hJ henv hcheck.1 (by intro j'; simp)
          exact eval_df_step hChk ih _ dfVars ρ _ rest v hcheck.2 henv hJ' heval
  | dfJps, dfVars, ρ, J, .jmp j as, v, hcheck, henv, hJ, heval => by
      rw [eval_jmp] at heval
      obtain ⟨⟨e, rest⟩, hluO, hev1⟩ := result_bind_ok_inv heval
      have hlu := result_ofOption_ok_inv hluO
      obtain ⟨vs, hvsO, hev2⟩ := result_bind_ok_inv hev1
      have hvs := result_ofOption_ok_inv hvsO
      obtain ⟨dfJpsB, dfVarsB, hbodyB, hJB, hEnvB⟩ := lookupJ_df hJ hlu
      unfold jumpTo at hev2
      split at hev2
      · rename_i hlen
        have hEnvBind : EnvDF isDead dfVarsB (Fir.bindAll e.env e.params vs) := by
          apply hEnvB vs hlen
          intro hjMem
          have hjc : dfJps.contains j = true := List.contains_iff_mem.mpr hjMem
          simp only [codeReturnsDeadFree, hjc, ↓reduceIte] at hcheck
          exact evalArgs_noDeadFields henv hcheck hvs
        cases hce : e.charged with
        | true =>
          simp only [hce, ↓reduceIte] at hev2
          cases k with
          | zero => simp [later] at hev2
          | succ k' =>
            simp only [later] at hev2
            exact (ih k' (by omega)).2.2 dfJpsB dfVarsB _ _ e.body v hbodyB hEnvBind hJB hev2
        | false =>
          simp only [hce, Bool.false_eq_true, ↓reduceIte] at hev2
          have hw : e.body.size + jweight (e.after rest) < Code.size (.jmp j as) + jweight J := by
            have hlw := lookupJ_weight j hlu
            rw [JEntry.jweight_after]
            simp only [Code.size, JEntry.weight, hce, Bool.false_eq_true, ↓reduceIte] at hlw ⊢
            omega
          exact eval_df_step hChk ih dfJpsB dfVarsB _ _ e.body v hbodyB hEnvBind hJB hev2
      · cases hev2
  | dfJps, dfVars, ρ, J, .case x alts d, v, hcheck, henv, hJ, heval => by
      unfold codeReturnsDeadFree at hcheck
      simp only [Bool.and_eq_true] at hcheck
      rw [eval_case] at heval
      obtain ⟨xv, _, hev1⟩ := result_bind_ok_inv heval
      cases hct : xv.asCtor P.known with
      | none => simp [hct] at hev1
      | some pair =>
        rcases pair with ⟨key, fs⟩
        simp only [hct] at hev1
        exact evalAlts_df_step
          (fun b w hsz hb hevB =>
            eval_df_step hChk ih dfJps dfVars ρ J b w hb henv hJ hevB)
          hcheck.1 hcheck.2 hev1
  | _, dfVars, ρ, _, .ret a, v, hcheck, henv, _, heval => by
      simp only [codeReturnsDeadFree] at hcheck
      rw [eval_ret] at heval
      exact evalArg_noDeadFields henv hcheck (result_ofOption_ok_inv heval)
  | _, dfVars, ρ, _, .tcall g as, v, hcheck, henv, _, heval => by
      simp only [codeReturnsDeadFree, Bool.or_eq_true, Bool.and_eq_true] at hcheck
      rw [eval_tcall] at heval
      obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
      have hvs := result_ofOption_ok_inv hvsO
      rcases hcheck with hUncond | ⟨hPres, hArgs⟩
      · exact evalCall_df_step_uncond hChk ih (List.contains_iff_mem.mp hUncond) hcall
      · exact evalCall_df_step_pres hChk ih (List.contains_iff_mem.mp hPres)
          (evalArgs_noDeadFields henv hArgs hvs) hcall
  | _, _, _, _, .trap, _, _, _, _, heval => by
      rw [eval_trap] at heval; cases heval
termination_by _ _ _ J c _ _ _ _ _ => c.size + jweight J
decreasing_by
  all_goals first
    | exact hw
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem df_strong {P : Program} {isDead : CtorKey → Nat → Bool}
    {dfFns dfPresFns : List FunId}
    (hChk : checkDeadFreeFuns P isDead dfFns dfPresFns = true) :
    ∀ k, DFSimIH P isDead dfFns dfPresFns k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk
    have ihJ : DFSimIH P isDead dfFns dfPresFns j := ih j hjk
    exact ⟨fun _ _ _ hf hev => evalCall_df_step_uncond hChk ihJ hf hev,
           fun _ _ _ hf hvs hev => evalCall_df_step_pres hChk ihJ hf hvs hev,
           fun dfJps dfVars ρ J c v hc henv hJ hev =>
             eval_df_step hChk ihJ dfJps dfVars ρ J c v hc henv hJ hev⟩

/-- Soundness of `exportsDeadFree`: any successful call to an exported function of `P`
on `NoDeadFields` arguments returns a value satisfying `NoDeadFields isDead`. -/
theorem evalCall_noDeadFields_of_exportsDeadFree {P : Program} {isDead : CtorKey → Nat → Bool}
    (hdf : exportsDeadFree P isDead = true)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val}
    (hf : f ∈ P.exports)
    (hvs : NoDeadFieldsList isDead vs)
    (heval : evalCall P k f vs = .ok v) :
    NoDeadFields isDead v := by
  unfold exportsDeadFree at hdf
  cases hloop : computeDeadFreeLoop P isDead (2 * P.size + 1)
      (P.funList.map Prod.fst) (P.funList.map Prod.fst) with
  | none => simp [hloop] at hdf
  | some pair =>
    rcases pair with ⟨dfFns, dfPresFns⟩
    simp only [hloop] at hdf
    have hSpec := checkDeadFreeFuns_spec hdf
    have ih := df_strong hdf k
    rcases hSpec.2.2 f hf with hUncond | hPres
    · exact evalCall_df_step_uncond hdf ih hUncond heval
    · exact evalCall_df_step_pres hdf ih hPres hvs heval

/-- **Exact Backward Soundness on Structured Returns under `exportsDeadFree`**:
when `eraseProgramDeadFree? P isDead = some P'`, `f ∈ P.exports`, inputs satisfy
`ValListRel isDead vs' vs` and `NoDeadFieldsList isDead vs`, any successful evaluation
`Fir.evalCall P' k f vs' = .ok v'` yields the exact same result `Fir.evalCall P k f vs = .ok v'`
(preserving `Fir.obsV` identically on structured constructor returns). -/
theorem evalCall_deadFieldErase_eq_of_exportsDeadFree
    {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgramDeadFree? P isDead = some P')
    {k : Nat} {f : FunId} {vs' vs : List Val} {v' : Val}
    (hf : f ∈ P.exports)
    (hvs : ValListRel isDead vs' vs)
    (hnd : NoDeadFieldsList isDead vs)
    (heval : evalCall P' k f vs' = .ok v') :
    evalCall P k f vs = .ok v' := by
  obtain ⟨hdf, hErase⟩ := eraseProgramDeadFree?_spec hProg
  obtain ⟨v, hv, hrel⟩ := evalCall_deadFieldErase hErase hvs heval
  have hndV := evalCall_noDeadFields_of_exportsDeadFree hdf hf hnd hv
  rwa [valRel_eq_of_noDeadFields hrel hndV]

/-- Explicit `Fir.obsV` preservation corollary for `evalCall_deadFieldErase_eq_of_exportsDeadFree`. -/
theorem evalCall_deadFieldErase_obsV_of_exportsDeadFree
    {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgramDeadFree? P isDead = some P')
    {k : Nat} {f : FunId} {vs' vs : List Val} {v' : Val}
    (hf : f ∈ P.exports)
    (hvs : ValListRel isDead vs' vs)
    (hnd : NoDeadFieldsList isDead vs)
    (heval : evalCall P' k f vs' = .ok v') :
    ∃ v, evalCall P k f vs = .ok v ∧ v' = v ∧ Fir.obsV v' = Fir.obsV v :=
  ⟨v', evalCall_deadFieldErase_eq_of_exportsDeadFree hProg hf hvs hnd heval, rfl, rfl⟩

/-- Exact forward soundness whenever the original output `v` satisfies `NoDeadFields isDead`. -/
theorem evalCall_deadFieldErase_fwd_noDeadFields
    {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgram? P isDead = some P')
    (hdom : ∀ g gd, P.fun? g = some gd → g < P.size)
    {k : Nat} {f : FunId} {vs' vs : List Val} {v : Val}
    (hvs : ValListRel isDead vs' vs)
    (hnd : NoDeadFields isDead v)
    (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f vs' = .ok v := by
  obtain ⟨v', hv', hrel⟩ := evalCall_deadFieldErase_fwd hProg hdom hvs heval
  rwa [valRel_eq_of_noDeadFields hrel hnd] at hv'

/-- **Exact Forward Soundness on Structured Returns under `exportsDeadFree`**:
when `eraseProgramDeadFree? P isDead = some P'`, all functions lie below `P.size`,
`f ∈ P.exports`, and inputs satisfy `ValListRel isDead vs' vs` and `NoDeadFieldsList isDead vs`,
`Fir.evalCall P k f vs = .ok v → Fir.evalCall P' k f vs' = .ok v` (exact equality, preserving
`Fir.obsV` identically). -/
theorem evalCall_deadFieldErase_fwd_eq
    {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgramDeadFree? P isDead = some P')
    (hdom : ∀ g gd, P.fun? g = some gd → g < P.size)
    {k : Nat} {f : FunId} {vs' vs : List Val} {v : Val}
    (hf : f ∈ P.exports)
    (hvs : ValListRel isDead vs' vs)
    (hnd : NoDeadFieldsList isDead vs)
    (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f vs' = .ok v := by
  obtain ⟨hdf, hErase⟩ := eraseProgramDeadFree?_spec hProg
  have hndV := evalCall_noDeadFields_of_exportsDeadFree hdf hf hnd heval
  exact evalCall_deadFieldErase_fwd_noDeadFields hErase hdom hvs hndV heval

/-- Explicit `Fir.obsV` preservation corollary for `evalCall_deadFieldErase_fwd_eq`. -/
theorem evalCall_deadFieldErase_fwd_obsV_of_exportsDeadFree
    {P P' : Program} {isDead : CtorKey → Nat → Bool}
    (hProg : eraseProgramDeadFree? P isDead = some P')
    (hdom : ∀ g gd, P.fun? g = some gd → g < P.size)
    {k : Nat} {f : FunId} {vs' vs : List Val} {v : Val}
    (hf : f ∈ P.exports)
    (hvs : ValListRel isDead vs' vs)
    (hnd : NoDeadFieldsList isDead vs)
    (heval : evalCall P k f vs = .ok v) :
    ∃ v', evalCall P' k f vs' = .ok v' ∧ v' = v ∧ Fir.obsV v' = Fir.obsV v :=
  ⟨v, evalCall_deadFieldErase_fwd_eq hProg hdom hf hvs hnd heval, rfl, rfl⟩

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

private def maxVarArg (acc : Nat) : Arg → Nat
  | .var x => max acc x
  | _ => acc

private def maxVarArgs (acc : Nat) (as : List Arg) : Nat :=
  as.foldl maxVarArg acc

private def maxVarRhs (acc : Nat) : Rhs → Nat
  | .arg a => maxVarArg acc a
  | .ctor _ as | .prim _ as | .call _ as => maxVarArgs acc as
  | .proj y _ _ => max acc y

private structure FlatMetaAcc where
  maxVar : Nat := 0
  callees : Std.HashSet FunId := {}

mutual

private def scanFlatMetaCode (acc : FlatMetaAcc) : Code → FlatMetaAcc
  | .bind x r k =>
    let mv := max (max acc.maxVar x) (maxVarRhs 0 r)
    let cs := match r with
      | .call g _ => acc.callees.insert g
      | _ => acc.callees
    scanFlatMetaCode { maxVar := mv, callees := cs } k
  | .jp _ ps _ b k =>
    let mv := ps.foldl max acc.maxVar
    let acc1 := scanFlatMetaCode { acc with maxVar := mv } b
    scanFlatMetaCode acc1 k
  | .case x alts d =>
    let acc1 := scanFlatMetaAlts { acc with maxVar := max acc.maxVar x } alts
    scanFlatMetaOpt acc1 d
  | .jmp _ as => { acc with maxVar := maxVarArgs acc.maxVar as }
  | .ret a => { acc with maxVar := maxVarArg acc.maxVar a }
  | .tcall g as =>
    { maxVar := maxVarArgs acc.maxVar as, callees := acc.callees.insert g }
  | .trap => acc

private def scanFlatMetaAlts (acc : FlatMetaAcc) : List Alt → FlatMetaAcc
  | [] => acc
  | .mk _ b :: rest => scanFlatMetaAlts (scanFlatMetaCode acc b) rest

private def scanFlatMetaOpt (acc : FlatMetaAcc) : Option Code → FlatMetaAcc
  | none => acc
  | some c => scanFlatMetaCode acc c

end

private def isFlatArgArr (flatVars : Array Bool) : Arg → Bool
  | .lit _ | .erased => true
  | .var x => flatVars.getD x false

private def withErasedFlatVars (vf : Array Bool) (f : Array Bool → Bool × Array Bool) :
    List Var → Bool × Array Bool
  | [] => f vf
  | p :: rest =>
    if p < vf.size then
      let prev := vf[p]!
      let (ok, vf1) := withErasedFlatVars (vf.set! p false) f rest
      (ok, vf1.set! p prev)
    else
      withErasedFlatVars vf f rest

mutual

private def codeReturnsFlatArr (flatFns : Array Bool) (flatVars : Array Bool) :
    Code → Bool × Array Bool
  | .bind x r k =>
    let isFlat := match r with
      | .arg a => isFlatArgArr flatVars a
      | .ctor c _ => c.arity == 0
      | .prim op _ => !op.isArr
      | .call g _ => flatFns.getD g false
      | .proj _ _ _ => false
    if x < flatVars.size then
      let prev := flatVars[x]!
      let (ok, vf1) := codeReturnsFlatArr flatFns (flatVars.set! x isFlat) k
      (ok, vf1.set! x prev)
    else
      codeReturnsFlatArr flatFns flatVars k
  | .jp _ ps _ b k =>
    let (okB, vf1) := withErasedFlatVars flatVars (fun vf => codeReturnsFlatArr flatFns vf b) ps
    if okB then codeReturnsFlatArr flatFns vf1 k
    else (false, vf1)
  | .case _ alts d =>
    let (okA, vf1) := altsReturnFlatArr flatFns flatVars alts
    if okA then optReturnsFlatArr flatFns vf1 d
    else (false, vf1)
  | .jmp _ _ | .trap => (true, flatVars)
  | .ret a => (isFlatArgArr flatVars a, flatVars)
  | .tcall g _ => (flatFns.getD g false, flatVars)

private def altsReturnFlatArr (flatFns : Array Bool) (flatVars : Array Bool) :
    List Alt → Bool × Array Bool
  | [] => (true, flatVars)
  | .mk _ b :: rest =>
    let (ok, vf1) := codeReturnsFlatArr flatFns flatVars b
    if ok then altsReturnFlatArr flatFns vf1 rest
    else (false, vf1)

private def optReturnsFlatArr (flatFns : Array Bool) (flatVars : Array Bool) :
    Option Code → Bool × Array Bool
  | none => (true, flatVars)
  | some c => codeReturnsFlatArr flatFns flatVars c

end

private def isFlatArgSet (flatVars : Std.HashSet Var) : Arg → Bool
  | .lit _ | .erased => true
  | .var x => flatVars.contains x

mutual

private def codeReturnsFlatSet (flatFns : Array Bool) (flatVars : Std.HashSet Var) : Code → Bool
  | .bind x r k =>
    let isFlat := match r with
      | .arg a => isFlatArgSet flatVars a
      | .ctor c _ => c.arity == 0
      | .prim op _ => !op.isArr
      | .call g _ => flatFns.getD g false
      | .proj _ _ _ => false
    let fv' := if isFlat then flatVars.insert x else flatVars.erase x
    codeReturnsFlatSet flatFns fv' k
  | .jp _ ps _ b k =>
    let fvB := ps.foldl (init := flatVars) fun s p => s.erase p
    codeReturnsFlatSet flatFns fvB b && codeReturnsFlatSet flatFns flatVars k
  | .case _ alts d =>
    altsReturnFlatSet flatFns flatVars alts && optReturnsFlatSet flatFns flatVars d
  | .jmp _ _ | .trap => true
  | .ret a => isFlatArgSet flatVars a
  | .tcall g _ => flatFns.getD g false

private def altsReturnFlatSet (flatFns : Array Bool) (flatVars : Std.HashSet Var) :
    List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeReturnsFlatSet flatFns flatVars b && altsReturnFlatSet flatFns flatVars rest

private def optReturnsFlatSet (flatFns : Array Bool) (flatVars : Std.HashSet Var) :
    Option Code → Bool
  | none => true
  | some c => codeReturnsFlatSet flatFns flatVars c

end

/-- Greatest-fixed-point check that every exported function in `P` only returns
flat values (literals, erased values, or nullary constructors such as `Bool` / `Unit`),
so `evalCall_deadFieldErase_lit` / `evalCall_deadFieldErase_nullary` give exact
output equality with zero readback divergence. Propagates non-flatness over a
reverse-caller worklist and fails closed (`false`) if the step bound is exhausted. -/
def exportsAreFlat (P : Program) : Bool := Id.run do
  let funs := P.funList
  let maxFid := funs.foldl (init := P.size) fun m (f, _) => max m (f + 1)
  let mut funArr : Array (Option Fun) := Array.replicate maxFid none
  let mut flatFns : Array Bool := Array.replicate maxFid false
  let mut callersOf : Array (List FunId) := Array.replicate maxFid []
  let mut inQueue : Array Bool := Array.replicate maxFid false
  let mut worklist : Array FunId := Array.mkEmpty funs.length
  let mut maxVar : Nat := 0
  let mut totalEdges : Nat := 0
  for (f, fd) in funs do
    funArr := funArr.set! f (some fd)
    flatFns := flatFns.set! f true
    inQueue := inQueue.set! f true
    worklist := worklist.push f
    let initMax := fd.params.foldl (init := maxVar) fun mv (v, _) => max mv v
    let fmeta := scanFlatMetaCode { maxVar := initMax, callees := {} } fd.body
    maxVar := fmeta.maxVar
    for g in fmeta.callees do
      if g < maxFid then
        callersOf := callersOf.set! g (f :: callersOf[g]!)
        totalEdges := totalEdges + 1
  let useArr := maxVar < 262144
  let mut varFlat : Array Bool := if useArr then Array.replicate (maxVar + 1) false else #[]
  let maxSteps := funs.length + totalEdges + 1
  let mut converged := false
  for _ in [0 : maxSteps] do
    if worklist.isEmpty then
      converged := true
      break
    let f := worklist.back!
    worklist := worklist.pop
    inQueue := inQueue.set! f false
    if flatFns.getD f false then
      match funArr.getD f none with
      | some fd =>
        let mut ok := false
        if useArr then
          let (ok', vf') := codeReturnsFlatArr flatFns varFlat fd.body
          varFlat := vf'
          ok := ok'
        else
          ok := codeReturnsFlatSet flatFns {} fd.body
        if !ok then
          flatFns := flatFns.set! f false
          for caller in callersOf.getD f [] do
            if flatFns.getD caller false && !inQueue.getD caller false then
              inQueue := inQueue.set! caller true
              worklist := worklist.push caller
      | none =>
        flatFns := flatFns.set! f false
  if !converged then return false
  return P.exports.all fun f => flatFns.getD f false

/-- Count trailing zero bits of a non-zero `UInt64`. -/
private def ctz64 (x : UInt64) : Nat :=
  let (n, x) := if (x &&& 0xFFFFFFFF) == 0 then (32, x >>> 32) else (0, x)
  let (n, x) := if (x &&& 0xFFFF) == 0 then (n + 16, x >>> 16) else (n, x)
  let (n, x) := if (x &&& 0xFF) == 0 then (n + 8, x >>> 8) else (n, x)
  let (n, x) := if (x &&& 0xF) == 0 then (n + 4, x >>> 4) else (n, x)
  let (n, x) := if (x &&& 0x3) == 0 then (n + 2, x >>> 2) else (n, x)
  if (x &&& 0x1) == 0 then n + 1 else n

/-- Union `ctorSub[i]` into `init` for every set bit `i` of `mask` across
`numWords` 64-bit chunks. -/
private def foldSetBitsOr (numWords : Nat) (ctorSub : Array Nat) (mask init : Nat) : Nat := Id.run do
  if mask == 0 then return init
  let mut acc := init
  let mut rem := mask
  for w in [0 : numWords] do
    if rem == 0 then break
    let low : UInt64 := UInt64.ofNat rem
    if low != 0 then
      let base := w * 64
      let mut x := low
      for _ in [0 : 64] do
        if x == 0 then break
        let bit := ctz64 x
        acc := acc ||| ctorSub.getD (base + bit) 0
        x := x &&& (x - 1)
    rem := rem >>> 64
  return acc

private structure EscMetaAcc where
  maxVar : Nat := 0
  cidToIdx : Std.HashMap Nat Nat := {}
  idxToCid : Array Nat := #[]

private def registerCid (acc : EscMetaAcc) (cid : Nat) : EscMetaAcc :=
  if acc.cidToIdx.contains cid then acc
  else
    let idx := acc.idxToCid.size
    { acc with cidToIdx := acc.cidToIdx.insert cid idx, idxToCid := acc.idxToCid.push cid }

mutual

private def scanEscMetaCode (acc : EscMetaAcc) : Code → EscMetaAcc
  | .bind x r k =>
    let acc1 := { acc with maxVar := max acc.maxVar x }
    let acc2 := match r with
      | .ctor c _ =>
        match c.key with
        | .src cid => registerCid acc1 cid
        | _ => acc1
      | .proj _ (.src cid) _ => registerCid acc1 cid
      | _ => acc1
    scanEscMetaCode acc2 k
  | .jp _ _ _ b k =>
    scanEscMetaCode (scanEscMetaCode acc b) k
  | .case _ alts d =>
    scanEscMetaOpt (scanEscMetaAlts acc alts) d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => acc

private def scanEscMetaAlts (acc : EscMetaAcc) : List Alt → EscMetaAcc
  | [] => acc
  | .mk _ b :: rest => scanEscMetaAlts (scanEscMetaCode acc b) rest

private def scanEscMetaOpt (acc : EscMetaAcc) : Option Code → EscMetaAcc
  | none => acc
  | some c => scanEscMetaCode acc c

end

private def argMaskOf (varCtors : Array Nat) : Arg → Nat
  | .var x => varCtors.getD x 0
  | _ => 0

private structure EscStateFast where
  varCtors : Array Nat
  retCtors : Array Nat
  ctorSub : Array Nat
  protParams : Array Nat
  escMask : Nat := 0
  changed : Bool := false

private def applyProtCall (curFid : FunId) (paramIdx : Array Nat) (gProt : Nat)
    (st : EscStateFast) (as : List Arg) : EscStateFast :=
  if gProt == 0 then st
  else
    let rec go (idx : Nat) (s : EscStateFast) : List Arg → EscStateFast
      | [] => s
      | a :: rest =>
        let s1 :=
          if gProt.testBit idx then
            let aMask := argMaskOf s.varCtors a
            let s' :=
              if aMask != 0 then
                let newEsc := s.escMask ||| aMask
                if newEsc != s.escMask then { s with escMask := newEsc, changed := true }
                else s
              else s
            match a with
            | .var v =>
              let pPlus1 := paramIdx.getD v 0
              if pPlus1 > 0 && curFid < s'.protParams.size then
                let oldP := s'.protParams[curFid]!
                let bit := 1 <<< (pPlus1 - 1)
                if (oldP &&& bit) == 0 then
                  { s' with protParams := s'.protParams.set! curFid (oldP ||| bit), changed := true }
                else s'
              else s'
            | _ => s'
          else s
        go (idx + 1) s1 rest
    go 0 st as

mutual

private def scanEscCodeFast (cidToIdx : Std.HashMap Nat Nat) (bitOf : Array Nat)
    (numWords : Nat) (curFid : FunId) (paramIdx : Array Nat) (st : EscStateFast) :
    Code → EscStateFast
  | .bind x r k =>
    let (xMask, st1) : Nat × EscStateFast := match r with
      | .arg a => (argMaskOf st.varCtors a, st)
      | .ctor c as =>
        match c.key with
        | .src cid =>
          match cidToIdx[cid]? with
          | some cIdx =>
            let argMask := as.foldl (init := 0) fun m a => m ||| argMaskOf st.varCtors a
            let st' :=
              if argMask != 0 && cIdx < st.ctorSub.size then
                let oldSub := st.ctorSub[cIdx]!
                let newSub := oldSub ||| argMask
                if newSub != oldSub then
                  { st with ctorSub := st.ctorSub.set! cIdx newSub, changed := true }
                else st
              else st
            (bitOf.getD cIdx 0, st')
          | none => (0, st)
        | _ => (0, st)
      | .proj y (.src cid) _ =>
        let fromC := match cidToIdx[cid]? with
          | some cIdx => st.ctorSub.getD cIdx 0
          | none => 0
        let yMask := st.varCtors.getD y 0
        (foldSetBitsOr numWords st.ctorSub yMask fromC, st)
      | .proj _ _ _ | .prim _ _ => (0, st)
      | .call g as =>
        let st' := applyProtCall curFid paramIdx (st.protParams.getD g 0) st as
        (st'.retCtors.getD g 0, st')
    if xMask != 0 && x < st1.varCtors.size then
      let prev := st1.varCtors[x]!
      let st2 := scanEscCodeFast cidToIdx bitOf numWords curFid paramIdx
        { st1 with varCtors := st1.varCtors.set! x xMask } k
      { st2 with varCtors := st2.varCtors.set! x prev }
    else
      scanEscCodeFast cidToIdx bitOf numWords curFid paramIdx st1 k
  | .jp _ _ _ b k =>
    let st1 := scanEscCodeFast cidToIdx bitOf numWords curFid paramIdx st b
    scanEscCodeFast cidToIdx bitOf numWords curFid paramIdx st1 k
  | .case _ alts d =>
    let st1 := scanEscAltsFast cidToIdx bitOf numWords curFid paramIdx st alts
    scanEscOptFast cidToIdx bitOf numWords curFid paramIdx st1 d
  | .ret a =>
    let aMask := argMaskOf st.varCtors a
    if aMask != 0 && curFid < st.retCtors.size then
      let oldR := st.retCtors[curFid]!
      let newR := oldR ||| aMask
      if newR != oldR then
        { st with retCtors := st.retCtors.set! curFid newR, changed := true }
      else st
    else st
  | .tcall g as =>
    let st1 := applyProtCall curFid paramIdx (st.protParams.getD g 0) st as
    let gMask := st1.retCtors.getD g 0
    if gMask != 0 && curFid < st1.retCtors.size then
      let oldR := st1.retCtors[curFid]!
      let newR := oldR ||| gMask
      if newR != oldR then
        { st1 with retCtors := st1.retCtors.set! curFid newR, changed := true }
      else st1
    else st1
  | .jmp _ _ | .trap => st

private def scanEscAltsFast (cidToIdx : Std.HashMap Nat Nat) (bitOf : Array Nat)
    (numWords : Nat) (curFid : FunId) (paramIdx : Array Nat) (st : EscStateFast) :
    List Alt → EscStateFast
  | [] => st
  | .mk _ b :: rest =>
    scanEscAltsFast cidToIdx bitOf numWords curFid paramIdx
      (scanEscCodeFast cidToIdx bitOf numWords curFid paramIdx st b) rest

private def scanEscOptFast (cidToIdx : Std.HashMap Nat Nat) (bitOf : Array Nat)
    (numWords : Nat) (curFid : FunId) (paramIdx : Array Nat) (st : EscStateFast) :
    Option Code → EscStateFast
  | none => st
  | some c => scanEscCodeFast cidToIdx bitOf numWords curFid paramIdx st c

end

private def collectProtectedCtors (P : Program) (protectedFuns : Std.HashSet FunId) :
    Std.HashSet Nat := Id.run do
  if protectedFuns.isEmpty then return {}
  let funs := P.funList
  let maxFid := funs.foldl (init := P.size) fun m (f, _) => max m (f + 1)
  let mut escMeta : EscMetaAcc := {}
  for (_, fd) in funs do
    let initMax := fd.params.foldl (init := escMeta.maxVar) fun mv (v, _) => max mv v
    escMeta := scanEscMetaCode { escMeta with maxVar := initMax } fd.body
  let numCtors := escMeta.idxToCid.size
  if numCtors == 0 then return {}
  let numWords := (numCtors + 63) / 64
  let bitOf : Array Nat := (Array.range numCtors).map fun i => 1 <<< i
  let mut protParams : Array Nat := Array.replicate maxFid 0
  for (f, fd) in funs do
    if protectedFuns.contains f then
      let mask := (1 <<< fd.params.length) - 1
      protParams := protParams.set! f mask
  let mut paramIdx : Array Nat := Array.replicate (escMeta.maxVar + 1) 0
  let mut st : EscStateFast := {
    varCtors := Array.replicate (escMeta.maxVar + 1) 0
    retCtors := Array.replicate maxFid 0
    ctorSub := Array.replicate numCtors 0
    protParams
    escMask := 0
    changed := false
  }
  for _ in [0:8] do
    st := { st with changed := false }
    for (f, fd) in funs do
      let mut idx := 0
      for (v, _) in fd.params do
        if v < paramIdx.size then
          paramIdx := paramIdx.set! v (idx + 1)
        idx := idx + 1
      st := scanEscCodeFast escMeta.cidToIdx bitOf numWords f paramIdx st fd.body
      for (v, _) in fd.params do
        if v < paramIdx.size then
          paramIdx := paramIdx.set! v 0
    if !st.changed then break
  -- Transitive closure through constructor fields so sub-structures passed to
  -- intrinsics (e.g. `ByteList` / `DigestWords`) stay intact.
  let mut escMask := st.escMask
  for _ in [0:8] do
    let nextMask := foldSetBitsOr numWords st.ctorSub escMask escMask
    if nextMask == escMask then break
    escMask := nextMask
  let mut esc : Std.HashSet Nat := {}
  let mut rem := escMask
  for w in [0 : numWords] do
    if rem == 0 then break
    let low : UInt64 := UInt64.ofNat rem
    if low != 0 then
      let base := w * 64
      let mut x := low
      for _ in [0 : 64] do
        if x == 0 then break
        let bit := ctz64 x
        let idx := base + bit
        if h : idx < escMeta.idxToCid.size then
          esc := esc.insert escMeta.idxToCid[idx]
        x := x &&& (x - 1)
    rem := rem >>> 64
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

/-! ## 7. Regression Tests & Axiom Pins -/

section RegressionTests

private def testKnown : Lam.Known := {}
private def testDeadCtor : CtorInfo :=
  { key := .src 10, tag := 0, nobj := 1, fieldKinds := [.shared] }
private def testLivePairCtor : CtorInfo :=
  { key := .src 11, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
private def testNullaryCtor : CtorInfo :=
  { key := .src 12, tag := 0, nobj := 0, fieldKinds := [] }

private def testIsDead : CtorKey → Nat → Bool :=
  fun k i => k == testDeadCtor.key && i == 0

private def mkTestFun (params : List Var) (body : Code) : Fun :=
  { key := default, params := params.map (·, .tobj), body }

private def mkTestProg (funs : List (FunId × Fun)) (exports : List FunId) : Program :=
  { funs := funs.foldl (init := .leaf) fun m (f, fd) => m.insert f fd
    size := funs.length
    exports
    ctors := []
    known := testKnown }

/-- S3-6 Bug 1 counterexample: variable `0` is bound to a flat literal, then shadowed
by a non-flat constructor and returned. Must fail both `exportsAreFlat` and `exportsDeadFree`. -/
private def progShadowBind : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.bind 0 (.arg (.lit (.nat 42)))
        (.bind 0 (.ctor testDeadCtor [.lit (.nat 1)])
          (.ret (.var 0)))))]
    [0]

#guard exportsAreFlat progShadowBind == false
#guard exportsDeadFree progShadowBind testIsDead == false
#guard exportsDeadFree progShadowBind (fun _ _ => false) == true

/-- S3-6 Bug 2 counterexample: variable `0` is flat in outer scope, then shadowed by
join-point parameter `0` to which a non-flat constructor is passed. Must fail both
`exportsAreFlat` and `exportsDeadFree`. -/
private def progShadowJp : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.bind 0 (.arg (.lit (.nat 42)))
        (.jp 0 [0] false
          (.ret (.var 0))
          (.bind 1 (.ctor testDeadCtor [.lit (.nat 7)])
            (.jmp 0 [.var 1])))))]
    [0]

#guard exportsAreFlat progShadowJp == false
#guard exportsDeadFree progShadowJp testIsDead == false
#guard exportsDeadFree progShadowJp (fun _ _ => false) == true

/-- S3-6 Bug 3 counterexample: 18-function tail-call chain (`f0 -> f1 -> ... -> f17`)
where `f17` returns a non-flat constructor. Exceeds the old fixed 16-iteration bound;
must fail both `exportsAreFlat` and `exportsDeadFree`. -/
private def progChain18 : Program :=
  let chainFuns : List (FunId × Fun) :=
    (List.range 17).map (fun i => (i, mkTestFun [] (.tcall (i + 1) []))) ++
    [(17, mkTestFun [] (.bind 0 (.ctor testDeadCtor [.lit (.nat 99)]) (.ret (.var 0))))]
  mkTestProg chainFuns [0]

#guard exportsAreFlat progChain18 == false
#guard exportsDeadFree progChain18 testIsDead == false
#guard exportsDeadFree progChain18 (fun _ _ => false) == true

/-- Positive flat-return regression check. -/
private def progFlatOk : Program :=
  mkTestProg
    [(0, mkTestFun [] (.bind 0 (.ctor testNullaryCtor []) (.ret (.var 0))))]
    [0]

#guard exportsAreFlat progFlatOk == true
#guard exportsDeadFree progFlatOk testIsDead == true

/-- Positive structured-return check: internally builds a dead-field ctor (unused dead field),
returns a 2-field constructor whose fields are all live. Rejected by `exportsAreFlat`
(non-flat), accepted by `exportsDeadFree` and `eraseProgramDeadFree?`. -/
private def progStructLiveOk : Program :=
  mkTestProg
    [(0, mkTestFun [0]
      (.bind 1 (.ctor testDeadCtor [.var 0])
        (.bind 2 (.ctor testLivePairCtor [.var 0, .lit (.nat 1)])
          (.ret (.var 2)))))]
    [0]

#guard exportsAreFlat progStructLiveOk == false
#guard exportsDeadFree progStructLiveOk testIsDead == true
#guard (eraseProgramDeadFree? progStructLiveOk testIsDead).isSome == true

/-- Negative indirect-escape check: identity helper `f1(x) := ret x` receives a dead-field
constructor from export `f0`. Must fail `exportsDeadFree` and `eraseProgramDeadFree?`. -/
private def progIndirectEscape : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.bind 0 (.ctor testDeadCtor [.lit (.nat 5)])
        (.tcall 1 [.var 0]))),
     (1, mkTestFun [0] (.ret (.var 0)))]
    [0]

#guard exportsDeadFree progIndirectEscape testIsDead == false
#guard (eraseProgramDeadFree? progIndirectEscape testIsDead).isNone == true

/-- Negative nested dead-field check: outer constructor has only live fields, but embeds a
constructor with a dead field. Must fail `exportsDeadFree`. -/
private def progNestedDead : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.bind 0 (.ctor testDeadCtor [.lit (.nat 5)])
        (.bind 1 (.ctor testLivePairCtor [.lit (.nat 1), .var 0])
          (.ret (.var 1)))))]
    [0]

#guard exportsDeadFree progNestedDead testIsDead == false

/-- Positive structured join-point check: join point passes a live-only structured value. -/
private def progJpLiveOk : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.jp 0 [0] false
        (.ret (.var 0))
        (.bind 1 (.ctor testLivePairCtor [.lit (.nat 7), .lit (.nat 8)])
          (.jmp 0 [.var 1]))))]
    [0]

#guard exportsAreFlat progJpLiveOk == false
#guard exportsDeadFree progJpLiveOk testIsDead == true

-- Bit-scan helper matches every single bit position 0..63.
#guard (List.range 64).all fun i => ctz64 ((1 : UInt64) <<< i.toUInt64) == i

/-- Mutual recursion cycle of flat functions stays flat under the greatest fixed point. -/
private def progFlatCycle : Program :=
  mkTestProg
    [(0, mkTestFun [] (.tcall 1 [])),
     (1, mkTestFun [] (.tcall 0 []))]
    [0]

#guard exportsAreFlat progFlatCycle == true

/-- Transitive intrinsic-escape check: `f0` builds `testDeadCtor`, wraps it inside
`testLivePairCtor`, passes the pair to wrapper `f1`, which forwards its parameter to
protected intrinsic `f2`. Both outer and inner constructors must be protected. -/
private def progTransitiveProt : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.bind 0 (.ctor testDeadCtor [.lit (.nat 5)])
        (.bind 1 (.ctor testLivePairCtor [.var 0, .lit (.nat 1)])
          (.bind 2 (.call 1 [.var 1]) (.ret (.lit (.nat 0))))))),
     (1, mkTestFun [0]
      (.bind 1 (.call 2 [.var 0]) (.ret (.var 1)))),
     (2, mkTestFun [0] (.ret (.lit (.nat 0))))]
    [0]

#guard (planDeadFields progTransitiveProt (({} : Std.HashSet FunId).insert 2)).isEmpty == true
#guard (planDeadFields progTransitiveProt {}).contains (10, 0) == true

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_deadFieldErase

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_deadFieldErase_fwd

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_fwd_lit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_deadFieldErase_fwd_lit

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_fwd_nullary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_deadFieldErase_fwd_nullary

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_fwd_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_deadFieldErase_fwd_eq

/--
info: 'IxCC.AiurBackend.DeadFieldErase.valRel_eq_of_noDeadFields' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms valRel_eq_of_noDeadFields

/--
info: 'IxCC.AiurBackend.DeadFieldErase.valRel_obsV_eq_of_noDeadFields' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms valRel_obsV_eq_of_noDeadFields

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_eq_of_exportsDeadFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_deadFieldErase_eq_of_exportsDeadFree

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_obsV_of_exportsDeadFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_deadFieldErase_obsV_of_exportsDeadFree

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_fwd_noDeadFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_deadFieldErase_fwd_noDeadFields

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_fwd_obsV_of_exportsDeadFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_deadFieldErase_fwd_obsV_of_exportsDeadFree

end RegressionTests

end IxCC.AiurBackend.DeadFieldErase
