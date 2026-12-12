import IxCC.Lir.Opt.SinkLoad
import IxCC.Lir.Proof.Steps
import IxCC.Lir.Proof.Run
import IxCC.Sem.Forward

/-!
# Soundness of dead-load sinking (`Lir.Opt.SinkLoad`)

Proves `sinkLoadSite_sim`: if `sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2 = some q`,
then `q` simulates `p` with exact value/memory equality and identity clock map `id`,
via a direct `Sem.Forward` simulation.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir

/-! ## Environment relations: `SLAgree` (off dead regs) and `SLRen` (renaming `x → x2`) -/

private def SLAgree (dead : VReg → Prop) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ (r : VReg), ¬ dead r → ρ₁[r]? = ρ₂[r]?

private def SLRen (x x2 : VReg) (ρ₁ ρ₂ : Env) : Prop :=
  (∀ (r : VReg), r ≠ x → r ≠ x2 → ρ₁[r]? = ρ₂[r]?) ∧ ρ₂[x2]? = ρ₁[x]?

private theorem slAgree_refl (dead : VReg → Prop) (ρ : Env) : SLAgree dead ρ ρ :=
  fun _ _ => rfl

private theorem slAgree_mono {d1 d2 : VReg → Prop} {ρ₁ ρ₂ : Env}
    (h : SLAgree d1 ρ₁ ρ₂) (hsub : ∀ r, d1 r → d2 r) : SLAgree d2 ρ₁ ρ₂ :=
  fun r hr => h r fun h1 => hr (hsub r h1)

private theorem slAgree_insert {dead : VReg → Prop} {ρ₁ ρ₂ : Env}
    (h : SLAgree dead ρ₁ ρ₂) (r : VReg) (v : Word) :
    SLAgree dead (ρ₁.insert r v) (ρ₂.insert r v) := by
  intro y hy
  rw [env_insert_get, env_insert_get]
  split
  · rfl
  · exact h y hy

private theorem slAgree_insert_right_eq {dead : VReg → Prop} {ρ₁ ρ₂ : Env}
    (h : SLAgree dead ρ₁ ρ₂) {r : VReg} {v : Word} (hv : ρ₁[r]? = some v) :
    SLAgree (fun y => dead y ∧ y ≠ r) ρ₁ (ρ₂.insert r v) := by
  intro y hy
  rw [env_insert_get]
  split
  · rename_i heq; subst heq; exact hv
  · rename_i hne; exact h y fun hd => hy ⟨hd, Ne.symm hne⟩

private theorem slAgree_to_ren {x x2 : VReg} {ρ₁ ρ₂ : Env} {v : Word}
    (h : SLAgree (fun r => r = x ∨ r = x2) ρ₁ ρ₂) (hv : ρ₁[x]? = some v) :
    SLRen x x2 ρ₁ (ρ₂.insert x2 v) := by
  refine ⟨fun r hrx hrx2 => ?_, ?_⟩
  · rw [env_insert_ne _ _ (Ne.symm hrx2)]
    exact h r (by intro hor; rcases hor with rfl | rfl <;> contradiction)
  · rw [env_insert_self]; exact hv.symm

private theorem slRen_to_agree {x x2 : VReg} {ρ₁ ρ₂ : Env} (h : SLRen x x2 ρ₁ ρ₂) :
    SLAgree (fun r => r = x ∨ r = x2) ρ₁ ρ₂ :=
  fun r hr => h.1 r (fun h1 => hr (.inl h1)) (fun h2 => hr (.inr h2))

private theorem slRen_insert {x x2 : VReg} {ρ₁ ρ₂ : Env} (h : SLRen x x2 ρ₁ ρ₂)
    {r : VReg} (hrx : r ≠ x) (hrx2 : r ≠ x2) (v : Word) :
    SLRen x x2 (ρ₁.insert r v) (ρ₂.insert r v) := by
  refine ⟨fun y hyx hyx2 => ?_, ?_⟩
  · rw [env_insert_get, env_insert_get]
    split
    · rfl
    · exact h.1 y hyx hyx2
  · rw [env_insert_ne _ _ hrx2, env_insert_ne _ _ hrx]
    exact h.2

/-! ## Evaluation preservation under `SLAgree` -/

private theorem slAgree_arg {dead : VReg → Prop} {ρ₁ ρ₂ : Env} (h : SLAgree dead ρ₁ ρ₂)
    {a : Arg} (ha : ∀ r ∈ a.uses, ¬ dead r) : a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | imm k => rfl
  | v r => exact h r (ha r (by simp [Arg.uses, Arg.vreg?]))

private theorem slAgree_args {dead : VReg → Prop} {ρ₁ ρ₂ : Env} (h : SLAgree dead ρ₁ ρ₂) :
    ∀ {as : List Arg}, (∀ a ∈ as, ∀ r ∈ a.uses, ¬ dead r) → evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _ => rfl
  | a :: rest, hok => by
      simp only [evalArgs, List.mapM_cons, bind, Option.bind]
      rw [slAgree_arg h (hok a (by simp))]
      cases a.eval ρ₂ with
      | none => rfl
      | some v =>
          have hrest : List.mapM (Arg.eval ρ₁) rest = List.mapM (Arg.eval ρ₂) rest :=
            slAgree_args h (fun b hb => hok b (by simp [hb]))
          rw [hrest]

private theorem slAgree_addr {dead : VReg → Prop} {ρ₁ ρ₂ : Env} (h : SLAgree dead ρ₁ ρ₂)
    {m : Addr} {ctx : Word} (hm : ∀ r ∈ m.uses, ¬ dead r) : m.eval ρ₁ ctx = m.eval ρ₂ ctx := by
  rcases m with ⟨mb, mi, disp⟩
  unfold Addr.eval
  dsimp only
  cases mb with
  | none =>
      cases mi with
      | none => rfl
      | some p =>
          rcases p with ⟨r, sc⟩
          dsimp only
          rw [h r (hm r (by simp [Addr.uses]))]
  | some b =>
      cases b with
      | ctx =>
          cases mi with
          | none => rfl
          | some p =>
              rcases p with ⟨r, sc⟩
              dsimp only
              rw [h r (hm r (by simp [Addr.uses]))]
      | v rb =>
          dsimp only
          rw [h rb (hm rb (by simp [Addr.uses, Base.uses]))]
          cases mi with
          | none => rfl
          | some p =>
              rcases p with ⟨r, sc⟩
              dsimp only
              rw [h r (hm r (by simp [Addr.uses]))]

private theorem slAgree_rhs {dead : VReg → Prop} {ρ₁ ρ₂ : Env} (h : SLAgree dead ρ₁ ρ₂)
    {r : Rhs} {mem : X86.Memory} {ctx : Word} (hr : ∀ u ∈ r.uses, ¬ dead u) :
    r.eval ρ₁ mem ctx = r.eval ρ₂ mem ctx := by
  cases r with
  | arg a => exact slAgree_arg h hr
  | bin o w a b =>
      simp only [Rhs.eval, Option.bind_eq_bind]
      rw [slAgree_arg h (fun u hu => hr u (by simp [Rhs.uses, hu])),
          slAgree_arg h (fun u hu => hr u (by simp [Rhs.uses, hu]))]
  | load w ext m =>
      simp only [Rhs.eval, Option.bind_eq_bind]
      rw [slAgree_addr h hr]
  | addr m => exact slAgree_addr h hr
  | select c w a b t f =>
      simp only [Rhs.eval, Option.bind_eq_bind]
      rw [slAgree_arg h (fun u hu => hr u (by simp [Rhs.uses, hu])),
          slAgree_arg h (fun u hu => hr u (by simp [Rhs.uses, hu])),
          slAgree_arg h (fun u hu => hr u (by simp [Rhs.uses, hu])),
          slAgree_arg h (fun u hu => hr u (by simp [Rhs.uses, hu]))]
  | test c w a b =>
      simp only [Rhs.eval, Option.bind_eq_bind]
      rw [slAgree_arg h (fun u hu => hr u (by simp [Rhs.uses, hu])),
          slAgree_arg h (fun u hu => hr u (by simp [Rhs.uses, hu]))]
  | bsr64 a =>
      simp only [Rhs.eval, Option.bind_eq_bind]
      rw [slAgree_arg h hr]

private theorem slAgree_limb {dead : VReg → Prop} {ρ₁ ρ₂ : Env} (h : SLAgree dead ρ₁ ρ₂)
    {op : LimbOp} (hop : ∀ u ∈ op.uses, ¬ dead u) : op.eval ρ₁ = op.eval ρ₂ := by
  cases op with
  | mulWide64 a b =>
      simp only [LimbOp.eval, Option.bind_eq_bind]
      rw [slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu])),
          slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu]))]
  | divWide64 hi lo d =>
      simp only [LimbOp.eval, Option.bind_eq_bind]
      rw [slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu])),
          slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu])),
          slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu]))]
  | addCarry64 a b c =>
      simp only [LimbOp.eval, Option.bind_eq_bind]
      rw [slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu])),
          slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu])),
          slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu]))]
  | subBorrow64 a b c =>
      simp only [LimbOp.eval, Option.bind_eq_bind]
      rw [slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu])),
          slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu])),
          slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu]))]
  | mulAddCarry64 a b acc c =>
      simp only [LimbOp.eval, Option.bind_eq_bind]
      rw [slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu])),
          slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu])),
          slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu])),
          slAgree_arg h (fun u hu => hop u (by simp [LimbOp.uses, hu]))]

private theorem slAgree_stmt {dead : VReg → Prop} {ρ₁ ρ₂ ρ₁' : Env} {mem mem' : X86.Memory} {ctx : Word}
    (h : SLAgree dead ρ₁ ρ₂) {s : Stmt} (huses : ∀ u ∈ s.uses, ¬ dead u)
    (hx : Stmt.exec ρ₁ mem ctx s = some (ρ₁', mem')) :
    ∃ ρ₂', Stmt.exec ρ₂ mem ctx s = some (ρ₂', mem') ∧ SLAgree dead ρ₁' ρ₂' := by
  cases s with
  | assign d rhs =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl⟩ := hx
      rw [slAgree_rhs h huses] at hv
      exact ⟨ρ₂.insert d v, ⟨v, hv, rfl, rfl⟩, slAgree_insert h d v⟩
  | limb d1 d2 op =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hx ⊢
      obtain ⟨⟨v1, v2⟩, hop, rfl, rfl⟩ := hx
      rw [slAgree_limb h huses] at hop
      exact ⟨(ρ₂.insert d1 v1).insert d2 v2, ⟨(v1, v2), hop, rfl, rfl⟩,
        slAgree_insert (slAgree_insert h d1 v1) d2 v2⟩
  | store w m a =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨va, hm, vv, ha, hwr⟩ := hx
      rw [slAgree_addr h (fun u hu => huses u (by simp [Stmt.uses, hu]))] at hm
      rw [slAgree_arg h (fun u hu => huses u (by simp [Stmt.uses, hu]))] at ha
      cases hmem : mem.write? w va vv with
      | error _ => rw [hmem] at hwr; cases hwr
      | ok mem'' =>
          rw [hmem] at hwr; simp only [Option.some.injEq, Prod.mk.injEq] at hwr
          obtain ⟨rfl, rfl⟩ := hwr
          exact ⟨ρ₂, ⟨va, hm, vv, ha, by simp [hmem]⟩, h⟩
  | call _ _ _ => simp [Stmt.exec] at hx

private theorem slAgree_bindParams {dead : VReg → Prop} :
    ∀ {xs : List VReg} {vs : List Word} {ρ₁ ρ₂ ρ₁' : Env},
      SLAgree dead ρ₁ ρ₂ → bindParams ρ₁ xs vs = some ρ₁' →
      ∃ ρ₂', bindParams ρ₂ xs vs = some ρ₂' ∧ SLAgree dead ρ₁' ρ₂'
  | [], [], _, ρ₂, _, h, hbp => by
      simp only [bindParams, Option.some.injEq] at hbp; subst hbp; exact ⟨ρ₂, rfl, h⟩
  | r :: xs, v :: vs, _, _, _, h, hbp => by
      simp only [bindParams] at hbp ⊢
      exact slAgree_bindParams (slAgree_insert h r v) hbp
  | [], _ :: _, _, _, _, _, hbp | _ :: _, [], _, _, _, _, hbp => by cases hbp

/-! ## Evaluation preservation under `SLRen` -/

private theorem slRen_arg {x x2 : VReg} {ρ₁ ρ₂ : Env} (h : SLRen x x2 ρ₁ ρ₂)
    {a : Arg} (hna : x2 ∉ a.uses) : a.eval ρ₁ = (slRenArg x x2 a).eval ρ₂ := by
  cases a with
  | imm k => rfl
  | v r =>
      simp only [Arg.eval, slRenArg]
      by_cases hrx : r = x
      · subst hrx; simp [h.2]
      · have hrx2 : r ≠ x2 := fun heq => hna (by simp [Arg.uses, Arg.vreg?, heq])
        simp [hrx, h.1 r hrx hrx2]

private theorem slRen_args {x x2 : VReg} {ρ₁ ρ₂ : Env} (h : SLRen x x2 ρ₁ ρ₂) :
    ∀ {as : List Arg}, (∀ a ∈ as, x2 ∉ a.uses) →
      evalArgs ρ₁ as = evalArgs ρ₂ (as.map (slRenArg x x2))
  | [], _ => rfl
  | a :: rest, hok => by
      simp only [List.map_cons, evalArgs, List.mapM_cons, bind, Option.bind]
      rw [slRen_arg h (hok a (by simp))]
      cases (slRenArg x x2 a).eval ρ₂ with
      | none => rfl
      | some v =>
          have hrest : List.mapM (Arg.eval ρ₁) rest = List.mapM (Arg.eval ρ₂) (rest.map (slRenArg x x2)) :=
            slRen_args h (fun b hb => hok b (by simp [hb]))
          rw [hrest]

private theorem slRen_addr {x x2 : VReg} {ρ₁ ρ₂ : Env} (h : SLRen x x2 ρ₁ ρ₂)
    {m : Addr} {ctx : Word} (hm : x2 ∉ m.uses) :
    m.eval ρ₁ ctx = (slRenAddr x x2 m).eval ρ₂ ctx := by
  rcases m with ⟨mb, mi, disp⟩
  unfold Addr.eval slRenAddr
  dsimp only
  have hbase_v : ∀ rb, x2 ∉ Base.uses (.v rb) →
      ρ₁[rb]? = ρ₂[if rb == x then x2 else rb]? := by
    intro rb hrb
    by_cases hrx : rb = x
    · subst hrx; simp [h.2]
    · have hrx2 : rb ≠ x2 := fun heq => hrb (by simp [Base.uses, heq])
      simp [hrx, h.1 rb hrx hrx2]
  have hidx_v : ∀ r, r ≠ x2 → ρ₁[r]? = ρ₂[if r == x then x2 else r]? := by
    intro r hrx2
    by_cases hrx : r = x
    · subst hrx; simp [h.2]
    · simp [hrx, h.1 r hrx hrx2]
  cases mb with
  | none =>
      cases mi with
      | none => rfl
      | some p =>
          rcases p with ⟨r, sc⟩
          simp only [Option.map_some, Option.map_none]
          rw [hidx_v r (fun heq => hm (by simp [Addr.uses, heq]))]
  | some b =>
      cases b with
      | ctx =>
          cases mi with
          | none => rfl
          | some p =>
              rcases p with ⟨r, sc⟩
              simp only [Option.map_some, slRenBase]
              rw [hidx_v r (fun heq => hm (by simp [Addr.uses, heq]))]
      | v rb =>
          simp only [Option.map_some, slRenBase]
          rw [hbase_v rb (fun h1 => hm (by simp [Addr.uses, h1]))]
          cases mi with
          | none => rfl
          | some p =>
              rcases p with ⟨r, sc⟩
              simp only [Option.map_some]
              rw [hidx_v r (fun heq => hm (by simp [Addr.uses, heq]))]

private theorem slRen_rhs {x x2 : VReg} {ρ₁ ρ₂ : Env} (h : SLRen x x2 ρ₁ ρ₂)
    {r : Rhs} {mem : X86.Memory} {ctx : Word} (hr : x2 ∉ r.uses) :
    r.eval ρ₁ mem ctx = (slRenRhs x x2 r).eval ρ₂ mem ctx := by
  cases r with
  | arg a => exact slRen_arg h hr
  | bin o w a b =>
      simp only [Rhs.eval, slRenRhs, Option.bind_eq_bind]
      rw [slRen_arg h (fun h1 => hr (by simp [Rhs.uses, h1])),
          slRen_arg h (fun h1 => hr (by simp [Rhs.uses, h1]))]
  | load w ext m =>
      simp only [Rhs.eval, slRenRhs, Option.bind_eq_bind]
      rw [slRen_addr h hr]
  | addr m => exact slRen_addr h hr
  | select c w a b t f =>
      simp only [Rhs.eval, slRenRhs, Option.bind_eq_bind]
      rw [slRen_arg h (fun h1 => hr (by simp [Rhs.uses, h1])),
          slRen_arg h (fun h1 => hr (by simp [Rhs.uses, h1])),
          slRen_arg h (fun h1 => hr (by simp [Rhs.uses, h1])),
          slRen_arg h (fun h1 => hr (by simp [Rhs.uses, h1]))]
  | test c w a b =>
      simp only [Rhs.eval, slRenRhs, Option.bind_eq_bind]
      rw [slRen_arg h (fun h1 => hr (by simp [Rhs.uses, h1])),
          slRen_arg h (fun h1 => hr (by simp [Rhs.uses, h1]))]
  | bsr64 a =>
      simp only [Rhs.eval, slRenRhs, Option.bind_eq_bind]
      rw [slRen_arg h hr]

private theorem slRen_limb {x x2 : VReg} {ρ₁ ρ₂ : Env} (h : SLRen x x2 ρ₁ ρ₂)
    {op : LimbOp} (hop : x2 ∉ op.uses) :
    op.eval ρ₁ = (slRenLimbOp x x2 op).eval ρ₂ := by
  cases op with
  | mulWide64 a b =>
      simp only [LimbOp.eval, slRenLimbOp, Option.bind_eq_bind]
      rw [slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1])),
          slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1]))]
  | divWide64 hi lo d =>
      simp only [LimbOp.eval, slRenLimbOp, Option.bind_eq_bind]
      rw [slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1])),
          slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1])),
          slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1]))]
  | addCarry64 a b c =>
      simp only [LimbOp.eval, slRenLimbOp, Option.bind_eq_bind]
      rw [slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1])),
          slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1])),
          slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1]))]
  | subBorrow64 a b c =>
      simp only [LimbOp.eval, slRenLimbOp, Option.bind_eq_bind]
      rw [slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1])),
          slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1])),
          slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1]))]
  | mulAddCarry64 a b acc c =>
      simp only [LimbOp.eval, slRenLimbOp, Option.bind_eq_bind]
      rw [slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1])),
          slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1])),
          slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1])),
          slRen_arg h (fun h1 => hop (by simp [LimbOp.uses, h1]))]

private theorem slRen_stmt {x x2 : VReg} {ρ₁ ρ₂ ρ₁' : Env} {mem mem' : X86.Memory} {ctx : Word}
    (h : SLRen x x2 ρ₁ ρ₂) {s : Stmt} (hnoX2U : x2 ∉ s.uses) (hnoXD : x ∉ s.defs) (hnoX2D : x2 ∉ s.defs)
    (hx : Stmt.exec ρ₁ mem ctx s = some (ρ₁', mem')) :
    ∃ ρ₂', Stmt.exec ρ₂ mem ctx (slRenStmt x x2 s) = some (ρ₂', mem') ∧ SLRen x x2 ρ₁' ρ₂' := by
  cases s with
  | assign d rhs =>
      simp only [Stmt.defs, List.mem_singleton] at hnoXD hnoX2D
      simp only [Stmt.exec, slRenStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl⟩ := hx
      rw [slRen_rhs h hnoX2U] at hv
      exact ⟨ρ₂.insert d v, ⟨v, hv, rfl, rfl⟩, slRen_insert h (Ne.symm hnoXD) (Ne.symm hnoX2D) v⟩
  | limb d1 d2 op =>
      simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnoXD hnoX2D
      simp only [Stmt.exec, slRenStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hx ⊢
      obtain ⟨⟨v1, v2⟩, hop, rfl, rfl⟩ := hx
      rw [slRen_limb h hnoX2U] at hop
      exact ⟨(ρ₂.insert d1 v1).insert d2 v2, ⟨(v1, v2), hop, rfl, rfl⟩,
        slRen_insert (slRen_insert h (Ne.symm hnoXD.1) (Ne.symm hnoX2D.1) v1)
          (Ne.symm hnoXD.2) (Ne.symm hnoX2D.2) v2⟩
  | store w m a =>
      simp only [Stmt.exec, slRenStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨va, hm, vv, ha, hwr⟩ := hx
      rw [slRen_addr h (fun hu => hnoX2U (by simp [Stmt.uses, hu]))] at hm
      rw [slRen_arg h (fun hu => hnoX2U (by simp [Stmt.uses, hu]))] at ha
      cases hmem : mem.write? w va vv with
      | error _ => rw [hmem] at hwr; cases hwr
      | ok mem'' =>
          rw [hmem] at hwr; simp only [Option.some.injEq, Prod.mk.injEq] at hwr
          obtain ⟨rfl, rfl⟩ := hwr
          exact ⟨ρ₂, ⟨va, hm, vv, ha, by simp [hmem]⟩, h⟩
  | call _ _ _ => simp [Stmt.exec] at hx

private theorem slRen_bindParams {x x2 : VReg} :
    ∀ {xs : List VReg} {vs : List Word} {ρ₁ ρ₂ ρ₁' : Env},
      SLRen x x2 ρ₁ ρ₂ → x ∉ xs → x2 ∉ xs →
      bindParams ρ₁ xs vs = some ρ₁' →
      ∃ ρ₂', bindParams ρ₂ xs vs = some ρ₂' ∧ SLRen x x2 ρ₁' ρ₂'
  | [], [], _, ρ₂, _, h, _, _, hbp => by
      simp only [bindParams, Option.some.injEq] at hbp; subst hbp; exact ⟨ρ₂, rfl, h⟩
  | r :: xs, v :: vs, _, _, _, h, hnx, hnx2, hbp => by
      simp only [List.mem_cons, not_or] at hnx hnx2
      simp only [bindParams] at hbp ⊢
      exact slRen_bindParams (slRen_insert h (Ne.symm hnx.1) (Ne.symm hnx2.1) v) hnx.2 hnx2.2 hbp
  | [], _ :: _, _, _, _, _, _, _, hbp | _ :: _, [], _, _, _, _, _, _, hbp => by cases hbp

/-! ## Load-ready invariant across post-load statements in block `b` -/

private def LoadReady (mem : X86.Memory) (ctx : Word) (ρ : Env)
    (x : VReg) (w : Width) (ext : Ext) (addr : Addr) : Prop :=
  ∃ va v, addr.eval ρ ctx = some va ∧ loadWord mem w ext va = some v ∧ ρ[x]? = some v

private theorem loadReady_of_exec {mem : X86.Memory} {ctx : Word} {ρ ρ' : Env} {mem' : X86.Memory}
    {x : VReg} {w : Width} {ext : Ext} {addr : Addr}
    (hnx : x ∉ addr.uses)
    (hx : Stmt.exec ρ mem ctx (.assign x (.load w ext addr)) = some (ρ', mem')) :
    mem' = mem ∧ LoadReady mem ctx ρ' x w ext addr ∧ ∀ y, y ≠ x → ρ'[y]? = ρ[y]? := by
  simp only [Stmt.exec, Rhs.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at hx
  obtain ⟨v, ⟨va, hva, hld⟩, rfl, rfl⟩ := hx
  refine ⟨rfl, ⟨va, v, ?_, hld, by rw [env_insert_self]⟩, fun y hy => env_insert_ne _ _ (Ne.symm hy)⟩
  have hag : SLAgree (fun r => r = x) (ρ.insert x v) ρ := fun r hr => env_insert_ne _ _ (Ne.symm hr)
  rw [slAgree_addr hag (fun r hr heq => hnx (heq ▸ hr))]
  exact hva

private theorem loadReady_preserve_stmt {mem mem' : X86.Memory} {ctx : Word} {ρ ρ' : Env}
    {x : VReg} {w : Width} {ext : Ext} {addr : Addr} {s : Stmt}
    (hlr : LoadReady mem ctx ρ x w ext addr)
    (hnomem : slStmtTouchesMem s = false)
    (hnx : x ∉ s.defs) (haddr : ∀ d ∈ s.defs, d ∉ addr.uses)
    (hx : Stmt.exec ρ mem ctx s = some (ρ', mem')) :
    mem' = mem ∧ LoadReady mem ctx ρ' x w ext addr := by
  obtain ⟨va, v, hva, hld, hrx⟩ := hlr
  cases s with
  | assign d rhs =>
      simp only [Stmt.defs, List.mem_singleton] at hnx haddr
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hx
      obtain ⟨vd, _, rfl, rfl⟩ := hx
      refine ⟨rfl, va, v, ?_, hld, by rw [env_insert_ne _ _ (Ne.symm hnx)]; exact hrx⟩
      have hag : SLAgree (fun r => r = d) (ρ.insert d vd) ρ := fun r hr => env_insert_ne _ _ (Ne.symm hr)
      rw [slAgree_addr hag (fun r hr heq => haddr d rfl (heq ▸ hr))]; exact hva
  | limb d1 d2 op =>
      simp only [Stmt.defs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnx
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hx
      obtain ⟨⟨v1, v2⟩, _, rfl, rfl⟩ := hx
      refine ⟨rfl, va, v, ?_, hld, by rw [env_insert_ne _ _ (Ne.symm hnx.2), env_insert_ne _ _ (Ne.symm hnx.1)]; exact hrx⟩
      have hag : SLAgree (fun r => r = d1 ∨ r = d2) ((ρ.insert d1 v1).insert d2 v2) ρ := fun r hr => by
        rw [env_insert_ne _ _ (fun h2 => hr (.inr h2.symm)), env_insert_ne _ _ (fun h1 => hr (.inl h1.symm))]
      rw [slAgree_addr hag (fun r hr hor => by
        rcases hor with rfl | rfl
        · exact haddr r (by simp [Stmt.defs]) hr
        · exact haddr r (by simp [Stmt.defs]) hr)]
      exact hva
  | store _ _ _ => simp [slStmtTouchesMem] at hnomem
  | call _ _ _ => simp [slStmtTouchesMem] at hnomem

private theorem loadReady_preserve_insert {mem : X86.Memory} {ctx : Word} {ρ : Env}
    {x : VReg} {w : Width} {ext : Ext} {addr : Addr} {d : VReg} {vd : Word}
    (hlr : LoadReady mem ctx ρ x w ext addr) (hnx : x ≠ d) (haddr : d ∉ addr.uses) :
    LoadReady mem ctx (ρ.insert d vd) x w ext addr := by
  obtain ⟨va, v, hva, hld, hrx⟩ := hlr
  refine ⟨va, v, ?_, hld, by rw [env_insert_ne _ _ (Ne.symm hnx)]; exact hrx⟩
  have hag : SLAgree (fun r => r = d) (ρ.insert d vd) ρ := fun r hr => env_insert_ne _ _ (Ne.symm hr)
  rw [slAgree_addr hag (fun r hr heq => haddr (heq ▸ hr))]; exact hva

private theorem loadReady_preserve_bindParams {mem : X86.Memory} {ctx : Word}
    {x : VReg} {w : Width} {ext : Ext} {addr : Addr} :
    ∀ {xs : List VReg} {vs : List Word} {ρ ρ' : Env},
      LoadReady mem ctx ρ x w ext addr →
      x ∉ xs → (∀ p ∈ xs, p ∉ addr.uses) →
      bindParams ρ xs vs = some ρ' →
      LoadReady mem ctx ρ' x w ext addr
  | [], [], _, _, hlr, _, _, hbp => by
      simp only [bindParams, Option.some.injEq] at hbp; subst hbp; exact hlr
  | r :: xs, v :: vs, _, _, hlr, hnx, haddr, hbp => by
      simp only [List.mem_cons, not_or] at hnx
      simp only [bindParams] at hbp
      exact loadReady_preserve_bindParams
        (loadReady_preserve_insert hlr hnx.1 (haddr r (by simp)))
        hnx.2 (fun p hp => haddr p (by simp [hp])) hbp
  | [], _ :: _, _, _, _, _, _, hbp | _ :: _, [], _, _, _, _, _, hbp => by cases hbp

/-! ## Extracting structured facts from `sinkLoadOk` -/

private structure SLFacts (F : Func) (b pos : Nat) (x : VReg) (w : Width) (ext : Ext) (addr : Addr)
    (t1 : Label) (inSub1 : Array Bool) (t2? : Option (Label × VReg)) (inSub2 : Array Bool) where
  hnPos : 0 < F.blocks.size
  hbLt : b < F.blocks.size
  ht1Gt : b < t1
  ht1Lt : t1 < F.blocks.size
  hsub1Sz : inSub1.size = F.blocks.size
  hsub1_0 : inSub1.getD 0 false = false
  hsub1_b : inSub1.getD b false = false
  hsub1_t1 : inSub1.getD t1 false = true
  ht2Ok : ∀ t2 x2, t2? = some (t2, x2) →
    b < t2 ∧ t2 < F.blocks.size ∧ t2 ≠ t1 ∧
    inSub2.size = F.blocks.size ∧ inSub2.getD 0 false = false ∧
    inSub2.getD b false = false ∧ inSub2.getD t2 false = true ∧
    x2 ≠ x ∧ slFuncMentionsReg F x2 = false ∧
    (∀ u < F.blocks.size, !(inSub1.getD u false && inSub2.getD u false) = true)
  blkB : Block
  hblkB : F.blocks[b]? = some blkB
  hposLt : pos < blkB.body.size
  hposStmt : blkB.body[pos]? = some (.assign x (.load w ext addr))
  haddrNoX : x ∉ addr.uses
  hpreOk : ∀ k, k < pos → ∀ s, blkB.body[k]? = some s → x ∉ s.uses
  hpostOk : ∀ k, pos < k → k < blkB.body.size → ∀ s, blkB.body[k]? = some s →
    slStmtTouchesMem s = false ∧ x ∉ s.uses ∧ x ∉ s.defs ∧ (∀ d ∈ s.defs, d ∉ addr.uses)
  htermNoX : x ∉ blkB.term.uses ∧ x ∉ blkB.term.edgeUses ∧ x ∉ blkB.term.defs ∧
    (∀ d ∈ blkB.term.defs, d ∉ addr.uses)
  blkT1 : Block
  hblkT1 : F.blocks[t1]? = some blkT1
  ht1Params : x ∉ blkT1.params ∧ (∀ p ∈ blkT1.params, p ∉ addr.uses)
  ht2Params : ∀ t2 x2, t2? = some (t2, x2) →
    ∃ blkT2, F.blocks[t2]? = some blkT2 ∧ x ∉ blkT2.params ∧ (∀ p ∈ blkT2.params, p ∉ addr.uses)
  hreg0 : ∀ u blkU, F.blocks[u]? = some blkU →
    slRegion inSub1 t2?.isSome inSub2 u = 0 →
    (u = b ∨ slBlkMentionsReg blkU x = false) ∧
    (∀ e ∈ blkU.term.edges, e.target < F.blocks.size ∧
      (slRegion inSub1 t2?.isSome inSub2 e.target = 0 ∨
       (u = b ∧ (e.target = t1 ∨ t2?.map Prod.fst = some e.target))))
  hreg1 : ∀ u blkU, F.blocks[u]? = some blkU →
    slRegion inSub1 t2?.isSome inSub2 u = 1 →
    (∀ e ∈ blkU.term.edges, e.target < F.blocks.size ∧
      slRegion inSub1 t2?.isSome inSub2 e.target ≠ 2 ∧ e.target ≠ t1)
  hreg2 : ∀ u blkU, F.blocks[u]? = some blkU →
    slRegion inSub1 t2?.isSome inSub2 u = 2 →
    slBlkDefsReg blkU x = false ∧
    (∀ e ∈ blkU.term.edges, e.target < F.blocks.size ∧
      slRegion inSub1 t2?.isSome inSub2 e.target ≠ 1 ∧ t2?.map Prod.fst ≠ some e.target)

private theorem bool_ite_false_eq_true {c t : Bool} (h : (if c then false else t) = true) :
    c = false ∧ t = true := by
  cases c <;> simp_all

private theorem bool_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> simp_all

private theorem slFacts_of_ok {F : Func} {b pos : Nat} {x : VReg} {w : Width} {ext : Ext}
    {addr : Addr} {t1 : Label} {inSub1 : Array Bool} {t2? : Option (Label × VReg)}
    {inSub2 : Array Bool}
    (hok : sinkLoadOk F b pos x w ext addr t1 inSub1 t2? inSub2 = true) :
    Nonempty (SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2) := by
  unfold sinkLoadOk at hok
  dsimp only at hok
  obtain ⟨h1, hok⟩ := bool_ite_false_eq_true hok
  obtain ⟨h2, hok⟩ := bool_ite_false_eq_true hok
  obtain ⟨hok2', hok⟩ := bool_ite_false_eq_true hok
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h1
  have hnPos : 0 < F.blocks.size := Nat.pos_of_ne_zero h1.1.1.1
  have hbLt' : b < F.blocks.size := Nat.lt_of_not_le h1.1.1.2
  have ht1Gt' : b < t1 := Nat.lt_of_not_le h1.1.2
  have ht1Lt' : t1 < F.blocks.size := Nat.lt_of_not_le h1.2
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at h2
  have hsub1Sz' : inSub1.size = F.blocks.size := h2.1.1.1
  have hsub1_0' : inSub1.getD 0 false = false := h2.1.1.2
  have hsub1_b' : inSub1.getD b false = false := h2.1.2
  have hsub1_t1' : inSub1.getD t1 false = true := h2.2
  have hok2 := bool_not_eq_false hok2'
  cases hB : F.blocks[b]? with
  | none => rw [hB] at hok; cases hok
  | some blkB =>
      cases hT1 : F.blocks[t1]? with
      | none => rw [hB, hT1] at hok; cases hok
      | some blkT1 =>
          rw [hB, hT1] at hok
          dsimp only at hok
          obtain ⟨hokBT, hok⟩ := bool_ite_false_eq_true hok
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hokBT
          have hokB := hokBT.1.1
          have hokT1 := hokBT.1.2
          have hokT2 := hokBT.2
          have hposStmt : blkB.body[pos]? = some (.assign x (.load w ext addr)) ∧
              x ∉ addr.uses ∧
              (∀ k, k < pos → ∀ s, blkB.body[k]? = some s → x ∉ s.uses) ∧
              (∀ k, pos < k → k < blkB.body.size → ∀ s, blkB.body[k]? = some s →
                slStmtTouchesMem s = false ∧ x ∉ s.uses ∧ x ∉ s.defs ∧ (∀ d ∈ s.defs, d ∉ addr.uses)) ∧
              (x ∉ blkB.term.uses ∧ x ∉ blkB.term.edgeUses ∧ x ∉ blkB.term.defs ∧
                (∀ d ∈ blkB.term.defs, d ∉ addr.uses)) := by
            cases hs : blkB.body[pos]? with
            | none => rw [hs] at hokB; cases hokB
            | some st =>
                cases st with
                | assign x' rhs =>
                    cases rhs with
                    | load w' ext' addr' =>
                        rw [hs] at hokB
                        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
                          List.all_eq_true] at hokB
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hna⟩, htake⟩, hdrop⟩, ht1⟩, ht2⟩, ht3⟩, ht4⟩ := hokB
                        refine ⟨rfl, by simpa [List.contains_iff_mem] using hna,
                          fun k hk s hsk => ?_, fun k hgt hlt s hsk => ?_,
                          by simpa [List.contains_iff_mem] using ht1,
                          by simpa [List.contains_iff_mem] using ht2,
                          by simpa [List.contains_iff_mem] using ht3, fun d hd => ?_⟩
                        · have hmem : s ∈ blkB.body.toList.take pos := by
                            have : (blkB.body.toList.take pos)[k]? = some s := by
                              rw [List.getElem?_take_of_lt hk]
                              simpa [Array.getElem?_toList] using hsk
                            exact List.mem_of_getElem? this
                          have := htake s hmem
                          simpa [Bool.not_eq_true', List.contains_iff_mem] using this
                        · have hmem : s ∈ blkB.body.toList.drop (pos + 1) := by
                            have : (blkB.body.toList.drop (pos + 1))[k - (pos + 1)]? = some s := by
                              rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega)]
                              simpa [Array.getElem?_toList] using hsk
                            exact List.mem_of_getElem? this
                          have hsd := hdrop s hmem
                          exact ⟨hsd.1.1.1,
                            by simpa [List.contains_iff_mem] using hsd.1.1.2,
                            by simpa [List.contains_iff_mem] using hsd.1.2, fun d hd => by
                              have := hsd.2 d hd; simpa [Bool.not_eq_true', List.contains_iff_mem] using this⟩
                        · have := ht4 d hd; simpa [Bool.not_eq_true', List.contains_iff_mem] using this
                    | _ => rw [hs] at hokB; cases hokB
                | _ => rw [hs] at hokB; cases hokB
          have hposLt : pos < blkB.body.size := by
            have := hposStmt.1; rw [Array.getElem?_eq_some_iff] at this; exact this.1
          simp only [List.all_eq_true, List.mem_range] at hok
          refine ⟨{
            hnPos, hbLt := hbLt', ht1Gt := ht1Gt', ht1Lt := ht1Lt',
            hsub1Sz := hsub1Sz', hsub1_0 := hsub1_0', hsub1_b := hsub1_b', hsub1_t1 := hsub1_t1',
            ht2Ok := fun t2 x2 ht2 => by
              have hok2_ := hok2; simp only [ht2] at hok2_
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
                Bool.not_eq_true', List.all_eq_true, List.mem_range] at hok2_
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hgt, hlt⟩, hne⟩, hsz⟩, h0⟩, hb2⟩, ht2'⟩, hxne⟩, hnf⟩, hdisj⟩ := hok2_
              exact ⟨hgt, hlt, hne, hsz, h0, hb2, ht2', hxne, hnf, fun u hu => by rw [hdisj u hu]; rfl⟩
            blkB, hblkB := hB, hposLt, hposStmt := hposStmt.1,
            haddrNoX := hposStmt.2.1, hpreOk := hposStmt.2.2.1,
            hpostOk := hposStmt.2.2.2.1, htermNoX := hposStmt.2.2.2.2,
            blkT1, hblkT1 := hT1,
            ht1Params := by
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hokT1
              exact ⟨by simpa [List.contains_iff_mem] using hokT1.1, fun p hp => by
                simpa [Bool.not_eq_true', List.contains_iff_mem] using hokT1.2 p hp⟩
            ht2Params := fun t2 x2 ht2 => by
              have hokT2_ := hokT2; simp only [ht2] at hokT2_
              cases hT2 : F.blocks[t2]? with
              | none => simp [hT2] at hokT2_
              | some blkT2 =>
                  simp only [hT2, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hokT2_
                  exact ⟨blkT2, rfl, by simpa [List.contains_iff_mem] using hokT2_.1, fun p hp => by
                    simpa [Bool.not_eq_true', List.contains_iff_mem] using hokT2_.2 p hp⟩
            hreg0 := fun u blkU hU hreg => by
              have huLt : u < F.blocks.size := (Array.getElem?_eq_some_iff.mp hU).1
              have hku := hok u huLt
              rw [hU] at hku; dsimp only at hku; rw [hreg] at hku
              have h00 : ((0 : Nat) == 0) = true := rfl
              simp only [h00, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
                Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hku
              refine ⟨hku.1, fun e he => hku.2 e he⟩
            hreg1 := fun u blkU hU hreg => by
              have huLt : u < F.blocks.size := (Array.getElem?_eq_some_iff.mp hU).1
              have hku := hok u huLt
              rw [hU] at hku; dsimp only at hku; rw [hreg] at hku
              have h10 : ((1 : Nat) == 0) = false := rfl
              have h11 : ((1 : Nat) == 1) = true := rfl
              simp only [h10, h11, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hku
              intro e he
              have hke := hku e he
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hke
              exact ⟨hke.1.1, hke.1.2, hke.2⟩
            hreg2 := fun u blkU hU hreg => by
              have huLt : u < F.blocks.size := (Array.getElem?_eq_some_iff.mp hU).1
              have hku := hok u huLt
              rw [hU] at hku; dsimp only at hku; rw [hreg] at hku
              have h20 : ((2 : Nat) == 0) = false := rfl
              have h21 : ((2 : Nat) == 1) = false := rfl
              simp only [h20, h21, Bool.false_eq_true, ↓reduceIte,
                Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hku
              refine ⟨hku.1, fun e he => ?_⟩
              have hke := hku.2 e he
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hke
              exact ⟨hke.1.1, hke.1.2, hke.2⟩
          }⟩

/-! ## Block lookup and helper lemmas on `buildSinkLoadFunc` -/

private theorem buildSL_params (F : Func) (b pos : Nat) (x : VReg) (w : Width) (ext : Ext)
    (addr : Addr) (t1 : Label) (t2? : Option (Label × VReg)) (inSub2 : Array Bool) :
    (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).params = F.params := rfl

private theorem buildSL_results (F : Func) (b pos : Nat) (x : VReg) (w : Width) (ext : Ext)
    (addr : Addr) (t1 : Label) (t2? : Option (Label × VReg)) (inSub2 : Array Bool) :
    (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).results = F.results := rfl

private theorem buildSL_conv (F : Func) (b pos : Nat) (x : VReg) (w : Width) (ext : Ext)
    (addr : Addr) (t1 : Label) (t2? : Option (Label × VReg)) (inSub2 : Array Bool) :
    (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).conv = F.conv := rfl

private def slTransformBlk (b pos : Nat) (x : VReg) (w : Width) (ext : Ext) (addr : Addr)
    (t1 : Label) (t2? : Option (Label × VReg)) (inSub2 : Array Bool) (u : Label) (blk : Block) : Block :=
  if u == b then { blk with body := (blk.body.toList.eraseIdx pos).toArray }
  else if u == t1 then { blk with body := #[.assign x (.load w ext addr)] ++ blk.body }
  else match t2? with
    | some (t2, x2) =>
        if inSub2.getD u false then
          let ren := slRenBlock x x2 blk
          if u == t2 then { ren with body := #[.assign x2 (.load w ext addr)] ++ ren.body }
          else ren
        else blk
    | none => blk

private theorem buildSL_block_get {F : Func} {b pos : Nat} {x : VReg} {w : Width} {ext : Ext}
    {addr : Addr} {t1 : Label} {inSub1 : Array Bool} {t2? : Option (Label × VReg)}
    {inSub2 : Array Bool}
    (_hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2)
    {u : Label} {blk : Block} (hU : F.blocks[u]? = some blk) :
    (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).blocks[u]? =
      some (slTransformBlk b pos x w ext addr t1 t2? inSub2 u blk) := by
  have huLt : u < F.blocks.size := (Array.getElem?_eq_some_iff.mp hU).1
  unfold buildSinkLoadFunc slTransformBlk
  simp only [Array.getElem?_map, List.getElem?_toArray, List.getElem?_range huLt, Option.map_some, hU]
  rfl

private theorem buildSL_block_params {F : Func} {b pos : Nat} {x : VReg} {w : Width} {ext : Ext}
    {addr : Addr} {t1 : Label} {inSub1 : Array Bool} {t2? : Option (Label × VReg)}
    {inSub2 : Array Bool}
    (hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2)
    {u : Label} {blk : Block} (hU : F.blocks[u]? = some blk) :
    ∃ blk', (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).blocks[u]? = some blk' ∧
      blk'.params = blk.params := by
  refine ⟨_, buildSL_block_get hf hU, ?_⟩
  unfold slTransformBlk
  split
  · rfl
  · split
    · rfl
    · cases t2? with
      | none => rfl
      | some p =>
          rcases p with ⟨t2, x2⟩
          dsimp only
          split
          · split <;> rfl
          · rfl

private theorem slBlkMentions_false_uses {blk : Block} {r : VReg}
    (h : slBlkMentionsReg blk r = false) :
    (∀ (k : Nat) (s : Stmt), blk.body[k]? = some s → r ∉ s.uses ∧ r ∉ s.defs) ∧
    r ∉ blk.term.uses ∧ r ∉ blk.term.edgeUses ∧ r ∉ blk.term.defs ∧ r ∉ blk.params := by
  unfold slBlkMentionsReg slBlkUsesReg slBlkDefsReg at h
  simp only [Bool.or_eq_false_iff, Array.any_eq_false] at h
  obtain ⟨⟨⟨hbu, htu⟩, hteu⟩, ⟨⟨hp, hbd⟩, htd⟩⟩ := h
  refine ⟨fun k s hsk => ?_,
    by simpa [List.contains_iff_mem] using htu,
    by simpa [List.contains_iff_mem] using hteu,
    by simpa [List.contains_iff_mem] using htd,
    by simpa [List.contains_iff_mem] using hp⟩
  have hkLt : k < blk.body.size := (Array.getElem?_eq_some_iff.mp hsk).1
  have h1 := hbu k hkLt
  have h2 := hbd k hkLt
  have hget : blk.body[k] = s := (Array.getElem?_eq_some_iff.mp hsk).2
  rw [hget] at h1 h2
  exact ⟨by simpa [List.contains_iff_mem] using h1, by simpa [List.contains_iff_mem] using h2⟩

private theorem slFuncMentions_false_blk {F : Func} {r : VReg}
    (h : slFuncMentionsReg F r = false) {u : Label} {blk : Block} (hU : F.blocks[u]? = some blk) :
    slBlkMentionsReg blk r = false := by
  unfold slFuncMentionsReg at h
  simp only [Bool.or_eq_false_iff, Array.any_eq_false] at h
  have huLt : u < F.blocks.size := (Array.getElem?_eq_some_iff.mp hU).1
  have hget : F.blocks[u] = blk := (Array.getElem?_eq_some_iff.mp hU).2
  have := h.2 u huLt
  simpa [hget] using this

private theorem slBlkDefs_false {blk : Block} {r : VReg}
    (h : slBlkDefsReg blk r = false) :
    r ∉ blk.params ∧ (∀ (k : Nat) (s : Stmt), blk.body[k]? = some s → r ∉ s.defs) ∧ r ∉ blk.term.defs := by
  unfold slBlkDefsReg at h
  simp only [Bool.or_eq_false_iff, Array.any_eq_false] at h
  refine ⟨by simpa [List.contains_iff_mem] using h.1.1, fun k s hsk => ?_,
    by simpa [List.contains_iff_mem] using h.2⟩
  have hkLt : k < blk.body.size := (Array.getElem?_eq_some_iff.mp hsk).1
  have hget : blk.body[k] = s := (Array.getElem?_eq_some_iff.mp hsk).2
  have := h.1.2 k hkLt
  rw [hget] at this
  simpa [List.contains_iff_mem] using this

private theorem edge_uses_of_mem_edges {t : Term} {e : Edge} (he : e ∈ t.edges)
    {a : Arg} (ha : a ∈ e.args) {r : VReg} (hr : r ∈ a.uses) : r ∈ t.edgeUses := by
  simp only [Term.edgeUses, argsUses, List.mem_flatMap]
  exact ⟨e, he, a, ha, hr⟩

private theorem reg_zero_of_entry {F : Func} {b pos : Nat} {x : VReg} {w : Width} {ext : Ext}
    {addr : Addr} {t1 : Label} {inSub1 : Array Bool} {t2? : Option (Label × VReg)}
    {inSub2 : Array Bool}
    (hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2) :
    slRegion inSub1 t2?.isSome inSub2 0 = 0 := by
  unfold slRegion
  rw [hf.hsub1_0]
  cases ht2 : t2? with
  | none => simp
  | some p =>
      rcases p with ⟨t2, x2⟩
      have := (hf.ht2Ok t2 x2 ht2).2.2.2.2.1
      simp [this]

private theorem reg_zero_of_b {F : Func} {b pos : Nat} {x : VReg} {w : Width} {ext : Ext}
    {addr : Addr} {t1 : Label} {inSub1 : Array Bool} {t2? : Option (Label × VReg)}
    {inSub2 : Array Bool}
    (hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2) :
    slRegion inSub1 t2?.isSome inSub2 b = 0 := by
  unfold slRegion
  rw [hf.hsub1_b]
  cases ht2 : t2? with
  | none => simp
  | some p =>
      rcases p with ⟨t2, x2⟩
      have := (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.1
      simp [this]

private theorem reg_one_of_t1 {F : Func} {b pos : Nat} {x : VReg} {w : Width} {ext : Ext}
    {addr : Addr} {t1 : Label} {inSub1 : Array Bool} {t2? : Option (Label × VReg)}
    {inSub2 : Array Bool}
    (hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2) :
    slRegion inSub1 t2?.isSome inSub2 t1 = 1 := by
  unfold slRegion; simp [hf.hsub1_t1]

private theorem reg_two_of_t2 {F : Func} {b pos : Nat} {x : VReg} {w : Width} {ext : Ext}
    {addr : Addr} {t1 : Label} {inSub1 : Array Bool} {t2? : Option (Label × VReg)}
    {inSub2 : Array Bool} {t2 : Label} {x2 : VReg}
    (hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2) (ht2 : t2? = some (t2, x2)) :
    slRegion inSub1 t2?.isSome inSub2 t2 = 2 := by
  obtain ⟨_, hlt, _, _, _, _, hin2, _, _, hdisj⟩ := hf.ht2Ok t2 x2 ht2
  have hdisjT2 := hdisj t2 hlt
  have hin1 : inSub1.getD t2 false = false := by
    cases h : inSub1.getD t2 false <;> simp_all
  unfold slRegion; simp [ht2, hin1, hin2]

private theorem slRegion_cases (inSub1 : Array Bool) (has2 : Bool) (inSub2 : Array Bool) (u : Label) :
    slRegion inSub1 has2 inSub2 u = 0 ∨
    slRegion inSub1 has2 inSub2 u = 1 ∨
    slRegion inSub1 has2 inSub2 u = 2 := by
  unfold slRegion
  split
  · exact .inr (.inl rfl)
  · split
    · exact .inr (.inr rfl)
    · exact .inl rfl

private theorem slRegion_eq_zero_inSub2 {inSub1 : Array Bool} {t2 : Label} {x2 : VReg}
    {inSub2 : Array Bool} {u : Label}
    (h : slRegion inSub1 (some (t2, x2)).isSome inSub2 u = 0) :
    inSub1.getD u false = false ∧ inSub2.getD u false = false := by
  unfold slRegion at h
  split at h
  · omega
  · rename_i h1
    split at h
    · omega
    · rename_i h2
      simp only [Option.isSome_some, Bool.true_and, Bool.not_eq_true] at h2
      exact ⟨Bool.eq_false_iff.mpr h1, h2⟩

private theorem slRegion_eq_one_inSub2 {F : Func} {b pos : Nat} {x : VReg} {w : Width} {ext : Ext}
    {addr : Addr} {t1 : Label} {inSub1 : Array Bool} {t2 : Label} {x2 : VReg}
    {inSub2 : Array Bool} {u : Label}
    (hf : SLFacts F b pos x w ext addr t1 inSub1 (some (t2, x2)) inSub2)
    (huLt : u < F.blocks.size)
    (h : slRegion inSub1 (some (t2, x2)).isSome inSub2 u = 1) :
    inSub1.getD u false = true ∧ inSub2.getD u false = false := by
  unfold slRegion at h
  split at h
  · rename_i h1
    have hdisj := (hf.ht2Ok t2 x2 rfl).2.2.2.2.2.2.2.2.2 u huLt
    have h2 : inSub2.getD u false = false := by
      cases h' : inSub2.getD u false <;> simp_all
    exact ⟨h1, h2⟩
  · split at h <;> omega

private theorem slRegion_eq_two_inSub2 {inSub1 : Array Bool} {t2 : Label} {x2 : VReg}
    {inSub2 : Array Bool} {u : Label}
    (h : slRegion inSub1 (some (t2, x2)).isSome inSub2 u = 2) :
    inSub1.getD u false = false ∧ inSub2.getD u false = true := by
  unfold slRegion at h
  split at h
  · omega
  · rename_i h1
    split at h
    · rename_i h2
      simp only [Option.isSome_some, Bool.true_and] at h2
      exact ⟨Bool.eq_false_iff.mpr h1, h2⟩
    · omega

/-! ## Dead-register predicates and frame relations -/

private def slDeadOut (x : VReg) (t2? : Option (Label × VReg)) (r : VReg) : Prop :=
  r = x ∨ ∃ t2, t2? = some (t2, r)

private def slDeadIn1 (t2? : Option (Label × VReg)) (r : VReg) : Prop :=
  ∃ t2, t2? = some (t2, r)

private inductive SLCallerRel (fi : FunId) (F : Func) (b pos : Nat) (x : VReg) (t1 : Label)
    (inSub1 : Array Bool) (t2? : Option (Label × VReg)) (inSub2 : Array Bool) :
    Frame → Frame → Prop
  | other {fr : Frame} (hne : fr.fn ≠ fi) :
      SLCallerRel fi F b pos x t1 inSub1 t2? inSub2 fr fr
  | out {fr₁ fr₂ : Frame}
      (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
      (hlbl : fr₂.label = fr₁.label) (hdsts : fr₂.dsts = fr₁.dsts)
      (hreg : slRegion inSub1 t2?.isSome inSub2 fr₁.label = 0)
      (hpos : fr₁.label = b → fr₁.pos ≤ pos)
      (hposEq : fr₂.pos = fr₁.pos)
      (hag : SLAgree (slDeadOut x t2?) fr₁.env fr₂.env) :
      SLCallerRel fi F b pos x t1 inSub1 t2? inSub2 fr₁ fr₂
  | in1 {fr₁ fr₂ : Frame}
      (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
      (hlbl : fr₂.label = fr₁.label) (hdsts : fr₂.dsts = fr₁.dsts)
      (hreg : slRegion inSub1 t2?.isSome inSub2 fr₁.label = 1)
      (hposEq : fr₂.pos = if fr₁.label = t1 then fr₁.pos + 1 else fr₁.pos)
      (hag : SLAgree (slDeadIn1 t2?) fr₁.env fr₂.env) :
      SLCallerRel fi F b pos x t1 inSub1 t2? inSub2 fr₁ fr₂
  | in2 {fr₁ fr₂ : Frame} {t2 : Label} {x2 : VReg}
      (ht2 : t2? = some (t2, x2))
      (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
      (hlbl : fr₂.label = fr₁.label) (hdsts : fr₂.dsts = fr₁.dsts)
      (hreg : slRegion inSub1 t2?.isSome inSub2 fr₁.label = 2)
      (hposEq : fr₂.pos = if fr₁.label = t2 then fr₁.pos + 1 else fr₁.pos)
      (hren : SLRen x x2 fr₁.env fr₂.env) :
      SLCallerRel fi F b pos x t1 inSub1 t2? inSub2 fr₁ fr₂

private inductive SLTopRel (fi : FunId) (F : Func) (b pos : Nat) (x : VReg) (w : Width) (ext : Ext)
    (addr : Addr) (t1 : Label) (inSub1 : Array Bool) (t2? : Option (Label × VReg)) (inSub2 : Array Bool)
    (mem : X86.Memory) (ctx : Word) : Frame → Frame → Prop
  | caller {fr₁ fr₂ : Frame}
      (hc : SLCallerRel fi F b pos x t1 inSub1 t2? inSub2 fr₁ fr₂) :
      SLTopRel fi F b pos x w ext addr t1 inSub1 t2? inSub2 mem ctx fr₁ fr₂
  | postB {fr₁ fr₂ : Frame}
      (hfn1 : fr₁.fn = fi) (hfn2 : fr₂.fn = fi)
      (hlbl1 : fr₁.label = b) (hlbl2 : fr₂.label = b)
      (hdsts : fr₂.dsts = fr₁.dsts)
      (hposGt : pos < fr₁.pos)
      (hposEq : fr₂.pos = fr₁.pos - 1)
      (hag : SLAgree (slDeadOut x t2?) fr₁.env fr₂.env)
      (hlr : LoadReady mem ctx fr₁.env x w ext addr) :
      SLTopRel fi F b pos x w ext addr t1 inSub1 t2? inSub2 mem ctx fr₁ fr₂

private inductive SLCallersRel (fi : FunId) (F : Func) (b pos : Nat) (x : VReg) (t1 : Label)
    (inSub1 : Array Bool) (t2? : Option (Label × VReg)) (inSub2 : Array Bool) :
    List Frame → List Frame → Prop
  | nil : SLCallersRel fi F b pos x t1 inSub1 t2? inSub2 [] []
  | cons {c₁ c₂ : Frame} {rest₁ rest₂ : List Frame}
      (hc : SLCallerRel fi F b pos x t1 inSub1 t2? inSub2 c₁ c₂)
      (hrest : SLCallersRel fi F b pos x t1 inSub1 t2? inSub2 rest₁ rest₂) :
      SLCallersRel fi F b pos x t1 inSub1 t2? inSub2 (c₁ :: rest₁) (c₂ :: rest₂)

private inductive SLStackRel (fi : FunId) (F : Func) (b pos : Nat) (x : VReg) (w : Width) (ext : Ext)
    (addr : Addr) (t1 : Label) (inSub1 : Array Bool) (t2? : Option (Label × VReg)) (inSub2 : Array Bool)
    (mem : X86.Memory) (ctx : Word) : List Frame → List Frame → Prop
  | nil : SLStackRel fi F b pos x w ext addr t1 inSub1 t2? inSub2 mem ctx [] []
  | cons {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
      (htop : SLTopRel fi F b pos x w ext addr t1 inSub1 t2? inSub2 mem ctx fr₁ fr₂)
      (hrest : SLCallersRel fi F b pos x t1 inSub1 t2? inSub2 rest₁ rest₂) :
      SLStackRel fi F b pos x w ext addr t1 inSub1 t2? inSub2 mem ctx (fr₁ :: rest₁) (fr₂ :: rest₂)

private def SLStateRel (fi : FunId) (F : Func) (b pos : Nat) (x : VReg) (w : Width) (ext : Ext)
    (addr : Addr) (t1 : Label) (inSub1 : Array Bool) (t2? : Option (Label × VReg)) (inSub2 : Array Bool)
    (s₁ s₂ : State) : Prop :=
  s₂.mem = s₁.mem ∧ s₂.ctx = s₁.ctx ∧
  SLStackRel fi F b pos x w ext addr t1 inSub1 t2? inSub2 s₁.mem s₁.ctx s₁.stack s₂.stack

private def SLStackWf (_p : Program) (fi : FunId) (F : Func) (stack : List Frame) : Prop :=
  match stack with
  | [] => True
  | _ :: rest => ∀ c ∈ rest, c.fn = fi →
      ∃ blk, F.blocks[c.label]? = some blk ∧
        c.pos > 0 ∧ ∃ fn as, blk.body[c.pos - 1]? = some (.call c.dsts fn as)

/-! ## Helper lemmas for enter, return, and edge transitions -/

private theorem sl_enter_rel {p q : Program} {fi : FunId} {F : Func} {b pos : Nat}
    {x : VReg} {w : Width} {ext : Ext} {addr : Addr} {t1 : Label}
    {inSub1 : Array Bool} {t2? : Option (Label × VReg)} {inSub2 : Array Bool}
    (hpfi : p.funcs[fi]? = some F)
    (hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2)
    (hq : q = { p with funcs := p.funcs.set! fi (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) })
    {g : FunId} {vals : List Word} {fr : Frame}
    (hent : enter p g vals = some fr) :
    enter q g vals = some fr ∧ SLCallerRel fi F b pos x t1 inSub1 t2? inSub2 fr fr := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.mp hpfi).1
  unfold enter at hent ⊢
  by_cases hg : g = fi
  · subst hg
    rw [hpfi] at hent
    have hqget : q.funcs[g]? = some (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) := by
      subst hq; simp [hfiLt]
    rw [hqget]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hent ⊢
    obtain ⟨F', hF', ρ, hbp, rfl⟩ := hent
    subst hF'
    refine ⟨⟨_, rfl, ρ, by simpa [buildSL_params] using hbp, rfl⟩, ?_⟩
    exact SLCallerRel.out rfl rfl rfl rfl (reg_zero_of_entry hf) (fun _ => Nat.zero_le pos) rfl
      (slAgree_refl _ _)
  · have hqget : q.funcs[g]? = p.funcs[g]? := by subst hq; simp [Ne.symm hg]
    rw [hqget]
    cases hpg : p.funcs[g]? with
    | none => rw [hpg] at hent; cases hent
    | some G =>
        rw [hpg] at hent
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hent ⊢
        obtain ⟨G', hG', ρ, hbp, rfl⟩ := hent
        subst hG'
        exact ⟨⟨_, rfl, ρ, hbp, rfl⟩, SLCallerRel.other hg⟩

private theorem sl_ret_caller {fi : FunId} {F : Func} {b pos : Nat} {x : VReg} {w : Width} {ext : Ext}
    {addr : Addr} {t1 : Label} {inSub1 : Array Bool} {t2? : Option (Label × VReg)} {inSub2 : Array Bool}
    {mem : X86.Memory} {ctx : Word} {c₁ c₂ : Frame} {vals : List Word} {ρ₁' : Env}
    (_hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2)
    (hcal : SLCallerRel fi F b pos x t1 inSub1 t2? inSub2 c₁ c₂)
    (hc1X : c₁.fn = fi → ∀ t2 x2, t2? = some (t2, x2) → x2 ∉ c₁.dsts)
    (hc1NoX : c₁.fn = fi → slRegion inSub1 t2?.isSome inSub2 c₁.label = 2 → x ∉ c₁.dsts)
    (hbp : bindParams c₁.env c₁.dsts vals = some ρ₁') :
    ∃ ρ₂', bindParams c₂.env c₂.dsts vals = some ρ₂' ∧
      SLTopRel fi F b pos x w ext addr t1 inSub1 t2? inSub2 mem ctx
        { c₁ with env := ρ₁', dsts := [] } { c₂ with env := ρ₂', dsts := [] } := by
  cases hcal with
  | other hne => exact ⟨ρ₁', hbp, .caller (.other hne)⟩
  | out hfn1 hfn2 hlbl hdsts hreg hpos hposEq hag =>
      rw [hdsts]
      obtain ⟨ρ₂', hbp2, hag'⟩ := slAgree_bindParams hag hbp
      exact ⟨ρ₂', hbp2, .caller (.out hfn1 hfn2 hlbl rfl hreg hpos hposEq hag')⟩
  | in1 hfn1 hfn2 hlbl hdsts hreg hposEq hag =>
      rw [hdsts]
      obtain ⟨ρ₂', hbp2, hag'⟩ := slAgree_bindParams hag hbp
      exact ⟨ρ₂', hbp2, .caller (.in1 hfn1 hfn2 hlbl rfl hreg hposEq hag')⟩
  | in2 ht2 hfn1 hfn2 hlbl hdsts hreg hposEq hren =>
      rw [hdsts]
      obtain ⟨ρ₂', hbp2, hren'⟩ := slRen_bindParams hren (hc1NoX hfn1 hreg) (hc1X hfn1 _ _ ht2) hbp
      exact ⟨ρ₂', hbp2, .caller (.in2 ht2 hfn1 hfn2 hlbl rfl hreg hposEq hren')⟩

private theorem sl_caller_dsts_no_x2 {F : Func} {b pos : Nat}
    {x : VReg} {w : Width} {ext : Ext} {addr : Addr} {t1 : Label}
    {inSub1 : Array Bool} {t2? : Option (Label × VReg)} {inSub2 : Array Bool}
    (hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2)
    {c : Frame} {blk : Block} (hblk : F.blocks[c.label]? = some blk)
    (hc : c.pos > 0 ∧ ∃ fn as, blk.body[c.pos - 1]? = some (.call c.dsts fn as)) :
    (∀ t2 x2, t2? = some (t2, x2) → x2 ∉ c.dsts) ∧
    (slRegion inSub1 t2?.isSome inSub2 c.label = 2 → x ∉ c.dsts) := by
  obtain ⟨_, fn, as, hcall⟩ := hc
  refine ⟨fun t2 x2 ht2 => ?_, fun hreg2 => ?_⟩
  · have hmb := slFuncMentions_false_blk (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.2.2.2.1 hblk
    exact (slBlkMentions_false_uses hmb).1 _ _ hcall |>.2
  · exact (slBlkDefs_false (hf.hreg2 c.label blk hblk hreg2).1).2.1 _ _ hcall

private theorem sl_jump_from_postB {p q : Program} {fi : FunId} {F : Func} {b pos : Nat}
    {x : VReg} {w : Width} {ext : Ext} {addr : Addr} {t1 : Label}
    {inSub1 : Array Bool} {t2? : Option (Label × VReg)} {inSub2 : Array Bool}
    {mem : X86.Memory} {ctx : Word} {ρ₁ ρ₂ ρ₁' : Env} {dsts : List VReg} {rest₁ rest₂ : List Frame}
    {e : Edge} {vals : List Word} {tgtBlk : Block}
    (hpfi : p.funcs[fi]? = some F)
    (hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2)
    (hq : q = { p with funcs := p.funcs.set! fi (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) })
    (hrest : SLCallersRel fi F b pos x t1 inSub1 t2? inSub2 rest₁ rest₂)
    (heMem : e ∈ hf.blkB.term.edges)
    (hag : SLAgree (slDeadOut x t2?) ρ₁ ρ₂)
    (hlr : LoadReady mem ctx ρ₁ x w ext addr)
    (hTgt : F.blocks[e.target]? = some tgtBlk)
    (hbp : bindParams ρ₁ tgtBlk.params vals = some ρ₁') :
    ∃ ρ₂' s₂',
      bindParams ρ₂ tgtBlk.params vals = some ρ₂' ∧
      Sem.Star (semStep q) { mem, ctx, stack := { fn := fi, label := e.target, pos := 0, env := ρ₂', dsts } :: rest₂ } 0 s₂' ∧
      SLStateRel fi F b pos x w ext addr t1 inSub1 t2? inSub2
        { mem, ctx, stack := { fn := fi, label := e.target, pos := 0, env := ρ₁', dsts } :: rest₁ }
        s₂' := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.mp hpfi).1
  have hqfi : q.funcs[fi]? = some (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) := by
    subst hq; simp [hfiLt]
  obtain ⟨ρ₂', hbp2, hag'⟩ := slAgree_bindParams hag hbp
  have hed := (hf.hreg0 b hf.blkB hf.hblkB (reg_zero_of_b hf)).2 e heMem
  rcases hed.2 with hreg0 | ⟨_, heT1 | heT2⟩
  · refine ⟨ρ₂', _, hbp2, .refl _, rfl, rfl, .cons (.caller (.out rfl rfl rfl rfl hreg0
      (fun _ => Nat.zero_le pos) rfl hag')) hrest⟩
  · rw [heT1] at hTgt ⊢
    have hblkEq : tgtBlk = hf.blkT1 := by rw [hf.hblkT1] at hTgt; cases hTgt; rfl
    subst hblkEq
    have hlr' := loadReady_preserve_bindParams hlr hf.ht1Params.1 hf.ht1Params.2 hbp
    obtain ⟨va, v, hva, hld, hrx⟩ := hlr'
    have haddrNoDead : ∀ r ∈ addr.uses, ¬ slDeadOut x t2? r := by
      intro r hr hd
      rcases hd with rfl | ⟨t2, ht2⟩
      · exact hf.haddrNoX hr
      · have hnf := (hf.ht2Ok t2 r ht2).2.2.2.2.2.2.2.2.1
        have hmb := slFuncMentions_false_blk hnf hf.hblkB
        exact ((slBlkMentions_false_uses hmb).1 pos (.assign x (.load w ext addr)) hf.hposStmt).1 hr
    have hva2 : addr.eval ρ₂' ctx = some va := by
      rw [← slAgree_addr hag' haddrNoDead]; exact hva
    have hqBlk := buildSL_block_get hf hf.hblkT1
    have hne : t1 ≠ b := Nat.ne_of_gt hf.ht1Gt
    simp only [slTransformBlk, beq_iff_eq, hne, ↓reduceIte, beq_self_eq_true] at hqBlk
    have hstep2 : step q { mem, ctx, stack := { fn := fi, label := t1, pos := 0, env := ρ₂', dsts } :: rest₂ } =
        .next { mem, ctx, stack := { fn := fi, label := t1, pos := 1, env := ρ₂'.insert x v, dsts } :: rest₂ } false := by
      unfold step
      have hlt0 : 0 < (#[Stmt.assign x (.load w ext addr)] ++ hf.blkT1.body).size := by simp; omega
      simp only [hqfi, hqBlk, hlt0, ↓reduceDIte]
      have hget0 : (#[Stmt.assign x (.load w ext addr)] ++ hf.blkT1.body)[0] = Stmt.assign x (.load w ext addr) := by
        simp
      rw [hget0]
      simp [Stmt.exec, Rhs.eval, hva2, hld]
    have hagIn1 : SLAgree (slDeadIn1 t2?) ρ₁' (ρ₂'.insert x v) := by
      have h1 := slAgree_insert_right_eq hag' hrx
      exact slAgree_mono h1 fun r hr => by
        rcases hr with ⟨rfl | ⟨t2, ht2⟩, hne⟩
        · exact absurd rfl hne
        · exact ⟨t2, ht2⟩
    refine ⟨ρ₂', _, hbp2, Sem.Star.single (semStep_next.2 hstep2), rfl, rfl,
      .cons (.caller (.in1 rfl rfl rfl rfl (reg_one_of_t1 hf) (by simp) hagIn1)) hrest⟩
  · cases ht2 : t2? with
    | none => rw [ht2] at heT2; cases heT2
    | some p2 =>
        rcases p2 with ⟨t2, x2⟩
        rw [ht2] at heT2
        simp only [Option.map_some, Option.some.injEq] at heT2
        rw [← heT2] at hTgt ⊢
        obtain ⟨hgt, _, hneT1, _, _, _, hin2, _, hnf, _⟩ := hf.ht2Ok t2 x2 ht2
        have hreg2 : slRegion inSub1 (some (t2, x2)).isSome inSub2 t2 = 2 := by
          have := reg_two_of_t2 hf ht2; rwa [ht2] at this
        obtain ⟨blkT2, hblkT2, ht2nx, ht2addr⟩ := hf.ht2Params t2 x2 ht2
        have hblkEq : tgtBlk = blkT2 := by rw [hblkT2] at hTgt; cases hTgt; rfl
        rw [hblkEq] at hbp hbp2
        have hlr' := loadReady_preserve_bindParams hlr ht2nx ht2addr hbp
        obtain ⟨va, v, hva, hld, hrx⟩ := hlr'
        have haddrNoDead : ∀ r ∈ addr.uses, ¬ slDeadOut x (some (t2, x2)) r := by
          intro r hr hd
          rcases hd with rfl | ⟨t2', ht2'⟩
          · exact hf.haddrNoX hr
          · cases ht2'
            have hmb := slFuncMentions_false_blk hnf hf.hblkB
            exact ((slBlkMentions_false_uses hmb).1 pos (.assign x (.load w ext addr)) hf.hposStmt).1 hr
        have hva2 : addr.eval ρ₂' ctx = some va := by
          rw [← slAgree_addr (by rw [ht2] at hag'; exact hag') haddrNoDead]; exact hva
        have hqBlk := buildSL_block_get hf hblkT2
        have hneB : t2 ≠ b := Nat.ne_of_gt hgt
        simp only [slTransformBlk, ht2, beq_iff_eq, hneB, hneT1, hin2, ↓reduceIte] at hqBlk
        have hstep2 : step q { mem, ctx, stack := { fn := fi, label := t2, pos := 0, env := ρ₂', dsts } :: rest₂ } =
            .next { mem, ctx, stack := { fn := fi, label := t2, pos := 1, env := ρ₂'.insert x2 v, dsts } :: rest₂ } false := by
          unfold step
          have hlt0 : 0 < (#[Stmt.assign x2 (.load w ext addr)] ++ (slRenBlock x x2 blkT2).body).size := by simp; omega
          simp only [hqfi, ht2, hqBlk, hlt0, ↓reduceDIte]
          have hget0 : (#[Stmt.assign x2 (.load w ext addr)] ++ (slRenBlock x x2 blkT2).body)[0] =
              Stmt.assign x2 (.load w ext addr) := by simp
          rw [hget0]
          simp [Stmt.exec, Rhs.eval, hva2, hld]
        have hag2 : SLAgree (fun r => r = x ∨ r = x2) ρ₁' ρ₂' := by
          intro r hr
          rw [ht2] at hag'
          exact hag' r fun hd => by
            rcases hd with rfl | ⟨_, heq⟩
            · exact hr (.inl rfl)
            · cases heq; exact hr (.inr rfl)
        have hren : SLRen x x2 ρ₁' (ρ₂'.insert x2 v) := slAgree_to_ren hag2 hrx
        refine ⟨ρ₂', _, hblkEq.symm ▸ hbp2, Sem.Star.single (semStep_next.2 hstep2), rfl, rfl,
          .cons (.caller (.in2 rfl rfl rfl rfl rfl hreg2 (by simp) hren)) (ht2 ▸ hrest)⟩

/-! ## Unified terminator step lemma under `SLAgree` (covers `.out`, `.in1`, `.postB`) -/

private theorem sl_term_agree {p q : Program} {fi : FunId} {F : Func} {b pos : Nat}
    {x : VReg} {w : Width} {ext : Ext} {addr : Addr} {t1 : Label}
    {inSub1 : Array Bool} {t2? : Option (Label × VReg)} {inSub2 : Array Bool}
    {dead : VReg → Prop} {u : Label} {blk blkQ : Block}
    {pos₁ pos₂ : Nat} {env₁ env₂ : Env} {dsts : List VReg}
    {rest₁ rest₂ : List Frame} {mem : X86.Memory} {ctx : Word} {s₁' : State} {ch : Bool}
    (hpfi : p.funcs[fi]? = some F)
    (hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2)
    (hq : q = { p with funcs := p.funcs.set! fi (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) })
    (hB : F.blocks[u]? = some blk)
    (hqB : (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).blocks[u]? = some blkQ)
    (htermEq : blkQ.term = blk.term)
    (hnpos1 : ¬ pos₁ < blk.body.size) (hnpos2 : ¬ pos₂ < blkQ.body.size)
    (hag : SLAgree dead env₁ env₂)
    (hTU : ∀ r ∈ blk.term.uses, ¬ dead r)
    (hTEU : ∀ r ∈ blk.term.edgeUses, ¬ dead r)
    (hrest : SLCallersRel fi F b pos x t1 inSub1 t2? inSub2 rest₁ rest₂)
    (hwf : SLStackWf p fi F ({ fn := fi, label := u, pos := pos₁, env := env₁, dsts } :: rest₁))
    (hEdge : ∀ (e : Edge) (_he : e ∈ blk.term.edges) (ρ₁ ρ₂ ρ₁' : Env) (vals : List Word) (tgtBlk : Block),
      (ρ₁ = env₁ ∧ ρ₂ = env₂ ∨ ∃ d vd, blk.term.defs = [d] ∧ ρ₁ = env₁.insert d vd ∧ ρ₂ = env₂.insert d vd) →
      SLAgree dead ρ₁ ρ₂ →
      F.blocks[e.target]? = some tgtBlk →
      bindParams ρ₁ tgtBlk.params vals = some ρ₁' →
      ∃ ρ₂' s₂',
        bindParams ρ₂ tgtBlk.params vals = some ρ₂' ∧
        Sem.Star (semStep q) { mem, ctx, stack := { fn := fi, label := e.target, pos := 0, env := ρ₂', dsts } :: rest₂ } 0 s₂' ∧
        SLStateRel fi F b pos x w ext addr t1 inSub1 t2? inSub2
          { mem, ctx, stack := { fn := fi, label := e.target, pos := 0, env := ρ₁', dsts } :: rest₁ }
          s₂')
    (hstep : step p { mem, ctx, stack := { fn := fi, label := u, pos := pos₁, env := env₁, dsts } :: rest₁ } = .next s₁' ch) :
    ∃ c s₂',
      Sem.Star (semStep q) { mem, ctx, stack := { fn := fi, label := u, pos := pos₂, env := env₂, dsts } :: rest₂ } c s₂' ∧
      ch.toNat ≤ c ∧
      SLStateRel fi F b pos x w ext addr t1 inSub1 t2? inSub2 s₁' s₂' ∧ SLStackWf p fi F s₁'.stack := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.mp hpfi).1
  have hqfi : q.funcs[fi]? = some (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) := by
    subst hq; simp [hfiLt]
  unfold step at hstep
  simp only [hpfi, hB, hnpos1, ↓reduceDIte] at hstep
  cases ht : blk.term with
  | jump e =>
      simp only [ht, takeEdge] at hstep
      have heMem : e ∈ blk.term.edges := by simp [ht, Term.edges]
      cases hT : F.blocks[e.target]? with
      | none => simp [hT] at hstep
      | some tb =>
          simp only [hT] at hstep
          have hevEq : evalArgs env₁ e.args = evalArgs env₂ e.args :=
            slAgree_args hag fun a ha r hr => hTEU r (edge_uses_of_mem_edges heMem ha hr)
          cases hev : evalArgs env₁ e.args with
          | none => simp only [hev] at hstep; cases hstep
          | some vs =>
              rw [hev] at hevEq; simp only [hev] at hstep
              cases hbp : bindParams env₁ tb.params vs with
              | none => simp only [hbp] at hstep; cases hstep
              | some ρ₁' =>
                  simp only [hbp, Step.next.injEq] at hstep
                  obtain ⟨rfl, rfl⟩ := hstep
                  obtain ⟨ρ₂', s₂', hbp2, hstar, hrel⟩ := hEdge e heMem env₁ env₂ ρ₁' vs tb (.inl ⟨rfl, rfl⟩) hag hT hbp
                  obtain ⟨tbQ, hqT, htbP⟩ := buildSL_block_params hf hT
                  have hst2 : step q { mem, ctx, stack := { fn := fi, label := u, pos := pos₂, env := env₂, dsts } :: rest₂ } =
                      .next { mem, ctx, stack := { fn := fi, label := e.target, pos := 0, env := ρ₂', dsts } :: rest₂ }
                        (decide (e.target ≤ u)) := by
                    unfold step takeEdge; simp [hqfi, hqB, hnpos2, htermEq, ht, hqT, htbP, ← hevEq, hbp2]
                  exact ⟨_, s₂', Sem.Star.head (semStep_next.2 hst2) (by simpa using hstar), by omega, hrel, hwf⟩
  | br c w' a b' t f =>
      simp only [ht] at hstep
      have haEq : a.eval env₁ = a.eval env₂ := slAgree_arg hag fun r hr => hTU r (by simp [ht, Term.uses, hr])
      have hbEq : b'.eval env₁ = b'.eval env₂ := slAgree_arg hag fun r hr => hTU r (by simp [ht, Term.uses, hr])
      cases ha : a.eval env₁ with
      | none => simp only [ha] at hstep; cases hstep
      | some va =>
          rw [ha] at haEq; simp only [ha] at hstep
          cases hb' : b'.eval env₁ with
          | none => simp only [hb'] at hstep; cases hstep
          | some vb =>
              rw [hb'] at hbEq; simp only [hb'] at hstep
              generalize hEd : (if c.holds w' va vb then t else f) = e at hstep
              simp only [takeEdge] at hstep
              have heMem : e ∈ blk.term.edges := by
                rw [← hEd]; split <;> simp [ht, Term.edges]
              cases hT : F.blocks[e.target]? with
              | none => simp [hT] at hstep
              | some tb =>
                  simp only [hT] at hstep
                  have hevEq : evalArgs env₁ e.args = evalArgs env₂ e.args :=
                    slAgree_args hag fun a ha r hr => hTEU r (edge_uses_of_mem_edges heMem ha hr)
                  cases hev : evalArgs env₁ e.args with
                  | none => simp only [hev] at hstep; cases hstep
                  | some vs =>
                      rw [hev] at hevEq; simp only [hev] at hstep
                      cases hbp : bindParams env₁ tb.params vs with
                      | none => simp only [hbp] at hstep; cases hstep
                      | some ρ₁' =>
                          simp only [hbp, Step.next.injEq] at hstep
                          obtain ⟨rfl, rfl⟩ := hstep
                          obtain ⟨ρ₂', s₂', hbp2, hstar, hrel⟩ := hEdge e heMem env₁ env₂ ρ₁' vs tb (.inl ⟨rfl, rfl⟩) hag hT hbp
                          obtain ⟨tbQ, hqT, htbP⟩ := buildSL_block_params hf hT
                          have hst2 : step q { mem, ctx, stack := { fn := fi, label := u, pos := pos₂, env := env₂, dsts } :: rest₂ } =
                              .next { mem, ctx, stack := { fn := fi, label := e.target, pos := 0, env := ρ₂', dsts } :: rest₂ }
                                (decide (e.target ≤ u)) := by
                            unfold step takeEdge; simp [hqfi, hqB, hnpos2, htermEq, ht, ← haEq, ← hbEq, hEd, hqT, htbP, ← hevEq, hbp2]
                          exact ⟨_, s₂', Sem.Star.head (semStep_next.2 hst2) (by simpa using hstar), by omega, hrel, hwf⟩
  | brOvf o d a b' ok ovf =>
      simp only [ht] at hstep
      have haEq : a.eval env₁ = a.eval env₂ := slAgree_arg hag fun r hr => hTU r (by simp [ht, Term.uses, hr])
      have hbEq : b'.eval env₁ = b'.eval env₂ := slAgree_arg hag fun r hr => hTU r (by simp [ht, Term.uses, hr])
      cases ha : a.eval env₁ with
      | none => simp only [ha] at hstep; cases hstep
      | some va =>
          rw [ha] at haEq; simp only [ha] at hstep
          cases hb' : b'.eval env₁ with
          | none => simp only [hb'] at hstep; cases hstep
          | some vb =>
              rw [hb'] at hbEq; simp only [hb'] at hstep
              generalize hEd : (if (o.eval va vb).2 then ovf else ok) = e at hstep
              simp only [takeEdge] at hstep
              have heMem : e ∈ blk.term.edges := by
                rw [← hEd]; split <;> simp [ht, Term.edges]
              have hag' := slAgree_insert hag d (o.eval va vb).1
              cases hT : F.blocks[e.target]? with
              | none => simp [hT] at hstep
              | some tb =>
                  simp only [hT] at hstep
                  have hevEq : evalArgs (env₁.insert d (o.eval va vb).1) e.args =
                      evalArgs (env₂.insert d (o.eval va vb).1) e.args :=
                    slAgree_args hag' fun a ha r hr => hTEU r (edge_uses_of_mem_edges heMem ha hr)
                  cases hev : evalArgs (env₁.insert d (o.eval va vb).1) e.args with
                  | none => simp only [hev] at hstep; cases hstep
                  | some vs =>
                      rw [hev] at hevEq; simp only [hev] at hstep
                      cases hbp : bindParams (env₁.insert d (o.eval va vb).1) tb.params vs with
                      | none => simp only [hbp] at hstep; cases hstep
                      | some ρ₁' =>
                          simp only [hbp, Step.next.injEq] at hstep
                          obtain ⟨rfl, rfl⟩ := hstep
                          obtain ⟨ρ₂', s₂', hbp2, hstar, hrel⟩ := hEdge e heMem
                            (env₁.insert d (o.eval va vb).1) (env₂.insert d (o.eval va vb).1) ρ₁' vs tb
                            (.inr ⟨d, (o.eval va vb).1, by simp [ht, Term.defs], rfl, rfl⟩) hag' hT hbp
                          obtain ⟨tbQ, hqT, htbP⟩ := buildSL_block_params hf hT
                          have hst2 : step q { mem, ctx, stack := { fn := fi, label := u, pos := pos₂, env := env₂, dsts } :: rest₂ } =
                              .next { mem, ctx, stack := { fn := fi, label := e.target, pos := 0, env := ρ₂', dsts } :: rest₂ }
                                (decide (e.target ≤ u)) := by
                            unfold step takeEdge; simp [hqfi, hqB, hnpos2, htermEq, ht, ← haEq, ← hbEq, hEd, hqT, htbP, ← hevEq, hbp2]
                          exact ⟨_, s₂', Sem.Star.head (semStep_next.2 hst2) (by simpa using hstar), by omega, hrel, hwf⟩
  | ret as =>
      simp only [ht] at hstep
      have hevEq : evalArgs env₁ as = evalArgs env₂ as :=
        slAgree_args hag fun a ha r hr => hTU r (by simp [ht, Term.uses, argsUses]; exact ⟨a, ha, hr⟩)
      cases hev : evalArgs env₁ as with
      | none => simp only [hev] at hstep; cases hstep
      | some vals =>
          rw [hev] at hevEq; simp only [hev] at hstep
          cases hrest with
          | nil => simp at hstep
          | @cons c₁ c₂ cs₁ cs₂ hc hcs =>
              dsimp only at hstep
              cases hbp : bindParams c₁.env c₁.dsts vals with
              | none => simp only [hbp] at hstep; cases hstep
              | some ρ₁' =>
                  simp only [hbp, Step.next.injEq] at hstep
                  obtain ⟨rfl, rfl⟩ := hstep
                  have hwfC := hwf c₁ (by simp)
                  have hnoX2 : c₁.fn = fi → ∀ t2 x2, t2? = some (t2, x2) → x2 ∉ c₁.dsts := by
                    intro hfn t2 x2 ht2
                    obtain ⟨blkC, hblkC, hposC, fnC, asC, hcallC⟩ := hwfC hfn
                    exact (sl_caller_dsts_no_x2 hf hblkC ⟨hposC, fnC, asC, hcallC⟩).1 t2 x2 ht2
                  have hnoX : c₁.fn = fi → slRegion inSub1 t2?.isSome inSub2 c₁.label = 2 → x ∉ c₁.dsts := by
                    intro hfn hreg2
                    obtain ⟨blkC, hblkC, hposC, fnC, asC, hcallC⟩ := hwfC hfn
                    exact (sl_caller_dsts_no_x2 hf hblkC ⟨hposC, fnC, asC, hcallC⟩).2 hreg2
                  obtain ⟨ρ₂', hbp2, htop'⟩ := sl_ret_caller hf hc hnoX2 hnoX hbp
                  have hst2 : step q { mem, ctx, stack := { fn := fi, label := u, pos := pos₂, env := env₂, dsts } :: c₂ :: cs₂ } =
                      .next { mem, ctx, stack := { c₂ with env := ρ₂', dsts := [] } :: cs₂ } false := by
                    unfold step; simp [hqfi, hqB, hnpos2, htermEq, ht, ← hevEq, hbp2]
                  exact ⟨0, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                    ⟨rfl, rfl, .cons htop' hcs⟩, fun c hcMem => hwf c (by simp [hcMem])⟩
  | tail g as =>
      rw [ht] at hstep; simp only [Option.bind_eq_bind] at hstep
      have hevEq : evalArgs env₁ as = evalArgs env₂ as :=
        slAgree_args hag fun a ha r hr => hTU r (by simp [ht, Term.uses, argsUses]; exact ⟨a, ha, hr⟩)
      cases hev : evalArgs env₁ as with
      | none => rw [hev] at hstep; cases hstep
      | some vals =>
          rw [hev] at hstep hevEq; simp only [Option.bind_some] at hstep
          cases hent : enter p g vals with
          | none => rw [hent] at hstep; cases hstep
          | some callee =>
              rw [hent] at hstep; simp only [Step.next.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              obtain ⟨hent2, hcalRel⟩ := sl_enter_rel hpfi hf hq hent
              have hst2 : step q { mem, ctx, stack := { fn := fi, label := u, pos := pos₂, env := env₂, dsts } :: rest₂ } =
                  .next { mem, ctx, stack := callee :: rest₂ } true := by
                unfold step; simp [hqfi, hqB, hnpos2, htermEq, ht, ← hevEq, hent2]
              exact ⟨1, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                ⟨rfl, rfl, .cons (.caller hcalRel) hrest⟩, hwf⟩
  | fail _ | trap => rw [ht] at hstep; cases hstep

/-! ## Inversion helpers for terminal steps (`done`, `fail`, `trap`) -/

private theorem sl_takeEdge_ne_done {F : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge} {vs : List Word} {m : X86.Memory} :
    takeEdge F s fr rest ρ e ≠ .done vs m := by
  unfold takeEdge
  cases F.blocks[e.target]? with
  | none => simp
  | some tb =>
      cases evalArgs ρ e.args with
      | none => simp
      | some vals => dsimp only; cases bindParams ρ tb.params vals <;> simp

private theorem sl_takeEdge_ne_fail {F : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge} {fl : Sem.Resource} :
    takeEdge F s fr rest ρ e ≠ .fail fl := by
  unfold takeEdge
  cases F.blocks[e.target]? with
  | none => simp
  | some tb =>
      cases evalArgs ρ e.args with
      | none => simp
      | some vals => dsimp only; cases bindParams ρ tb.params vals <;> simp

private theorem sl_takeEdge_ne_trap {F : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge} :
    takeEdge F s fr rest ρ e ≠ .trap := by
  unfold takeEdge
  cases F.blocks[e.target]? with
  | none => simp
  | some tb =>
      cases evalArgs ρ e.args with
      | none => simp
      | some vals => dsimp only; cases bindParams ρ tb.params vals <;> simp

private theorem sl_done_inv {p : Program} {mem m : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {vs : List Word}
    (hs : step p { mem, ctx, stack := fr :: rest } = .done vs m) :
    ∃ F B as, p.funcs[fr.fn]? = some F ∧ F.blocks[fr.label]? = some B ∧
      ¬fr.pos < B.body.size ∧ B.term = .ret as ∧ evalArgs fr.env as = some vs ∧
      rest = [] ∧ m = mem := by
  unfold step at hs; dsimp only at hs
  cases hpf : p.funcs[fr.fn]? with
  | none => simp [hpf] at hs
  | some F =>
      simp only [hpf] at hs
      cases hblk : F.blocks[fr.label]? with
      | none => simp [hblk] at hs
      | some B =>
          simp only [hblk] at hs
          by_cases hpos : fr.pos < B.body.size
          · simp only [hpos, ↓reduceDIte] at hs
            cases hst : B.body[fr.pos] with
            | call _ g as =>
                simp only [hst] at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    simp only [hev, Option.bind_eq_bind, Option.bind_some] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | assign x rhs => simp only [hst] at hs; cases hex : (Stmt.assign x rhs).exec fr.env mem ctx <;> simp [hex] at hs
            | limb r1 r2 op => simp only [hst] at hs; cases hex : (Stmt.limb r1 r2 op).exec fr.env mem ctx <;> simp [hex] at hs
            | store w m' a' => simp only [hst] at hs; cases hex : (Stmt.store w m' a').exec fr.env mem ctx <;> simp [hex] at hs
          · simp only [hpos, ↓reduceDIte] at hs
            cases ht : B.term with
            | ret as =>
                simp only [ht] at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    simp only [hev] at hs
                    cases rest with
                    | nil => simp only [Step.done.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs; exact ⟨F, B, as, rfl, hblk, hpos, ht, hev, rfl, rfl⟩
                    | cons c r => dsimp only at hs; cases hbp : bindParams c.env c.dsts vals <;> simp [hbp] at hs
            | jump _ => simp only [ht] at hs; exact absurd hs sl_takeEdge_ne_done
            | br _ _ a' b' _ _ => simp only [ht] at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs sl_takeEdge_ne_done
            | brOvf _ _ a' b' _ _ => simp only [ht] at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs sl_takeEdge_ne_done
            | tail g as =>
                simp only [ht] at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    simp only [hev, Option.bind_eq_bind, Option.bind_some] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | fail _ | trap => simp [ht] at hs

private theorem sl_fail_inv {p : Program} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {fl : Sem.Resource}
    (hs : step p { mem, ctx, stack := fr :: rest } = .fail fl) :
    ∃ F B, p.funcs[fr.fn]? = some F ∧ F.blocks[fr.label]? = some B ∧
      ¬fr.pos < B.body.size ∧ B.term = .fail fl := by
  unfold step at hs; dsimp only at hs
  cases hpf : p.funcs[fr.fn]? with
  | none => simp [hpf] at hs
  | some F =>
      simp only [hpf] at hs
      cases hblk : F.blocks[fr.label]? with
      | none => simp [hblk] at hs
      | some B =>
          simp only [hblk] at hs
          by_cases hpos : fr.pos < B.body.size
          · simp only [hpos, ↓reduceDIte] at hs
            cases hst : B.body[fr.pos] with
            | call _ g as =>
                simp only [hst] at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    simp only [hev, Option.bind_eq_bind, Option.bind_some] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | assign x rhs => simp only [hst] at hs; cases hex : (Stmt.assign x rhs).exec fr.env mem ctx <;> simp [hex] at hs
            | limb r1 r2 op => simp only [hst] at hs; cases hex : (Stmt.limb r1 r2 op).exec fr.env mem ctx <;> simp [hex] at hs
            | store w m' a' => simp only [hst] at hs; cases hex : (Stmt.store w m' a').exec fr.env mem ctx <;> simp [hex] at hs
          · simp only [hpos, ↓reduceDIte] at hs
            cases ht : B.term with
            | fail fl' => simp only [ht, Step.fail.injEq] at hs; subst hs; exact ⟨F, B, rfl, hblk, hpos, ht⟩
            | jump _ => simp only [ht] at hs; exact absurd hs sl_takeEdge_ne_fail
            | br _ _ a' b' _ _ => simp only [ht] at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs sl_takeEdge_ne_fail
            | brOvf _ _ a' b' _ _ => simp only [ht] at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs sl_takeEdge_ne_fail
            | ret as =>
                simp only [ht] at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    simp only [hev] at hs
                    cases rest with
                    | nil => simp at hs
                    | cons c r => dsimp only at hs; cases hbp : bindParams c.env c.dsts vals <;> simp [hbp] at hs
            | tail g as =>
                simp only [ht] at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    simp only [hev, Option.bind_eq_bind, Option.bind_some] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | trap => simp [ht] at hs

private theorem sl_trap_inv {p : Program} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame}
    (hs : step p { mem, ctx, stack := fr :: rest } = .trap) :
    ∃ F B, p.funcs[fr.fn]? = some F ∧ F.blocks[fr.label]? = some B ∧
      ¬fr.pos < B.body.size ∧ B.term = .trap := by
  unfold step at hs; dsimp only at hs
  cases hpf : p.funcs[fr.fn]? with
  | none => simp [hpf] at hs
  | some F =>
      simp only [hpf] at hs
      cases hblk : F.blocks[fr.label]? with
      | none => simp [hblk] at hs
      | some B =>
          simp only [hblk] at hs
          by_cases hpos : fr.pos < B.body.size
          · simp only [hpos, ↓reduceDIte] at hs
            cases hst : B.body[fr.pos] with
            | call _ g as =>
                simp only [hst] at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    simp only [hev, Option.bind_eq_bind, Option.bind_some] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | assign x rhs => simp only [hst] at hs; cases hex : (Stmt.assign x rhs).exec fr.env mem ctx <;> simp [hex] at hs
            | limb r1 r2 op => simp only [hst] at hs; cases hex : (Stmt.limb r1 r2 op).exec fr.env mem ctx <;> simp [hex] at hs
            | store w m' a' => simp only [hst] at hs; cases hex : (Stmt.store w m' a').exec fr.env mem ctx <;> simp [hex] at hs
          · simp only [hpos, ↓reduceDIte] at hs
            cases ht : B.term with
            | trap => exact ⟨F, B, rfl, hblk, hpos, ht⟩
            | jump _ => simp only [ht] at hs; exact absurd hs sl_takeEdge_ne_trap
            | br _ _ a' b' _ _ => simp only [ht] at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs sl_takeEdge_ne_trap
            | brOvf _ _ a' b' _ _ => simp only [ht] at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs sl_takeEdge_ne_trap
            | ret as =>
                simp only [ht] at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    simp only [hev] at hs
                    cases rest with
                    | nil => simp at hs
                    | cons c r => dsimp only at hs; cases hbp : bindParams c.env c.dsts vals <;> simp [hbp] at hs
            | tail g as =>
                simp only [ht] at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    simp only [hev, Option.bind_eq_bind, Option.bind_some] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | fail _ => simp [ht] at hs

/-! ## Forward simulation diagram for `sinkLoadSite` -/

private theorem sl_forward {p q : Program} {fi : FunId} {F : Func} {b pos : Nat}
    {x : VReg} {w : Width} {ext : Ext} {addr : Addr} {t1 : Label}
    {inSub1 : Array Bool} {t2? : Option (Label × VReg)} {inSub2 : Array Bool}
    (hpfi : p.funcs[fi]? = some F)
    (hf : SLFacts F b pos x w ext addr t1 inSub1 t2? inSub2)
    (hq : q = { p with funcs := p.funcs.set! fi (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) }) :
    Sem.Forward (semStep p) (semStep q) Eq
      (fun s₁ s₂ => SLStateRel fi F b pos x w ext addr t1 inSub1 t2? inSub2 s₁ s₂ ∧ SLStackWf p fi F s₁.stack) := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.mp hpfi).1
  have hqfi : q.funcs[fi]? = some (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) := by
    subst hq; simp [hfiLt]
  refine ⟨?_, ?_⟩
  · -- `next`
    intro s₁ s₁' s₂ ch ⟨⟨hmem, hctx, hstk⟩, hwf⟩ hsem
    have hstep := semStep_next.1 hsem
    cases s₁ with | mk mem₁ ctx₁ stk₁ =>
    cases s₂ with | mk mem₂ ctx₂ stk₂ =>
    dsimp only at hmem hctx; subst mem₂; subst ctx₂
    cases hstk with
    | nil => simp [step] at hstep
    | @cons fr₁ fr₂ rest₁ rest₂ htop hrest =>
        cases htop with
        | caller hc =>
            cases hc with
            | other hne =>
                have hqfn : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by subst hq; simp [Ne.symm hne]
                unfold step at hstep
                dsimp only at hstep
                cases hG : p.funcs[fr₁.fn]? with
                | none => simp only [hG] at hstep; cases hstep
                | some G =>
                    simp only [hG] at hstep
                    cases hB : G.blocks[fr₁.label]? with
                    | none => simp only [hB] at hstep; cases hstep
                    | some blk =>
                        simp only [hB] at hstep
                        by_cases hpos : fr₁.pos < blk.body.size
                        · simp only [hpos, ↓reduceDIte] at hstep
                          cases hs : blk.body[fr₁.pos] with
                          | call rs g as =>
                              rw [hs] at hstep; simp only [Option.bind_eq_bind] at hstep
                              cases hev : evalArgs fr₁.env as with
                              | none => rw [hev] at hstep; cases hstep
                              | some vals =>
                                  rw [hev] at hstep; simp only [Option.bind_some] at hstep
                                  cases hent : enter p g vals with
                                  | none => rw [hent] at hstep; cases hstep
                                  | some callee =>
                                      rw [hent] at hstep; simp only [Step.next.injEq] at hstep
                                      obtain ⟨rfl, rfl⟩ := hstep
                                      obtain ⟨hent2, hcalRel⟩ := sl_enter_rel hpfi hf hq hent
                                      have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                                          .next { mem := mem₁, ctx := ctx₁, stack := callee :: { fr₁ with pos := fr₁.pos + 1, dsts := rs } :: rest₂ } true := by
                                        unfold step; simp [hqfn, hG, hB, hpos, hs, hev, hent2]
                                      refine .inl ⟨1, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                        ⟨rfl, rfl, .cons (.caller hcalRel) (.cons (.other hne) hrest)⟩, ?_⟩
                                      intro c hcMem hcFn
                                      simp only [List.mem_cons] at hcMem
                                      rcases hcMem with rfl | hcMem
                                      · exact absurd hcFn hne
                                      · exact hwf c hcMem hcFn
                          | assign _ _ | limb _ _ _ | store _ _ _ =>
                              rw [hs] at hstep
                              cases hex : Stmt.exec fr₁.env mem₁ ctx₁ blk.body[fr₁.pos] with
                              | none => rw [hs] at hex; simp [hex] at hstep
                              | some p' =>
                                  rcases p' with ⟨ρ', mem'⟩
                                  rw [hs] at hex; simp only [hex, Step.next.injEq] at hstep
                                  obtain ⟨rfl, rfl⟩ := hstep
                                  have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                                      .next { mem := mem', ctx := ctx₁, stack := { fr₁ with pos := fr₁.pos + 1, env := ρ' } :: rest₂ } false := by
                                    unfold step; simp [hqfn, hG, hB, hpos, hs, hex]
                                  exact .inl ⟨0, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                    ⟨rfl, rfl, .cons (.caller (.other hne)) hrest⟩, hwf⟩
                        · simp only [hpos, ↓reduceDIte] at hstep
                          cases ht : blk.term with
                          | jump e =>
                              simp only [ht, takeEdge] at hstep
                              cases hT : G.blocks[e.target]? with
                              | none => simp [hT] at hstep
                              | some tb =>
                                  simp only [hT] at hstep
                                  cases hev : evalArgs fr₁.env e.args with
                                  | none => simp only [hev] at hstep; cases hstep
                                  | some vs =>
                                      simp only [hev] at hstep
                                      cases hbp : bindParams fr₁.env tb.params vs with
                                      | none => simp only [hbp] at hstep; cases hstep
                                      | some ρ' =>
                                          simp only [hbp, Step.next.injEq] at hstep
                                          obtain ⟨rfl, rfl⟩ := hstep
                                          have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                                              .next { mem := mem₁, ctx := ctx₁, stack := { fn := fr₁.fn, label := e.target, pos := 0, env := ρ', dsts := fr₁.dsts } :: rest₂ }
                                                (decide (e.target ≤ fr₁.label)) := by
                                            unfold step takeEdge; simp [hqfn, hG, hB, hpos, ht, hT, hev, hbp]
                                          exact .inl ⟨_, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                            ⟨rfl, rfl, .cons (.caller (.other hne)) hrest⟩, hwf⟩
                          | br c w' a b' t f =>
                              simp only [ht] at hstep
                              cases ha : a.eval fr₁.env with
                              | none => simp only [ha] at hstep; cases hstep
                              | some va =>
                                  simp only [ha] at hstep
                                  cases hb' : b'.eval fr₁.env with
                                  | none => simp only [hb'] at hstep; cases hstep
                                  | some vb =>
                                      simp only [hb'] at hstep
                                      generalize hEd : (if c.holds w' va vb then t else f) = e at hstep
                                      simp only [takeEdge] at hstep
                                      cases hT : G.blocks[e.target]? with
                                      | none => simp [hT] at hstep
                                      | some tb =>
                                          simp only [hT] at hstep
                                          cases hev : evalArgs fr₁.env e.args with
                                          | none => simp only [hev] at hstep; cases hstep
                                          | some vs =>
                                              simp only [hev] at hstep
                                              cases hbp : bindParams fr₁.env tb.params vs with
                                              | none => simp only [hbp] at hstep; cases hstep
                                              | some ρ' =>
                                                  simp only [hbp, Step.next.injEq] at hstep
                                                  obtain ⟨rfl, rfl⟩ := hstep
                                                  have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                                                      .next { mem := mem₁, ctx := ctx₁, stack := { fn := fr₁.fn, label := e.target, pos := 0, env := ρ', dsts := fr₁.dsts } :: rest₂ }
                                                        (decide (e.target ≤ fr₁.label)) := by
                                                    unfold step takeEdge; simp [hqfn, hG, hB, hpos, ht, ha, hb', hEd, hT, hev, hbp]
                                                  exact .inl ⟨_, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                                    ⟨rfl, rfl, .cons (.caller (.other hne)) hrest⟩, hwf⟩
                          | brOvf o d a b' ok ovf =>
                              simp only [ht] at hstep
                              cases ha : a.eval fr₁.env with
                              | none => simp only [ha] at hstep; cases hstep
                              | some va =>
                                  simp only [ha] at hstep
                                  cases hb' : b'.eval fr₁.env with
                                  | none => simp only [hb'] at hstep; cases hstep
                                  | some vb =>
                                      simp only [hb'] at hstep
                                      generalize hEd : (if (o.eval va vb).2 then ovf else ok) = e at hstep
                                      simp only [takeEdge] at hstep
                                      cases hT : G.blocks[e.target]? with
                                      | none => simp [hT] at hstep
                                      | some tb =>
                                          simp only [hT] at hstep
                                          cases hev : evalArgs (fr₁.env.insert d (o.eval va vb).1) e.args with
                                          | none => simp only [hev] at hstep; cases hstep
                                          | some vs =>
                                              simp only [hev] at hstep
                                              cases hbp : bindParams (fr₁.env.insert d (o.eval va vb).1) tb.params vs with
                                              | none => simp only [hbp] at hstep; cases hstep
                                              | some ρ' =>
                                                  simp only [hbp, Step.next.injEq] at hstep
                                                  obtain ⟨rfl, rfl⟩ := hstep
                                                  have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                                                      .next { mem := mem₁, ctx := ctx₁, stack := { fn := fr₁.fn, label := e.target, pos := 0, env := ρ', dsts := fr₁.dsts } :: rest₂ }
                                                        (decide (e.target ≤ fr₁.label)) := by
                                                    unfold step takeEdge; simp [hqfn, hG, hB, hpos, ht, ha, hb', hEd, hT, hev, hbp]
                                                  exact .inl ⟨_, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                                    ⟨rfl, rfl, .cons (.caller (.other hne)) hrest⟩, hwf⟩
                          | ret as =>
                              simp only [ht] at hstep
                              cases hev : evalArgs fr₁.env as with
                              | none => simp only [hev] at hstep; cases hstep
                              | some vals =>
                                  simp only [hev] at hstep
                                  cases hrest with
                                  | nil => simp at hstep
                                  | @cons c₁ c₂ cs₁ cs₂ hc hcs =>
                                      dsimp only at hstep
                                      cases hbp : bindParams c₁.env c₁.dsts vals with
                                      | none => simp only [hbp] at hstep; cases hstep
                                      | some ρ₁' =>
                                          simp only [hbp, Step.next.injEq] at hstep
                                          obtain ⟨rfl, rfl⟩ := hstep
                                          have hwfC := hwf c₁ (by simp)
                                          have hnoX2 : c₁.fn = fi → ∀ t2 x2, t2? = some (t2, x2) → x2 ∉ c₁.dsts := by
                                            intro hfn t2 x2 ht2
                                            obtain ⟨blkC, hblkC, hposC, fnC, asC, hcallC⟩ := hwfC hfn
                                            exact (sl_caller_dsts_no_x2 hf hblkC ⟨hposC, fnC, asC, hcallC⟩).1 t2 x2 ht2
                                          have hnoX : c₁.fn = fi → slRegion inSub1 t2?.isSome inSub2 c₁.label = 2 → x ∉ c₁.dsts := by
                                            intro hfn hreg2
                                            obtain ⟨blkC, hblkC, hposC, fnC, asC, hcallC⟩ := hwfC hfn
                                            exact (sl_caller_dsts_no_x2 hf hblkC ⟨hposC, fnC, asC, hcallC⟩).2 hreg2
                                          obtain ⟨ρ₂', hbp2, htop'⟩ := sl_ret_caller hf hc hnoX2 hnoX hbp
                                          have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := fr₁ :: c₂ :: cs₂ } =
                                              .next { mem := mem₁, ctx := ctx₁, stack := { c₂ with env := ρ₂', dsts := [] } :: cs₂ } false := by
                                            unfold step; simp [hqfn, hG, hB, hpos, ht, hev, hbp2]
                                          exact .inl ⟨0, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                            ⟨rfl, rfl, .cons htop' hcs⟩, fun c hcMem => hwf c (by simp [hcMem])⟩
                          | tail g as =>
                              rw [ht] at hstep; simp only [Option.bind_eq_bind] at hstep
                              cases hev : evalArgs fr₁.env as with
                              | none => rw [hev] at hstep; cases hstep
                              | some vals =>
                                  rw [hev] at hstep; simp only [Option.bind_some] at hstep
                                  cases hent : enter p g vals with
                                  | none => rw [hent] at hstep; cases hstep
                                  | some callee =>
                                      rw [hent] at hstep; simp only [Step.next.injEq] at hstep
                                      obtain ⟨rfl, rfl⟩ := hstep
                                      obtain ⟨hent2, hcalRel⟩ := sl_enter_rel hpfi hf hq hent
                                      have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                                          .next { mem := mem₁, ctx := ctx₁, stack := callee :: rest₂ } true := by
                                        unfold step; simp [hqfn, hG, hB, hpos, ht, hev, hent2]
                                      exact .inl ⟨1, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                        ⟨rfl, rfl, .cons (.caller hcalRel) hrest⟩, hwf⟩
                          | fail _ | trap => rw [ht] at hstep; cases hstep
            | out hfn1 hfn2 hlbl hdsts hreg hposLe hposEq hag =>
                cases fr₁ with | mk fn₁ lbl₁ pos₁ env₁ dsts₁ =>
                cases fr₂ with | mk fn₂ lbl₂ pos₂ env₂ dsts₂ =>
                dsimp only at hfn1 hfn2 hlbl hdsts hreg hposLe hposEq hag
                subst fn₁; subst fn₂; subst lbl₂; subst dsts₂; subst pos₂
                cases hB : F.blocks[lbl₁]? with
                | none => unfold step at hstep; simp only [hpfi, hB] at hstep; cases hstep
                | some blk =>
                    have hqBlk := buildSL_block_get hf hB
                    by_cases hIsB : lbl₁ = b
                    · -- In block `b`, `pos₁ ≤ pos`
                      subst lbl₁
                      have hblkEq : blk = hf.blkB := by rw [hf.hblkB] at hB; cases hB; rfl
                      subst hblkEq
                      simp only [slTransformBlk, beq_self_eq_true, ↓reduceIte] at hqBlk
                      have hle : pos₁ ≤ pos := hposLe rfl
                      have hlt : pos₁ < hf.blkB.body.size := Nat.lt_of_le_of_lt hle hf.hposLt
                      by_cases hAtPos : pos₁ = pos
                      · subst pos₁
                        unfold step at hstep; simp only [hpfi, hB] at hstep; simp only [hlt, ↓reduceDIte] at hstep
                        have hget : hf.blkB.body[pos] = .assign x (.load w ext addr) :=
                          (Array.getElem?_eq_some_iff.mp hf.hposStmt).2
                        rw [hget] at hstep
                        cases hex : Stmt.exec env₁ mem₁ ctx₁ (.assign x (.load w ext addr)) with
                        | none => simp [hex] at hstep
                        | some p' =>
                            rcases p' with ⟨ρ₁', mem'⟩
                            simp only [hex, Step.next.injEq] at hstep
                            obtain ⟨rfl, rfl⟩ := hstep
                            obtain ⟨rfl, hlr, hother⟩ := loadReady_of_exec hf.haddrNoX hex
                            have hag' : SLAgree (slDeadOut x t2?) ρ₁' env₂ := fun r hr => by
                              rw [hother r (fun heq => hr (.inl heq))]; exact hag r hr
                            exact .inl ⟨0, _, .refl _, Nat.le_refl _,
                              ⟨rfl, rfl, .cons (.postB rfl rfl rfl rfl rfl (Nat.lt_succ_self pos) (Nat.add_sub_cancel pos 1).symm hag' hlr) hrest⟩,
                              hwf⟩
                      · have hltPos : pos₁ < pos := Nat.lt_of_le_of_ne hle hAtPos
                        have hltQ : pos₁ < (hf.blkB.body.toList.eraseIdx pos).toArray.size := by
                          have hposLt := hf.hposLt
                          have hlen : (hf.blkB.body.toList.eraseIdx pos).length = hf.blkB.body.size - 1 :=
                            List.length_eraseIdx_of_lt hposLt
                          simp [hlen]; omega
                        have hgetQ : (hf.blkB.body.toList.eraseIdx pos).toArray[pos₁] = hf.blkB.body[pos₁] := by
                          simpa using List.getElem_eraseIdx_of_lt (l := hf.blkB.body.toList) (i := pos) (j := pos₁)
                            (by simpa using hltQ) hltPos
                        have huses : ∀ u ∈ hf.blkB.body[pos₁].uses, ¬ slDeadOut x t2? u := by
                          intro u hu hd
                          have hsk : hf.blkB.body[pos₁]? = some hf.blkB.body[pos₁] := Array.getElem?_eq_getElem hlt
                          rcases hd with rfl | ⟨t2, ht2⟩
                          · exact hf.hpreOk pos₁ hltPos _ hsk hu
                          · have hmb := slFuncMentions_false_blk (hf.ht2Ok t2 u ht2).2.2.2.2.2.2.2.2.1 hB
                            exact ((slBlkMentions_false_uses hmb).1 pos₁ _ hsk).1 hu
                        unfold step at hstep; simp only [hpfi, hB] at hstep; simp only [hlt, ↓reduceDIte] at hstep
                        cases hs : hf.blkB.body[pos₁] with
                        | call rs g as =>
                            rw [hs] at hstep; simp only [Option.bind_eq_bind] at hstep
                            have hevEq : evalArgs env₁ as = evalArgs env₂ as :=
                              slAgree_args hag fun a ha r hr => huses r (by simp [hs, Stmt.uses, argsUses]; exact ⟨a, ha, hr⟩)
                            cases hev : evalArgs env₁ as with
                            | none => rw [hev] at hstep; cases hstep
                            | some vals =>
                                rw [hev] at hstep hevEq; simp only [Option.bind_some] at hstep
                                cases hent : enter p g vals with
                                | none => rw [hent] at hstep; cases hstep
                                | some callee =>
                                    rw [hent] at hstep; simp only [Step.next.injEq] at hstep
                                    obtain ⟨rfl, rfl⟩ := hstep
                                    obtain ⟨hent2, hcalRel⟩ := sl_enter_rel hpfi hf hq hent
                                    have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := b, pos := pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                        .next { mem := mem₁, ctx := ctx₁, stack := callee :: { fn := fi, label := b, pos := pos₁ + 1, env := env₂, dsts := rs } :: rest₂ } true := by
                                      unfold step; simp only [hqfi, hqBlk, hltQ, ↓reduceDIte, hgetQ, hs, ← hevEq, hent2, Option.bind_eq_bind, Option.bind_some]
                                    refine .inl ⟨1, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                      ⟨rfl, rfl, .cons (.caller hcalRel)
                                        (.cons (.out rfl rfl rfl rfl hreg (fun _ => hltPos) rfl hag) hrest)⟩, ?_⟩
                                    intro c hcMem hcFn
                                    simp only [List.mem_cons] at hcMem
                                    rcases hcMem with rfl | hcMem
                                    · exact ⟨hf.blkB, hB, Nat.zero_lt_succ _, g, as, by simp [Array.getElem?_eq_getElem hlt, hs]⟩
                                    · exact hwf c hcMem hcFn
                        | assign _ _ | limb _ _ _ | store _ _ _ =>
                            rw [hs] at hstep
                            cases hex : Stmt.exec env₁ mem₁ ctx₁ hf.blkB.body[pos₁] with
                            | none => rw [hs] at hex; simp [hex] at hstep
                            | some p' =>
                                rcases p' with ⟨ρ₁', mem'⟩
                                rw [hs] at hex; simp only [hex, Step.next.injEq] at hstep
                                obtain ⟨rfl, rfl⟩ := hstep
                                rw [← hs] at hex
                                obtain ⟨ρ₂', hex2, hag'⟩ := slAgree_stmt hag huses hex
                                have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := b, pos := pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                    .next { mem := mem', ctx := ctx₁, stack := { fn := fi, label := b, pos := pos₁ + 1, env := ρ₂', dsts := dsts₁ } :: rest₂ } false := by
                                  unfold step; simp only [hqfi, hqBlk, hltQ, ↓reduceDIte, hgetQ, hs]; rw [← hs, hex2]
                                exact .inl ⟨0, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                  ⟨rfl, rfl, .cons (.caller (.out rfl rfl rfl rfl hreg (fun _ => hltPos) rfl hag')) hrest⟩, hwf⟩
                    · -- Region 0, `lbl₁ ≠ b`: block is identical in `q` and does not mention `x` or `x2`!
                      have hneT1 : lbl₁ ≠ t1 := fun heq => by subst heq; rw [reg_one_of_t1 hf] at hreg; omega
                      have hqBlkEq : (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).blocks[lbl₁]? = some blk := by
                        rw [hqBlk]; simp only [slTransformBlk]
                        simp only [beq_iff_eq, hIsB, hneT1, ↓reduceIte]
                        cases ht2 : t2? with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨t2, x2⟩
                            rw [ht2] at hreg
                            have hin2 := (slRegion_eq_zero_inSub2 hreg).2
                            simp [hin2]
                      have hnoX := (hf.hreg0 lbl₁ blk hB hreg).1.resolve_left hIsB
                      have hU := slBlkMentions_false_uses hnoX
                      have hnotDead : ∀ r, r ≠ x → (∀ t2 x2, t2? = some (t2, x2) → r ≠ x2) → ¬ slDeadOut x t2? r := by
                        intro r hrx hrx2 hd
                        rcases hd with rfl | ⟨t2, ht2⟩
                        · exact hrx rfl
                        · exact hrx2 t2 r ht2 rfl
                      by_cases hlt : pos₁ < blk.body.size
                      · have hsk : blk.body[pos₁]? = some blk.body[pos₁] := Array.getElem?_eq_getElem hlt
                        have huses : ∀ u ∈ blk.body[pos₁].uses, ¬ slDeadOut x t2? u := fun u hu =>
                          hnotDead u (fun heq => (hU.1 pos₁ _ hsk).1 (heq ▸ hu)) fun t2 x2 ht2 heq =>
                            ((slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.2.2.2.1 hB)).1 pos₁ _ hsk).1 (heq ▸ hu)
                        unfold step at hstep; simp only [hpfi, hB] at hstep; simp only [hlt, ↓reduceDIte] at hstep
                        cases hs : blk.body[pos₁] with
                        | call rs g as =>
                            rw [hs] at hstep; simp only [Option.bind_eq_bind] at hstep
                            have hevEq : evalArgs env₁ as = evalArgs env₂ as :=
                              slAgree_args hag fun a ha r hr => huses r (by simp [hs, Stmt.uses, argsUses]; exact ⟨a, ha, hr⟩)
                            cases hev : evalArgs env₁ as with
                            | none => rw [hev] at hstep; cases hstep
                            | some vals =>
                                rw [hev] at hstep hevEq; simp only [Option.bind_some] at hstep
                                cases hent : enter p g vals with
                                | none => rw [hent] at hstep; cases hstep
                                | some callee =>
                                    rw [hent] at hstep; simp only [Step.next.injEq] at hstep
                                    obtain ⟨rfl, rfl⟩ := hstep
                                    obtain ⟨hent2, hcalRel⟩ := sl_enter_rel hpfi hf hq hent
                                    have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                        .next { mem := mem₁, ctx := ctx₁, stack := callee :: { fn := fi, label := lbl₁, pos := pos₁ + 1, env := env₂, dsts := rs } :: rest₂ } true := by
                                      unfold step; simp [hqfi, hqBlkEq, hlt, hs, ← hevEq, hent2]
                                    refine .inl ⟨1, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                      ⟨rfl, rfl, .cons (.caller hcalRel)
                                        (.cons (.out rfl rfl rfl rfl hreg (fun hb => absurd hb hIsB) rfl hag) hrest)⟩, ?_⟩
                                    intro c hcMem hcFn
                                    simp only [List.mem_cons] at hcMem
                                    rcases hcMem with rfl | hcMem
                                    · exact ⟨blk, hB, Nat.zero_lt_succ _, g, as, by simp [hsk, hs]⟩
                                    · exact hwf c hcMem hcFn
                        | assign _ _ | limb _ _ _ | store _ _ _ =>
                            rw [hs] at hstep
                            cases hex : Stmt.exec env₁ mem₁ ctx₁ blk.body[pos₁] with
                            | none => rw [hs] at hex; simp [hex] at hstep
                            | some p' =>
                                rcases p' with ⟨ρ₁', mem'⟩
                                rw [hs] at hex; simp only [hex, Step.next.injEq] at hstep
                                obtain ⟨rfl, rfl⟩ := hstep
                                rw [← hs] at hex
                                obtain ⟨ρ₂', hex2, hag'⟩ := slAgree_stmt hag huses hex
                                have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                    .next { mem := mem', ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := pos₁ + 1, env := ρ₂', dsts := dsts₁ } :: rest₂ } false := by
                                  unfold step; simp [hqfi, hqBlkEq, hlt, hs]; rw [← hs, hex2]
                                exact .inl ⟨0, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                  ⟨rfl, rfl, .cons (.caller (.out rfl rfl rfl rfl hreg (fun hb => absurd hb hIsB) rfl hag')) hrest⟩, hwf⟩
                      · -- Terminator in region 0, `lbl₁ ≠ b`
                        have hTU : ∀ r ∈ blk.term.uses, ¬ slDeadOut x t2? r := fun r hr =>
                          hnotDead r (fun heq => hU.2.1 (heq ▸ hr)) fun t2 x2 ht2 heq =>
                            (slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.2.2.2.1 hB)).2.1 (heq ▸ hr)
                        have hTEU : ∀ r ∈ blk.term.edgeUses, ¬ slDeadOut x t2? r := fun r hr =>
                          hnotDead r (fun heq => hU.2.2.1 (heq ▸ hr)) fun t2 x2 ht2 heq =>
                            (slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.2.2.2.1 hB)).2.2.1 (heq ▸ hr)
                        refine .inl (sl_term_agree hpfi hf hq hB hqBlkEq rfl hlt hlt hag hTU hTEU hrest hwf ?_ hstep)
                        intro e heMem ρ₁ ρ₂ ρ₁' vals tgtBlk _ hag' hT hbp
                        obtain ⟨ρ₂', hbp2, hag2⟩ := slAgree_bindParams hag' hbp
                        have hed := (hf.hreg0 lbl₁ blk hB hreg).2 e heMem
                        have hregT : slRegion inSub1 t2?.isSome inSub2 e.target = 0 :=
                          hed.2.resolve_right fun h => hIsB h.1
                        exact ⟨ρ₂', _, hbp2, .refl _, rfl, rfl,
                          .cons (.caller (.out rfl rfl rfl rfl hregT (fun _ => Nat.zero_le pos) rfl hag2)) hrest⟩
            | in1 hfn1 hfn2 hlbl hdsts hreg hposEq hag =>
                cases fr₁ with | mk fn₁ lbl₁ pos₁ env₁ dsts₁ =>
                cases fr₂ with | mk fn₂ lbl₂ pos₂ env₂ dsts₂ =>
                dsimp only at hfn1 hfn2 hlbl hdsts hreg hposEq hag
                subst fn₁; subst fn₂; subst lbl₂; subst dsts₂; subst pos₂
                cases hB : F.blocks[lbl₁]? with
                | none => unfold step at hstep; simp only [hpfi, hB] at hstep; cases hstep
                | some blk =>
                    have hneB : lbl₁ ≠ b := fun heq => by subst heq; rw [reg_zero_of_b hf] at hreg; omega
                    have huLt : lbl₁ < F.blocks.size := (Array.getElem?_eq_some_iff.mp hB).1
                    have hqBlk := buildSL_block_get hf hB
                    let blkQ : Block := if lbl₁ = t1 then { blk with body := #[.assign x (.load w ext addr)] ++ blk.body } else blk
                    have hqBlkEq : (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).blocks[lbl₁]? = some blkQ := by
                      rw [hqBlk]; simp only [slTransformBlk, beq_iff_eq, hneB, ↓reduceIte]
                      by_cases hT1 : lbl₁ = t1
                      · simp [blkQ, hT1]
                      · simp only [blkQ, hT1, ↓reduceIte]
                        cases ht2 : t2? with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨t2, x2⟩
                            rw [ht2] at hreg
                            have hin2 := (slRegion_eq_one_inSub2 (by rw [ht2] at hf; exact hf) huLt hreg).2
                            simp [hin2]
                    have htermEq : blkQ.term = blk.term := by dsimp only [blkQ]; split <;> rfl
                    have hszQ : blkQ.body.size = if lbl₁ = t1 then blk.body.size + 1 else blk.body.size := by
                      dsimp only [blkQ]; split <;> simp [Nat.add_comm]
                    have hnotDead2 : ∀ r, (∀ t2 x2, t2? = some (t2, x2) → r ≠ x2) → ¬ slDeadIn1 t2? r :=
                      fun r h ⟨t2, ht2⟩ => h t2 r ht2 rfl
                    by_cases hlt : pos₁ < blk.body.size
                    · have hsk : blk.body[pos₁]? = some blk.body[pos₁] := Array.getElem?_eq_getElem hlt
                      have hltQ : (if lbl₁ = t1 then pos₁ + 1 else pos₁) < blkQ.body.size := by
                        rw [hszQ]; split <;> omega
                      have hgetQ : blkQ.body[if lbl₁ = t1 then pos₁ + 1 else pos₁] = blk.body[pos₁] := by
                        dsimp only [blkQ]; split <;> simp [Array.getElem_append_right]
                      have huses : ∀ u ∈ blk.body[pos₁].uses, ¬ slDeadIn1 t2? u := fun u hu =>
                        hnotDead2 u fun t2 x2 ht2 heq =>
                          ((slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.2.2.2.1 hB)).1 pos₁ _ hsk).1 (heq ▸ hu)
                      unfold step at hstep; simp only [hpfi, hB] at hstep; simp only [hlt, ↓reduceDIte] at hstep
                      cases hs : blk.body[pos₁] with
                      | call rs g as =>
                          rw [hs] at hstep; simp only [Option.bind_eq_bind] at hstep
                          have hevEq : evalArgs env₁ as = evalArgs env₂ as :=
                            slAgree_args hag fun a ha r hr => huses r (by simp [hs, Stmt.uses, argsUses]; exact ⟨a, ha, hr⟩)
                          cases hev : evalArgs env₁ as with
                          | none => rw [hev] at hstep; cases hstep
                          | some vals =>
                              rw [hev] at hstep hevEq; simp only [Option.bind_some] at hstep
                              cases hent : enter p g vals with
                              | none => rw [hent] at hstep; cases hstep
                              | some callee =>
                                  rw [hent] at hstep; simp only [Step.next.injEq] at hstep
                                  obtain ⟨rfl, rfl⟩ := hstep
                                  obtain ⟨hent2, hcalRel⟩ := sl_enter_rel hpfi hf hq hent
                                  have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := if lbl₁ = t1 then pos₁ + 1 else pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                      .next { mem := mem₁, ctx := ctx₁, stack := callee :: { fn := fi, label := lbl₁, pos := (if lbl₁ = t1 then pos₁ + 1 else pos₁) + 1, env := env₂, dsts := rs } :: rest₂ } true := by
                                    unfold step; simp [hqfi, hqBlkEq, hltQ, hgetQ, hs, ← hevEq, hent2]
                                  refine .inl ⟨1, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                    ⟨rfl, rfl, .cons (.caller hcalRel)
                                      (.cons (.in1 rfl rfl rfl rfl hreg (by by_cases h : lbl₁ = t1 <;> simp [h]) hag) hrest)⟩, ?_⟩
                                  intro c hcMem hcFn
                                  simp only [List.mem_cons] at hcMem
                                  rcases hcMem with rfl | hcMem
                                  · exact ⟨blk, hB, Nat.zero_lt_succ _, g, as, by simp [hsk, hs]⟩
                                  · exact hwf c hcMem hcFn
                      | assign _ _ | limb _ _ _ | store _ _ _ =>
                          rw [hs] at hstep
                          cases hex : Stmt.exec env₁ mem₁ ctx₁ blk.body[pos₁] with
                          | none => rw [hs] at hex; simp [hex] at hstep
                          | some p' =>
                              rcases p' with ⟨ρ₁', mem'⟩
                              rw [hs] at hex; simp only [hex, Step.next.injEq] at hstep
                              obtain ⟨rfl, rfl⟩ := hstep
                              rw [← hs] at hex
                              obtain ⟨ρ₂', hex2, hag'⟩ := slAgree_stmt hag huses hex
                              have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := if lbl₁ = t1 then pos₁ + 1 else pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                  .next { mem := mem', ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := (if lbl₁ = t1 then pos₁ + 1 else pos₁) + 1, env := ρ₂', dsts := dsts₁ } :: rest₂ } false := by
                                unfold step; simp [hqfi, hqBlkEq, hltQ, hgetQ, hs]; rw [← hs, hex2]
                              exact .inl ⟨0, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                ⟨rfl, rfl, .cons (.caller (.in1 rfl rfl rfl rfl hreg (by by_cases h : lbl₁ = t1 <;> simp [h]) hag')) hrest⟩, hwf⟩
                    · have hnltQ : ¬ (if lbl₁ = t1 then pos₁ + 1 else pos₁) < blkQ.body.size := by
                        rw [hszQ]; split <;> omega
                      have hTU : ∀ r ∈ blk.term.uses, ¬ slDeadIn1 t2? r := fun r hr =>
                        hnotDead2 r fun t2 x2 ht2 heq =>
                          (slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.2.2.2.1 hB)).2.1 (heq ▸ hr)
                      have hTEU : ∀ r ∈ blk.term.edgeUses, ¬ slDeadIn1 t2? r := fun r hr =>
                        hnotDead2 r fun t2 x2 ht2 heq =>
                          (slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.2.2.2.1 hB)).2.2.1 (heq ▸ hr)
                      refine .inl (sl_term_agree hpfi hf hq hB hqBlkEq htermEq hlt hnltQ hag hTU hTEU hrest hwf ?_ hstep)
                      intro e heMem ρ₁ ρ₂ ρ₁' vals tgtBlk _ hag' hT hbp
                      obtain ⟨ρ₂', hbp2, hag2⟩ := slAgree_bindParams hag' hbp
                      have hed := hf.hreg1 lbl₁ blk hB hreg e heMem
                      rcases slRegion_cases inSub1 t2?.isSome inSub2 e.target with h0 | h1 | h2
                      · exact ⟨ρ₂', _, hbp2, .refl _, rfl, rfl,
                          .cons (.caller (.out rfl rfl rfl rfl h0 (fun _ => Nat.zero_le pos) rfl
                            (slAgree_mono hag2 fun r hr => .inr hr))) hrest⟩
                      · exact ⟨ρ₂', _, hbp2, .refl _, rfl, rfl,
                          .cons (.caller (.in1 rfl rfl rfl rfl h1 (by simp [hed.2.2]) hag2)) hrest⟩
                      · exact absurd h2 hed.2.1
            | in2 ht2 hfn1 hfn2 hlbl hdsts hreg hposEq hren =>
                rename_i t2 x2
                cases fr₁ with | mk fn₁ lbl₁ pos₁ env₁ dsts₁ =>
                cases fr₂ with | mk fn₂ lbl₂ pos₂ env₂ dsts₂ =>
                dsimp only at hfn1 hfn2 hlbl hdsts hreg hposEq hren
                subst fn₁; subst fn₂; subst lbl₂; subst dsts₂; subst pos₂
                cases hB : F.blocks[lbl₁]? with
                | none => unfold step at hstep; simp only [hpfi, hB] at hstep; cases hstep
                | some blk =>
                    have hneB : lbl₁ ≠ b := fun heq => by subst heq; rw [reg_zero_of_b hf] at hreg; omega
                    have hneT1 : lbl₁ ≠ t1 := fun heq => by subst heq; rw [reg_one_of_t1 hf] at hreg; omega
                    have hin2 : inSub2.getD lbl₁ false = true :=
                      (slRegion_eq_two_inSub2 (by rw [ht2] at hreg; exact hreg)).2
                    have hqBlk := buildSL_block_get hf hB
                    let renBlk := slRenBlock x x2 blk
                    let blkQ : Block := if lbl₁ = t2 then { renBlk with body := #[.assign x2 (.load w ext addr)] ++ renBlk.body } else renBlk
                    have hqBlkEq : (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).blocks[lbl₁]? = some blkQ := by
                      rw [hqBlk]; simp only [slTransformBlk, ht2, beq_iff_eq, hneB, hneT1, hin2, ↓reduceIte]
                      by_cases hT2 : lbl₁ = t2 <;> simp [blkQ, renBlk, hT2]
                    have htermEq : blkQ.term = slRenTerm x x2 blk.term := by dsimp only [blkQ, renBlk]; split <;> rfl
                    have hszQ : blkQ.body.size = if lbl₁ = t2 then blk.body.size + 1 else blk.body.size := by
                      dsimp only [blkQ, renBlk, slRenBlock]; split <;> simp [Nat.add_comm]
                    have hnoX2 := slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.2.2.2.1 hB)
                    have hnoXD := slBlkDefs_false (hf.hreg2 lbl₁ blk hB hreg).1
                    by_cases hlt : pos₁ < blk.body.size
                    · have hsk : blk.body[pos₁]? = some blk.body[pos₁] := Array.getElem?_eq_getElem hlt
                      have hltQ : (if lbl₁ = t2 then pos₁ + 1 else pos₁) < blkQ.body.size := by
                        rw [hszQ]; split <;> omega
                      have hgetQ : blkQ.body[if lbl₁ = t2 then pos₁ + 1 else pos₁] = slRenStmt x x2 blk.body[pos₁] := by
                        dsimp only [blkQ, renBlk, slRenBlock]
                        split <;> simp [Array.getElem_append_right]
                      have hnoX2S := hnoX2.1 pos₁ _ hsk
                      have hnoXDS := hnoXD.2.1 pos₁ _ hsk
                      unfold step at hstep; simp only [hpfi, hB] at hstep; simp only [hlt, ↓reduceDIte] at hstep
                      cases hs : blk.body[pos₁] with
                      | call rs g as =>
                          rw [hs] at hstep; simp only [Option.bind_eq_bind] at hstep
                          have hevEq : evalArgs env₁ as = evalArgs env₂ (as.map (slRenArg x x2)) :=
                            slRen_args hren fun a ha hr => hnoX2S.1 (by simp [hs, Stmt.uses, argsUses]; exact ⟨a, ha, hr⟩)
                          cases hev : evalArgs env₁ as with
                          | none => rw [hev] at hstep; cases hstep
                          | some vals =>
                              rw [hev] at hstep hevEq; simp only [Option.bind_some] at hstep
                              cases hent : enter p g vals with
                              | none => rw [hent] at hstep; cases hstep
                              | some callee =>
                                  rw [hent] at hstep; simp only [Step.next.injEq] at hstep
                                  obtain ⟨rfl, rfl⟩ := hstep
                                  obtain ⟨hent2, hcalRel⟩ := sl_enter_rel hpfi hf hq hent
                                  have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := if lbl₁ = t2 then pos₁ + 1 else pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                      .next { mem := mem₁, ctx := ctx₁, stack := callee :: { fn := fi, label := lbl₁, pos := (if lbl₁ = t2 then pos₁ + 1 else pos₁) + 1, env := env₂, dsts := rs } :: rest₂ } true := by
                                    unfold step; simp [hqfi, hqBlkEq, hltQ, hgetQ, hs, slRenStmt, ← hevEq, hent2]
                                  refine .inl ⟨1, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                    ⟨rfl, rfl, .cons (.caller hcalRel)
                                      (.cons (.in2 ht2 rfl rfl rfl rfl hreg (by by_cases h : lbl₁ = t2 <;> simp [h]) hren) hrest)⟩, ?_⟩
                                  intro c hcMem hcFn
                                  simp only [List.mem_cons] at hcMem
                                  rcases hcMem with rfl | hcMem
                                  · exact ⟨blk, hB, Nat.zero_lt_succ _, g, as, by simp [hsk, hs]⟩
                                  · exact hwf c hcMem hcFn
                      | assign _ _ | limb _ _ _ | store _ _ _ =>
                          rw [hs] at hstep
                          cases hex : Stmt.exec env₁ mem₁ ctx₁ blk.body[pos₁] with
                          | none => rw [hs] at hex; simp [hex] at hstep
                          | some p' =>
                              rcases p' with ⟨ρ₁', mem'⟩
                              rw [hs] at hex; simp only [hex, Step.next.injEq] at hstep
                              obtain ⟨rfl, rfl⟩ := hstep
                              rw [← hs] at hex
                              obtain ⟨ρ₂', hex2, hren'⟩ := slRen_stmt hren hnoX2S.1 hnoXDS hnoX2S.2 hex
                              have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := if lbl₁ = t2 then pos₁ + 1 else pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                  .next { mem := mem', ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := (if lbl₁ = t2 then pos₁ + 1 else pos₁) + 1, env := ρ₂', dsts := dsts₁ } :: rest₂ } false := by
                                unfold step; simp only [hqfi, hqBlkEq, hltQ, ↓reduceDIte, hgetQ, hs, slRenStmt]
                                rw [hs] at hex2; simp only [slRenStmt] at hex2; rw [hex2]
                              exact .inl ⟨0, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                ⟨rfl, rfl, .cons (.caller (.in2 ht2 rfl rfl rfl rfl hreg (by by_cases h : lbl₁ = t2 <;> simp [h]) hren')) hrest⟩, hwf⟩
                    · -- Terminator in region 2 (`slRenTerm`)
                      have hnltQ : ¬ (if lbl₁ = t2 then pos₁ + 1 else pos₁) < blkQ.body.size := by
                        rw [hszQ]; split <;> omega
                      have hJump2 : ∀ (e : Edge) (he : e ∈ blk.term.edges) (ρ₁ ρ₂ ρ₁' : Env) (vals : List Word) (tb : Block),
                          SLRen x x2 ρ₁ ρ₂ → F.blocks[e.target]? = some tb → bindParams ρ₁ tb.params vals = some ρ₁' →
                          ∃ ρ₂', bindParams ρ₂ tb.params vals = some ρ₂' ∧
                            SLCallerRel fi F b pos x t1 inSub1 t2? inSub2
                              { fn := fi, label := e.target, pos := 0, env := ρ₁', dsts := dsts₁ }
                              { fn := fi, label := e.target, pos := 0, env := ρ₂', dsts := dsts₁ } := by
                        intro e he ρ₁ ρ₂ ρ₁' vals tb hren' hT hbp
                        have hed := (hf.hreg2 lbl₁ blk hB hreg).2 e he
                        rcases slRegion_cases inSub1 t2?.isSome inSub2 e.target with h0 | h1 | h2
                        · have hag : SLAgree (slDeadOut x t2?) ρ₁ ρ₂ := fun r hr =>
                            slRen_to_agree hren' r fun hor => by
                              rcases hor with rfl | rfl
                              · exact hr (.inl rfl)
                              · exact hr (.inr ⟨t2, ht2⟩)
                          obtain ⟨ρ₂', hbp2, hag2⟩ := slAgree_bindParams hag hbp
                          exact ⟨ρ₂', hbp2, .out rfl rfl rfl rfl h0 (fun _ => Nat.zero_le pos) rfl hag2⟩
                        · exact absurd h1 hed.2.1
                        · have hnx : x ∉ tb.params := (slBlkDefs_false (hf.hreg2 e.target tb hT h2).1).1
                          have hnx2 : x2 ∉ tb.params :=
                            (slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.2.2.2.1 hT)).2.2.2.2
                          obtain ⟨ρ₂', hbp2, hren2⟩ := slRen_bindParams hren' hnx hnx2 hbp
                          have hneT2 : e.target ≠ t2 := fun heq => hed.2.2 (by simp [ht2, heq])
                          exact ⟨ρ₂', hbp2, .in2 ht2 rfl rfl rfl rfl h2 (by simp [hneT2]) hren2⟩
                      unfold step at hstep; simp only [hpfi, hB] at hstep; simp only [hlt, ↓reduceDIte] at hstep
                      cases ht : blk.term with
                      | jump e =>
                          simp only [ht, takeEdge] at hstep
                          have heMem : e ∈ blk.term.edges := by simp [ht, Term.edges]
                          cases hT : F.blocks[e.target]? with
                          | none => simp [hT] at hstep
                          | some tb =>
                              simp only [hT] at hstep
                              have hevEq : evalArgs env₁ e.args = evalArgs env₂ (e.args.map (slRenArg x x2)) :=
                                slRen_args hren fun a ha hr => hnoX2.2.2.1 (edge_uses_of_mem_edges heMem ha hr)
                              cases hev : evalArgs env₁ e.args with
                              | none => simp only [hev] at hstep; cases hstep
                              | some vs =>
                                  rw [hev] at hevEq; simp only [hev] at hstep
                                  cases hbp : bindParams env₁ tb.params vs with
                                  | none => simp only [hbp] at hstep; cases hstep
                                  | some ρ₁' =>
                                      simp only [hbp, Step.next.injEq] at hstep
                                      obtain ⟨rfl, rfl⟩ := hstep
                                      obtain ⟨ρ₂', hbp2, hcal⟩ := hJump2 e heMem env₁ env₂ ρ₁' vs tb hren hT hbp
                                      obtain ⟨tbQ, hqT, htbP⟩ := buildSL_block_params hf hT
                                      have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := if lbl₁ = t2 then pos₁ + 1 else pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                          .next { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := e.target, pos := 0, env := ρ₂', dsts := dsts₁ } :: rest₂ } (decide (e.target ≤ lbl₁)) := by
                                        unfold step takeEdge; simp [hqfi, hqBlkEq, hnltQ, htermEq, ht, slRenTerm, slRenEdge, hqT, htbP, ← hevEq, hbp2]
                                      exact .inl ⟨_, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                        ⟨rfl, rfl, .cons (.caller hcal) hrest⟩, hwf⟩
                      | br c w' a b' t f =>
                          simp only [ht] at hstep
                          have haEq : a.eval env₁ = (slRenArg x x2 a).eval env₂ :=
                            slRen_arg hren fun hr => hnoX2.2.1 (by simp [ht, Term.uses, hr])
                          have hbEq : b'.eval env₁ = (slRenArg x x2 b').eval env₂ :=
                            slRen_arg hren fun hr => hnoX2.2.1 (by simp [ht, Term.uses, hr])
                          cases ha : a.eval env₁ with
                          | none => simp only [ha] at hstep; cases hstep
                          | some va =>
                              rw [ha] at haEq; simp only [ha] at hstep
                              cases hb' : b'.eval env₁ with
                              | none => simp only [hb'] at hstep; cases hstep
                              | some vb =>
                                  rw [hb'] at hbEq; simp only [hb'] at hstep
                                  generalize hEd : (if c.holds w' va vb then t else f) = e at hstep
                                  simp only [takeEdge] at hstep
                                  have hEdQ : (if c.holds w' va vb then slRenEdge x x2 t else slRenEdge x x2 f) = slRenEdge x x2 e := by
                                    rw [← hEd]; split <;> rfl
                                  have heMem : e ∈ blk.term.edges := by rw [← hEd]; split <;> simp [ht, Term.edges]
                                  cases hT : F.blocks[e.target]? with
                                  | none => simp [hT] at hstep
                                  | some tb =>
                                      simp only [hT] at hstep
                                      have hevEq : evalArgs env₁ e.args = evalArgs env₂ (e.args.map (slRenArg x x2)) :=
                                        slRen_args hren fun a ha hr => hnoX2.2.2.1 (edge_uses_of_mem_edges heMem ha hr)
                                      cases hev : evalArgs env₁ e.args with
                                      | none => simp only [hev] at hstep; cases hstep
                                      | some vs =>
                                          rw [hev] at hevEq; simp only [hev] at hstep
                                          cases hbp : bindParams env₁ tb.params vs with
                                          | none => simp only [hbp] at hstep; cases hstep
                                          | some ρ₁' =>
                                              simp only [hbp, Step.next.injEq] at hstep
                                              obtain ⟨rfl, rfl⟩ := hstep
                                              obtain ⟨ρ₂', hbp2, hcal⟩ := hJump2 e heMem env₁ env₂ ρ₁' vs tb hren hT hbp
                                              obtain ⟨tbQ, hqT, htbP⟩ := buildSL_block_params hf hT
                                              have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := if lbl₁ = t2 then pos₁ + 1 else pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                                  .next { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := e.target, pos := 0, env := ρ₂', dsts := dsts₁ } :: rest₂ } (decide (e.target ≤ lbl₁)) := by
                                                unfold step takeEdge; simp only [hqfi, hqBlkEq, hnltQ, ↓reduceDIte, htermEq, ht, slRenTerm, ← haEq, ← hbEq]; rw [hEdQ]; simp [slRenEdge, hqT, htbP, ← hevEq, hbp2]; rfl
                                              exact .inl ⟨_, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                                ⟨rfl, rfl, .cons (.caller hcal) hrest⟩, hwf⟩
                      | brOvf o d a b' ok ovf =>
                          simp only [ht] at hstep
                          have haEq : a.eval env₁ = (slRenArg x x2 a).eval env₂ :=
                            slRen_arg hren fun hr => hnoX2.2.1 (by simp [ht, Term.uses, hr])
                          have hbEq : b'.eval env₁ = (slRenArg x x2 b').eval env₂ :=
                            slRen_arg hren fun hr => hnoX2.2.1 (by simp [ht, Term.uses, hr])
                          have hdx : d ≠ x := fun heq => hnoXD.2.2 (by simp [ht, Term.defs, heq])
                          have hdx2 : d ≠ x2 := fun heq => hnoX2.2.2.2.1 (by simp [ht, Term.defs, heq])
                          cases ha : a.eval env₁ with
                          | none => simp only [ha] at hstep; cases hstep
                          | some va =>
                              rw [ha] at haEq; simp only [ha] at hstep
                              cases hb' : b'.eval env₁ with
                              | none => simp only [hb'] at hstep; cases hstep
                              | some vb =>
                                  rw [hb'] at hbEq; simp only [hb'] at hstep
                                  generalize hEd : (if (o.eval va vb).2 then ovf else ok) = e at hstep
                                  simp only [takeEdge] at hstep
                                  have hEdQ : (if (o.eval va vb).2 then slRenEdge x x2 ovf else slRenEdge x x2 ok) = slRenEdge x x2 e := by
                                    rw [← hEd]; split <;> rfl
                                  have heMem : e ∈ blk.term.edges := by rw [← hEd]; split <;> simp [ht, Term.edges]
                                  have hren' := slRen_insert hren hdx hdx2 (o.eval va vb).1
                                  cases hT : F.blocks[e.target]? with
                                  | none => simp [hT] at hstep
                                  | some tb =>
                                      simp only [hT] at hstep
                                      have hevEq : evalArgs (env₁.insert d (o.eval va vb).1) e.args =
                                          evalArgs (env₂.insert d (o.eval va vb).1) (e.args.map (slRenArg x x2)) :=
                                        slRen_args hren' fun a ha hr => hnoX2.2.2.1 (edge_uses_of_mem_edges heMem ha hr)
                                      cases hev : evalArgs (env₁.insert d (o.eval va vb).1) e.args with
                                      | none => simp only [hev] at hstep; cases hstep
                                      | some vs =>
                                          rw [hev] at hevEq; simp only [hev] at hstep
                                          cases hbp : bindParams (env₁.insert d (o.eval va vb).1) tb.params vs with
                                          | none => simp only [hbp] at hstep; cases hstep
                                          | some ρ₁' =>
                                              simp only [hbp, Step.next.injEq] at hstep
                                              obtain ⟨rfl, rfl⟩ := hstep
                                              obtain ⟨ρ₂', hbp2, hcal⟩ := hJump2 e heMem _ _ ρ₁' vs tb hren' hT hbp
                                              obtain ⟨tbQ, hqT, htbP⟩ := buildSL_block_params hf hT
                                              have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := if lbl₁ = t2 then pos₁ + 1 else pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                                  .next { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := e.target, pos := 0, env := ρ₂', dsts := dsts₁ } :: rest₂ } (decide (e.target ≤ lbl₁)) := by
                                                unfold step takeEdge; simp only [hqfi, hqBlkEq, hnltQ, ↓reduceDIte, htermEq, ht, slRenTerm, ← haEq, ← hbEq]; rw [hEdQ]; simp [slRenEdge, hqT, htbP, ← hevEq, hbp2]; rfl
                                              exact .inl ⟨_, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                                ⟨rfl, rfl, .cons (.caller hcal) hrest⟩, hwf⟩
                      | ret as =>
                          simp only [ht] at hstep
                          have hevEq : evalArgs env₁ as = evalArgs env₂ (as.map (slRenArg x x2)) :=
                            slRen_args hren fun a ha hr => hnoX2.2.1 (by simp [ht, Term.uses, argsUses]; exact ⟨a, ha, hr⟩)
                          cases hev : evalArgs env₁ as with
                          | none => simp only [hev] at hstep; cases hstep
                          | some vals =>
                              rw [hev] at hevEq; simp only [hev] at hstep
                              cases hrest with
                              | nil => simp at hstep
                              | @cons c₁ c₂ cs₁ cs₂ hc hcs =>
                                  dsimp only at hstep
                                  cases hbp : bindParams c₁.env c₁.dsts vals with
                                  | none => simp only [hbp] at hstep; cases hstep
                                  | some ρ₁' =>
                                      simp only [hbp, Step.next.injEq] at hstep
                                      obtain ⟨rfl, rfl⟩ := hstep
                                      have hwfC := hwf c₁ (by simp)
                                      have hcnoX2 : c₁.fn = fi → ∀ t2' x2', t2? = some (t2', x2') → x2' ∉ c₁.dsts := by
                                        intro hfn t2' x2' ht2'
                                        obtain ⟨blkC, hblkC, hposC, fnC, asC, hcallC⟩ := hwfC hfn
                                        exact (sl_caller_dsts_no_x2 hf hblkC ⟨hposC, fnC, asC, hcallC⟩).1 t2' x2' ht2'
                                      have hcnoX : c₁.fn = fi → slRegion inSub1 t2?.isSome inSub2 c₁.label = 2 → x ∉ c₁.dsts := by
                                        intro hfn hreg2
                                        obtain ⟨blkC, hblkC, hposC, fnC, asC, hcallC⟩ := hwfC hfn
                                        exact (sl_caller_dsts_no_x2 hf hblkC ⟨hposC, fnC, asC, hcallC⟩).2 hreg2
                                      obtain ⟨ρ₂', hbp2, htop'⟩ := sl_ret_caller hf hc hcnoX2 hcnoX hbp
                                      have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := if lbl₁ = t2 then pos₁ + 1 else pos₁, env := env₂, dsts := dsts₁ } :: c₂ :: cs₂ } =
                                          .next { mem := mem₁, ctx := ctx₁, stack := { c₂ with env := ρ₂', dsts := [] } :: cs₂ } false := by
                                        unfold step; simp [hqfi, hqBlkEq, hnltQ, htermEq, ht, slRenTerm, ← hevEq, hbp2]
                                      exact .inl ⟨0, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                        ⟨rfl, rfl, .cons htop' hcs⟩, fun c hcMem => hwf c (by simp [hcMem])⟩
                      | tail g as =>
                          rw [ht] at hstep; simp only [Option.bind_eq_bind] at hstep
                          have hevEq : evalArgs env₁ as = evalArgs env₂ (as.map (slRenArg x x2)) :=
                            slRen_args hren fun a ha hr => hnoX2.2.1 (by simp [ht, Term.uses, argsUses]; exact ⟨a, ha, hr⟩)
                          cases hev : evalArgs env₁ as with
                          | none => rw [hev] at hstep; cases hstep
                          | some vals =>
                              rw [hev] at hstep hevEq; simp only [Option.bind_some] at hstep
                              cases hent : enter p g vals with
                              | none => rw [hent] at hstep; cases hstep
                              | some callee =>
                                  rw [hent] at hstep; simp only [Step.next.injEq] at hstep
                                  obtain ⟨rfl, rfl⟩ := hstep
                                  obtain ⟨hent2, hcalRel⟩ := sl_enter_rel hpfi hf hq hent
                                  have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := if lbl₁ = t2 then pos₁ + 1 else pos₁, env := env₂, dsts := dsts₁ } :: rest₂ } =
                                      .next { mem := mem₁, ctx := ctx₁, stack := callee :: rest₂ } true := by
                                    unfold step; simp [hqfi, hqBlkEq, hnltQ, htermEq, ht, slRenTerm, ← hevEq, hent2]
                                  exact .inl ⟨1, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                                    ⟨rfl, rfl, .cons (.caller hcalRel) hrest⟩, hwf⟩
                      | fail _ | trap => rw [ht] at hstep; cases hstep
        | postB hfn1 hfn2 hlbl1 hlbl2 hdsts hposGt hposEq hag hlr =>
            cases fr₁ with | mk fn₁ lbl₁ pos₁ env₁ dsts₁ =>
            cases fr₂ with | mk fn₂ lbl₂ pos₂ env₂ dsts₂ =>
            dsimp only at hfn1 hfn2 hlbl1 hlbl2 hdsts hposGt hposEq hag hlr
            subst fn₁; subst fn₂; subst lbl₁; subst lbl₂; subst dsts₂; subst pos₂
            have hqBlk := buildSL_block_get hf hf.hblkB
            simp only [slTransformBlk, beq_self_eq_true, ↓reduceIte] at hqBlk
            have hszQ : (hf.blkB.body.toList.eraseIdx pos).toArray.size = hf.blkB.body.size - 1 := by
              have hlen : (hf.blkB.body.toList.eraseIdx pos).length = hf.blkB.body.size - 1 :=
                List.length_eraseIdx_of_lt hf.hposLt
              simp [hlen]
            by_cases hlt : pos₁ < hf.blkB.body.size
            · have hsk : hf.blkB.body[pos₁]? = some hf.blkB.body[pos₁] := Array.getElem?_eq_getElem hlt
              have hpost := hf.hpostOk pos₁ hposGt hlt _ hsk
              have hltQ : pos₁ - 1 < (hf.blkB.body.toList.eraseIdx pos).toArray.size := by omega
              have hgetQ : (hf.blkB.body.toList.eraseIdx pos).toArray[pos₁ - 1] = hf.blkB.body[pos₁] := by
                have hge : pos ≤ pos₁ - 1 := by omega
                have hidx : pos₁ - 1 + 1 = pos₁ := by omega
                have h := List.getElem_eraseIdx_of_ge (l := hf.blkB.body.toList) (i := pos) (j := pos₁ - 1)
                  (by simpa using hltQ) hge
                simpa [hidx] using h
              have huses : ∀ u ∈ hf.blkB.body[pos₁].uses, ¬ slDeadOut x t2? u := by
                intro u hu hd
                rcases hd with rfl | ⟨t2, ht2⟩
                · exact hpost.2.1 hu
                · exact ((slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 u ht2).2.2.2.2.2.2.2.2.1 hf.hblkB)).1 pos₁ _ hsk).1 hu
              unfold step at hstep; simp only [hpfi, hf.hblkB] at hstep; simp only [hlt, ↓reduceDIte] at hstep
              cases hs : hf.blkB.body[pos₁] with
              | call _ _ _ => rw [hs] at hpost; simp [slStmtTouchesMem] at hpost
              | store _ _ _ => rw [hs] at hpost; simp [slStmtTouchesMem] at hpost
              | assign _ _ | limb _ _ _ =>
                  rw [hs] at hstep
                  cases hex : Stmt.exec env₁ mem₁ ctx₁ hf.blkB.body[pos₁] with
                  | none => rw [hs] at hex; simp [hex] at hstep
                  | some p' =>
                      rcases p' with ⟨ρ₁', mem'⟩
                      rw [hs] at hex; simp only [hex, Step.next.injEq] at hstep
                      obtain ⟨rfl, rfl⟩ := hstep
                      rw [← hs] at hex
                      obtain ⟨hmemEq, hlr'⟩ := loadReady_preserve_stmt hlr hpost.1 hpost.2.2.1 hpost.2.2.2 hex
                      subst mem'
                      obtain ⟨ρ₂', hex2, hag'⟩ := slAgree_stmt hag huses hex
                      have hst2 : step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := b, pos := pos₁ - 1, env := env₂, dsts := dsts₁ } :: rest₂ } =
                          .next { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := b, pos := pos₁ - 1 + 1, env := ρ₂', dsts := dsts₁ } :: rest₂ } false := by
                        unfold step; simp only [hqfi, hqBlk, hltQ, ↓reduceDIte, hgetQ, hs]; rw [← hs, hex2]
                      exact .inl ⟨0, _, Sem.Star.single (semStep_next.2 hst2), Nat.le_refl _,
                        ⟨rfl, rfl, .cons (.postB rfl rfl rfl rfl rfl (by dsimp only; omega) (by dsimp only; omega) hag' hlr') hrest⟩, hwf⟩
            · -- Terminator of `b` (post-load!): jump to `0`, `t1`, or `t2`!
              have hnltQ : ¬ pos₁ - 1 < (hf.blkB.body.toList.eraseIdx pos).toArray.size := by omega
              have hTU : ∀ r ∈ hf.blkB.term.uses, ¬ slDeadOut x t2? r := by
                intro r hr hd
                rcases hd with rfl | ⟨t2, ht2⟩
                · exact hf.htermNoX.1 hr
                · exact (slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 r ht2).2.2.2.2.2.2.2.2.1 hf.hblkB)).2.1 hr
              have hTEU : ∀ r ∈ hf.blkB.term.edgeUses, ¬ slDeadOut x t2? r := by
                intro r hr hd
                rcases hd with rfl | ⟨t2, ht2⟩
                · exact hf.htermNoX.2.1 hr
                · exact (slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 r ht2).2.2.2.2.2.2.2.2.1 hf.hblkB)).2.2.1 hr
              refine .inl (sl_term_agree hpfi hf hq hf.hblkB hqBlk rfl hlt hnltQ hag hTU hTEU hrest hwf ?_ hstep)
              intro e heMem ρ₁ ρ₂ ρ₁' vals tgtBlk hEnv hag' hT hbp
              have hlr' : LoadReady mem₁ ctx₁ ρ₁ x w ext addr := by
                rcases hEnv with ⟨rfl, rfl⟩ | ⟨d, vd, hdefs, rfl, rfl⟩
                · exact hlr
                · have hdx : x ≠ d := fun heq => hf.htermNoX.2.2.1 (by simp [hdefs, heq])
                  have hda : d ∉ addr.uses := hf.htermNoX.2.2.2 d (by simp [hdefs])
                  exact loadReady_preserve_insert hlr hdx hda
              exact sl_jump_from_postB hpfi hf hq hrest heMem hag' hlr' hT hbp
  · -- `final` (non-stuck final states: `.done`, `.fail`, `.trap`)
    intro s₁ s₂ r ⟨⟨hmem, hctx, hstk⟩, _⟩ hfin hns
    cases s₁ with | mk mem₁ ctx₁ stk₁ =>
    cases s₂ with | mk mem₂ ctx₂ stk₂ =>
    dsimp only at hmem hctx; subst mem₂; subst ctx₂
    cases hstk with
    | nil =>
        have : semStep p { mem := mem₁, ctx := ctx₁, stack := [] } = .stuck := by
          simp [semStep, step, Step.toSem]
        rw [this] at hfin; cases hfin; exact absurd rfl hns
    | @cons fr₁ fr₂ rest₁ rest₂ htop hrest =>
        have hFinalOfStep :
            (∀ vs m, step p { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } = .done vs m →
              step q { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } = .done vs m) →
            (∀ fl, step p { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } = .fail fl →
              step q { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } = .fail fl) →
            (step p { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } = .trap →
              step q { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } = .trap) →
            (∃ c s₂' r₂, Sem.Star (semStep q) { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } c s₂' ∧
              Sem.Final (semStep q s₂') r₂ ∧ Sem.Result.Refines Eq r r₂) ∨
            Sem.Fails (semStep q) { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } := by
          intro hD hF hT
          refine .inl ⟨0, _, r, Sem.Star.refl _, ?_, Sem.Result.Refines.refl (fun _ => rfl)⟩
          cases hst : step p { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } with
          | next _ _ => rw [semStep_next.2 hst] at hfin; cases hfin
          | stuck =>
              have : semStep p { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } = .stuck := by
                simp [semStep, Step.toSem, hst]
              rw [this] at hfin; cases hfin; exact absurd rfl hns
          | done vs m => rw [semStep_done.2 hst] at hfin; cases hfin; rw [semStep_done.2 (hD vs m hst)]; exact .done
          | fail fl => rw [semStep_fail.2 hst] at hfin; cases hfin; rw [semStep_fail.2 (hF fl hst)]; exact .fail
          | trap => rw [semStep_trap.2 hst] at hfin; cases hfin; rw [semStep_trap.2 (hT hst)]; exact .trap
        -- Helper: matching `done`/`fail`/`trap` when `p` and `q` have identical terminators
        have finAgree : ∀ {dead : VReg → Prop} {u : Label} {blk blkQ : Block} {pos₁ pos₂ : Nat}
            {env₁ env₂ : Env} {dsts : List VReg},
            F.blocks[u]? = some blk →
            (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).blocks[u]? = some blkQ →
            blkQ.term = blk.term →
            (pos₁ < blk.body.size ↔ pos₂ < blkQ.body.size) →
            SLAgree dead env₁ env₂ →
            (∀ v ∈ blk.term.uses, ¬ dead v) →
            (∀ vs m, step p { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := u, pos := pos₁, env := env₁, dsts } :: rest₁ } = .done vs m →
              step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := u, pos := pos₂, env := env₂, dsts } :: rest₂ } = .done vs m) ∧
            (∀ fl, step p { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := u, pos := pos₁, env := env₁, dsts } :: rest₁ } = .fail fl →
              step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := u, pos := pos₂, env := env₂, dsts } :: rest₂ } = .fail fl) ∧
            (step p { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := u, pos := pos₁, env := env₁, dsts } :: rest₁ } = .trap →
              step q { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := u, pos := pos₂, env := env₂, dsts } :: rest₂ } = .trap) := by
          intro dead u blk blkQ pos₁ pos₂ env₁ env₂ dsts hB hqB htermEq hszIff hag hTU
          refine ⟨fun vs m hs => ?_, fun fl hs => ?_, fun hs => ?_⟩
          · obtain ⟨G, B, as, hpg, hblk, hnlt, ht, hev, hrestNil, rfl⟩ := sl_done_inv hs
            have hGF : G = F := Option.some.inj (hpg.symm.trans hpfi); subst hGF
            have hBE : B = blk := Option.some.inj (hblk.symm.trans hB); subst hBE
            subst hrestNil; cases hrest
            have hnltQ : ¬ pos₂ < blkQ.body.size := fun h => hnlt (hszIff.mpr h)
            have hevEq : evalArgs env₁ as = evalArgs env₂ as :=
              slAgree_args hag fun a ha v hv => hTU v (by simp [ht, Term.uses, argsUses]; exact ⟨a, ha, hv⟩)
            unfold step; simp [hqfi, hqB, hnltQ, htermEq, ht, ← hevEq, hev]
          · obtain ⟨G, B, hpg, hblk, hnlt, ht⟩ := sl_fail_inv hs
            have hGF : G = F := Option.some.inj (hpg.symm.trans hpfi); subst hGF
            have hBE : B = blk := Option.some.inj (hblk.symm.trans hB); subst hBE
            have hnltQ : ¬ pos₂ < blkQ.body.size := fun h => hnlt (hszIff.mpr h)
            unfold step; simp [hqfi, hqB, hnltQ, htermEq, ht]
          · obtain ⟨G, B, hpg, hblk, hnlt, ht⟩ := sl_trap_inv hs
            have hGF : G = F := Option.some.inj (hpg.symm.trans hpfi); subst hGF
            have hBE : B = blk := Option.some.inj (hblk.symm.trans hB); subst hBE
            have hnltQ : ¬ pos₂ < blkQ.body.size := fun h => hnlt (hszIff.mpr h)
            unfold step; simp [hqfi, hqB, hnltQ, htermEq, ht]
        cases htop with
        | caller hc =>
            cases hc with
            | other hne =>
                have hqfn : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by subst hq; simp [Ne.symm hne]
                apply hFinalOfStep
                · intro vs m hs
                  obtain ⟨G, B, as, hpg, hblk, hnlt, ht, hev, hrestNil, rfl⟩ := sl_done_inv hs
                  subst hrestNil; cases hrest
                  unfold step; simp [hqfn, hpg, hblk, hnlt, ht, hev]
                · intro fl hs
                  obtain ⟨G, B, hpg, hblk, hnlt, ht⟩ := sl_fail_inv hs
                  unfold step; simp [hqfn, hpg, hblk, hnlt, ht]
                · intro hs
                  obtain ⟨G, B, hpg, hblk, hnlt, ht⟩ := sl_trap_inv hs
                  unfold step; simp [hqfn, hpg, hblk, hnlt, ht]
            | out hfn1 hfn2 hlbl hdsts hreg hposLe hposEq hag =>
                cases fr₁ with | mk fn₁ lbl₁ pos₁ env₁ dsts₁ =>
                cases fr₂ with | mk fn₂ lbl₂ pos₂ env₂ dsts₂ =>
                dsimp only at hfn1 hfn2 hlbl hdsts hreg hposLe hposEq hag
                subst fn₁; subst fn₂; subst lbl₂; subst dsts₂; subst pos₂
                cases hB : F.blocks[lbl₁]? with
                | none =>
                    have : semStep p { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := pos₁, env := env₁, dsts := dsts₁ } :: rest₁ } = .stuck := by
                      simp [semStep, step, Step.toSem, hpfi, hB]
                    rw [this] at hfin; cases hfin; exact absurd rfl hns
                | some blk =>
                    by_cases hIsB : lbl₁ = b
                    · subst lbl₁
                      have hblkEq : blk = hf.blkB := by rw [hf.hblkB] at hB; cases hB; rfl
                      subst hblkEq
                      have hlt : pos₁ < hf.blkB.body.size := Nat.lt_of_le_of_lt (hposLe rfl) hf.hposLt
                      apply hFinalOfStep
                      · intro vs m hs
                        obtain ⟨G, B, _, hpg, hblk, hnlt, _, _, _, _⟩ := sl_done_inv hs
                        have hGF : G = F := Option.some.inj (hpg.symm.trans hpfi); subst hGF
                        have hBE : B = hf.blkB := Option.some.inj (hblk.symm.trans hB); subst hBE
                        exact absurd hlt hnlt
                      · intro fl hs
                        obtain ⟨G, B, hpg, hblk, hnlt, _⟩ := sl_fail_inv hs
                        have hGF : G = F := Option.some.inj (hpg.symm.trans hpfi); subst hGF
                        have hBE : B = hf.blkB := Option.some.inj (hblk.symm.trans hB); subst hBE
                        exact absurd hlt hnlt
                      · intro hs
                        obtain ⟨G, B, hpg, hblk, hnlt, _⟩ := sl_trap_inv hs
                        have hGF : G = F := Option.some.inj (hpg.symm.trans hpfi); subst hGF
                        have hBE : B = hf.blkB := Option.some.inj (hblk.symm.trans hB); subst hBE
                        exact absurd hlt hnlt
                    · have hneT1 : lbl₁ ≠ t1 := fun heq => by subst heq; rw [reg_one_of_t1 hf] at hreg; omega
                      have hqBlk := buildSL_block_get hf hB
                      have hqBlkEq : (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).blocks[lbl₁]? = some blk := by
                        rw [hqBlk]; simp only [slTransformBlk, beq_iff_eq, hIsB, hneT1, ↓reduceIte]
                        cases ht2 : t2? with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨t2, x2⟩; rw [ht2] at hreg
                            simp [(slRegion_eq_zero_inSub2 hreg).2]
                      have hnoX := slBlkMentions_false_uses ((hf.hreg0 lbl₁ blk hB hreg).1.resolve_left hIsB)
                      have hTU : ∀ v ∈ blk.term.uses, ¬ slDeadOut x t2? v := fun v hv hd => by
                        rcases hd with rfl | ⟨t2, ht2⟩
                        · exact hnoX.2.1 hv
                        · exact (slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 v ht2).2.2.2.2.2.2.2.2.1 hB)).2.1 hv
                      have ⟨hD, hF, hT⟩ := finAgree (pos₁ := pos₁) (pos₂ := pos₁) (dsts := dsts₁) hB hqBlkEq rfl Iff.rfl hag hTU
                      exact hFinalOfStep hD hF hT
            | in1 hfn1 hfn2 hlbl hdsts hreg hposEq hag =>
                cases fr₁ with | mk fn₁ lbl₁ pos₁ env₁ dsts₁ =>
                cases fr₂ with | mk fn₂ lbl₂ pos₂ env₂ dsts₂ =>
                dsimp only at hfn1 hfn2 hlbl hdsts hreg hposEq hag
                subst fn₁; subst fn₂; subst lbl₂; subst dsts₂; subst pos₂
                cases hB : F.blocks[lbl₁]? with
                | none =>
                    have : semStep p { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := pos₁, env := env₁, dsts := dsts₁ } :: rest₁ } = .stuck := by
                      simp [semStep, step, Step.toSem, hpfi, hB]
                    rw [this] at hfin; cases hfin; exact absurd rfl hns
                | some blk =>
                    have hneB : lbl₁ ≠ b := fun heq => by subst heq; rw [reg_zero_of_b hf] at hreg; omega
                    have huLt : lbl₁ < F.blocks.size := (Array.getElem?_eq_some_iff.mp hB).1
                    have hqBlk := buildSL_block_get hf hB
                    let blkQ : Block := if lbl₁ = t1 then { blk with body := #[.assign x (.load w ext addr)] ++ blk.body } else blk
                    have hqBlkEq : (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).blocks[lbl₁]? = some blkQ := by
                      rw [hqBlk]; simp only [slTransformBlk, beq_iff_eq, hneB, ↓reduceIte]
                      by_cases hT1 : lbl₁ = t1
                      · simp [blkQ, hT1]
                      · simp only [blkQ, hT1, ↓reduceIte]
                        cases ht2 : t2? with
                        | none => rfl
                        | some p2 =>
                            rcases p2 with ⟨t2, x2⟩; rw [ht2] at hreg
                            simp [(slRegion_eq_one_inSub2 (by rw [ht2] at hf; exact hf) huLt hreg).2]
                    have htermEq : blkQ.term = blk.term := by dsimp only [blkQ]; split <;> rfl
                    have hszIff : pos₁ < blk.body.size ↔ (if lbl₁ = t1 then pos₁ + 1 else pos₁) < blkQ.body.size := by
                      dsimp only [blkQ]; split <;> simp [Nat.add_comm]
                    have hTU : ∀ v ∈ blk.term.uses, ¬ slDeadIn1 t2? v := fun v hv ⟨t2, ht2⟩ =>
                      (slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 v ht2).2.2.2.2.2.2.2.2.1 hB)).2.1 hv
                    have ⟨hD, hF, hT⟩ := finAgree (dsts := dsts₁) hB hqBlkEq htermEq hszIff hag hTU
                    exact hFinalOfStep hD hF hT
            | in2 ht2 hfn1 hfn2 hlbl hdsts hreg hposEq hren =>
                rename_i t2 x2
                cases fr₁ with | mk fn₁ lbl₁ pos₁ env₁ dsts₁ =>
                cases fr₂ with | mk fn₂ lbl₂ pos₂ env₂ dsts₂ =>
                dsimp only at hfn1 hfn2 hlbl hdsts hreg hposEq hren
                subst fn₁; subst fn₂; subst lbl₂; subst dsts₂; subst pos₂
                cases hB : F.blocks[lbl₁]? with
                | none =>
                    have : semStep p { mem := mem₁, ctx := ctx₁, stack := { fn := fi, label := lbl₁, pos := pos₁, env := env₁, dsts := dsts₁ } :: rest₁ } = .stuck := by
                      simp [semStep, step, Step.toSem, hpfi, hB]
                    rw [this] at hfin; cases hfin; exact absurd rfl hns
                | some blk =>
                    have hneB : lbl₁ ≠ b := fun heq => by subst heq; rw [reg_zero_of_b hf] at hreg; omega
                    have hneT1 : lbl₁ ≠ t1 := fun heq => by subst heq; rw [reg_one_of_t1 hf] at hreg; omega
                    have hin2 : inSub2.getD lbl₁ false = true :=
                      (slRegion_eq_two_inSub2 (by rw [ht2] at hreg; exact hreg)).2
                    have hqBlk := buildSL_block_get hf hB
                    let renBlk := slRenBlock x x2 blk
                    let blkQ : Block := if lbl₁ = t2 then { renBlk with body := #[.assign x2 (.load w ext addr)] ++ renBlk.body } else renBlk
                    have hqBlkEq : (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2).blocks[lbl₁]? = some blkQ := by
                      rw [hqBlk]; simp only [slTransformBlk, ht2, beq_iff_eq, hneB, hneT1, hin2, ↓reduceIte]
                      by_cases hT2 : lbl₁ = t2 <;> simp [blkQ, renBlk, hT2]
                    have htermEq : blkQ.term = slRenTerm x x2 blk.term := by dsimp only [blkQ, renBlk]; split <;> rfl
                    have hszQ : blkQ.body.size = if lbl₁ = t2 then blk.body.size + 1 else blk.body.size := by
                      dsimp only [blkQ, renBlk, slRenBlock]; split <;> simp [Nat.add_comm]
                    have hnoX2 := slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 x2 ht2).2.2.2.2.2.2.2.2.1 hB)
                    apply hFinalOfStep
                    · intro vs m hs
                      obtain ⟨G, B, as, hpg, hblk, hnlt, ht, hev, hrestNil, rfl⟩ := sl_done_inv hs
                      have hGF : G = F := Option.some.inj (hpg.symm.trans hpfi); subst hGF
                      have hBE : B = blk := Option.some.inj (hblk.symm.trans hB); subst hBE
                      subst hrestNil; cases hrest
                      have hnltQ : ¬ (if lbl₁ = t2 then pos₁ + 1 else pos₁) < blkQ.body.size := by dsimp only at hnlt; rw [hszQ]; by_cases hT2 : lbl₁ = t2 <;> simp [hT2] <;> omega
                      have hevEq : evalArgs env₁ as = evalArgs env₂ (as.map (slRenArg x x2)) :=
                        slRen_args hren fun a ha hr => hnoX2.2.1 (by simp [ht, Term.uses, argsUses]; exact ⟨a, ha, hr⟩)
                      unfold step; simp [hqfi, hqBlkEq, hnltQ, htermEq, ht, slRenTerm, ← hevEq, hev]
                    · intro fl hs
                      obtain ⟨G, B, hpg, hblk, hnlt, ht⟩ := sl_fail_inv hs
                      have hGF : G = F := Option.some.inj (hpg.symm.trans hpfi); subst hGF
                      have hBE : B = blk := Option.some.inj (hblk.symm.trans hB); subst hBE
                      have hnltQ : ¬ (if lbl₁ = t2 then pos₁ + 1 else pos₁) < blkQ.body.size := by dsimp only at hnlt; rw [hszQ]; by_cases hT2 : lbl₁ = t2 <;> simp [hT2] <;> omega
                      unfold step; simp [hqfi, hqBlkEq, hnltQ, htermEq, ht, slRenTerm]
                    · intro hs
                      obtain ⟨G, B, hpg, hblk, hnlt, ht⟩ := sl_trap_inv hs
                      have hGF : G = F := Option.some.inj (hpg.symm.trans hpfi); subst hGF
                      have hBE : B = blk := Option.some.inj (hblk.symm.trans hB); subst hBE
                      have hnltQ : ¬ (if lbl₁ = t2 then pos₁ + 1 else pos₁) < blkQ.body.size := by dsimp only at hnlt; rw [hszQ]; by_cases hT2 : lbl₁ = t2 <;> simp [hT2] <;> omega
                      unfold step; simp [hqfi, hqBlkEq, hnltQ, htermEq, ht, slRenTerm]
        | postB hfn1 hfn2 hlbl1 hlbl2 hdsts hposGt hposEq hag _ =>
            cases fr₁ with | mk fn₁ lbl₁ pos₁ env₁ dsts₁ =>
            cases fr₂ with | mk fn₂ lbl₂ pos₂ env₂ dsts₂ =>
            dsimp only at hfn1 hfn2 hlbl1 hlbl2 hdsts hposGt hposEq hag
            subst fn₁; subst fn₂; subst lbl₁; subst lbl₂; subst dsts₂; subst pos₂
            have hqBlk := buildSL_block_get hf hf.hblkB
            simp only [slTransformBlk, beq_self_eq_true, ↓reduceIte] at hqBlk
            have hszQ : (hf.blkB.body.toList.eraseIdx pos).toArray.size = hf.blkB.body.size - 1 := by
              have hlen : (hf.blkB.body.toList.eraseIdx pos).length = hf.blkB.body.size - 1 :=
                List.length_eraseIdx_of_lt hf.hposLt
              simp [hlen]
            have hszIff : pos₁ < hf.blkB.body.size ↔ pos₁ - 1 < (hf.blkB.body.toList.eraseIdx pos).toArray.size := by
              omega
            have hTU : ∀ v ∈ hf.blkB.term.uses, ¬ slDeadOut x t2? v := fun v hv hd => by
              rcases hd with rfl | ⟨t2, ht2⟩
              · exact hf.htermNoX.1 hv
              · exact (slBlkMentions_false_uses (slFuncMentions_false_blk (hf.ht2Ok t2 v ht2).2.2.2.2.2.2.2.2.1 hf.hblkB)).2.1 hv
            have ⟨hD, hF, hT⟩ := finAgree (dsts := dsts₁) hf.hblkB hqBlk rfl hszIff hag hTU
            exact hFinalOfStep hD hF hT

/-! ## Public simulation, interface, and `withMain` theorems -/

theorem sinkLoadSite_sim {p q : Program} {fi : FunId} {b pos : Nat} {x : VReg}
    {w : Width} {ext : Ext} {addr : Addr} {t1 : Label} {inSub1 : Array Bool}
    {t2? : Option (Label × VReg)} {inSub2 : Array Bool}
    (h : sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2 = some q)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx) := by
  unfold sinkLoadSite at h
  cases hpfi : p.funcs[fi]? with
  | none => rw [hpfi] at h; cases h
  | some F =>
      rw [hpfi] at h; dsimp only at h
      cases hok : sinkLoadOk F b pos x w ext addr t1 inSub1 t2? inSub2 with
      | false => rw [hok] at h; cases h
      | true =>
          rw [hok] at h; simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          have ⟨hf⟩ := slFacts_of_ok hok
          have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.mp hpfi).1
          have hfwd := sl_forward hpfi hf rfl
          cases hinit1 : Lir.State.initial p args mem ctx with
          | none =>
              have hinit2 : Lir.State.initial
                  { p with funcs := p.funcs.set! fi (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) }
                  args mem ctx = none := by
                unfold Lir.State.initial at hinit1 ⊢
                cases he1 : enter p p.main args with
                | some fr => rw [he1] at hinit1; cases hinit1
                | none =>
                    have he2 : enter { p with funcs := p.funcs.set! fi (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) }
                        p.main args = none := by
                      unfold enter at he1 ⊢
                      by_cases hm : p.main = fi
                      · subst hm
                        have hget : (p.funcs.set! p.main (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2))[p.main]? =
                            some (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) := by simp [hfiLt]
                        rw [hpfi] at he1; rw [hget]
                        simpa [buildSL_params] using he1
                      · have hget : (p.funcs.set! fi (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2))[p.main]? =
                            p.funcs[p.main]? := by simp [Ne.symm hm]
                        rw [hget]; exact he1
                    rw [he2]; rfl
              refine ⟨fun k _ => ⟨0, by simp [eval, hinit1]; exact .stuck⟩,
                fun k hk => by simp [eval, hinit1] at hk⟩
          | some s₁ =>
              simp only [Lir.State.initial, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.some.injEq] at hinit1
              obtain ⟨fr₁, hent₁, rfl⟩ := hinit1
              obtain ⟨hent₂, hfrRel⟩ := sl_enter_rel hpfi hf rfl hent₁
              have hinit2 : Lir.State.initial
                  { p with funcs := p.funcs.set! fi (buildSinkLoadFunc F b pos x w ext addr t1 t2? inSub2) }
                  args mem ctx = some { mem := mem, ctx := ctx, stack := [fr₁] } := by
                unfold Lir.State.initial; rw [hent₂]; rfl
              have hrel0 : (SLStateRel fi F b pos x w ext addr t1 inSub1 t2? inSub2
                  { mem := mem, ctx := ctx, stack := [fr₁] }
                  { mem := mem, ctx := ctx, stack := [fr₁] }) ∧
                  SLStackWf p fi F [fr₁] :=
                ⟨⟨rfl, rfl, .cons (.caller hfrRel) .nil⟩, fun _ hc => by simp at hc⟩
              exact hfwd.sim hrel0
                (runs_eval (by unfold Lir.State.initial; rw [hent₁]; rfl))
                (runs_eval hinit2)

theorem sinkLoadSite_withMain {p : Program} {fi : FunId} {b pos : Nat} {x : VReg}
    {w : Width} {ext : Ext} {addr : Addr} {t1 : Label} {inSub1 : Array Bool}
    {t2? : Option (Label × VReg)} {inSub2 : Array Bool} (g : FunId) :
    sinkLoadSite { p with main := g } fi b pos x w ext addr t1 inSub1 t2? inSub2 =
      (sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2).map fun q => { q with main := g } := by
  unfold sinkLoadSite
  cases hp : p.funcs[fi]? with
  | none => rfl
  | some F =>
      dsimp only
      split <;> rfl

theorem sinkLoadSite_sameIface {p q : Program} {fi : FunId} {b pos : Nat} {x : VReg}
    {w : Width} {ext : Ext} {addr : Addr} {t1 : Label} {inSub1 : Array Bool}
    {t2? : Option (Label × VReg)} {inSub2 : Array Bool}
    (h : sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2 = some q) :
    q.main = p.main ∧ q.funcs.size = p.funcs.size ∧
    ∀ (g : FunId) (F : Func), p.funcs[g]? = some F →
      ∃ G, q.funcs[g]? = some G ∧ G.conv = F.conv ∧ G.params = F.params ∧ G.results = F.results := by
  unfold sinkLoadSite at h
  cases hp : p.funcs[fi]? with
  | none => rw [hp] at h; cases h
  | some F0 =>
      rw [hp] at h; dsimp only at h
      cases hok : sinkLoadOk F0 b pos x w ext addr t1 inSub1 t2? inSub2 with
      | false => rw [hok] at h; cases h
      | true =>
          rw [hok] at h; simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.mp hp).1
          refine ⟨rfl, by simp, fun g F hFg => ?_⟩
          by_cases hg : g = fi
          · subst hg
            rw [hp] at hFg; cases hFg
            exact ⟨buildSinkLoadFunc F0 b pos x w ext addr t1 t2? inSub2, by simp [hfiLt], rfl, rfl, rfl⟩
          · exact ⟨F, by simp [Ne.symm hg, hFg], rfl, rfl, rfl⟩

end IxCC.Lir.Opt
