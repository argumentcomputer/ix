import IxCC.Cfg.Rc.Proof.Array.BasicHelpers

/-! # Certified RC Array Primitive Helpers & Fit/Kind Lemmas (`IxCC.Cfg.Rc.Proof.Array.BasicArrOpsA`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 6: Certified Static-Kind Array Primitives (`.bind x (.prim (.arr op) args) k`) -/

section ArrPrimStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

theorem arr_reaches_trap_star_aux {lp : Lir.Program} {s : Lir.State} {fuel : Nat}
    {out : Sem.Result (List Lir.Word × X86.Memory)} (hr : Sem.Reaches (Lir.semStep lp) s fuel out)
    (ho : out = .trap) :
    ∃ cost final, Sem.Star (Lir.semStep lp) s cost final ∧ Lir.step lp final = .trap := by
  induction hr with
  | final h =>
    subst ho
    refine ⟨0, _, .refl _, ?_⟩
    cases hs : Lir.step lp _ <;> simp [Lir.semStep, hs] at h ⊢ <;> cases h
  | timeout _ => cases ho
  | free hs _ ih =>
    obtain ⟨cost, final, hstar, htrap⟩ := ih ho
    exact ⟨0 + cost, final, (Sem.Star.single hs).trans hstar, htrap⟩
  | charge hs _ ih =>
    obtain ⟨cost, final, hstar, htrap⟩ := ih ho
    exact ⟨1 + cost, final, (Sem.Star.single hs).trans hstar, htrap⟩

theorem arr_reaches_trap_star {lp : Lir.Program} {s : Lir.State} {fuel : Nat}
    (hr : Sem.Reaches (Lir.semStep lp) s fuel .trap) :
    ∃ cost final, Sem.Star (Lir.semStep lp) s cost final ∧ Lir.step lp final = .trap :=
  arr_reaches_trap_star_aux hr rfl

theorem takeConsumed_avail_sub :
    ∀ {Γ Γ' : Ctx} {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      Own.Plain.takeConsumed Γ us as = .ok Γ' → ∀ z, Γ'.avail z = true → Γ.avail z = true
  | _, _, [], _, h, z, hz => by simp [Own.Plain.takeConsumed] at h; subst h; exact hz
  | _, _, _ :: _, [], h, z, hz => by simp [Own.Plain.takeConsumed] at h; subst h; exact hz
  | _, _, .consume :: us, .var y :: as, h, z, hz => by
    simp only [Own.Plain.takeConsumed] at h
    obtain ⟨Γ₁, ht, hrest⟩ := Own.Plain.except_bind_ok h
    exact (Own.Plain.Ctx.take_weaker ht).avail (takeConsumed_avail_sub hrest z hz)
  | _, _, .consume :: us, .lit _ :: as, h, z, hz
  | _, _, .consume :: us, .erased :: as, h, z, hz
  | _, _, .read :: us, _ :: as, h, z, hz
  | _, _, .imm :: us, _ :: as, h, z, hz => by
    simp only [Own.Plain.takeConsumed] at h
    exact takeConsumed_avail_sub h z hz

theorem markImm_avail_sub_outer {Γ : Ctx} :
    ∀ {Γ₁ : Ctx} (_ : ∀ z, Γ₁.avail z = true → Γ.avail z = true)
      {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      (∀ y, Fir.Arg.var y ∈ as → Γ.avail y = true) →
      ∀ z, (Own.Plain.markImm Γ₁ us as).avail z = true → Γ.avail z = true
  | _, htake, [], _, _, z, hz => htake z hz
  | _, htake, _ :: _, [], _, z, hz => by
    simp only [Own.Plain.markImm] at hz; exact htake z hz
  | _, htake, .imm :: us, .var y :: as, hav, z, hz =>
    markImm_avail_sub_outer (Γ₁ := _) (fun u hu => by
      by_cases huy : u = y
      · subst huy; exact hav u List.mem_cons_self
      · exact htake u (ctx_setImmUniq_avail_ne huy hu))
      (fun u hu => hav u (List.mem_cons_of_mem _ hu)) z hz
  | _, htake, .imm :: us, .lit _ :: as, hav, z, hz
  | _, htake, .imm :: us, .erased :: as, hav, z, hz
  | _, htake, .consume :: us, _ :: as, hav, z, hz
  | _, htake, .read :: us, _ :: as, hav, z, hz => by
    simp only [Own.Plain.markImm] at hz
    exact markImm_avail_sub_outer htake (fun u hu => hav u (List.mem_cons_of_mem _ hu)) z hz

theorem takeConsumed_epochs :
    ∀ {Γ Γ' : Ctx} {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      Own.Plain.takeConsumed Γ us as = .ok Γ' →
      (∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch) →
      ∀ y e, Γ'.brw.get? y = some e → e ≤ Γ'.epoch
  | _, _, [], _, h, he => by simp [Own.Plain.takeConsumed] at h; subst h; exact he
  | _, _, _ :: _, [], h, he => by simp [Own.Plain.takeConsumed] at h; subst h; exact he
  | _, _, .consume :: us, .var y :: as, h, he => by
    simp only [Own.Plain.takeConsumed] at h
    obtain ⟨Γ₁, ht, hrest⟩ := Own.Plain.except_bind_ok h
    have hw := Own.Plain.Ctx.take_weaker ht
    exact takeConsumed_epochs hrest (by rw [hw.brw, hw.epoch]; exact he)
  | _, _, .consume :: us, .lit _ :: as, h, he
  | _, _, .consume :: us, .erased :: as, h, he
  | _, _, .read :: us, _ :: as, h, he
  | _, _, .imm :: us, _ :: as, h, he => by
    simp only [Own.Plain.takeConsumed] at h
    exact takeConsumed_epochs h he

theorem markImm_epochs :
    ∀ {Γ : Ctx} {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      (∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch) →
      ∀ y e, (Own.Plain.markImm Γ us as).brw.get? y = some e → e ≤ (Own.Plain.markImm Γ us as).epoch
  | _, [], _, he => he
  | _, _ :: _, [], he => by simpa [Own.Plain.markImm] using he
  | Γ, .imm :: us, .var x :: as, he =>
    markImm_epochs (Γ := Γ.setImmUniq x) fun y e hy => by
      simp only [Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm, Src.NatMap.get?_erase] at hy ⊢
      split at hy
      · cases hy
      · exact he y e hy
  | _, .imm :: us, .lit _ :: as, he
  | _, .imm :: us, .erased :: as, he
  | _, .consume :: us, _ :: as, he
  | _, .read :: us, _ :: as, he => by
    simp only [Own.Plain.markImm]
    exact markImm_epochs he

theorem primStep_avail_sub {Γ Γ' : Ctx} {sig : Own.Plain.PrimSig} {x : Fir.Var}
    {args : List Fir.Arg}
    (hepoch : ∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch)
    (h : Own.Plain.primStep Γ sig x args = .ok Γ') :
    ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true := by
  intro z hne hz
  unfold Own.Plain.primStep at h
  obtain ⟨_, hneed, h1⟩ := Own.Plain.except_bind_ok h
  obtain ⟨Γ₁, htake, h2⟩ := Own.Plain.except_bind_ok h1
  obtain ⟨_, hread, h3⟩ := Own.Plain.except_bind_ok h2
  have hav := Own.Plain.Ctx.needArgs_avail hneed
  let Γ₂ := Own.Plain.markImm Γ₁ sig.args args
  let Γ₃ := if sig.release then Γ₂.release else Γ₂
  have hz3 : Γ₃.avail z = true := by
    cases hs : sig.result with
    | imm =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      exact ctx_setImmUniq_avail_ne hne hz
    | fresh b =>
      cases b with
      | true =>
        simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
        exact ctx_addUniqOwn_avail_ne hne hz
      | false =>
        simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
        exact ctx_addOwn_avail_ne hne hz
    | borrowed _ =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      exact ctx_setBorrow_avail_ne hne hz
  have hz2 : Γ₂.avail z = true := by
    dsimp only [Γ₃] at hz3
    split at hz3
    · exact ctx_release_avail_sub (markImm_epochs (takeConsumed_epochs htake hepoch)) hz3
    · exact hz3
  exact markImm_avail_sub_outer (takeConsumed_avail_sub htake) hav z hz2

theorem primStep_avail_self {Γ Γ' : Ctx} {sig : Own.Plain.PrimSig} {x : Fir.Var}
    {args : List Fir.Arg} (h : Own.Plain.primStep Γ sig x args = .ok Γ') :
    Γ'.avail x = true := by
  unfold Own.Plain.primStep at h
  obtain ⟨_, _, h1⟩ := Own.Plain.except_bind_ok h
  obtain ⟨_, _, h2⟩ := Own.Plain.except_bind_ok h1
  obtain ⟨_, _, h3⟩ := Own.Plain.except_bind_ok h2
  cases hs : sig.result with
  | imm =>
    simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
    simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm,
      Own.Plain.Ctx.isImm, Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert]
  | fresh b =>
    cases b with
    | true =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addUniqOwn, Own.Plain.Ctx.addOwn,
        Own.Plain.Ctx.tokens, Src.NatMap.getD, Src.NatMap.get?_insert]
    | false =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addOwn, Own.Plain.Ctx.tokens, Src.NatMap.getD,
        Src.NatMap.get?_insert]
  | borrowed _ =>
    simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
    simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setBorrow, Own.Plain.Ctx.borrowed,
      Src.NatMap.get?_insert]

theorem listDataElem?_parts {F : Fir.Program} {cert : Fir.Shape.ShapeCert} {d : Nat}
    {e : Shape.Shape} (h : Fir.Shape.listDataElem? F cert d = some e) :
    ∃ nilC consC D,
      Fir.listCtors F.ctors F.known = some (nilC, consC) ∧
      cert.data? d = some D ∧
      (nilC.key, []) ∈ D.ctors ∧
      (consC.key, [e, .data d]) ∈ D.ctors := by
  unfold Fir.Shape.listDataElem? at h
  cases hlc : Fir.listCtors F.ctors F.known with
  | none => simp [hlc] at h
  | some nc =>
    obtain ⟨nilC, consC⟩ := nc
    cases hD : cert.data? d with
    | none => simp [hlc, hD] at h
    | some D =>
      simp only [hlc, hD] at h
      cases hnil : Fir.Shape.ctorFields D nilC.key with
      | none => simp [hnil] at h
      | some flN =>
        cases flN with
        | cons _ _ => simp [hnil] at h
        | nil =>
          cases hcons : Fir.Shape.ctorFields D consC.key with
          | none => simp [hnil, hcons] at h
          | some flC =>
            rcases flC with _ | ⟨e0, _ | ⟨s1, _ | ⟨_, _⟩⟩⟩
            all_goals try simp [hnil, hcons] at h
            cases s1 with
            | data d' =>
              simp only at h
              split at h
              · rename_i hdEq
                subst hdEq; cases h
                have hmemN : (nilC.key, []) ∈ D.ctors := by
                  unfold Fir.Shape.ctorFields at hnil
                  cases hf : D.ctors.find? (·.1 == nilC.key) with
                  | none => simp [hf] at hnil
                  | some pr =>
                    simp only [hf, Option.map_some, Option.some.injEq] at hnil
                    have hk : pr.1 = nilC.key := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == nilC.key) hf)
                    have hm := List.mem_of_find?_eq_some hf
                    rw [← hk, ← hnil]; exact hm
                have hmemC : (consC.key, [e, .data d']) ∈ D.ctors := by
                  unfold Fir.Shape.ctorFields at hcons
                  cases hf : D.ctors.find? (·.1 == consC.key) with
                  | none => simp [hf] at hcons
                  | some pr =>
                    simp only [hf, Option.map_some, Option.some.injEq] at hcons
                    have hk : pr.1 = consC.key := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == consC.key) hf)
                    have hm := List.mem_of_find?_eq_some hf
                    rw [← hk, ← hcons]; exact hm
                exact ⟨nilC, consC, D, rfl, rfl, hmemN, hmemC⟩
              · cases h
            | _ => simp at h

theorem list_elems_valRepOk {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {nilC consC : Fir.CtorInfo}
    {d : Nat} {D : Shape.DataDecl Key.CtorKey} {e : Shape.Shape}
    (hwf : cert.WF) (hD : cert.data? d = some D) (hconsM : (consC.key, [e, .data d]) ∈ D.ctors)
    (hconsNeArr : consC.key ≠ .arr) :
    ∀ (fuel : Nat) (vL : Own.RVal) (fs : List Own.RVal),
      Own.RVal.asListAux nilC consC H fuel vL = some fs →
      ValRepOk cert (arrRepModel H addresses mem) (.data d) vL →
      ∀ u ∈ fs, ValRepOk cert (arrRepModel H addresses mem) e u
  | fuel, .ctor0 c, fs, hasL, _, u, hu => by
    simp only [Own.RVal.asListAux] at hasL
    split at hasL
    · cases hasL; cases hu
    · cases hasL
  | 0, .loc _, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | _, .lit _, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | _, .erased, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | fuel + 1, .loc ℓ, fs, hasL, hrep, u, hu => by
    simp only [Own.RVal.asListAux] at hasL
    cases hcl : H.cell? ℓ with
    | none => simp [hcl] at hasL
    | some cell =>
      cases cell with
      | dead => simp [hcl] at hasL
      | live rc m bd =>
        simp only [hcl] at hasL
        split at hasL
        · cases hasL; cases hu
        · split at hasL
          · rename_i hbc
            have hbcEq : bd.ctor = consC := by simpa using hbc
            rcases hfields : bd.fields with _ | ⟨hd, _ | ⟨tl, _ | ⟨_, _⟩⟩⟩
            all_goals try (rw [hfields] at hasL; simp at hasL)
            obtain ⟨rest, htl, rfl⟩ := hasL
            have hneArr2 : consC ≠ Fir.arrInfo 2 := fun heq => hconsNeArr (by rw [heq]; rfl)
            have hctorLoc : (arrRepModel H addresses mem).asCtor (.loc ℓ) = some (consC.key, [hd, tl]) := by
              simp [arrRepModel, hcl, hneArr2, hbcEq, hfields]
            cases hrep with
            | data hD2 hmem2 _ hC2 hfs2 =>
              rw [hD] at hD2; cases hD2
              rw [hctorLoc] at hC2; cases hC2
              have hflEq := hwf d D hD consC.key _ [e, .data d] hmem2 hconsM
              subst hflEq
              cases hfs2 with
              | cons hhd htlR =>
                cases htlR with
                | cons htlRep hnilR =>
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact hhd
                  · exact list_elems_valRepOk hwf hD hconsM hconsNeArr fuel tl rest htl htlRep u hu'
          · cases hasL

theorem list_elems_allBoxed {H : Own.Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {nilC consC : Fir.CtorInfo} (hconsNeArr : consC.key ≠ .arr) :
    ∀ (fuel : Nat) (vL : Own.RVal) (fs : List Own.RVal),
      Own.RVal.asListAux nilC consC H fuel vL = some fs →
      AllBoxed (arrRepModel H addresses mem) vL →
      ∀ u ∈ fs, AllBoxed (arrRepModel H addresses mem) u
  | _, .ctor0 _, fs, hasL, _, _, hu => by
    simp only [Own.RVal.asListAux] at hasL; split at hasL <;> cases hasL; cases hu
  | 0, .loc _, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | _, .lit _, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | _, .erased, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | fuel + 1, .loc ℓ, fs, hasL, hbox, u, hu => by
    simp only [Own.RVal.asListAux] at hasL
    cases hcl : H.cell? ℓ with
    | none => simp [hcl] at hasL
    | some cell =>
      cases cell with
      | dead => simp [hcl] at hasL
      | live rc m bd =>
        simp only [hcl] at hasL
        split at hasL
        · cases hasL; cases hu
        · split at hasL
          · rename_i hbc
            have hbcEq : bd.ctor = consC := by simpa using hbc
            rcases hfields : bd.fields with _ | ⟨hd, _ | ⟨tl, _ | ⟨_, _⟩⟩⟩
            all_goals try (rw [hfields] at hasL; simp at hasL)
            obtain ⟨rest, htl, rfl⟩ := hasL
            have hneArr2 : consC ≠ Fir.arrInfo 2 := fun heq => hconsNeArr (by rw [heq]; rfl)
            have hnoArrLoc : (arrRepModel H addresses mem).asArr (.loc ℓ) = none := by
              simp [arrRepModel, hcl, hneArr2, hbcEq, hfields]
            have hctorLoc : (arrRepModel H addresses mem).asCtor (.loc ℓ) = some (consC.key, [hd, tl]) := by
              simp [arrRepModel, hcl, hneArr2, hbcEq, hfields]
            cases hbox with
            | arr hA _ _ => rw [hnoArrLoc] at hA; cases hA
            | atom _ hC => rw [hctorLoc] at hC; cases hC
            | ctor _ hC hfsBox =>
              rw [hctorLoc] at hC; cases hC
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact hfsBox u (by simp)
              · exact list_elems_allBoxed hconsNeArr fuel tl rest htl (hfsBox tl (by simp)) u hu'
          · cases hasL

theorem allocListStep_cells_intact {consC : Fir.CtorInfo} :
    ∀ {xs : List Own.RVal} {H H' : Own.Heap nc} {acc res : Own.RVal},
      Own.Plain.allocListStep consC H acc xs = some (res, H') →
      H.size ≤ H'.size ∧
      (∀ l r m b, l < H.size → H.cell? l = some (.live r m b) →
        ∃ r', H'.cell? l = some (.live r' m b))
  | [], H, H', acc, res, h => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun _ r _ _ _ hc => ⟨r, hc⟩⟩
  | x :: xs, H, H', acc, res, h => by
    simp only [Own.Plain.allocListStep, bind, Option.bind] at h
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      have hsz1 : H₁.size = H.size := (Own.Rc.changeCount_sameBodies hi).1.symm
      obtain ⟨hsz2, hlive2⟩ := allocListStep_cells_intact h
      have hszA : (H₁.alloc .rc { ctor := consC, fields := [x, acc] }).2.size = H₁.size + 1 :=
        Own.Proof.alloc_size .rc H₁ _
      refine ⟨by omega, fun l r m b hl hc => ?_⟩
      -- `inc` preserves live cell with same mode & body
      have hlive1 : ∃ r1, H₁.cell? l = some (.live r1 m b) := by
        cases x with
        | lit _ | ctor0 _ | erased =>
          simp only [Own.Rc.inc, Own.Rc.changeCount, Option.some.injEq] at hi; subst hi; exact ⟨r, hc⟩
        | loc lx =>
          unfold Own.Rc.inc Own.Rc.changeCount at hi
          cases hcx : H.cell? lx with
          | none => simp [hcx] at hi
          | some cx =>
            cases cx with
            | dead => simp [hcx] at hi
            | live rx mx bx =>
              simp only [hcx] at hi
              cases mx with
              | static => simp only [Option.some.injEq] at hi; subst hi; exact ⟨r, hc⟩
              | dyn =>
                cases rx with
                | zero => simp at hi
                | succ rx' =>
                  simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, bind, Option.bind,
                    Option.some.injEq] at hi
                  subst hi
                  rw [Own.Rc.setCell_cell H lx _ (Own.Proof.cell?_some hcx) l]
                  by_cases hll : lx = l
                  · subst hll; rw [hcx] at hc; cases hc; exact ⟨rx'.succ + 1, by simp⟩
                  · simp [hll, hc]
      obtain ⟨r1, hc1⟩ := hlive1
      have hcA : (H₁.alloc .rc { ctor := consC, fields := [x, acc] }).2.cell? l = some (.live r1 m b) := by
        rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l (by omega)]; exact hc1
      exact hlive2 l r1 m b (by omega) hcA

theorem allocListStep_valRepOk_data {cert : Fir.Shape.ShapeCert}
    {consC : Fir.CtorInfo} {addresses' : AddressMap} {mem' : X86.Memory}
    {d : Nat} {D : Shape.DataDecl Key.CtorKey} {e : Shape.Shape}
    (hD : cert.data? d = some D) (hconsM : (consC.key, [e, .data d]) ∈ D.ctors)
    (hconsNeArr : consC.key ≠ .arr) :
    ∀ {xs : List Own.RVal} {H H' : Own.Heap nc} {acc res : Own.RVal},
      Own.Plain.allocListStep consC H acc xs = some (res, H') →
      ValRepOk cert (arrRepModel H' addresses' mem') (.data d) acc →
      (∀ u ∈ xs, ValRepOk cert (arrRepModel H' addresses' mem') e u) →
      ValRepOk cert (arrRepModel H' addresses' mem') (.data d) res
  | [], H, H', acc, res, h, hacc, _ => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hacc
  | x :: xs, H, H', acc, res, h, hacc, hxs => by
    simp only [Own.Plain.allocListStep, bind, Option.bind] at h
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      let alloc1 := H₁.alloc .rc { ctor := consC, fields := [x, acc] }
      have hcell1 : alloc1.2.cell? H₁.size = some (.live 1 .dyn { ctor := consC, fields := [x, acc] }) := by
        simpa [alloc1, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H₁ { ctor := consC, fields := [x, acc] }
      have hlt1 : H₁.size < alloc1.2.size := by rw [Own.Proof.alloc_size]; omega
      obtain ⟨_, hlive⟩ := allocListStep_cells_intact h
      obtain ⟨r', hcell'⟩ := hlive H₁.size 1 .dyn { ctor := consC, fields := [x, acc] } hlt1 hcell1
      have hneArr : consC ≠ Fir.arrInfo 2 := fun heq => hconsNeArr (by rw [heq]; rfl)
      have hnoArr : (arrRepModel H' addresses' mem').asArr alloc1.1 = none := by
        simp [alloc1, Own.Proof.alloc_fst, arrRepModel, hcell', hneArr]
      have hctor : (arrRepModel H' addresses' mem').asCtor alloc1.1 = some (consC.key, [x, acc]) := by
        simp [alloc1, Own.Proof.alloc_fst, arrRepModel, hcell', hneArr]
      have hacc1 : ValRepOk cert (arrRepModel H' addresses' mem') (.data d) alloc1.1 :=
        .data hD hconsM hnoArr hctor (.cons (hxs x List.mem_cons_self) (.cons hacc .nil))
      exact allocListStep_valRepOk_data hD hconsM hconsNeArr h hacc1
        (fun u hu => hxs u (List.mem_cons_of_mem _ hu))

theorem allocListStep_allBoxed {consC : Fir.CtorInfo} {addresses' : AddressMap} {mem' : X86.Memory}
    (hconsNeArr : consC.key ≠ .arr) :
    ∀ {xs : List Own.RVal} {H H' : Own.Heap nc} {acc res : Own.RVal},
      Own.Plain.allocListStep consC H acc xs = some (res, H') →
      AllBoxed (arrRepModel H' addresses' mem') acc →
      (∀ u ∈ xs, AllBoxed (arrRepModel H' addresses' mem') u) →
      AllBoxed (arrRepModel H' addresses' mem') res
  | [], H, H', acc, res, h, hacc, _ => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hacc
  | x :: xs, H, H', acc, res, h, hacc, hxs => by
    simp only [Own.Plain.allocListStep, bind, Option.bind] at h
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      let alloc1 := H₁.alloc .rc { ctor := consC, fields := [x, acc] }
      have hcell1 : alloc1.2.cell? H₁.size = some (.live 1 .dyn { ctor := consC, fields := [x, acc] }) := by
        simpa [alloc1, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H₁ { ctor := consC, fields := [x, acc] }
      have hlt1 : H₁.size < alloc1.2.size := by rw [Own.Proof.alloc_size]; omega
      obtain ⟨_, hlive⟩ := allocListStep_cells_intact h
      obtain ⟨r', hcell'⟩ := hlive H₁.size 1 .dyn { ctor := consC, fields := [x, acc] } hlt1 hcell1
      have hneArr : consC ≠ Fir.arrInfo 2 := fun heq => hconsNeArr (by rw [heq]; rfl)
      have hnoArr : (arrRepModel H' addresses' mem').asArr alloc1.1 = none := by
        simp [alloc1, Own.Proof.alloc_fst, arrRepModel, hcell', hneArr]
      have hctor : (arrRepModel H' addresses' mem').asCtor alloc1.1 = some (consC.key, [x, acc]) := by
        simp [alloc1, Own.Proof.alloc_fst, arrRepModel, hcell', hneArr]
      have hacc1 : AllBoxed (arrRepModel H' addresses' mem') alloc1.1 :=
        .ctor hnoArr hctor (fun u hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hxs u List.mem_cons_self
          · exact hacc)
      exact allocListStep_allBoxed hconsNeArr h hacc1
        (fun u hu => hxs u (List.mem_cons_of_mem _ hu))

theorem elemKind_packed_le {e : Shape.Shape} {w : Src.Width}
    (h : e.elemKind = .packed w) : e.le (.natLt w.size) = true := by
  cases e with
  | word w' =>
    simp only [Shape.Shape.elemKind, Shape.ElemKind.packed.injEq] at h; subst h
    simp [Shape.Shape.le]
  | natLt b =>
    simp only [Shape.Shape.elemKind] at h
    cases hw : Shape.widthOfBound b with
    | none => simp [hw] at h
    | some w' =>
      simp only [hw, Shape.ElemKind.packed.injEq] at h; subst h
      have hle : b ≤ w'.size := by
        unfold Shape.widthOfBound at hw
        split at hw
        · cases hw; exact by assumption
        · split at hw
          · cases hw; exact by assumption
          · split at hw
            · cases hw; exact by assumption
            · split at hw
              · cases hw; exact by assumption
              · cases hw
      simp [Shape.Shape.le, hle]
  | any | irr | nat | enum _ | data _ | fn _ _ | arr _ _ | inter _ _ =>
    simp [Shape.Shape.elemKind] at h

theorem shapeElemKindToRt_packed_inv {ek : Shape.ElemKind} {pw : X86.Width}
    (h : Raw.shapeElemKindToRt ek = .packed pw) :
    ek = .packed (ArrayNative.x86ToSrcWidth pw) := by
  cases ek with
  | boxed => cases h
  | packed w => cases w <;> cases h <;> rfl

theorem pmodel_asNat_some {H : Own.Heap} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {v : Own.RVal} {n : Nat} (h : (Own.pmodel H lc).asNat (.val v) = some n) :
    v = .lit (.nat n) := by
  cases v with
  | lit l => cases l with
    | nat m => simp [Own.pmodel, Own.PVal.asNat] at h; subst h; rfl
    | str _ => simp [Own.pmodel, Own.PVal.asNat] at h
  | ctor0 _ | loc _ | erased => simp [Own.pmodel, Own.PVal.asNat] at h

theorem pmodel_asNat_natIn {H : Own.Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {v : Own.RVal} {n : Nat} (h : (Own.pmodel H lc).asNat (.val v) = some n) :
    v.natIn H = some n := by
  rw [← Own.PVal.asNat_val]; exact h

theorem rval_asArr_lit {H : Own.Heap nc} {l : Lam.Lit} : (Own.RVal.lit l).asArr H = none := by
  cases nc <;> rfl

theorem rval_asArr_erased {H : Own.Heap nc} : Own.RVal.erased.asArr H = none := by
  cases nc <;> rfl

theorem rval_asArr_ctor0 {H : Own.Heap nc} {c : Fir.CtorInfo} :
    (Own.RVal.ctor0 c).asArr H = if c.key = .arr then some [] else none := by
  cases nc <;> rfl

/-- In the default heap mode a value holding a natural is that natural's literal. -/
theorem natIn_eq_lit_default {H : Own.Heap} {v : Own.RVal} {n : Nat}
    (h : v.natIn H = some n) : v = .lit (.nat n) :=
  pmodel_asNat_some (lc := none)
    (show Own.PVal.asNat H (.val v) = some n by rw [Own.PVal.asNat_val]; exact h)

/-- A value denoting a natural certified below `b` holds that natural (`RVal.natIn`), in either
heap mode. -/
theorem valOk_natLt_natIn {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc}
    {v : Own.RVal} {w : Fir.Val} {σ : Shape.Shape} {b : Nat}
    (hden : Own.Proof.Den H v w) (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w)
    (hle : σ.le (.natLt b) = true) : ∃ n, v.natIn H = some n ∧ n < b := by
  have hnat : Fir.Shape.ValOk cert Fir.Shape.arrEnc (.natLt b) w :=
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert σ (.natLt b) w hle hv
  obtain ⟨n, rfl, hn⟩ := Fir.Proof.Shape.valOk_natLt_inv hnat
  exact ⟨n, by rw [Own.Proof.natIn_den hden]; rfl, hn⟩

theorem pmodel_asArr_some {H : Own.Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {v : Own.RVal} {ps : List Own.PVal} (h : (Own.pmodel H lc).asArr (.val v) = some ps) :
    ∃ fs, v.asArr H = some fs ∧ ps = fs.map .val := by
  simp only [Own.pmodel, Own.PVal.asArr] at h
  cases ha : v.asArr H with
  | none => simp [ha] at h
  | some fs => simp only [ha, Option.map_some, Option.some.injEq] at h; exact ⟨fs, rfl, h.symm⟩

theorem pvals_map_val (fs : List Own.RVal) : Own.Plain.pvals (fs.map .val) = some fs := by
  induction fs with
  | nil => rfl
  | cons a rest ih => simp [Own.Plain.pvals, ih]

theorem arr_eval_nonStuck_asNat {H : Own.Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {op : Src.ArrOp} {vs : List Own.RVal}
    (hne : op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck) :
    match op, vs with
    | .replicate, [vn, _] => ∃ n, vn.natIn H = some n
    | .get, [va, vi] => (va.asArr H ≠ none) ∧ ∃ i, vi.natIn H = some i
    | .set, [va, vi, _] => (va.asArr H ≠ none) ∧ ∃ i, vi.natIn H = some i
    | .push, [va, _] => va.asArr H ≠ none
    | .pop, [va] => va.asArr H ≠ none
    | .append, [va, vb] => va.asArr H ≠ none ∧ vb.asArr H ≠ none
    | .extract, [va, vs0, vt0] => (va.asArr H ≠ none) ∧ (∃ s, vs0.natIn H = some s) ∧ (∃ t, vt0.natIn H = some t)
    | .copySlice, [va, vs0, vd, vt0, vn] =>
      (va.asArr H ≠ none) ∧ (vd.asArr H ≠ none) ∧
      (∃ s, vs0.natIn H = some s) ∧ (∃ t, vt0.natIn H = some t) ∧ (∃ n, vn.natIn H = some n)
    | .toList, [va] => va.asArr H ≠ none
    | _, _ => True := by
  cases op with
  | empty | size | ofList | toLimbs | ofLimbs => trivial
  | replicate =>
    rcases vs with _ | ⟨vn, _ | ⟨vv, _ | ⟨_, _⟩⟩⟩
    all_goals try trivial
    cases hn : (Own.pmodel H lc).asNat (.val vn) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, hn]
    | some n => exact ⟨n, pmodel_asNat_natIn hn⟩
  | get =>
    rcases vs with _ | ⟨va, _ | ⟨vi, _ | ⟨_, _⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ =>
      cases hi : (Own.pmodel H lc).asNat (.val vi) with
      | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hi]
      | some i =>
        obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha
        exact ⟨by simp [hfs], i, pmodel_asNat_natIn hi⟩
  | set =>
    rcases vs with _ | ⟨va, _ | ⟨vi, _ | ⟨vv, _ | ⟨_, _⟩⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ =>
      cases hi : (Own.pmodel H lc).asNat (.val vi) with
      | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hi]
      | some i =>
        obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha
        exact ⟨by simp [hfs], i, pmodel_asNat_natIn hi⟩
  | push =>
    rcases vs with _ | ⟨va, _ | ⟨vv, _ | ⟨_, _⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ => obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha; simp [hfs]
  | pop =>
    rcases vs with _ | ⟨va, _ | ⟨_, _⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ => obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha; simp [hfs]
  | append =>
    rcases vs with _ | ⟨va, _ | ⟨vb, _ | ⟨_, _⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ =>
      cases hb : (Own.pmodel H lc).asArr (.val vb) with
      | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hb]
      | some _ =>
        obtain ⟨fsa, hfsa, _⟩ := pmodel_asArr_some ha
        obtain ⟨fsb, hfsb, _⟩ := pmodel_asArr_some hb
        exact ⟨by simp [hfsa], by simp [hfsb]⟩
  | extract =>
    rcases vs with _ | ⟨va, _ | ⟨vs0, _ | ⟨vt0, _ | ⟨_, _⟩⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ =>
      cases hs : (Own.pmodel H lc).asNat (.val vs0) with
      | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs]
      | some s =>
        cases ht : (Own.pmodel H lc).asNat (.val vt0) with
        | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs, ht]
        | some t =>
          obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha
          exact ⟨by simp [hfs], ⟨s, pmodel_asNat_natIn hs⟩, ⟨t, pmodel_asNat_natIn ht⟩⟩
  | copySlice =>
    rcases vs with _ | ⟨va, _ | ⟨vs0, _ | ⟨vd, _ | ⟨vt0, _ | ⟨vn, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ =>
      cases hs : (Own.pmodel H lc).asNat (.val vs0) with
      | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs]
      | some s =>
        cases hd : (Own.pmodel H lc).asArr (.val vd) with
        | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs, hd]
        | some _ =>
          cases ht : (Own.pmodel H lc).asNat (.val vt0) with
          | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs, hd, ht]
          | some t =>
            cases hn : (Own.pmodel H lc).asNat (.val vn) with
            | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs, hd, ht, hn]
            | some n =>
              obtain ⟨fsa, hfsa, _⟩ := pmodel_asArr_some ha
              obtain ⟨fsd, hfsd, _⟩ := pmodel_asArr_some hd
              exact ⟨by simp [hfsa], by simp [hfsd], ⟨s, pmodel_asNat_natIn hs⟩,
                ⟨t, pmodel_asNat_natIn ht⟩, ⟨n, pmodel_asNat_natIn hn⟩⟩
  | toList =>
    rcases vs with _ | ⟨va, _ | ⟨_, _⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ => obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha; simp [hfs]

theorem evalArr_nonStuck_opEval {H : Own.Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {op : Src.ArrOp} {vs : List Own.RVal}
    (h : Own.Plain.evalArr H op vs lc = .trap ∨ ∃ r, Own.Plain.evalArr H op vs lc = .ok r) :
    op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck := by
  intro hst
  unfold Own.Plain.evalArr at h
  rw [hst] at h
  rcases h with h1 | ⟨_, h2⟩
  · cases h1
  · cases h2

theorem arr_evalArgs_nth {ρo : Own.Env} {ρf : Fir.Env} {H : Own.Heap nc}
    {args : List Fir.Arg} {vs : List Own.RVal} {ws : List Fir.Val}
    (hvs : Own.evalArgs ρo args = some vs) (hws : Fir.evalArgs ρf args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    {i : Nat} {a : Fir.Arg} {v : Own.RVal}
    (ha : args[i]? = some a) (hv : vs[i]? = some v) :
    Own.evalArg ρo a = some v ∧ ∃ w', ws[i]? = some w' ∧ a.eval ρf = some w' ∧ Own.Proof.Den H v w' := by
  induction args generalizing vs ws i with
  | nil => simp at ha
  | cons a0 as ih =>
    cases ha0 : Own.evalArg ρo a0 with
    | none => simp [Own.evalArgs, ha0] at hvs
    | some v0 =>
      cases hvas : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha0, hvas] at hvs
      | some vs' =>
        simp only [Own.evalArgs, ha0, hvas, Option.some.injEq] at hvs; subst hvs
        cases hw0 : a0.eval ρf with
        | none => simp [Fir.evalArgs, hw0] at hws
        | some w0 =>
          cases hwas : Fir.evalArgs ρf as with
          | none => simp [Fir.evalArgs, hw0, hwas] at hws
          | some ws' =>
            simp only [Fir.evalArgs, hw0, hwas, Option.some.injEq] at hws; subst hws
            cases hds with
            | cons hd0 hds' =>
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hv
                subst ha; subst hv
                exact ⟨ha0, w0, rfl, hw0, hd0⟩
              | succ j =>
                simp only [List.getElem?_cons_succ] at ha hv
                exact ih hvas hwas hds' ha hv

theorem arg_eval_valOk_of_envOk {cert : Fir.Shape.ShapeCert} {fs : Fir.Shape.FunShapes}
    {ρf : Fir.Env} (henv : Fir.Shape.EnvOk cert Fir.Shape.arrEnc fs ρf)
    {a : Fir.Arg} {w : Fir.Val} (ha : a.eval ρf = some w) :
    Fir.Shape.ValOk cert Fir.Shape.arrEnc (Fir.Shape.argShape fs a) w := by
  cases a with
  | var y => exact henv y w ha
  | lit l =>
    cases l with
    | nat n =>
      simp only [Fir.Arg.eval, Option.some.injEq] at ha; subst ha
      exact .natLt (Nat.lt_succ_self n)
    | str _ =>
      simp only [Fir.Arg.eval, Option.some.injEq] at ha; subst ha
      exact .any _
  | erased =>
    simp only [Fir.Arg.eval, Option.some.injEq] at ha; subst ha
    exact .irr

def arrExpectedParamWidths (k : ElemKind) (op : Src.ArrOp) : List (Option Src.Width) :=
  match k with
  | .boxed => []
  | .packed _ =>
    match op with
    | .empty | .size | .toLimbs | .ofLimbs => []
    | _ => (arrOpParamWidths k op).map (Option.map ArrayNative.x86ToSrcWidth)

theorem arrOp_abi_expected (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    {k : ElemKind} {op : Src.ArrOp} {callee : Nat}
    (hcid : ArrayNative.arrStaticOpId (layoutOf P) k op = some callee) :
    (arrRawTablesOf F P pairs).paramWidths callee 0 = arrExpectedParamWidths k op ∧
    (arrRawTablesOf F P pairs).retWidth callee =
      (arrOpRetWidth k op).map ArrayNative.x86ToSrcWidth := by
  have h := arrOp_abi_match F P pairs hcid
  cases k with
  | boxed => exact h
  | packed pw => cases op <;> exact h

theorem arrSetUniq_abi_expected (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (k : ElemKind) :
    (arrRawTablesOf F P pairs).paramWidths (ArrayUniq.setUniqId (layoutOf P) k) 0 =
      arrExpectedParamWidths k .set ∧
    (arrRawTablesOf F P pairs).retWidth (ArrayUniq.setUniqId (layoutOf P) k) =
      (arrOpRetWidth k .set).map ArrayNative.x86ToSrcWidth := by
  cases k with
  | boxed => exact arrSetUniq_abi_match F P pairs .boxed
  | packed pw => exact arrSetUniq_abi_match F P pairs (.packed pw)

/-- The count-free push wrapper's raw ABI is the packed `push`'s (lane D, D3). -/
theorem arrPushUniq_abi_expected (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (pw : X86.Width) :
    (arrRawTablesOf F P pairs).paramWidths (ArrayNative.pushUniqWrapId (layoutOf P) pw) 0 =
      arrExpectedParamWidths (.packed pw) .push ∧
    (arrRawTablesOf F P pairs).retWidth (ArrayNative.pushUniqWrapId (layoutOf P) pw) =
      (arrOpRetWidth (.packed pw) .push).map ArrayNative.x86ToSrcWidth := by
  have hge : P.base.size ≤ ArrayNative.pushUniqWrapId (layoutOf P) pw := by
    simp [ArrayNative.pushUniqWrapId, ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf]; omega
  rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
  have h1 : ¬ (ArrayNative.arrBase (layoutOf P) + 67 ≤ ArrayNative.pushUniqWrapId (layoutOf P) pw ∧
      ArrayNative.pushUniqWrapId (layoutOf P) pw < ArrayNative.arrBase (layoutOf P) + 67 + 40) := by
    simp only [ArrayNative.pushUniqWrapId, Lir.FunId]; omega
  have h2 : ArrayNative.arrBase (layoutOf P) + 122 ≤ ArrayNative.pushUniqWrapId (layoutOf P) pw ∧
      ArrayNative.pushUniqWrapId (layoutOf P) pw < ArrayNative.arrBase (layoutOf P) + 126 := by
    simp only [ArrayNative.pushUniqWrapId, Lir.FunId]; cases pw <;> simp [ArrayNative.packedKindIndex]
  have h3 : ArrayNative.pushUniqWrapId (layoutOf P) pw - (ArrayNative.arrBase (layoutOf P) + 122) =
      ArrayNative.packedKindIndex pw := by
    simp only [ArrayNative.pushUniqWrapId, Lir.FunId]; omega
  constructor
  · simp only [ArrayNative.runtimeParamWidths]
    split
    · rename_i hc; exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc
    · split
      · rw [h3]; cases pw <;> rfl
      · rename_i hc; exfalso; apply hc; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2
  · simp only [ArrayNative.runtimeRetWidth]
    split
    · rename_i hc; exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc
    · rfl

theorem width_size_le_of_ne {sw : Src.Width} (h : sw ≠ .w64) : sw.size ≤ 2 ^ 63 := by
  cases sw with
  | w64 => exact absurd rfl h
  | _ => decide

/-- **The operands at an array wrapper's raw positions**, in either heap mode: an operand at a
raw position of the wrapper's parameter widths `pws` holds a natural, and below a 64-bit
position it is a literal fitting the position's width. -/
theorem arr_prim_fitArgsN {F : Fir.Program} {L : Raw.ArrLayout} {natCells : Bool}
    {H : Own.Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg} {vs : List Own.RVal} {ws : List Fir.Val}
    {ρo : Own.Env} {ρf : Fir.Env} {pws : List (Option Src.Width)}
    (henvOk : Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc (L.cert.fn f) ρf)
    (harrPrim : Raw.arrPrimConsistent F L.cert (L.cert.fn f) x op args = true)
    (hvs : Own.evalArgs ρo args = some vs) (hws : Fir.evalArgs ρf args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    (habi : pws = arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args natCells) op)
    (hne : op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck) :
    ∀ i sw v, pws.getD i none = some sw → vs[i]? = some v →
      ∃ n, v.natIn H = some n ∧ (sw ≠ .w64 → v = .lit (.nat n) ∧ n < sw.size) := by
  intro i sw v hsw hv
  have hnonStuck := arr_eval_nonStuck_asNat hne
  have hlen : vs.length = args.length := Own.evalArgs_length ρo hvs
  cases hkk : ArrayNative.arrOpKind L f x op args natCells with
  | boxed =>
    rw [hkk] at habi
    simp only [arrExpectedParamWidths] at habi
    rw [habi] at hsw; simp at hsw
  | packed pw =>
    rw [hkk] at habi
    simp only [arrExpectedParamWidths] at habi
    cases op with
    | empty | size | toLimbs | ofLimbs =>
      rw [habi] at hsw; simp at hsw
    | pop | append | ofList | toList =>
      rw [habi] at hsw
      cases i <;> simp [arrOpParamWidths] at hsw
      all_goals rename_i j; cases j <;> simp at hsw
    | get =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
      rcases i with _ | _ | i'
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          ArrayNative.x86ToSrcWidth, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        obtain ⟨_, n, hn⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp [arrOpParamWidths] at hsw
    | replicate =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
      have hkx : L.arrKind f x = .packed pw := by
        simpa [ArrayNative.arrOpKind] using hkk
      simp only [Raw.ArrLayout.arrKind] at hkx
      rw [hkx] at harrPrim
      rcases i with _ | _ | i'
      · simp only [arrOpParamWidths, List.map_cons, Option.map_some, ArrayNative.x86ToSrcWidth,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨n, hn⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, w1, _, hw1, hden1⟩ := arr_evalArgs_nth hvs hws hds (i := 1) rfl rfl
        have hle : (Fir.Shape.argShape (L.cert.fn f) a1).le
            (.natLt (ArrayNative.x86ToSrcWidth pw).size) = true := by
          cases pw <;> simpa [ArrayNative.x86ToSrcWidth] using harrPrim
        obtain ⟨n, hn, hlt⟩ := valOk_natLt_natIn hden1 (arg_eval_valOk_of_envOk henvOk hw1) hle
        exact ⟨n, hn, fun hne => ⟨natIn_lit_of_lt hn (Nat.lt_of_lt_of_le hlt (width_size_le_of_ne hne)), hlt⟩⟩
      · simp [arrOpParamWidths] at hsw
    | set =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      have hkx : L.arrKind f x = .packed pw := by
        simpa [ArrayNative.arrOpKind] using hkk
      simp only [Raw.ArrLayout.arrKind] at hkx
      have hka : Raw.ArrLayout.shapeArrKind (Fir.Shape.argShape (L.cert.fn f) a0) = .packed pw :=
        harrPrim.1.trans hkx
      have hlePrim := harrPrim.2; rw [hka] at hlePrim
      rcases i with _ | _ | _ | i'
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, Option.map_some, ArrayNative.x86ToSrcWidth,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, n, hn⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, w2, _, hw2, hden2⟩ := arr_evalArgs_nth hvs hws hds (i := 2) rfl rfl
        have hle : (Fir.Shape.argShape (L.cert.fn f) a2).le
            (.natLt (ArrayNative.x86ToSrcWidth pw).size) = true := by
          cases pw <;> simpa [ArrayNative.x86ToSrcWidth] using hlePrim
        obtain ⟨n, hn, hlt⟩ := valOk_natLt_natIn hden2 (arg_eval_valOk_of_envOk henvOk hw2) hle
        exact ⟨n, hn, fun hne => ⟨natIn_lit_of_lt hn (Nat.lt_of_lt_of_le hlt (width_size_le_of_ne hne)), hlt⟩⟩
      · simp [arrOpParamWidths] at hsw
    | push =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
      have hkx : L.arrKind f x = .packed pw := by
        simpa [ArrayNative.arrOpKind] using hkk
      simp only [Raw.ArrLayout.arrKind] at hkx
      have hka : Raw.ArrLayout.shapeArrKind (Fir.Shape.argShape (L.cert.fn f) a0) = .packed pw :=
        harrPrim.1.trans hkx
      have hlePrim := harrPrim.2; rw [hka] at hlePrim
      rcases i with _ | _ | i'
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, w1, _, hw1, hden1⟩ := arr_evalArgs_nth hvs hws hds (i := 1) rfl rfl
        have hle : (Fir.Shape.argShape (L.cert.fn f) a1).le
            (.natLt (ArrayNative.x86ToSrcWidth pw).size) = true := by
          cases pw <;> simpa [ArrayNative.x86ToSrcWidth] using hlePrim
        obtain ⟨n, hn, hlt⟩ := valOk_natLt_natIn hden1 (arg_eval_valOk_of_envOk henvOk hw1) hle
        exact ⟨n, hn, fun hne => ⟨natIn_lit_of_lt hn (Nat.lt_of_lt_of_le hlt (width_size_le_of_ne hne)), hlt⟩⟩
      · simp [arrOpParamWidths] at hsw
    | extract =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      rcases i with _ | _ | _ | i'
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, Option.map_some, ArrayNative.x86ToSrcWidth,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, ⟨n, hn⟩, _⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          ArrayNative.x86ToSrcWidth, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, _, ⟨n, hn⟩⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp [arrOpParamWidths] at hsw
    | copySlice =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
        simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
      rcases i with _ | _ | _ | _ | _ | i'
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, Option.map_some, ArrayNative.x86ToSrcWidth,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, _, ⟨n, hn⟩, _, _⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, Option.map_some, ArrayNative.x86ToSrcWidth,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, _, _, ⟨n, hn⟩, _⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          ArrayNative.x86ToSrcWidth, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, _, _, _, ⟨n, hn⟩⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp [arrOpParamWidths] at hsw

theorem arr_prim_fitArgs {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H : Own.Heap} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg} {vs : List Own.RVal} {ws : List Fir.Val}
    {ρo : Own.Env} {ρf : Fir.Env} {callee : Nat}
    (henvOk : Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc ((arrLayoutOf F).cert.fn f) ρf)
    (harrPrim : Raw.arrPrimConsistent F (arrLayoutOf F).cert ((arrLayoutOf F).cert.fn f) x op args = true)
    (hvs : Own.evalArgs ρo args = some vs) (hws : Fir.evalArgs ρf args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    (habi : (arrRawTablesOf F P pairs).paramWidths callee 0 =
      arrExpectedParamWidths (ArrayNative.arrOpKind (arrLayoutOf F) f x op args) op)
    (hne : op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck) :
    ∀ i sw v, ((arrRawTablesOf F P pairs).paramWidths callee 0).getD i none = some sw →
      vs[i]? = some v → ∃ n, v = .lit (.nat n) ∧ (sw ≠ .w64 → n < sw.size) := by
  intro i sw v hsw hv
  obtain ⟨n, hn, hsmall⟩ :=
    arr_prim_fitArgsN henvOk harrPrim hvs hws hds habi hne i sw v hsw hv
  exact ⟨n, natIn_eq_lit_default hn, fun h => (hsmall h).2⟩

theorem liveArrKind_of_valRepOk_eq {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hparts : ArrLayoutOkParts F L) :
    ∀ {σ τ : Shape.Shape} {v : Own.RVal},
      (τ = .any ∨ ∃ e' len', τ = .arr e' len') →
      ValRepOk L.cert (arrRepModel H addresses mem) σ v →
      Fir.ShapeInfer.flowOkRep (Fir.ShapeInfer.allBoxedTable L.cert) σ τ = true →
      Raw.ArrLayout.shapeArrKind σ = Raw.ArrLayout.shapeArrKind τ →
      ∀ {l : Nat}, v = .loc l → v.asArr H ≠ none →
      LiveArrKind addresses mem l (Raw.ArrLayout.shapeArrKind σ)
  | .arr e len, _, _, _, hrep, _, _, l, hv, _ =>
    ValRepOk_liveArrKind hready hHok hrep l hv
  | .any, _, _, _, .any hb, _, _, l, hv, hasArr
  | .irr, _, _, _, .irr hb, _, _, l, hv, hasArr
  | .nat, _, _, _, .nat hb, _, _, l, hv, hasArr
  | .natLt _, _, _, _, .natLt hb, _, _, l, hv, hasArr
  | .word _, _, _, _, .word hb, _, _, l, hv, hasArr
  | .enum _, _, _, _, .enum hb, _, _, l, hv, hasArr
  | .fn _ _, _, _, _, .fn hb, _, _, l, hv, hasArr =>
    ValRepOk_allBoxed_liveArrKind hready hHok hb l hv hasArr
  | .data d, _, _, _, .data _ _ hNoArr _ _, _, _, l, hv, hasArr => by
    exfalso; subst hv
    rw [Own.RVal.asArr_loc] at hasArr
    cases hc : H.cell? l with
    | none => simp [hc] at hasArr
    | some cell =>
      cases cell with
      | dead => simp [hc] at hasArr
      | live r m b =>
        simp only [hc] at hasArr
        split at hasArr
        · rename_i hkey
          obtain ⟨_, slot, _, _, _, hlc⟩ := hready.idle.live_slot hc
          cases hlc with
          | ctor hne _ _ => exact absurd hkey.1 hne
          | nat n hb _ _ hlc hnc =>
            subst hb hnc
            have hge := hlc.ge
            simp [Own.natCellAt, Own.natCell?, Own.natBody, hge] at hkey
          | arr hctorEq _ _ _ _ _ _ _ => simp [arrRepModel, hc, hctorEq] at hNoArr
        · exact hasArr rfl
  | .inter a b, τ, v, hτ, .inter ha hb, hflow, hkEq, l, hv, hasArr => by
    have hkτ : Raw.ArrLayout.shapeArrKind τ = .boxed := hkEq.symm
    have hside : ∀ {s : Shape.Shape},
        ValRepOk L.cert (arrRepModel H addresses mem) s v →
        Fir.ShapeInfer.flowOkRep (Fir.ShapeInfer.allBoxedTable L.cert) s τ = true →
        Raw.ArrLayout.shapeArrKind s = .boxed := by
      intro s _ hfs
      cases s with
      | arr es _ =>
        rcases hτ with rfl | ⟨e', len', rfl⟩
        · simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true,
            beq_iff_eq] at hfs
          simp [Raw.ArrLayout.shapeArrKind, Raw.shapeElemKindToRt, hfs.1]
        · simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true, beq_iff_eq] at hfs
          simpa [Raw.ArrLayout.shapeArrKind, hfs.1] using hkτ
      | _ => rfl
    simp only [Raw.ArrLayout.shapeArrKind] at hkEq ⊢
    simp only [Fir.ShapeInfer.flowOkRep, Bool.or_eq_true] at hflow
    rcases hflow with hfa | hfb
    · have hka := hside ha hfa
      rw [← hka]
      exact liveArrKind_of_valRepOk_eq hready hHok hparts hτ ha hfa (hka.trans hkτ.symm) hv hasArr
    · have hkb := hside hb hfb
      rw [← hkb]
      exact liveArrKind_of_valRepOk_eq hready hHok hparts hτ hb hfb (hkb.trans hkτ.symm) hv hasArr

theorem rhsOk_arr_dst_shape {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {op : Src.ArrOp} {args : List Fir.Arg}
    (h1 : op ≠ .size) (h2 : op ≠ .get) (h3 : op ≠ .toList) (h4 : op ≠ .ofLimbs) :
    ∀ {τ}, Fir.Shape.RhsOk F cert fs (.prim (.arr op) args) τ →
      τ = .any ∨ ∃ e len, τ = .arr e len := by
  have rec_s : ∀ {r τ}, Fir.Shape.RhsOk F cert fs r τ → r = .prim (.arr op) args →
      τ = .any ∨ ∃ e len, τ = .arr e len := by
    intro r τ hr hEq
    induction hr with
    | prim _ hprim =>
      cases hEq
      cases hprim with
      | natAny _ => cases op <;> simp [Fir.Shape.natPrimResult]
    | primBool hb _ _ _ _ _ => cases hEq; cases op <;> simp [Fir.Shape.isBoolPrim] at hb
    | primAny => cases hEq; exact .inl rfl
    | arr _ harr =>
      cases hEq
      cases harr with
      | empty | replicate | set | push | pop | append | extract | copySlice | toLimbs
      | arrAny _ _ _ _ =>
        exact .inr ⟨_, _, rfl⟩
      | sizeKnown | size => exact absurd rfl h1
      | get => exact absurd rfl h2
      | ofLimbs => exact absurd rfl h4
      | any => exact .inl rfl
    | arrOfList _ _ _ _ _ => cases hEq; exact .inr ⟨_, _, rfl⟩
    | arrToList _ _ _ _ _ => cases hEq; exact absurd rfl h3
    | @weaken _ _ τ' _ hle ih =>
      rcases ih hEq with rfl | ⟨e, len, rfl⟩
      · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
      · cases τ' with
        | any => exact .inl rfl
        | arr e' len' => exact .inr ⟨e', len', rfl⟩
        | _ => simp [Shape.Shape.le] at hle
    | _ => cases hEq
  intro τ hr; exact rec_s hr rfl

/-- **The shape facts of an array primitive's binding** at a layout `L`, in either heap mode: what
`arr_prim_fitArgsN`, `arr_prim_inputsKindOkN` and `arr_prim_resValRepOkN` read of the activation's
shape state (`ArrShapeState.toPrim` at `arrLayoutOf F`). -/
structure ArrPrimShape (F : Fir.Program) (L : Raw.ArrLayout) (H : Own.Heap nc)
    (addresses : AddressMap) (memory : X86.Memory) (f : Nat) (Γ : Ctx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (code : Own.Plain.Code) : Prop where
  codeOk : ∃ fs : Fir.Shape.FunShapes,
    FsRefines fs (L.cert.fn f) ∧ Fir.Shape.CodeOk F L.cert fs (Own.Plain.eraseCode code)
  codeFlows : Fir.ShapeInfer.codeFlowsData F L.cert
    (Fir.ShapeInfer.allBoxedTable L.cert) (L.cert.fn f) (Own.Plain.eraseCode code) = true
  arrCode : Raw.arrCodeConsistent F L.cert (L.cert.fn f) (Own.Plain.eraseCode code) = true
  envOk : Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc (L.cert.fn f) sourceEnv
  envRepOk : ∀ x v, Γ.avail x = true → ownedEnv.get? x = some v →
    RawW.ValRepOk L.cert (arrRepModel H addresses memory) ((L.cert.fn f).var x) v

theorem ArrShapeState.toPrim {F : Fir.Program} {H : Own.Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {op : Src.ArrOp} {args : List Fir.Arg} {k : Own.Plain.Code}
    (h : ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      (.bind x (.prim (.arr op) args) k)) :
    ArrPrimShape F (arrLayoutOf F) H addresses mem f Γ sourceEnv ownedEnv
      (.bind x (.prim (.arr op) args) k) := by
  obtain ⟨fs, href, hco0, _⟩ := h.codeOk
  exact ⟨⟨fs, href, hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)⟩,
    h.codeFlows, h.arrCode, h.envOk, h.envRepOk⟩

theorem arrPrimShape_arg_valRepOk {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {code : Own.Plain.Code}
    (hshape : ArrPrimShape F L H addresses mem f Γ sourceEnv ownedEnv code)
    {a : Fir.Arg} {v : Own.RVal}
    (hev : Own.evalArg ownedEnv a = some v)
    (havail : ∀ y, a = .var y → Γ.avail y = true) :
    RawW.ValRepOk L.cert (arrRepModel H addresses mem) (Fir.Shape.argShape (L.cert.fn f) a) v := by
  cases a with
  | var y =>
    exact hshape.envRepOk y v (havail y rfl) hev
  | lit l =>
    cases l with
    | nat n =>
      simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
      exact .natLt (.atom rfl rfl)
    | str s =>
      simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
      exact .any (.atom rfl rfl)
  | erased =>
    simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
    exact .irr (.atom rfl rfl)

/-- **The input arrays of an array primitive have the operation's static kind**, in either heap
mode. In the big-`Nat` mode an `ofList` into a packed 64-bit array reads a list whose certified
element shape is below `2^63` (`hofList`; the packed-store check gives it on the cells route), so
its elements are literals. -/
theorem arr_prim_inputsKindOkN {F : Fir.Program} {L : Raw.ArrLayout} {natCells : Bool}
    {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f x : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {op : Src.ArrOp} {args : List Fir.Arg} {k : Own.Plain.Code}
    {vs : List Own.RVal} {ws : List Fir.Val}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hparts : ArrLayoutOkParts F L)
    (hshape : ArrPrimShape F L H addresses mem f Γ sourceEnv ownedEnv
      (.bind x (.prim (.arr op) args) k))
    (havail : ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hvs : Own.evalArgs ownedEnv args = some vs)
    (hws : Fir.evalArgs sourceEnv args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    (hne : op.eval (Own.pmodel H (Fir.listCtors F.ctors F.known)) (vs.map .val) ≠ .stuck)
    (hofList : nc = true → ∀ a0, args = [a0] → ∀ d e,
      Fir.Shape.argShape (L.cert.fn f) a0 = .data d →
      Fir.Shape.listDataElem? F L.cert d = some e → L.arrKind f x = .packed .w64 →
      e.le (.natLt (2 ^ 63)) = true) :
    ArrInputsKindOk H (Fir.listCtors F.ctors F.known) addresses mem
      (ArrayNative.arrOpKind L f x op args natCells) op vs := by
  obtain ⟨fsA, href, hcodeOk⟩ := hshape.codeOk
  obtain ⟨hrhsOk, _⟩ := codeOk_bind_arr_inv hcodeOk
  have hdstArrBase : op ≠ .size → op ≠ .get → op ≠ .toList → op ≠ .ofLimbs →
      ((L.cert.fn f).var x) = .any ∨
        ∃ e n, ((L.cert.fn f).var x) = .arr e n := fun h1 h2 h3 h4 => by
    rcases rhsOk_arr_dst_shape h1 h2 h3 h4 hrhsOk with hAny | ⟨e, n, hArr⟩
    · exact .inl ((href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny)
    · exact .inr ⟨e, n, (href.var_arr_iff x e n).mp hArr⟩
  have hflows := hshape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  have harrC := hshape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have hnonStuck := arr_eval_nonStuck_asNat hne
  have hlen : vs.length = args.length := Own.evalArgs_length ownedEnv hvs
  have hargRep : ∀ i a v, args[i]? = some a → vs[i]? = some v →
      ValRepOk L.cert (arrRepModel H addresses mem)
        (Fir.Shape.argShape (L.cert.fn f) a) v := fun i a v ha hv => by
    have hev := (arr_evalArgs_nth hvs hws hds ha hv).1
    exact arrPrimShape_arg_valRepOk hshape hev (fun y hy => by
      subst hy; exact havail y (List.mem_of_getElem? ha))
  cases op with
  | empty | replicate | size | toLimbs | ofLimbs => trivial
  | get =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl0 := hflows.1; dsimp only at hfl0
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.argArrKind]
    cases hs0 : Fir.Shape.argShape (L.cert.fn f) a0 with
    | arr e len =>
      rw [hs0] at hr0
      exact ValRepOk_liveArrKind hready hHok hr0 l hv0
    | _ =>
      rw [hs0] at hfl0 hr0
      simp only [Bool.and_eq_true] at hfl0
      exact ValRepOk_allBoxed_liveArrKind hready hHok
        (valRepOk_allBoxed hparts.allBoxedOk hr0 hfl0.1) l hv0 hnonStuck.1
  | toList =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl0 := hflows.1; dsimp only at hfl0
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.argArrKind]
    cases hs0 : Fir.Shape.argShape (L.cert.fn f) a0 with
    | arr e len =>
      rw [hs0] at hr0
      exact ValRepOk_liveArrKind hready hHok hr0 l hv0
    | _ =>
      rw [hs0] at hfl0 hr0
      simp only [Bool.and_eq_true] at hfl0
      exact ValRepOk_allBoxed_liveArrKind hready hHok
        (valRepOk_allBoxed hparts.allBoxedOk hr0 hfl0.1) l hv0 hnonStuck
  | set =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    rw [← hc.1]
    exact liveArrKind_of_valRepOk_eq hready hHok hparts
      (hdstArrBase (by decide) (by decide) (by decide) (by decide)) hr0 hfl.1.2 hc.1 hv0 hnonStuck.1
  | push =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    rw [← hc.1]
    exact liveArrKind_of_valRepOk_eq hready hHok hparts
      (hdstArrBase (by decide) (by decide) (by decide) (by decide)) hr0 hfl.1.2 hc.1 hv0 hnonStuck
  | pop =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    rw [← hc]
    exact liveArrKind_of_valRepOk_eq hready hHok hparts
      (hdstArrBase (by decide) (by decide) (by decide) (by decide)) hr0 hfl.1 hc hv0 hnonStuck
  | extract =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    rw [← hc]
    exact liveArrKind_of_valRepOk_eq hready hHok hparts
      (hdstArrBase (by decide) (by decide) (by decide) (by decide)) hr0 hfl.1 hc hv0 hnonStuck.1
  | append =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hr1 := hargRep 1 a1 v1 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    have hdst := hdstArrBase (by decide) (by decide) (by decide) (by decide)
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    exact ⟨fun l hv0 => by
        rw [← hc.1]
        exact liveArrKind_of_valRepOk_eq hready hHok hparts hdst hr0 hfl.1.1.1 hc.1 hv0 hnonStuck.1,
      fun l hv1 => by
        rw [← hc.2]
        exact liveArrKind_of_valRepOk_eq hready hHok hparts hdst hr1 hfl.1.1.2 hc.2 hv1 hnonStuck.2⟩
  | copySlice =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
      simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hr2 := hargRep 2 a2 v2 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    have hdst := hdstArrBase (by decide) (by decide) (by decide) (by decide)
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    exact ⟨fun l hv0 => by
        rw [← hc.1]
        exact liveArrKind_of_valRepOk_eq hready hHok hparts hdst hr0 hfl.1.1.1 hc.1 hv0 hnonStuck.1,
      fun l hv2 => by
        rw [← hc.2]
        exact liveArrKind_of_valRepOk_eq hready hHok hparts hdst hr2 hfl.1.1.2 hc.2 hv2 hnonStuck.2.1⟩
  | ofList =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    intro pw hpk fs hasL u hu
    have hc := harrC.1
    have hkx : Raw.ArrLayout.shapeArrKind ((L.cert.fn f).var x) = .packed pw := by
      simpa [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind] using hpk
    rw [hkx] at hc; dsimp only at hc
    cases hs0 : Fir.Shape.argShape (L.cert.fn f) a0 with
    | data d =>
      rw [hs0] at hc; dsimp only at hc
      cases hle' : Fir.Shape.listDataElem? F L.cert d with
      | none => simp [hle'] at hc
      | some e =>
        rw [hle'] at hc; dsimp only at hc
        have hekRt : Raw.shapeElemKindToRt e.elemKind = .packed pw := beq_iff_eq.mp hc
        have hek := shapeElemKindToRt_packed_inv hekRt
        have heLe := elemKind_packed_le hek
        obtain ⟨nilC, consC, D, hlc, hD, _, hconsM⟩ := listDataElem?_parts hle'
        simp only [Own.pmodel, hlc, Own.PVal.asList] at hasL
        cases hal : v0.asList nilC consC H with
        | none => simp [hal] at hasL
        | some fs0 =>
          simp only [hal, Option.map_some, Option.some.injEq] at hasL
          have hfsEq : fs0 = fs := by
            have h1 := congrArg (List.map fun p => match p with | Own.PVal.val r => r | _ => .erased) hasL
            have hcomp : ((fun p => match p with | Own.PVal.val r => r | _ => .erased) ∘ Own.PVal.val) = id := rfl
            simpa [List.map_map, hcomp] using h1
          subst hfsEq
          obtain ⟨_, w0, _, hw0, hden0⟩ := arr_evalArgs_nth hvs hws hds (i := 0) rfl rfl
          have hw0Ok := arg_eval_valOk_of_envOk hshape.envOk hw0
          rw [hs0] at hw0Ok
          -- Extract `Den H u wu` and `ValOk cert arrEnc e wu` from `v0.asList = some fs0` + `ValOk (.data d)`!
          have hlistDenOk : ∀ (fuel : Nat) (vL : Own.RVal) (wL : Fir.Val) (xs : List Own.RVal),
              Own.RVal.asListAux nilC consC H fuel vL = some xs →
              Own.Proof.Den H vL wL →
              Fir.Shape.ValOk L.cert Fir.Shape.arrEnc (.data d) wL →
              ∀ y ∈ xs, ∃ wy, Own.Proof.Den H y wy ∧
                Fir.Shape.ValOk L.cert Fir.Shape.arrEnc e wy := by
            intro fuel
            induction fuel with
            | zero =>
              intro vL wL xs haux _ _ y hy
              cases vL with
              | ctor0 c => simp only [Own.RVal.asListAux] at haux; split at haux <;> cases haux; cases hy
              | lit _ | loc _ | erased => simp [Own.RVal.asListAux] at haux
            | succ fuel ih =>
              intro vL wL xs haux hdL hwL y hy
              cases vL with
              | ctor0 c => simp only [Own.RVal.asListAux] at haux; split at haux <;> cases haux; cases hy
              | lit _ | erased => simp [Own.RVal.asListAux] at haux
              | loc ℓ =>
                simp only [Own.RVal.asListAux] at haux
                cases hcl : H.cell? ℓ with
                | none => simp [hcl] at haux
                | some cell =>
                  cases cell with
                  | dead => simp [hcl] at haux
                  | live rc m bd =>
                    simp only [hcl] at haux
                    split at haux
                    · cases haux; cases hy
                    · split at haux
                      · rename_i hbc
                        have hbcEq : bd.ctor = consC := by simpa using hbc
                        rcases hbf : bd.fields with _ | ⟨hd, _ | ⟨tl, _ | ⟨_, _⟩⟩⟩
                        all_goals try simp [hbf] at haux
                        obtain ⟨rest, htl, rfl⟩ := haux
                        obtain ⟨r', m', b', hcl', hcase⟩ := Own.Proof.den_locN hdL
                        rw [hcl] at hcl'; cases hcl'
                        rcases hcase with ⟨_, _, rfl⟩ | ⟨_, ws', rfl, htlDen⟩
                        · cases hwL
                        rw [hbf] at htlDen
                        have htlF2 := Own.Proof.dens_of_toFirList (Nat.le_succ _) htlDen
                        cases hwL with
                        | data hD2 hmem2 hfs2 =>
                          rw [hD] at hD2; cases hD2
                          rw [hbcEq] at hmem2
                          have hflEq := hparts.checked.wf d D hD consC.key _ [e, .data d] hmem2 hconsM
                          subst hflEq
                          cases htlF2 with
                          | cons hhdD htlD =>
                            cases htlD with
                            | cons htlD2 hnilD =>
                              cases hnilD
                              cases hfs2 with
                              | cons hhdOk htlOk =>
                                cases htlOk with
                                | cons htlOk2 hnilOk =>
                                  rcases List.mem_cons.mp hy with rfl | hy'
                                  · exact ⟨_, hhdD, hhdOk⟩
                                  · exact ih tl _ rest htl htlD2 htlOk2 y hy'
                      · cases haux
          obtain ⟨wu, hdenU, hokU⟩ := hlistDenOk (H.size + 1) v0 w0 fs0 hal hden0 hw0Ok u hu
          obtain ⟨n, hn, hlt⟩ := valOk_natLt_natIn hdenU hokU heLe
          have hlit : u = .lit (.nat n) := by
            cases nc with
            | false => exact natIn_eq_lit_default hn
            | true =>
              cases pw with
              | w64 =>
                have hle63 := hofList rfl a0 rfl d e hs0 hle'
                  (by simpa [ArrayNative.arrOpKind] using hpk)
                obtain ⟨n', hn', hlt'⟩ := valOk_natLt_natIn hdenU hokU hle63
                rw [hn] at hn'; cases hn'
                exact natIn_lit_of_lt hn hlt'
              | _ =>
                exact natIn_lit_of_lt hn (Nat.lt_of_lt_of_le hlt (by
                  simp [ArrayNative.x86ToSrcWidth, Src.Width.size, Src.Width.bits]))
          subst hlit
          exact ⟨n, rfl, by cases pw <;> simpa [ArrayNative.x86ToSrcWidth, X86.Width.bits, Src.Width.bits, Src.Width.size] using hlt⟩
    | any | irr | nat | natLt _ | word _ | enum _ | fn _ _ | arr _ _ | inter _ _ =>
      simp [hs0] at hc


end ArrPrimStep

end IxCC.Cfg.Rc.Proof.Array
