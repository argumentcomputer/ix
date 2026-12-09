import IxCC.Cfg.Rc.Proof.Deep.Activation
import IxCC.Cfg.Rc.Proof.Physical.ReuseWrappers
import IxCC.Cfg.Rc.Proof.Physical.DropStep
import IxCC.Cfg.Rc.Proof.Physical.FrameTransport
import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedContinuation
import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedOperands
import IxCC.Cfg.Rc.Proof.Physical.Bridge.CtorTables
import IxCC.Own.Plain.Proof.Owned.DeepSteps
import IxCC.Own.Plain.Proof.Owned.DeepSteps2
import IxCC.Fir.Proof.Unfold

/-! # Physical Simulation Steps for `dropSlot`, `reuse`, and `reset` under Deep Uniqueness

Pairs the concrete native LIR reuse/reset wrappers (`ReuseWrappers.lean`) with
`deep_dropSlot_step`, `deep_reuse_step`, and `deep_reset_step` (`nc = false`). -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

open IxCC.Cfg.Rc.Native IxCC.Rt.Rc
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Rt.Rc.Procs IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx DeepCtx JCtx checkDeepCode)

private theorem generate_known_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {raw : RawLayout} {P : Program} (h : generate F bodies raw = some P) : P.base.known = F.known := by
  unfold generate at h
  cases he : entries F bodies (List.range F.size) with
  | none => simp [he] at h
  | some es =>
    simp only [he, bind, Option.bind, Option.some.injEq] at h
    subst P; rfl

private theorem ctorOk_of_validReuse_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {ctor : Fir.CtorInfo} {cls : Nat}
    (hct : Fir.CtorInfo.ofKey F.ctors ctor.key = some ctor)
    (hnz : F.known.natZero ≠ some ctor.key) (hns : F.known.natSucc ≠ some ctor.key)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls) :
    Rt.Proof.CtorOk (tablesOf P pairs) ctor := by
  have hgen := checkScopedProgramDeep_generate checked
  have hctors : P.base.ctors = F.ctors := generate_ctors hgen
  have hknown : P.base.known = F.known := generate_known_deep hgen
  obtain ⟨_, _, _, htag, _, _, _, _, _, _, _, _⟩ := validReuseCtor_full hvc
  refine ⟨by simpa [tablesOf, Raw.rawTables, Rt.Lower.tables, consumed, hctors] using hct, ?_, htag⟩
  simp [tablesOf, Raw.rawTables, Rt.Lower.tables, consumed, Rt.Lower.isNatKey, hknown, hnz, hns]

private theorem layout_ctor_at_index_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {ctor : Fir.CtorInfo} (hof : Fir.CtorInfo.ofKey F.ctors ctor.key = some ctor)
    (hpos : 0 < ctor.arity) :
    ∃ row, (layoutOf P).ctors[heapCtorIndex F.ctors ctor.key]? = some row ∧
      row.tag = ctor.tag ∧ row.arity = ctor.arity := by
  have hctors : P.base.ctors = F.ctors :=
    generate_ctors (checkScopedProgramDeep_generate checked)
  have hofP : Fir.CtorInfo.ofKey P.base.ctors ctor.key = some ctor := by rwa [hctors]
  obtain ⟨expected, hfind, _, harity, _⟩ := table_row hofP
  have hmem : expected ∈ (layoutOf P).ctors :=
    List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hfind, decide_eq_true (by omega)⟩
  have hkey : (expected.key == ctor.key) = true :=
    List.find?_some (p := fun r : Lam.CtorInfo => r.key == ctor.key) hfind
  have hisSome : ((layoutOf P).ctors.zipIdx.find? fun p => p.1.key == ctor.key).isSome := by
    rw [List.find?_isSome]
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨(expected, idx), ?_, hkey⟩
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp [hlt], by simp [hget]⟩
  cases hf : (layoutOf P).ctors.zipIdx.find? (fun p => p.1.key == ctor.key) with
  | none => simp [hf] at hisSome
  | some p =>
    obtain ⟨r, idx⟩ := p
    have hci : ctorIndex (layoutOf P) ctor.key = some idx := by simp [ctorIndex, hf]
    have hhi : heapCtorIndex F.ctors ctor.key = idx := by
      unfold heapCtorIndex
      have hlay : (layoutOf P).ctors = F.ctors.filter (fun c => decide (c.arity > 0)) := by
        simp [layoutOf, hctors]
      rw [← hlay, hf]; rfl
    obtain ⟨row, hrow, htag', harity', _⟩ := ctorIndex_binding hofP hpos hci
    exact ⟨row, by rwa [hhi], htag', harity'⟩

private theorem envRoots_cons_inv_deep {m : Src.NatMap RVal} {a : Nat} {l : List Nat} {xs : List RVal}
    (h : Own.Plain.EnvRoots m (a :: l) xs) :
    ∃ v xs', m.get? a = some v ∧ Own.Plain.EnvRoots m l xs' ∧ xs = v :: xs' := by
  simp only [Own.Plain.EnvRoots, List.map_cons, Own.evalArgs, Own.evalArg] at h
  cases hm : m.get? a with
  | none => simp [hm] at h
  | some v =>
    cases hl : Own.evalArgs m (l.map Fir.Arg.var) with
    | none => simp [hm, hl] at h
    | some xs' =>
      simp only [hm, hl, Option.some.injEq] at h
      exact ⟨v, xs', rfl, hl, h.symm⟩

private theorem envRoots_cons_deep {m : Src.NatMap RVal} {a : Nat} {l : List Nat} {v : RVal} {xs : List RVal}
    (hm : m.get? a = some v) (h : Own.Plain.EnvRoots m l xs) :
    Own.Plain.EnvRoots m (a :: l) (v :: xs) := by
  change Own.evalArgs m (l.map Fir.Arg.var) = some xs at h
  simp only [Own.Plain.EnvRoots, List.map_cons, Own.evalArgs, Own.evalArg, hm, h]

private theorem envRoots_perm_sameRefs_deep {m : Src.NatMap RVal} {p q : List Nat}
    (hp : p.Perm q) :
    ∀ {xs ys : List RVal}, Own.Plain.EnvRoots m p xs → Own.Plain.EnvRoots m q ys →
      Own.Plain.SameRefs xs ys := by
  induction hp with
  | nil =>
    intro xs ys hx hy
    have h1 := Own.Plain.EnvRoots.nil_inv hx
    have h2 := Own.Plain.EnvRoots.nil_inv hy
    subst h1; subst h2; intro _; rfl
  | cons a _ ih =>
    intro xs ys hx hy
    obtain ⟨v1, xs', hma1, hx', rfl⟩ := envRoots_cons_inv_deep hx
    obtain ⟨v2, ys', hma2, hy', rfl⟩ := envRoots_cons_inv_deep hy
    have hv : v1 = v2 := Option.some.inj (hma1.symm.trans hma2)
    subst hv
    have hs := ih hx' hy'
    intro l; simp only [refsIn, hs l]
  | swap a b rest =>
    intro xs ys hx hy
    obtain ⟨vb1, xs1, hmb1, hx1, rfl⟩ := envRoots_cons_inv_deep hx
    obtain ⟨va1, xs2, hma1, hx2, rfl⟩ := envRoots_cons_inv_deep hx1
    obtain ⟨va2, ys1, hma2, hy1, rfl⟩ := envRoots_cons_inv_deep hy
    obtain ⟨vb2, ys2, hmb2, hy2, rfl⟩ := envRoots_cons_inv_deep hy1
    have h1 : va1 = va2 := Option.some.inj (hma1.symm.trans hma2)
    have h2 : vb1 = vb2 := Option.some.inj (hmb1.symm.trans hmb2)
    subst h1; subst h2
    have hrest : xs2 = ys2 := Option.some.inj (hx2.symm.trans hy2)
    subst hrest
    intro l; simp only [refsIn]; omega
  | trans _ _ ih1 ih2 =>
    intro xs ys hx hy
    have hex : ∀ {l : List Nat} {zs : List RVal}, Own.Plain.EnvRoots m l zs →
        ∀ l', l.Perm l' → ∃ zs', Own.Plain.EnvRoots m l' zs' := by
      intro l zs hzs l' hperm
      induction hperm generalizing zs with
      | nil =>
        have h1 := Own.Plain.EnvRoots.nil_inv hzs; subst h1; exact ⟨[], rfl⟩
      | cons a _ ihp =>
        obtain ⟨v, zs', hma, hzs', rfl⟩ := envRoots_cons_inv_deep hzs
        obtain ⟨zs'', hz'⟩ := ihp hzs'
        exact ⟨v :: zs'', envRoots_cons_deep hma hz'⟩
      | swap a b rest =>
        obtain ⟨vb, zs1, hmb, h1, rfl⟩ := envRoots_cons_inv_deep hzs
        obtain ⟨va, zs2, hma, h2, rfl⟩ := envRoots_cons_inv_deep h1
        exact ⟨va :: vb :: zs2, envRoots_cons_deep hma (envRoots_cons_deep hmb h2)⟩
      | trans _ _ ihp1 ihp2 =>
        obtain ⟨z1, hz1⟩ := ihp1 hzs; exact ihp2 hz1
    rename_i hperm1 _
    obtain ⟨zm, hzm⟩ := hex hx _ hperm1
    have h1 := ih1 hx hzm
    have h2 := ih2 hzm hy
    intro l; exact (h1 l).trans (h2 l)

private theorem slotVals_erase_sameRefs_deep {Γ Γ' : Ctx} {rslots : Src.NatMap RVal}
    {slotVals slotVals' : List RVal} {s : Nat} {sv : RVal}
    (hs1 : ∃ keys, Own.Plain.Ctx.SlotKeys Γ keys ∧ Own.Plain.EnvRoots rslots keys slotVals)
    (hs2 : ∃ keys', Own.Plain.Ctx.SlotKeys Γ' keys' ∧ Own.Plain.EnvRoots (rslots.erase s) keys' slotVals')
    (hsv : rslots.get? s = some sv)
    (hscont : Γ.rset.contains s = true)
    (hrset : Γ'.rset = Γ.rset.erase s) :
    Own.Plain.SameRefs slotVals (sv :: slotVals') := by
  obtain ⟨skeys, hsk, hsroots⟩ := hs1
  obtain ⟨skeys', hsk', hsroots'⟩ := hs2
  obtain ⟨hsmem, hsk₁⟩ := hsk.erase hscont (Γ' := Γ') hrset
  obtain ⟨slotVals₁, hsroots₁_old, hssame⟩ := Own.Plain.EnvRoots.erase hsv hsroots hsmem
  have hsroots₁ : Own.Plain.EnvRoots (rslots.erase s) (skeys.erase s) slotVals₁ :=
    hsroots₁_old.congr (fun s' hs' => by
      have hne : s' ≠ s := (hsk.nodup.mem_erase_iff.mp hs').1
      simp [Src.NatMap.get?_erase, hne])
  have hperm : (skeys.erase s).Perm skeys' :=
    (List.perm_ext_iff_of_nodup hsk₁.nodup hsk'.nodup).mpr (fun s' => by
      rw [hsk₁.mem s', hsk'.mem s'])
  have hsr : Own.Plain.SameRefs slotVals₁ slotVals' :=
    envRoots_perm_sameRefs_deep hperm hsroots₁ hsroots'
  intro l; have h1 := hssame l; have h2 := hsr l; simp only [refsIn] at h1 ⊢; omega

private theorem bindParams_range_aux_deep : ∀ (n off : Nat) (env : Lir.Env) (ws : List Lir.Word)
    (hlen : ws.length = n),
    ∃ env', Lir.bindParams env ((List.range n).map (off + ·)) ws = some env' ∧
      (∀ r < off, env'[r]? = env[r]?) ∧
      (∀ j (hj : j < n), env'[off + j]? = some (ws[j]'(by omega)))
  | 0, off, env, [], _ => ⟨env, rfl, fun _ _ => rfl, fun _ hj => by omega⟩
  | 0, _, _, _ :: _, hlen => by simp at hlen
  | n + 1, _, _, [], hlen => by simp at hlen
  | n + 1, off, env, w :: ws, hlen => by
    have hrange : (List.range (n + 1)).map (off + ·) = off :: (List.range n).map (off + 1 + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro k _; dsimp only [Function.comp_apply]; omega
    obtain ⟨env', hbp, hkeep, hset⟩ :=
      bindParams_range_aux_deep n (off + 1) (env.insert off w) ws (by simpa using hlen)
    refine ⟨env', ?_, ?_, ?_⟩
    · rw [hrange]; simp only [Lir.bindParams]; exact hbp
    · intro r hr; rw [hkeep r (by omega), Lir.env_insert_ne _ _ (by omega)]
    · intro j hj
      cases j with
      | zero => rw [Nat.add_zero, hkeep off (by omega), Lir.env_insert_self]; rfl
      | succ j' =>
        have h1 := hset j' (by omega)
        rw [show off + (j' + 1) = off + 1 + j' by omega]; exact h1

private theorem bindParams_range_deep (n : Nat) (ws : List Lir.Word) (hlen : ws.length = n) :
    ∃ env, Lir.bindParams ({} : Lir.Env) (List.range n) ws = some env ∧
      (∀ j (hj : j < n), env[j]? = some (ws[j]'(by omega))) := by
  obtain ⟨env, hbp, _, hset⟩ := bindParams_range_aux_deep n 0 {} ws hlen
  refine ⟨env, by simpa using hbp, fun j hj => by simpa using hset j hj⟩

private theorem listRel_getElem_deep {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Rt.Proof.ListRel R xs ys →
      xs.length = ys.length ∧
      ∀ (j : Nat) (u : α), xs[j]? = some u → ∃ w, ys[j]? = some w ∧ R u w
  | [], [], .nil => ⟨rfl, fun _ _ h => by cases h⟩
  | x :: xs, y :: ys, .cons hxy hrel => by
    obtain ⟨hlen, hget⟩ := listRel_getElem_deep hrel
    refine ⟨by simp [hlen], ?_⟩
    intro j u hj
    cases j with
    | zero => simp at hj; subst hj; exact ⟨y, rfl, hxy⟩
    | succ j' => exact hget j' u hj

private theorem reusedHeap_size_deep (H : Heap) (l : Nat) (b' : Body) :
    (reusedHeap H l b').size = H.size + 1 := by
  unfold reusedHeap
  simp only [Own.Heap.alloc, Own.Heap.size, Array.size_push]
  have hs := setCell_size H l .dead
  simp only [Own.Heap.size] at hs; omega

private theorem reset_inv_deep {ctors : List Lam.CtorInfo} {K : Lam.Known} {Γ : Ctx}
    {s : Nat} {x : Fir.Var} {ctor : Fir.CtorInfo}
    {fields : List (Option Fir.Var)} {uniq : Bool} {xIsDun : Bool} {Γ' : Ctx}
    (h : Γ.reset ctors s x ctor fields uniq K xIsDun = .ok Γ') :
    Fir.CtorInfo.ofKey ctors ctor.key = some ctor ∧
    K.natZero ≠ some ctor.key ∧ K.natSucc ≠ some ctor.key ∧
    (∃ cls, Ctx.validReuseCtor ctor = some cls ∧
      Γ.rset.contains s = false ∧
      Γ.ctorOf.get? x = some ctor.key ∧
      fields.length = ctor.arity ∧
      Γ.isImm x = false ∧
      (uniq = true → Γ.isUniq x = true) ∧
      ∃ Γ₁ Γ₂, Γ.take x = .ok Γ₁ ∧
        Ctx.promoteResetFields Γ x ctor.key xIsDun 0 fields Γ₁ = .ok Γ₂ ∧
        Γ' = { Γ₂.release with rset := Γ₂.rset.insert s (cls, uniq) }) := by
  unfold Ctx.reset at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hct : (Fir.CtorInfo.ofKey ctors ctor.key == some ctor) with
  | false => simp [hct] at h
  | true =>
    simp only [hct, ↓reduceIte] at h
    have hct' : Fir.CtorInfo.ofKey ctors ctor.key = some ctor := beq_iff_eq.mp hct
    cases hnat : (K.natZero == some ctor.key || K.natSucc == some ctor.key) with
    | true => simp [hnat] at h
    | false =>
      simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
      have hnz : K.natZero ≠ some ctor.key := by intro he; simp [he] at hnat
      have hns : K.natSucc ≠ some ctor.key := by intro he; simp [he] at hnat
      cases hvc : Ctx.validReuseCtor ctor with
      | none => simp [hvc] at h
      | some cls =>
        simp only [hvc] at h
        cases hrs : Γ.rset.contains s with
        | true => simp [hrs] at h
        | false =>
          simp only [hrs, Bool.false_eq_true, ↓reduceIte] at h
          cases hco : (Γ.ctorOf.get? x == some ctor.key) with
          | false => simp [hco] at h
          | true =>
            simp only [hco, ↓reduceIte] at h
            have hco' : Γ.ctorOf.get? x = some ctor.key := beq_iff_eq.mp hco
            cases hfl : (fields.length == ctor.arity) with
            | false => simp [hfl] at h
            | true =>
              simp only [hfl, ↓reduceIte] at h
              have hfl' : fields.length = ctor.arity := beq_iff_eq.mp hfl
              cases him : Γ.isImm x with
              | true => simp [him] at h
              | false =>
                simp only [him, Bool.false_eq_true, ↓reduceIte] at h
                cases huq : (uniq && !Γ.isUniq x) with
                | true => simp [huq] at h
                | false =>
                  simp only [huq, Bool.false_eq_true, ↓reduceIte] at h
                  have huq' : uniq = true → Γ.isUniq x = true := by intro hu; subst hu; simpa using huq
                  cases ht : Γ.take x with
                  | error _ => simp [ht] at h
                  | ok Γ₁ =>
                    simp only [ht] at h
                    cases hprom : Ctx.promoteResetFields Γ x ctor.key xIsDun 0 fields Γ₁ with
                    | error _ => simp [hprom] at h
                    | ok Γ₂ =>
                      simp only [hprom, Except.ok.injEq] at h
                      exact ⟨hct', hnz, hns, cls, rfl, rfl, hco', hfl', rfl, huq', Γ₁, Γ₂, rfl, hprom, h.symm⟩

private theorem reuse_inv_deep {ctors : List Lam.CtorInfo} {K : Lam.Known} {Γ : Ctx}
    {x : Fir.Var} {s : Nat} {ctor : Fir.CtorInfo}
    {args : List Fir.Arg} {uniq : Bool} {Γ' : Ctx}
    (h : Γ.reuse ctors x s ctor args uniq K = .ok Γ') :
    Γ.known x = false ∧
    Fir.CtorInfo.ofKey ctors ctor.key = some ctor ∧
    K.natZero ≠ some ctor.key ∧ K.natSucc ≠ some ctor.key ∧
    (∃ cls slotUniq, Ctx.validReuseCtor ctor = some cls ∧
      args.length = ctor.arity ∧
      Γ.rset.get? s = some (cls, slotUniq) ∧
      (uniq = true → slotUniq = true) ∧
      ∃ Γ₂, ({ Γ with rset := Γ.rset.erase s } : Ctx).takeArgs args = .ok Γ₂ ∧
        Γ' = (Γ₂.addUniqOwn x).markDun x (slotUniq && Γ.allDun args)) := by
  unfold Ctx.reuse at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hkn : Γ.known x with
  | true => simp [hkn] at h
  | false =>
    simp only [hkn, Bool.false_eq_true, ↓reduceIte] at h
    cases hct : (Fir.CtorInfo.ofKey ctors ctor.key == some ctor) with
    | false => simp [hct] at h
    | true =>
      simp only [hct, ↓reduceIte] at h
      have hct' : Fir.CtorInfo.ofKey ctors ctor.key = some ctor := beq_iff_eq.mp hct
      cases hnat : (K.natZero == some ctor.key || K.natSucc == some ctor.key) with
      | true => simp [hnat] at h
      | false =>
        simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
        have hnz : K.natZero ≠ some ctor.key := by intro he; simp [he] at hnat
        have hns : K.natSucc ≠ some ctor.key := by intro he; simp [he] at hnat
        cases hvc : Ctx.validReuseCtor ctor with
        | none => simp [hvc] at h
        | some cls =>
          simp only [hvc] at h
          cases hal : (args.length == ctor.arity) with
          | false => simp [hal] at h
          | true =>
            simp only [hal, ↓reduceIte] at h
            have hal' : args.length = ctor.arity := beq_iff_eq.mp hal
            cases hrs : Γ.rset.get? s with
            | none => simp [hrs] at h
            | some pair =>
              obtain ⟨slotCls, slotUniq⟩ := pair
              simp only [hrs] at h
              cases hcm : (slotCls == cls) with
              | false => simp [hcm] at h
              | true =>
                simp only [hcm, ↓reduceIte] at h
                have hce : slotCls = cls := beq_iff_eq.mp hcm
                subst hce
                cases huq : (uniq && !slotUniq) with
                | true => simp [huq] at h
                | false =>
                  simp only [huq, Bool.false_eq_true, ↓reduceIte] at h
                  have huq' : uniq = true → slotUniq = true := by intro hu; subst hu; simpa using huq
                  cases ht : ({ Γ with rset := Γ.rset.erase s } : Ctx).takeArgs args with
                  | error _ => simp [ht] at h
                  | ok Γ₂ =>
                    simp only [ht, Except.ok.injEq] at h
                    exact ⟨rfl, hct', hnz, hns, slotCls, slotUniq, rfl, hal', rfl, huq', Γ₂, rfl, h.symm⟩

private theorem dropSlot_inv_deep {Γ : Ctx} {s : Nat} {Γ' : Ctx}
    (h : Γ.dropSlot s = .ok Γ') :
    Γ.rset.contains s = true ∧ Γ' = { Γ.release with rset := Γ.rset.erase s } := by
  unfold Ctx.dropSlot at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hc : Γ.rset.contains s with
  | false => simp [hc] at h
  | true => simp only [hc, ↓reduceIte, Except.ok.injEq] at h; exact ⟨rfl, h.symm⟩

private theorem heapHistory_reuseCell_deep {H H' : Heap} {l : Nat} {b' : Body}
    (hc : H.cell? l = some (.live 1 .dyn b'))
    {b'' : Body} (hrc : reuseCell H l b'' = some (.loc H.size, H'))
    (addresses : AddressMap) (address : Lir.Word) :
    H'.size = H.size + 1 ∧
    HeapHistory H.size addresses H'.size (placeFresh addresses H.size address) := by
  obtain ⟨_, rfl⟩ := reuseCell_of_some hc hrc
  refine ⟨reusedHeap_size_deep H l b'', ⟨by rw [reusedHeap_size_deep]; omega, ?_⟩⟩
  intro loc hlt; simp [placeFresh, Nat.ne_of_lt hlt]

private theorem envBounded_insert_deep {n : Nat} {env : Own.Env}
    (hb : Own.Plain.EnvBounded n env) {x : Nat} {v : RVal} (hv : Own.Plain.Bounded n v) :
    Own.Plain.EnvBounded n (env.insert x v) := by
  intro y u hy
  by_cases h : y = x
  · subst h; rw [Src.NatMap.get?_insert_self] at hy; cases hy; exact hv
  · rw [Src.NatMap.get?_insert_ne _ _ h] at hy; exact hb y u hy

private theorem fails_prefix_res_deep {α β : Type} {step : α → Sem.Step α β} {s s' : α} {c : Nat}
    (h : Sem.Star step s c s') (hf : Sem.Fails step s') : Sem.Fails step s :=
  let ⟨c', t, r, ht, hr⟩ := hf
  ⟨c + c', t, r, h.trans ht, hr⟩

private theorem promoteResetFieldsDun_pbrw {Γ0 : DeepCtx} {x : Fir.Var} {key : Key.CtorKey}
    {xIsDun : Bool} :
    ∀ (fs : List (Option Fir.Var)) {j : Nat} {Γ Γ' : DeepCtx},
      DeepCtx.promoteResetFieldsDun Γ0 x key xIsDun j fs Γ = .ok Γ' →
      Γ'.ctx.pbrw = Γ.ctx.pbrw
  | [], _, _, _, h => by simp only [DeepCtx.promoteResetFieldsDun, Except.ok.injEq] at h; rw [h]
  | none :: rest, _, _, _, h => promoteResetFieldsDun_pbrw rest h
  | some v :: rest, j, Γ, _, h => by
    unfold DeepCtx.promoteResetFieldsDun at h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases h1 : (v == x) with
    | true => simp [h1] at h
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : (Γ0.ctx.projOf.get? v == some (x, key, j)) with
      | false => simp [h2] at h
      | true =>
        simp only [h2, ↓reduceIte] at h
        cases h3 : Γ0.ctx.avail v with
        | false => simp [h3] at h
        | true =>
          simp only [h3, ↓reduceIte] at h
          have ih := promoteResetFieldsDun_pbrw rest h
          refine ih.trans ?_
          cases Γ.ctx.isImm v with
          | true => rfl
          | false => cases (xIsDun && (Γ.ctx.tokens v == 0) && !Γ.ctx.isPbrw v) <;> rfl

private theorem deepReset_pbrw {Γ Γ' : DeepCtx} {ctors : List Lam.CtorInfo} {s : Nat}
    {x : Fir.Var} {ctor : Fir.CtorInfo} {fields : List (Option Fir.Var)} {uniq : Bool}
    {known : Lam.Known} (h : Γ.reset ctors s x ctor fields uniq known = .ok Γ') :
    Γ'.ctx.pbrw = Γ.ctx.pbrw := by
  unfold DeepCtx.reset at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hct : (Fir.CtorInfo.ofKey ctors ctor.key == some ctor) with
  | false => simp [hct] at h
  | true =>
    simp only [hct, ↓reduceIte] at h
    cases hnat : (known.natZero == some ctor.key || known.natSucc == some ctor.key) with
    | true => simp [hnat] at h
    | false =>
      simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
      cases hvc : Own.Plain.Ctx.validReuseCtor ctor with
      | none => simp [hvc] at h
      | some cls =>
        simp only [hvc] at h
        cases hs : Γ.ctx.rset.contains s with
        | true => simp [hs] at h
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
          cases hco : (Γ.ctx.ctorOf.get? x == some ctor.key) with
          | false => simp [hco] at h
          | true =>
            simp only [hco, ↓reduceIte] at h
            cases hfl : (fields.length == ctor.arity) with
            | false => simp [hfl] at h
            | true =>
              simp only [hfl, ↓reduceIte] at h
              cases himm : Γ.ctx.isImm x with
              | true => simp [himm] at h
              | false =>
                simp only [himm, Bool.false_eq_true, ↓reduceIte] at h
                cases huq : (uniq && !Γ.ctx.isUniq x) with
                | true => simp [huq] at h
                | false =>
                  simp only [huq, Bool.false_eq_true, ↓reduceIte] at h
                  cases ht : Γ.take x with
                  | error _ => simp [ht] at h
                  | ok Γ₁ =>
                    simp only [ht] at h
                    obtain ⟨htc, _, _⟩ := DeepCtx.take_ctx ht
                    cases hprom : DeepCtx.promoteResetFieldsDun Γ x ctor.key (Γ.isDun x) 0 fields Γ₁ with
                    | error _ => simp [hprom] at h
                    | ok Γ₂ =>
                      simp only [hprom, Except.ok.injEq] at h
                      rw [← h]
                      exact (promoteResetFieldsDun_pbrw fields hprom).trans (Own.Plain.Ctx.take_weaker htc).pbrw

private theorem rewriteStmt_reuse_eq (l : Layout) (fs : DropDeep.FunSites)
    {x ci : Nat} {uniq : Bool} {as : List Lir.Arg} :
    StaticFree.rewriteStmt l fs (.call [x] (if uniq then l.reuseUWrapper ci else l.reuseWrapper ci) as) =
      .call [x] (if uniq then l.reuseUWrapper ci else l.reuseWrapper ci) as := by
  have hneDec : (if uniq then l.reuseUWrapper ci else l.reuseWrapper ci) ≠ l.decWrapper := by
    cases uniq <;>
      simp only [↓reduceIte, Bool.false_eq_true, Layout.reuseUWrapper, Layout.reuseWrapper,
        Layout.decWrapper, Layout.init, Layout.incProc] <;> omega
  have hgeU : l.resetUWrapper l.ctors.length ≤ (if uniq then l.reuseUWrapper ci else l.reuseWrapper ci) := by
    cases uniq <;>
      simp only [↓reduceIte, Bool.false_eq_true, Layout.reuseUWrapper, Layout.reuseWrapper,
        Layout.resetUWrapper, Layout.init, Layout.incProc] <;> omega
  unfold StaticFree.rewriteStmt
  cases as with
  | nil => rfl
  | cons a1 rest =>
    cases rest with
    | nil =>
      cases a1 with
      | v _ => simp [hneDec]
      | imm _ => rfl
    | cons a2 rest2 =>
      cases rest2 with
      | nil =>
        cases a1 with
        | imm _ => rfl
        | v _ =>
          cases a2 with
          | v _ => rfl
          | imm _ =>
            have hbf : (decide (l.resetUWrapper 0 ≤ (if uniq then l.reuseUWrapper ci else l.reuseWrapper ci)) &&
                decide ((if uniq then l.reuseUWrapper ci else l.reuseWrapper ci) < l.resetUWrapper l.ctors.length)) = false := by
              rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; exact .inr (by omega)
            simp [hbf]
      | cons _ _ => cases a1 <;> cases a2 <;> rfl

private theorem rewriteStmt_reset_false_eq (l : Layout) (fs : DropDeep.FunSites)
    {slotReg x ci : Nat} {maskWord : Lir.Word} (hci : ci < l.ctors.length) :
    StaticFree.rewriteStmt l fs (.call [slotReg] (l.resetWrapper ci) [.v x, .imm maskWord]) =
      .call [slotReg] (l.resetWrapper ci) [.v x, .imm maskWord] := by
  unfold StaticFree.rewriteStmt
  have hbf : (decide (l.resetUWrapper 0 ≤ l.resetWrapper ci) &&
      decide (l.resetWrapper ci < l.resetUWrapper l.ctors.length)) = false := by
    rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]
    exact .inl (by simp only [Layout.resetUWrapper, Layout.resetWrapper, Layout.init, Layout.incProc]; omega)
  simp [hbf]

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
  {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
  {sites : DropDeep.ProgramSites}

/-- **Drop a reset slot** (`.dropSlot s k`) under `DeepOwnedState`:
* when `sites` classifies `sourceFunction.vars + s` as `.freeLeaf`, executes count-free
  `Rt.Rc.Gen.freeLeaf` (zero live-cell refcount reads/writes, 0 charges);
* when `sites` leaves it `.dynamic`, executes standard `decrementWrapper` → `Rt.Rc.Gen.dec`. -/
theorem deep_physical_dropSlot
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {s : Nat} {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.dropSlot s k)
      borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdrop, typed⟩ := Own.Plain.checkDeepCode_dropSlot before.typed
  obtain ⟨hdropC, _⟩ := Own.Plain.DeepCtx.dropSlot_ctx hdrop
  obtain ⟨hscont, hΓ'eq⟩ := dropSlot_inv_deep hdropC
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by rw [hΓ'eq]; rfl
  obtain ⟨sv, H', slotVals', hsv, hev, state, hreach, hiso⟩ :=
    Own.Plain.deep_dropSlot_step before.owned hdrop
  obtain ⟨fd, scope, params, acc, nextB, first, lo, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let slotBase := sourceFunction.vars
  have head : source.rest = marker P.base.size first (.dec (slotBase + s)) ::
      Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) := by
    simpa only [skeleton, Cfg.Proof.spine, markerRhs_eq] using cursor
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have member : marker P.base.size first (.dec (slotBase + s)) ∈
      (acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.dropSlot s k) F.ctors slotBase)) := by
    simp [skeleton, Cfg.Proof.spine, markerRhs_eq]
  have markerBound : funcFirst bodies source.fn sourceFunction ≤ first :=
    (checked_marker_bounds_deep admission.gate range sourceLookup lookup blockLookup
      member (reserved_marker P.base.size first (.dec (slotBase + s)))
      (decode_marker P.base.size first (.dec (slotBase + s)))).1
  have frameLookup : source.env.get? (slotBase + s) = some sv := slotSub s sv hsv
  have hsrcLt : source.fn < P.base.size := consumed_lookup_lt admission.consuming before.frame.lookup
  have consuming : consume P (layoutOf P) (marker P.base.size first (.dec (slotBase + s))) =
      .ok (.bind first (.fir (.call (P.base.size + 1) [.var (slotBase + s)]))) :=
    IxCC.Cfg.Rc.Proof.Physical.Bridge.consume_decrement P (layoutOf P) first (slotBase + s)
  have outside : P.base.size ≤ P.base.size + 1 := Nat.le_add_right _ 1
  have noRaw := before.frame.cursor.noRaw head consuming admission.rawOk hsrcLt
    (rawFnInstr_runtime outside)
  have liveOperand : ¬ Rt.Proof.Fused (tablesOf P pairs) function (slotBase + s) :=
    consumed_call_live before.frame.cursor head consuming before.frame.lookup (.var (slotBase + s))
      (by simp) (slotBase + s) rfl
  obtain ⟨svWord, hsvWord, hreg⟩ := (before.frame.fused noRaw).word frameLookup liveOperand
  let lp := Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main
  rcases Public.Spec.deepStage_cursor_call (sites := sites) hsrcLt before.frame.cursor head
      consuming memory context callers with success | failure
  · obtain ⟨operands, nativeFunction, block, lowered, functionLookup, blockLookupLir,
      position, stmtRaw, continuation⟩ := success
    have operandsKnown : Rt.Lower.operands source.fn [.var (slotBase + s)] =
        .ok (some [.v (slotBase + s)]) := rfl
    rw [operandsAt_runtime admission.consuming outside, operandsKnown] at lowered
    cases lowered
    have hsrSlots := slotVals_erase_sameRefs_deep before.owned.flat.slotRoots state.flat.slotRoots
      hsv hscont (by rw [hΓ'eq])
    have hsrAll : Own.Plain.SameRefs (roots ++ slotVals) (sv :: (roots ++ slotVals')) := by
      intro l; have h1 := hsrSlots l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
    have hreadySplit : Gen.AllocatorReady maxClass H addresses memory
        (fun k => holdRoots external (roots ++ slotVals') k + refsIn k [sv])
        context base bump limit slots lists := by
      have heq : holdRoots external (roots ++ slotVals) =
          fun k => holdRoots external (roots ++ slotVals') k + refsIn k [sv] := by
        funext k; have h1 := hsrAll k; simp only [holdRoots, refsIn] at h1 ⊢; omega
      rw [← heq]; exact heap.ready
    let cont : Lir.Frame := { target with pos := target.pos + 1, dsts := [first] }
    have hfinish : ∀ (mem' : X86.Memory) (slots' : List Slot) (lists' : Nat → List Lir.Word)
        (cost : Nat),
        dropAll H [sv] = some H' →
        Gen.AllocatorReady maxClass H' addresses mem' (holdRoots external (roots ++ slotVals'))
          context base bump limit slots' lists' →
        Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context, stack := target :: callers } cost
          { mem := mem', ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } →
        DeepResultAt P pairs lp H addresses external context base limit regionBytes clock
          { mem := memory, ctx := context, stack := target :: callers } callers
          (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode k))
          F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies) := by
      intro mem' slots' lists' cost hda hready' htrace
      have hsize : H'.size = H.size := dropAll_size H [sv] hda
      have hbalSplit : Balance H (holdRoots external (roots ++ slotVals')) [sv] :=
        balance_hold.mp (hsrAll.balance before.owned.flat.counts)
      have hok' : HeapOk H' := by
        obtain ⟨H₃, hda₃, _, hok₃⟩ := dropAll_heapOk H [sv] hbalSplit heap.ordered
        rw [hda] at hda₃; cases hda₃; exact hok₃
      have heap' : HeapState P pairs H' addresses mem' external (roots ++ slotVals')
          context base bump limit regionBytes slots' lists' :=
        ⟨hready', hok', heap.compatible.dropAll H [sv] hda, heap.extent⟩
      have afterLayout : AtSlot slotBase F P
          { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
          ownedEnv ownedJoins k (rslots.erase s) :=
        ⟨fd, scope, params, marker P.base.size first (.dec (slotBase + s)) :: acc, nextB, first + 1,
          lo, lookup, range, impl_after_dropSlot layout, rfl, sub, below, loSlot,
          slotSub.erase s, scopedNames, vb, rc, joins⟩
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H' addresses external
          live Γ' Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
          { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
          borrows uniqs duns retUniq retDun iso (rslots.erase s) slotVals' jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) slotBase (sites.getD source.fn {}) :=
        ⟨state, typed, afterLayout,
          ⟨before.frame.lookup, continuation.withEnvs source.env (target.env.insert first 1) [],
            ((before.frame.fused noRaw).marker markerBound 1).ofFused, RawWords.of_noRaw noRaw,
            by rw [hsize]; exact before.frame.bounded, before.frame.compatible⟩,
          before.scope, rfl,
          consumed_call_done before.frame.lookup before.frame.cursor head consuming source.env,
          before.sitesOk.2 Γ' hdrop, hpbrwEq ▸ before.sitesStack⟩
      have history : HeapHistory H.size addresses H'.size addresses := ⟨by omega, fun _ _ => rfl⟩
      exact DeepResultAt.prefix htrace hreach hiso history (by omega)
        (next H' addresses external retUniq retDun iso (rslots.erase s) slotVals' jUniqs jDuns
          live Γ' Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction function
          { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
          { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
          mem' context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
    have hdecBranch :
        block.body[target.pos]'position = .call [first] (P.base.size + 1) [.v (slotBase + s)] →
        DeepResultAt P pairs lp H addresses external context base limit regionBytes clock
          { mem := memory, ctx := context, stack := target :: callers } callers
          (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode k))
          F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies) := by
      intro statement
      obtain ⟨wrapLookup, decLookup⟩ :=
        Public.Spec.deepStage_decrement_runtime P sites (Public.Spec.rawSource config P pairs) main
      have henterWrap : Lir.enter lp (P.base.size + 1) [svWord] =
          some { fn := P.base.size + 1, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 svWord } := by
        simp [Lir.enter, lp, wrapLookup, decrementWrapper, Lir.bindParams]
      have hcallWrap := Lir.step_call (p := lp) (mem := memory) (ctx := context) (rest := callers)
        (fr := target) functionLookup blockLookupLir position statement
        (vs := [svWord]) (by simp [Lir.evalArgs, Lir.Arg.eval, hreg]) henterWrap
      have henterDec : Lir.enter lp (layoutOf P).decProc [svWord] =
          some { fn := (layoutOf P).decProc, label := 0, pos := 0, env := Gen.decEnv svWord } := by
        simp [Lir.enter, lp, decLookup, Gen.dec, Lir.bindParams, Gen.decEnv]
      let wrapAfterDec : Lir.Frame :=
        { fn := P.base.size + 1, label := 0, pos := 1, env := ({} : Lir.Env).insert 0 svWord, dsts := [] }
      have hwrapBlk0 : (decrementWrapper (layoutOf P).decProc).blocks[0]? =
          some { body := #[.call [] (layoutOf P).decProc [.v 0]], term := .ret [.imm 1] } := rfl
      have hcallDec := Lir.step_call (p := lp) (mem := memory) (ctx := context) (rest := cont :: callers)
        (fr := { fn := P.base.size + 1, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 svWord })
        wrapLookup hwrapBlk0 (by simp) rfl (vs := [svWord])
        (by simp [Lir.evalArgs, Lir.Arg.eval]) henterDec
      obtain ⟨H₂, mem', slots', lists', chDec, hda, hready', hdecTrace⟩ :=
        hreadySplit.release_caller_ready svWord hsvWord lp (layoutOf P).decProc decLookup
          wrapAfterDec (cont :: callers) rfl
      have hHeq : H' = H₂ := by
        simp only [Own.Plain.evalDropVal, hda, Sem.Result.ofOption, Sem.Result.ok.injEq] at hev
        exact hev.symm
      subst hHeq
      have hretWrap := Lir.step_ret_caller (p := lp) (vals := [1]) (ρ := target.env.insert first 1)
        (mem := mem') (ctx := context) (fr := wrapAfterDec) (caller := cont) (rest' := callers)
        wrapLookup hwrapBlk0 (by simp [wrapAfterDec]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval]) (by simp [cont, Lir.bindParams])
      have htrace : Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context, stack := target :: callers } (1 + (1 + chDec))
          { mem := mem', ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } := by
        have hjoin := (Sem.Star.single (Lir.semStep_next.mpr hcallWrap)).trans
          ((Sem.Star.single (Lir.semStep_next.mpr hcallDec)).trans
            (hdecTrace.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))))
        simpa [cont, wrapAfterDec, Nat.add_assoc] using hjoin
      exact hfinish mem' slots' lists' (1 + (1 + chDec)) hda hready' htrace
    cases hsite : (sites.getD source.fn {}).decs.get? (slotBase + s) with
    | none =>
      exact hdecBranch (by
        have hdecEq : P.base.size + 1 = (layoutOf P).decWrapper := rfl
        simpa [StaticFree.rewriteStmt, hdecEq, hsite] using stmtRaw)
    | some kind =>
      cases kind with
      | dynamic =>
        exact hdecBranch (by
          have hdecEq : P.base.size + 1 = (layoutOf P).decWrapper := rfl
          simpa [StaticFree.rewriteStmt, hdecEq, hsite] using stmtRaw)
      | freeDeep =>
        exact absurd hsite before.sitesOk.1
      | freeLeaf =>
        -- Count-free leaf slot drop via `Rt.Rc.Gen.freeLeaf`!
        have statement : block.body[target.pos]'position =
            .call [first] (layoutOf P).freeLeafProc [.v (slotBase + s)] := by
          have hdecEq : P.base.size + 1 = (layoutOf P).decWrapper := rfl
          simpa [StaticFree.rewriteStmt, hdecEq, hsite] using stmtRaw
        have hleaf : ∀ l, sv = .loc l →
            ∃ b, H.cell? l = some (.live 1 .dyn b) ∧ ∀ j, refsIn j b.fields = 0 := by
          intro l hsvLoc
          cases hrs : Γ.ctx.rset.get? s with
          | none => simp [Src.NatMap.contains, hrs] at hscont
          | some p =>
            obtain ⟨cls, slotUniq⟩ := p
            obtain ⟨sv0, hsv0, hcase⟩ := before.owned.flat.rsetOk s cls slotUniq hrs
            have : sv0 = sv := Option.some.inj (hsv0.symm.trans hsv); subst sv0
            rcases hcase with ⟨hEq, _⟩ | ⟨l', b, hEq, hcl, _, hbfErased, _, _, _⟩
            · rw [hEq] at hsvLoc; cases hsvLoc
            · rw [hEq] at hsvLoc; cases hsvLoc
              refine ⟨b, hcl, fun j => ?_⟩
              rw [hbfErased]
              induction b.ctor.arity with
              | zero => rfl
              | succ m ih => simp [List.replicate, refsIn, ih]
        have hflLookup := Public.Spec.deepStage_freeLeafProc P sites
          (Public.Spec.rawSource config P pairs) main
        have henterLeaf : Lir.enter lp (layoutOf P).freeLeafProc [svWord] =
            some { fn := (layoutOf P).freeLeafProc, label := 0, pos := 0, env := Gen.decEnv svWord } := by
          simp [Lir.enter, lp, hflLookup, Gen.freeLeaf, Lir.bindParams, Gen.decEnv]
        have hcallLeaf := Lir.step_call (p := lp) (mem := memory) (ctx := context) (rest := callers)
          (fr := target) functionLookup blockLookupLir position statement
          (vs := [svWord]) (by simp [Lir.evalArgs, Lir.Arg.eval, hreg]) henterLeaf
        obtain ⟨H₂, mem', slots', lists', hda, hready', hleafTrace⟩ :=
          freeLeaf_caller_ready hreadySplit svWord hsvWord hleaf lp (layoutOf P).freeLeafProc
            hflLookup cont callers rfl
        have hHeq : H' = H₂ := by
          simp only [Own.Plain.evalDropVal, hda, Sem.Result.ofOption, Sem.Result.ok.injEq] at hev
          exact hev.symm
        subst hHeq
        have htrace : Sem.Star (Lir.semStep lp)
            { mem := memory, ctx := context, stack := target :: callers } 1
            { mem := mem', ctx := context,
              stack := { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } :: callers } := by
          simpa [cont] using (Sem.Star.single (Lir.semStep_next.mpr hcallLeaf)).trans hleafTrace
        exact hfinish mem' slots' lists' 1 hda hready' htrace
  · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
        ({ mem := memory, ctx := context, stack := target :: callers } : Lir.State) := by
      have hr := before.running; cases target; simp_all [Lir.atState]
    rw [same] at failure
    exact DeepResultAt.of_fails failure

/-- **Reuse a reset slot** (`.reuse x s ctor args uniq k`) under `DeepOwnedState`. -/
theorem deep_physical_reuse
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} {s : Nat} {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool}
    {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.reuse x s ctor args uniq k)
      borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] at scopeFacts
  obtain ⟨freshBool, _, bodyScope⟩ := scopeFacts
  have fresh : x ∉ live := by simpa using freshBool
  obtain ⟨Γ', hreuse, typed⟩ := Own.Plain.checkDeepCode_reuse before.typed
  obtain ⟨hreuseC, _, slotUniqD, Γ₂_deep, _, _, ht_deep, hΓ'deep⟩ := Own.Plain.DeepCtx.reuse_ctx hreuse
  have hctxEq' : Γ'.ctx = (Γ₂_deep.ctx.addUniqOwn x).markDun x (slotUniqD && Γ.ctx.allDun args) := by
    rw [hΓ'deep]
  obtain ⟨_, hct, hnz, hns, cls, slotUniq, hvc, halen, hrs, huq, Γ₂, ht, hΓ'eq⟩ :=
    reuse_inv_deep hreuseC
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
    rw [hctxEq']
    obtain ⟨htc, _⟩ := Own.Plain.DeepCtx.takeArgsCheckDun_ctx ht_deep
    exact (Own.Plain.Ctx.takeArgs_weaker htc).pbrw
  obtain ⟨hpos, _, _, htag, hnsc, hnobj, hfk, _, _, hclsLay, _, _⟩ := validReuseCtor_full hvc
  let Γ₁ : Ctx := { Γ.ctx with rset := Γ.ctx.rset.erase s }
  have htinv₁ : Own.Plain.TakeInv H Γ₁ sourceEnv ownedEnv roots := by
    obtain ⟨toks0, htok0, hroots0⟩ := before.owned.flat.roots
    exact ⟨before.owned.flat.den, ⟨toks0, htok0.same rfl rfl, hroots0⟩, before.owned.flat.immOk⟩
  obtain ⟨vs, logical, owned₁, ownArgs, sourceArgs, den, _, hrefsOwned, _⟩ :=
    Own.Plain.takeArgs_sem htinv₁ ht
  have hvlen : vs.length = ctor.arity := (Own.evalArgs_length ownedEnv ownArgs).trans halen
  have hllen : logical.length = ctor.arity := den.length.symm.trans hvlen
  have hfirRhs : Fir.evalRhs F sourceEnv (.ctor ctor args) = .ok (.ctor ctor logical) := by
    rw [Fir.evalRhs_ctor, sourceArgs]; simp [Sem.Result.ofOption, hllen]
  rw [Fir.eval_bind_ctor, hfirRhs]; simp only [Sem.Result.bind_ok]
  obtain ⟨sv, v, H', owned', slotVals', hsv, hev, state, hreach, hiso⟩ :=
    Own.Plain.deep_reuse_step before.owned fresh hreuse hfirRhs
  obtain ⟨fd, scope, params, acc, nextB, first, lo, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let slotBase := sourceFunction.vars
  simp only [names, Bool.and_eq_true, decide_eq_true_eq] at scopedNames
  simp only [varsBelow, Bool.and_eq_true, decide_eq_true_eq] at vb
  simp only [reuseCtorsOk, Bool.and_eq_true, decide_eq_true_eq] at rc
  let ci := heapCtorIndex F.ctors ctor.key
  let ins := reuseMarker P.base.size x (slotBase + s) ci uniq args
  let tail := Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase)
  have head : source.rest = ins :: tail := cursor
  have xReal : x < funcFirst bodies source.fn sourceFunction := by
    obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
    have hfb := checked_source_bounds_deep admission.gate range sourceLookup lookup
    have heach := (functionBounds_block hfb blockLookup).2.1
    have hmem : ins ∈ acc.reverse ++ Cfg.Proof.spine
        (skeleton P.base.size first (.reuse x s ctor args uniq k) F.ctors slotBase) := by
      simp [ins, ci, reuseMarker, skeleton, Cfg.Proof.spine]
    have hbd := List.all_eq_true.mp heach _ hmem
    have hnr : reserved P.base.size ins = false := by simp [ins, reuseMarker, reserved]
    have hir : isReuseOp P.base.size ins = true := by simp [ins, reuseMarker, isReuseOp]
    have hdr : decodeReset P.base.size ins = none := by simp [ins, reuseMarker, decodeReset]
    have hdu : decodeReuse P.base.size ins = some (x, slotBase + s, ci, uniq, args) := by
      cases uniq <;> simp [ins, reuseMarker, decodeReuse]
    simp only [instrBound, hnr, hir, hdr, hdu, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hbd
    exact hbd.1.1
  obtain ⟨row, hrow, htagRow, harityRow⟩ := layout_ctor_at_index_deep admission.gate hct hpos
  obtain ⟨actual, _, hcons0, _, _⟩ := before.frame.cursor.next head
  have hactEq := consume_reuse_of hcons0 hrow
  subst hactEq
  let callee := if uniq then (layoutOf P).reuseUWrapper ci else (layoutOf P).reuseWrapper ci
  have consuming : consume P (layoutOf P) ins =
      .ok (.bind x (.fir (.call callee (.var (slotBase + s) :: args)))) := hcons0
  have outside : P.base.size ≤ callee := by
    cases uniq <;> simp only [callee, ↓reduceIte, Bool.false_eq_true, Layout.reuseUWrapper,
      Layout.reuseWrapper, Layout.init, Layout.incProc, layoutOf] <;> omega
  have hsrcLt : source.fn < P.base.size := consumed_lookup_lt admission.consuming before.frame.lookup
  have noRaw := before.frame.cursor.noRaw head consuming admission.rawOk hsrcLt
    (rawFnInstr_runtime outside)
  have liveArgs := consumed_call_live before.frame.cursor head consuming before.frame.lookup
  have hframeArgs : Own.evalArgs source.env (.var (slotBase + s) :: args) = some (sv :: vs) := by
    simp only [Own.evalArgs, Own.evalArg, slotBase, slotSub s sv hsv, Cfg.Proof.evalArgs_sub sub ownArgs]
  let lp := Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main
  obtain ⟨hreuseWrap, hreuseUWrap, hallocProc⟩ :=
    Public.Spec.deepStage_reuse_runtime P sites (Public.Spec.rawSource config P pairs) main ci hrow
      (by rw [harityRow, htagRow]; exact hclsLay)
  rw [harityRow, htagRow] at hreuseWrap hreuseUWrap hallocProc
  have hcalleeFn : lp.funcs[callee]? = some (if uniq
      then mkReuseUWrapper (CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkReuseWrapper ((layoutOf P).allocProc ci) (CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    cases uniq <;> simpa [callee] using (by first | exact hreuseUWrap | exact hreuseWrap)
  rcases Public.Spec.deepStage_cursor_call (sites := sites) hsrcLt before.frame.cursor head
      consuming memory context callers with success | failure
  · obtain ⟨operands, nativeFunction, block, lowered, functionLookup, blockLookupLir,
      position, stmtRaw, continuation⟩ := success
    have statement : block.body[target.pos]'position = .call [x] callee operands := by
      simpa [callee, rewriteStmt_reuse_eq] using stmtRaw
    rw [operandsAt_runtime admission.consuming outside] at lowered
    obtain ⟨words, hevalWords, hrelWords, _⟩ :=
      fused_operands_words (before.frame.fused noRaw) lowered liveArgs hframeArgs
    obtain ⟨hwlen, hgetWord⟩ := listRel_getElem_deep hrelWords
    have hwsLen : words.length = ctor.arity + 1 := by simp at hwlen; omega
    obtain ⟨wrapEnv, hbindWrap, hwrapGet⟩ := bindParams_range_deep (ctor.arity + 1) words hwsLen
    have henter : Lir.enter lp callee words = some { fn := callee, label := 0, pos := 0, env := wrapEnv } := by
      cases uniq <;>
        simp [Lir.enter, hcalleeFn, mkReuseUWrapper, mkReuseWrapper, CellLayout.ofFields, hbindWrap]
    let cont : Lir.Frame := { target with pos := target.pos + 1, dsts := [x] }
    have hcall := Lir.step_call (p := lp) (mem := memory) (ctx := context) (rest := callers)
      (fr := target) functionLookup blockLookupLir position statement hevalWords henter
    have hsvRel : valueWord addresses sv = some (words[0]'(by omega)) := by
      obtain ⟨w0, hw0, hvw0⟩ := hgetWord 0 sv rfl
      rw [List.getElem?_eq_getElem (by omega : 0 < words.length)] at hw0
      cases hw0; exact hvw0
    have hwrap0 : wrapEnv[0]? = some (words[0]'(by omega)) := hwrapGet 0 (by omega)
    let argWords : Nat → Lir.Word := fun j => words[j + 1]!
    have hwrapArgs : ∀ j < ctor.arity, wrapEnv[j + 1]? = some (argWords j) := by
      intro j hj
      have hj1 : j + 1 < words.length := by omega
      simpa [argWords, hj1] using hwrapGet (j + 1) (by omega)
    have hargVals : ∀ j u, vs[j]? = some u → valueWord addresses u = some (argWords j) := by
      intro j u hj
      have hjLt : j < ctor.arity := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
      obtain ⟨wj, hwj, hvwj⟩ := hgetWord (j + 1) u (by simpa using hj)
      have hj1 : j + 1 < words.length := by omega
      rw [List.getElem?_eq_getElem hj1] at hwj
      cases hwj; simpa [argWords, hj1] using hvwj
    have hframeOnlyArgs : Own.evalArgs source.env args = some vs := Cfg.Proof.evalArgs_sub sub ownArgs
    have hfieldBounds := before.frame.bounded.args args hframeOnlyArgs
    have hbodyOk : BodyOk H.size { ctor, fields := vs } :=
      ⟨hvlen, hpos, fun loc hm => hfieldBounds (.loc loc) hm⟩
    have hliveOnlyArgs : ∀ a ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (tablesOf P pairs) function) a :=
      fun a ha => liveArgs a (List.mem_cons_of_mem _ ha)
    have hbodyCtorOk : BodyCtorOk (tablesOf P pairs) { ctor, fields := vs } :=
      ⟨ctorOk_of_validReuse_deep admission.gate hct hnz hns hvc,
        by simp [Fir.CtorInfo.fieldless]; omega,
        before.frame.compatible.args hliveOnlyArgs hframeOnlyArgs⟩
    have hscont : Γ.ctx.rset.contains s = true := by simp [Src.NatMap.contains, hrs]
    have hrset' : Γ'.ctx.rset = Γ.ctx.rset.erase s := by
      rw [hctxEq']
      obtain ⟨htc, _⟩ := Own.Plain.DeepCtx.takeArgsCheckDun_ctx ht_deep
      have hr2 := (Own.Plain.Ctx.takeArgs_weaker htc).rset
      simpa [Own.Plain.Ctx.markDun, Own.Plain.Ctx.addUniqOwn] using hr2
    have hsrSlots := slotVals_erase_sameRefs_deep before.owned.flat.slotRoots state.flat.slotRoots
      hsv hscont hrset'
    obtain ⟨sv0, hsv0, hsvCase⟩ := before.owned.flat.rsetOk s cls slotUniq hrs
    have hEqSv : sv0 = sv := Option.some.inj (hsv0.symm.trans hsv)
    subst hEqSv
    rcases hsvCase with ⟨rfl, hsluF⟩ | ⟨l, b, rfl, hcl, hvcb, hbfErased, _, _, _⟩
    · -- Fallback allocation on `.erased` (`uniq = false`).
      have huqF : uniq = false := by
        cases hu : uniq with
        | false => rfl
        | true => exact absurd (huq hu) (by simp [hsluF])
      subst huqF
      simp only [Bool.false_eq_true, ↓reduceIte] at hcalleeFn
      have hw0Eq : words[0]'(by omega) = 1 := Option.some.inj (hsvRel.symm.trans rfl)
      rw [hw0Eq] at hwrap0
      have hsrReady : Own.Plain.SameRefs (roots ++ slotVals) (vs ++ (owned₁ ++ slotVals')) := by
        intro k; have h1 := hrefsOwned k; have h2 := hsrSlots k
        simp only [refsIn_append, refsIn, reduceCtorEq, ↓reduceIte] at h1 h2 ⊢; omega
      have hreadySplit : Gen.AllocatorReady maxClass H addresses memory
          (fun k => holdRoots external (owned₁ ++ slotVals') k + refsIn k vs)
          context base bump limit slots lists := by
        have heq : holdRoots external (roots ++ slotVals) =
            fun k => holdRoots external (owned₁ ++ slotVals') k + refsIn k vs := by
          funext k; have h1 := hsrReady k; simp only [holdRoots, refsIn_append] at h1 ⊢; omega
        rw [← heq]; exact heap.ready
      rcases reuse_wrapper_fallback_exec hcalleeFn hallocProc hreadySplit hvc hvlen hwrap0
          hwrapArgs hargVals cont callers rfl with
        ⟨address, bump', mem', slots', lists', hreadyOut, hwrapTrace⟩ | hfail
      · have hnotfl : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
        have hevEq : v = (H.alloc .rc { ctor, fields := vs }).1 ∧
            H' = (H.alloc .rc { ctor, fields := vs }).2 := by
          simp only [Own.Plain.evalReuseVal, ownArgs, hnotfl, Bool.not_false, hvlen,
            decide_true, Bool.and_self, ↓reduceIte, Bool.false_eq_true, Sem.Result.ok.injEq] at hev
          exact ⟨(congrArg Prod.fst hev).symm, (congrArg Prod.snd hev).symm⟩
        obtain ⟨rfl, rfl⟩ := hevEq
        have hbalOut : Balance (H.alloc .rc { ctor, fields := vs }).2 external
            ((H.alloc .rc { ctor, fields := vs }).1 :: (owned₁ ++ slotVals')) := by
          have hb := Gen.balance_idle.mp hreadyOut.idle.balance
          intro k; have h1 := hb k
          simp only [holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
        have hsrOut : Own.Plain.SameRefs (owned' ++ slotVals')
            ((H.alloc .rc { ctor, fields := vs }).1 :: (owned₁ ++ slotVals')) :=
          balance_sameRefs state.flat.counts hbalOut
        have hreadyFinal : Gen.AllocatorReady maxClass (H.alloc .rc { ctor, fields := vs }).2
            (placeFresh addresses H.size address) mem' (holdRoots external (owned' ++ slotVals'))
            context base bump' limit slots' lists' := by
          have heq : (fun k => holdRoots external (owned₁ ++ slotVals') k +
              refsIn k [(H.alloc .rc { ctor, fields := vs }).1]) =
              holdRoots external (owned' ++ slotVals') := by
            funext k; have h1 := hsrOut k
            simp only [holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
          rwa [← heq]
        have htrace : Sem.Star (Lir.semStep lp)
            { mem := memory, ctx := context, stack := target :: callers } 2
            { mem := mem', ctx := context,
              stack := { target with pos := target.pos + 1, env := target.env.insert x address, dsts := [] } :: callers } := by
          simpa [cont] using (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans hwrapTrace
        have hbounds' : Own.Plain.EnvBounded (H.alloc .rc { ctor, fields := vs }).2.size
            (source.env.insert x (H.alloc .rc { ctor, fields := vs }).1) :=
          envBounded_insert_deep (before.frame.bounded.mono (by simp [Own.Heap.alloc, Own.Heap.size]))
            (by simp [Own.Plain.Bounded, Own.Heap.alloc, Own.Heap.size])
        have afterLayout : AtSlot slotBase F P { source with rest := tail, env := source.env.insert x (H.alloc .rc { ctor, fields := vs }).1 }
            (ownedEnv.insert x (H.alloc .rc { ctor, fields := vs }).1) ownedJoins k (rslots.erase s) := by
          refine ⟨fd, scope, params, ins :: acc, nextB, first, x + 1,
            lookup, range, layout, rfl, Cfg.Proof.Sub.insert sub x _, ?_, vb.1,
            (slotSub.erase s).insert_var vb.1 _, scopedNames.2, vb.2, rc.2, ?_⟩
          · intro y u hy
            by_cases eq : y = x
            · subst y; exact Nat.lt_succ_self x
            · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
              exact Nat.lt_of_lt_of_le (below y u hy) (by omega)
          · apply (joins.agree ?_).mono (show lo ≤ x + 1 by omega)
            intro y hy; exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ x)
        have heap' : HeapState P pairs (H.alloc .rc { ctor, fields := vs }).2
            (placeFresh addresses H.size address) mem' external (owned' ++ slotVals')
            context base bump' limit regionBytes slots' lists' :=
          ⟨hreadyFinal, heapOk_alloc heap.ordered hbodyOk, heap.compatible.alloc hbodyCtorOk, heap.extent⟩
        have activation : DeepActivation F P pairs
            (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
            (H.alloc .rc { ctor, fields := vs }).2
            (placeFresh addresses H.size address) external (live ++ [x]) Γ' Δ
            (sourceEnv.insert x (.ctor ctor logical))
            (ownedEnv.insert x (H.alloc .rc { ctor, fields := vs }).1)
            owned' lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x (H.alloc .rc { ctor, fields := vs }).1 }
            { target with pos := target.pos + 1, env := target.env.insert x address, dsts := [] }
            borrows uniqs duns retUniq retDun iso (rslots.erase s) slotVals' jUniqs jDuns
            (!Own.Plain.mapHasEnsureUnique bodies) slotBase (sites.getD source.fn {}) :=
          ⟨state, typed, afterLayout,
            ⟨before.frame.lookup, continuation.withEnvs _ _ [],
              ((before.frame.fused noRaw).publish xReal before.frame.bounded address).ofFused,
              RawWords.of_noRaw noRaw, hbounds',
              before.frame.compatible.bind x (by show ValueCtorOk (tablesOf P pairs) (.loc H.size); trivial)⟩,
            bodyScope, rfl, consumed_call_done before.frame.lookup before.frame.cursor head consuming _,
            before.sitesOk Γ' hreuse,
            hpbrwEq ▸ before.sitesStack.bind x (H.alloc .rc { ctor, fields := vs }).1 (.ctor ctor logical) fresh⟩
        have history := HeapHistory.allocate H { ctor, fields := vs } addresses address
        exact DeepResultAt.prefix htrace hreach hiso history (by omega)
          (next _ (placeFresh addresses H.size address) external retUniq retDun iso (rslots.erase s)
            slotVals' jUniqs jDuns (live ++ [x]) Γ' Δ (sourceEnv.insert x (.ctor ctor logical))
            (ownedEnv.insert x (H.alloc .rc { ctor, fields := vs }).1) owned' lex ownedJoins
            sourceFunction function
            { source with rest := tail, env := source.env.insert x (H.alloc .rc { ctor, fields := vs }).1 }
            { target with pos := target.pos + 1, env := target.env.insert x address, dsts := [] }
            mem' context base bump' limit regionBytes slots' lists' callers sourceLookup activation heap')
      · exact DeepResultAt.of_fails (fails_prefix_res_deep (Sem.Star.single (Lir.semStep_next.mpr hcall))
          (reaches_resource_fails hfail))
    · -- In-place reuse on unique live shell `.loc l` (`uniq = true` or `uniq = false`).
      have hclsB : Gen.classOf b.ctor = cls := (validReuseCtor_full hvcb).2.2.2.2.2.2.2.2.2.2.1
      have hbfZero : ∀ j, refsIn j b.fields = 0 := by
        intro j; rw [hbfErased]
        induction b.ctor.arity with
        | zero => rfl
        | succ m ih => simp [List.replicate, refsIn, ih]
      have hsrReady : Own.Plain.SameRefs (roots ++ slotVals) (.loc l :: (vs ++ (owned₁ ++ slotVals'))) := by
        intro j; have h1 := hrefsOwned j; have h2 := hsrSlots j
        simp only [refsIn_append, refsIn] at h1 h2 ⊢; omega
      have hreadySplit : Gen.AllocatorReady maxClass H addresses memory
          (fun j => external j + refsIn j (.loc l :: (vs ++ (owned₁ ++ slotVals'))))
          context base bump limit slots lists := by
        have heq : holdRoots external (roots ++ slotVals) =
            fun j => external j + refsIn j (.loc l :: (vs ++ (owned₁ ++ slotVals'))) := by
          funext j; have h1 := hsrReady j; simp only [holdRoots] at h1 ⊢; omega
        rw [← heq]; exact heap.ready
      obtain ⟨H₁, slots', hrc, hreadyOut, hwrapTrace⟩ :=
        reuse_wrapper_inplace_exec hcalleeFn hreadySplit hcl hsvRel hbfZero hvc hclsB hvlen
          hwrap0 hwrapArgs hargVals cont callers rfl
      have hnotfl : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
      have hevEq : v = .loc H.size ∧ H' = H₁ := by
        simp only [Own.Plain.evalReuseVal, ownArgs, hnotfl, Bool.not_false, hvlen,
          decide_true, Bool.and_self, ↓reduceIte, hrc, Sem.Result.ofOption,
          Sem.Result.ok.injEq, Prod.mk.injEq] at hev
        exact ⟨hev.1.symm, hev.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hevEq
      have hbalOut : Balance H' external (.loc H.size :: (owned₁ ++ slotVals')) :=
        Gen.balance_idle.mp hreadyOut.idle.balance
      have hsrOut : Own.Plain.SameRefs (owned' ++ slotVals') (.loc H.size :: (owned₁ ++ slotVals')) :=
        balance_sameRefs state.flat.counts hbalOut
      have hreadyFinal : Gen.AllocatorReady maxClass H' (placeFresh addresses H.size (words[0]'(by omega)))
          (Gen.writeCell memory addresses (words[0]'(by omega)) { ctor, fields := vs } cls)
          (holdRoots external (owned' ++ slotVals')) context base bump limit slots' lists := by
        rw [holdRoots_sameRefs hsrOut]; exact hreadyOut
      have htrace : Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context, stack := target :: callers } 1
          { mem := Gen.writeCell memory addresses (words[0]'(by omega)) { ctor, fields := vs } cls,
            ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert x (words[0]'(by omega)), dsts := [] } :: callers } := by
        simpa [cont] using (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans hwrapTrace
      obtain ⟨hsize', history⟩ := heapHistory_reuseCell_deep hcl hrc addresses (words[0]'(by omega))
      obtain ⟨_, rfl⟩ := reuseCell_of_some hcl hrc
      have hlLt : l < H.size := Own.Proof.cell?_some hcl
      have hbounds' : Own.Plain.EnvBounded (reusedHeap H l { ctor, fields := vs }).size
          (source.env.insert x (.loc H.size)) :=
        envBounded_insert_deep (before.frame.bounded.mono (by omega))
          (by show H.size < (reusedHeap H l { ctor, fields := vs }).size; omega)
      have afterLayout : AtSlot slotBase F P { source with rest := tail, env := source.env.insert x (.loc H.size) }
          (ownedEnv.insert x (.loc H.size)) ownedJoins k (rslots.erase s) := by
        refine ⟨fd, scope, params, ins :: acc, nextB, first, x + 1,
          lookup, range, layout, rfl, Cfg.Proof.Sub.insert sub x _, ?_, vb.1,
          (slotSub.erase s).insert_var vb.1 _, scopedNames.2, vb.2, rc.2, ?_⟩
        · intro y u hy
          by_cases eq : y = x
          · subst y; exact Nat.lt_succ_self x
          · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
            exact Nat.lt_of_lt_of_le (below y u hy) (by omega)
        · apply (joins.agree ?_).mono (show lo ≤ x + 1 by omega)
          intro y hy; exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ x)
      have heap' : HeapState P pairs (reusedHeap H l { ctor, fields := vs })
          (placeFresh addresses H.size (words[0]'(by omega)))
          (Gen.writeCell memory addresses (words[0]'(by omega)) { ctor, fields := vs } cls)
          external (owned' ++ slotVals') context base bump limit regionBytes slots' lists :=
        ⟨hreadyFinal, heapOk_reuseCell heap.ordered hlLt hbodyOk,
          heapCtorOk_reuseCell heap.compatible hlLt hbodyCtorOk, heap.extent⟩
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
          (reusedHeap H l { ctor, fields := vs })
          (placeFresh addresses H.size (words[0]'(by omega))) external (live ++ [x]) Γ' Δ
          (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x (.loc H.size))
          owned' lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x (.loc H.size) }
          { target with pos := target.pos + 1, env := target.env.insert x (words[0]'(by omega)), dsts := [] }
          borrows uniqs duns retUniq retDun iso (rslots.erase s) slotVals' jUniqs jDuns
          (!Own.Plain.mapHasEnsureUnique bodies) slotBase (sites.getD source.fn {}) :=
        ⟨state, typed, afterLayout,
          ⟨before.frame.lookup, continuation.withEnvs _ _ [],
            ((before.frame.fused noRaw).publish xReal before.frame.bounded (words[0]'(by omega))).ofFused,
            RawWords.of_noRaw noRaw, hbounds',
            before.frame.compatible.bind x (by show ValueCtorOk (tablesOf P pairs) (.loc H.size); trivial)⟩,
          bodyScope, rfl, consumed_call_done before.frame.lookup before.frame.cursor head consuming _,
          before.sitesOk Γ' hreuse,
          hpbrwEq ▸ before.sitesStack.bind x (.loc H.size) (.ctor ctor logical) fresh⟩
      exact DeepResultAt.prefix htrace hreach hiso history (by omega)
        (next _ (placeFresh addresses H.size (words[0]'(by omega))) external retUniq retDun iso
          (rslots.erase s) slotVals' jUniqs jDuns (live ++ [x]) Γ' Δ (sourceEnv.insert x (.ctor ctor logical))
          (ownedEnv.insert x (.loc H.size)) owned' lex ownedJoins sourceFunction function
          { source with rest := tail, env := source.env.insert x (.loc H.size) }
          { target with pos := target.pos + 1, env := target.env.insert x (words[0]'(by omega)), dsts := [] }
          (Gen.writeCell memory addresses (words[0]'(by omega)) { ctor, fields := vs } cls)
          context base bump limit regionBytes slots' lists callers sourceLookup activation heap')
  · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
        ({ mem := memory, ctx := context, stack := target :: callers } : Lir.State) := by
      have hr := before.running; cases target; simp_all [Lir.atState]
    rw [same] at failure
    exact DeepResultAt.of_fails failure

/-- **Reset a scrutinee into a reuse slot** (`.reset s x ctor fields uniq k`) under
`DeepOwnedState` (supports static-unique `resetU` and `dun` field promotion). -/
private theorem deepReset_inv {Γ Γ' : DeepCtx} {ctors : List Lam.CtorInfo} {s : Nat}
    {x : Fir.Var} {ctor : Fir.CtorInfo} {fields : List (Option Fir.Var)} {uniq : Bool}
    {known : Lam.Known}
    (h : Γ.reset ctors s x ctor fields uniq known = .ok Γ') :
    Fir.CtorInfo.ofKey ctors ctor.key = some ctor ∧
    known.natZero ≠ some ctor.key ∧ known.natSucc ≠ some ctor.key ∧
    ∃ cls, Own.Plain.Ctx.validReuseCtor ctor = some cls ∧
      Γ.ctx.rset.contains s = false ∧
      Γ.ctx.ctorOf.get? x = some ctor.key ∧
      fields.length = ctor.arity ∧
      Γ.ctx.isImm x = false ∧
      (uniq = true → Γ.ctx.isUniq x = true) ∧
      ∃ Γ₁, Γ.ctx.take x = .ok Γ₁ := by
  unfold Own.Plain.DeepCtx.reset at h
  cases hct : (Fir.CtorInfo.ofKey ctors ctor.key == some ctor) with
  | false => simp [hct, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hct, ↓reduceIte] at h
    have hct' : Fir.CtorInfo.ofKey ctors ctor.key = some ctor := by simpa using hct
    cases hnat : (known.natZero == some ctor.key || known.natSucc == some ctor.key) with
    | true => simp [hnat, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
      have hnz : known.natZero ≠ some ctor.key := by intro heq; simp [heq] at hnat
      have hns : known.natSucc ≠ some ctor.key := by intro heq; simp [heq] at hnat
      cases hvc : Own.Plain.Ctx.validReuseCtor ctor with
      | none => simp [hvc, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      | some cls =>
        simp only [hvc] at h
        cases hs : Γ.ctx.rset.contains s with
        | true => simp [hs, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
          cases hco : (Γ.ctx.ctorOf.get? x == some ctor.key) with
          | false => simp [hco, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          | true =>
            simp only [hco, ↓reduceIte] at h
            have hco' : Γ.ctx.ctorOf.get? x = some ctor.key := by simpa using hco
            cases hfl : (fields.length == ctor.arity) with
            | false => simp [hfl, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            | true =>
              simp only [hfl, ↓reduceIte] at h
              have hfl' : fields.length = ctor.arity := by simpa using hfl
              cases himm : Γ.ctx.isImm x with
              | true => simp [himm, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
              | false =>
                simp only [himm, Bool.false_eq_true, ↓reduceIte] at h
                cases huq : (uniq && !Γ.ctx.isUniq x) with
                | true => simp [huq, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                | false =>
                  simp only [huq, Bool.false_eq_true, ↓reduceIte] at h
                  have huq' : uniq = true → Γ.ctx.isUniq x = true := by
                    intro hu; subst hu; simpa using huq
                  cases ht : Γ.take x with
                  | error _ => simp [ht, bind, Except.bind] at h
                  | ok Γ₁d =>
                    have ht' : Γ.ctx.take x = .ok Γ₁d.ctx := by
                      unfold Own.Plain.DeepCtx.take at ht
                      cases htc : Γ.ctx.take x with
                      | error _ => simp [htc, bind, Except.bind] at ht
                      | ok c₁ =>
                        simp [htc, himm, bind, Except.bind, pure, Except.pure] at ht
                        subst ht; rfl
                    exact ⟨hct', hnz, hns, cls, rfl, rfl, hco', hfl', rfl, huq', Γ₁d.ctx, ht'⟩

theorem deep_physical_reset
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {s : Nat} {x : Fir.Var} {ctor : Fir.CtorInfo} {fields : List (Option Fir.Var)} {uniq : Bool}
    {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.reset s x ctor fields uniq k)
      borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨hallow, Γ', hreset, typed⟩ := Own.Plain.checkDeepCode_reset before.typed
  obtain ⟨hct, hnz, hns, cls, hvc, hsfree, hco, hfl, hnimm, huq, Γ₁, ht⟩ :=
    deepReset_inv hreset
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := deepReset_pbrw hreset
  obtain ⟨hpos, h61, hmaxF, htag, hnsc, hnobj, hfk, _, _, hclsLay, _, _⟩ := validReuseCtor_full hvc
  obtain ⟨sv, H', owned', slotVals', hev, state, hreach, hiso⟩ :=
    Own.Plain.deep_reset_step before.owned hreset hallow
  obtain ⟨vx, _, owned₁, hvx, _, _, _, hrefsX, _⟩ := Own.Plain.take_sem before.owned.takeInv ht
  obtain ⟨fd, scope, params, acc, nextB, first, lo, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let slotBase := sourceFunction.vars
  simp only [reuseCtorsOk, Bool.and_eq_true, decide_eq_true_eq] at rc
  let ci := heapCtorIndex F.ctors ctor.key
  let mask := Own.Plain.fieldsMask fields
  let ins := resetMarker P.base.size (slotBase + s) x ci mask uniq
  let tail := Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase)
  have head : source.rest = ins :: tail := cursor
  have slotReal : slotBase + s < funcFirst bodies source.fn sourceFunction := by
    obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
    have hfb := checked_source_bounds_deep admission.gate range sourceLookup lookup
    have heach := (functionBounds_block hfb blockLookup).2.1
    have hmem : ins ∈ acc.reverse ++ Cfg.Proof.spine
        (skeleton P.base.size first (.reset s x ctor fields uniq k) F.ctors slotBase) := by
      simp [ins, ci, mask, resetMarker, skeleton, Cfg.Proof.spine]
    have hbd := List.all_eq_true.mp heach _ hmem
    have hnr : reserved P.base.size ins = false := by simp [ins, resetMarker, reserved]
    have hir : isReuseOp P.base.size ins = true := by simp [ins, resetMarker, isReuseOp]
    have hdr : decodeReset P.base.size ins = some (slotBase + s, x, ci, mask, uniq) := by
      cases uniq <;> simp [ins, resetMarker, decodeReset]
    have hdu : decodeReuse P.base.size ins = none := by simp [ins, resetMarker, decodeReuse]
    simp only [instrBound, hnr, hir, hdr, hdu, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hbd
    exact hbd.1
  obtain ⟨row, hrow, htagRow, harityRow⟩ := layout_ctor_at_index_deep admission.gate hct hpos
  have hciLt : ci < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hrow).1
  let callee := if uniq then (layoutOf P).resetUWrapper ci else (layoutOf P).resetWrapper ci
  have consuming : consume P (layoutOf P) ins =
      .ok (.bind (slotBase + s) (.fir (.call callee [.var x, .lit (.nat mask)]))) :=
    consume_reset_of hrow (by omega) (by omega)
  have outside : P.base.size ≤ callee := by
    cases uniq <;> simp only [callee, ↓reduceIte, Bool.false_eq_true, Layout.resetUWrapper,
      Layout.resetWrapper, Layout.init, Layout.incProc, layoutOf] <;> omega
  have hsrcLt : source.fn < P.base.size := consumed_lookup_lt admission.consuming before.frame.lookup
  have noRaw := before.frame.cursor.noRaw head consuming admission.rawOk hsrcLt
    (rawFnInstr_runtime outside)
  have liveX : ¬ Rt.Proof.Fused (tablesOf P pairs) function x :=
    consumed_call_live before.frame.cursor head consuming before.frame.lookup (.var x) (by simp) x rfl
  obtain ⟨vxWord, hvxWord, hregX⟩ := (before.frame.fused noRaw).word (sub x vx hvx) liveX
  have hmaskLt : mask < 2 ^ 61 :=
    Nat.lt_of_lt_of_le (fieldsMask_lt fields) (Nat.pow_le_pow_right (by omega) (by omega))
  have hmaskNat := natWord_fieldsMask (fs := fields) (by omega)
  have mkAfterLayout : ∀ sv',
      AtSlot slotBase F P { source with rest := tail, env := source.env.insert (slotBase + s) sv' }
        ownedEnv ownedJoins k (rslots.insert s sv') := by
    intro sv'
    refine ⟨fd, scope, params, ins :: acc, nextB, first, lo,
      lookup, range, layout, rfl, ?_, below, loSlot, slotSub.insert_slot s sv',
      scopedNames, vb, rc.2, ?_⟩
    · intro y u hy
      have hlt := below y u hy
      rw [Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ slotBase + s)]
      exact sub y u hy
    · apply joins.agree
      intro y hy; exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ slotBase + s)
  let lp := Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main
  have hisULookup := Public.Spec.deepStage_isUnique_runtime P sites (Public.Spec.rawSource config P pairs) main
  obtain ⟨_, hincLookup⟩ := Public.Spec.deepStage_increment_runtime P sites (Public.Spec.rawSource config P pairs) main
  obtain ⟨_, hdecLookup⟩ := Public.Spec.deepStage_decrement_runtime P sites (Public.Spec.rawSource config P pairs) main
  obtain ⟨hresetWrap, hresetUWrap⟩ :=
    Public.Spec.deepStage_reset_runtime P sites (Public.Spec.rawSource config P pairs) main ci hrow
      (by rw [harityRow, htagRow]; exact hclsLay)
  rw [harityRow, htagRow] at hresetWrap hresetUWrap
  have hresetDWrap : lp.funcs[(layoutOf P).resetDWrapper ci]? =
      some (mkResetUWrapper (layoutOf P).freeDeepProc (CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    have h1 := Public.Spec.deepStage_resetDWrapper P sites (Public.Spec.rawSource config P pairs) main
      hrow (by rw [harityRow, htagRow]; exact hclsLay)
    rw [harityRow, htagRow] at h1
    simpa [lp] using h1
  have hfdLookup := Public.Spec.deepStage_freeDeepProc P sites (Public.Spec.rawSource config P pairs) main
  let useResetD : Bool :=
    uniq && ((sites.getD source.fn {}).resets.get? (slotBase + s) == some true) &&
      !(Inline.deadFields row.arity (UInt64.ofNat (2 * mask + 1))).isEmpty
  let actualCallee : Nat := if useResetD then (layoutOf P).resetDWrapper ci else callee
  have hcalleeFn : lp.funcs[callee]? = some (if uniq
      then mkResetUWrapper (layoutOf P).decProc (CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkResetWrapper (layoutOf P).isUniqueProc (layoutOf P).incProc (layoutOf P).decProc
        (CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    cases uniq <;> simpa [callee] using (by first | exact hresetUWrap | exact hresetWrap)
  rcases Public.Spec.deepStage_cursor_call (sites := sites) hsrcLt before.frame.cursor head
      consuming memory context callers with success | failure
  · obtain ⟨operands, nativeFunction, block, lowered, functionLookup, blockLookupLir,
      position, stmtRaw, continuation⟩ := success
    have hop : Rt.Lower.operands source.fn [.var x, .lit (.nat mask)] =
        .ok (some [.v x, .imm (UInt64.ofNat (2 * mask + 1))]) := by
      simp only [Rt.Lower.operands, Rt.Lower.operand, mask, hmaskNat, Option.map_some,
        pure, Except.pure, bind, Except.bind]
    rw [operandsAt_runtime admission.consuming outside, hop] at lowered
    cases lowered
    have statement : block.body[target.pos]'position =
        .call [slotBase + s] actualCallee [.v x, .imm (UInt64.ofNat (2 * mask + 1))] := by
      cases hu : uniq with
      | false =>
        have huseF : useResetD = false := by simp [useResetD, hu]
        simp only [actualCallee, huseF, Bool.false_eq_true, ↓reduceIte, callee, hu] at stmtRaw ⊢
        rw [rewriteStmt_reset_false_eq (layoutOf P) _ hciLt] at stmtRaw
        exact stmtRaw
      | true =>
        simp only [callee, hu, ↓reduceIte] at stmtRaw
        have hbounds : (layoutOf P).resetUWrapper 0 ≤ (layoutOf P).resetUWrapper ci ∧
            (layoutOf P).resetUWrapper ci < (layoutOf P).resetUWrapper (layoutOf P).ctors.length := by
          simp only [Layout.resetUWrapper]; omega
        have hsub : (layoutOf P).resetUWrapper ci - (layoutOf P).resetUWrapper 0 = ci := by
          simp only [Layout.resetUWrapper]; omega
        have hrew : StaticFree.rewriteStmt (layoutOf P) (sites.getD source.fn {})
            (.call [slotBase + s] ((layoutOf P).resetUWrapper ci)
              [.v x, .imm (UInt64.ofNat (2 * mask + 1))]) =
            .call [slotBase + s] actualCallee [.v x, .imm (UInt64.ofNat (2 * mask + 1))] := by
          unfold StaticFree.rewriteStmt
          simp only [hbounds.1, hbounds.2, decide_true, Bool.and_self, ↓reduceIte, hsub]
          have hrow' : (layoutOf P).ctors[ci]? = some row := hrow
          rw [hrow']
          dsimp only [actualCallee, useResetD, callee]
          simp only [hu, Bool.true_and]
          split <;> simp_all
        rw [hrew] at stmtRaw
        exact stmtRaw
    let wrapEnv : Lir.Env := (({} : Lir.Env).insert 0 vxWord).insert 1 (UInt64.ofNat (2 * mask + 1))
    have henter : Lir.enter lp actualCallee [vxWord, UInt64.ofNat (2 * mask + 1)] =
        some { fn := actualCallee, label := 0, pos := 0, env := wrapEnv } := by
      cases huse : useResetD with
      | true =>
        simp [actualCallee, huse, Lir.enter, hresetDWrap, mkResetUWrapper, Lir.bindParams, wrapEnv]
      | false =>
        simp only [actualCallee, huse, Bool.false_eq_true, ↓reduceIte]
        cases uniq <;>
          simp [Lir.enter, hcalleeFn, mkResetUWrapper, mkResetWrapper, Lir.bindParams, wrapEnv]
    let cont : Lir.Frame := { target with pos := target.pos + 1, dsts := [slotBase + s] }
    have hcall := Lir.step_call (p := lp) (mem := memory) (ctx := context) (rest := callers)
      (fr := target) functionLookup blockLookupLir position statement
      (vs := [vxWord, UInt64.ofNat (2 * mask + 1)])
      (by simp [Lir.evalArgs, Lir.Arg.eval, hregX]) henter
    have hwrap0 : wrapEnv[0]? = some vxWord := by
      rw [Lir.env_insert_ne _ _ (by omega)]; exact Lir.env_insert_self ..
    have hwrap1 : wrapEnv[1]? = some (UInt64.ofNat (2 * mask + 1)) := Lir.env_insert_self ..
    have hsrStart : Own.Plain.SameRefs (roots ++ slotVals) (vx :: (owned₁ ++ slotVals)) := by
      intro k; have h1 := hrefsX k; simp only [refsIn_append, refsIn] at h1 ⊢; omega
    have hreadyStart : Gen.AllocatorReady maxClass H addresses memory
        (holdRoots external (vx :: (owned₁ ++ slotVals))) context base bump limit slots lists := by
      rw [← holdRoots_sameRefs hsrStart]; exact heap.ready
    have hnotfl : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
    have finishImm : (∀ l, vx ≠ .loc l) →
        DeepResultAt P pairs lp H addresses external context base limit regionBytes clock
          { mem := memory, ctx := context, stack := target :: callers } callers
          (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode (.reset s x ctor fields uniq k)))
          F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies) := by
      intro himm
      have hevParts : uniq = false ∧ mask = 0 ∧ sv = .erased ∧ H' = H := by
        cases hvxCases : vx with
        | loc l => exact absurd hvxCases (himm l)
        | lit _ | ctor0 _ | erased =>
          subst hvxCases
          simp only [Own.Plain.evalResetMask, hnotfl, Bool.false_eq_true, ↓reduceIte, hvx] at hev
          change (if uniq || (mask != 0) then Sem.Result.stuck else Sem.Result.ok (.erased, H)) =
            Sem.Result.ok (sv, H') at hev
          cases hu : uniq with
          | true => simp [hu] at hev
          | false =>
            cases hm : (mask != 0) with
            | true => simp [hu, hm] at hev
            | false =>
              simp only [hu, hm, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                Sem.Result.ok.injEq, Prod.mk.injEq] at hev
              have hm0 : mask = 0 := by simpa [bne] using hm
              exact ⟨rfl, hm0, hev.1.symm, hev.2.symm⟩
      obtain ⟨huqF, hmask0, hsvE, hHEq⟩ := hevParts
      subst huqF; subst hsvE; subst H'
      have huseF : useResetD = false := by simp [useResetD]
      have hactEq : actualCallee = callee := by simp [actualCallee, huseF]
      rw [hactEq] at hcall
      simp only [Bool.false_eq_true, ↓reduceIte] at hcalleeFn
      have hwrap1' : wrapEnv[1]? = some 1 := by simpa [hmask0] using hwrap1
      obtain ⟨mem', slots', lists', costW, hreadyOut, hwrapTrace⟩ :=
        reset_wrapper_imm_exec hcalleeFn hisULookup hdecLookup hvc hreadyStart himm hvxWord
          hwrap0 hwrap1' cont callers rfl
      have hsrOut := balance_sameRefs state.flat.counts (Gen.balance_idle.mp hreadyOut.idle.balance)
      have hreadyFinal : Gen.AllocatorReady maxClass H addresses mem'
          (holdRoots external (owned' ++ slotVals')) context base bump limit slots' lists' := by
        rw [holdRoots_sameRefs hsrOut]; exact hreadyOut
      have htrace : Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context, stack := target :: callers } (1 + costW)
          { mem := mem', ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert (slotBase + s) 1, dsts := [] } :: callers } := by
        simpa [cont] using (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans hwrapTrace
      have heap' : HeapState P pairs H addresses mem' external (owned' ++ slotVals')
          context base bump limit regionBytes slots' lists' :=
        ⟨hreadyFinal, heap.ordered, heap.compatible, heap.extent⟩
      have activation : DeepActivation F P pairs
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses external
          live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert (slotBase + s) .erased }
          { target with pos := target.pos + 1, env := target.env.insert (slotBase + s) 1, dsts := [] }
          borrows uniqs duns retUniq retDun iso (rslots.insert s .erased) slotVals'
          jUniqs jDuns (!Own.Plain.mapHasEnsureUnique bodies) slotBase (sites.getD source.fn {}) :=
        ⟨state, typed, mkAfterLayout .erased,
          ⟨before.frame.lookup, continuation.withEnvs _ _ [],
            ((before.frame.fused noRaw).bind slotReal (show valueWord addresses .erased = some 1 from rfl)).ofFused,
            RawWords.of_noRaw noRaw,
            envBounded_insert_deep before.frame.bounded (show Own.Plain.Bounded H.size .erased from trivial),
            before.frame.compatible.bind (slotBase + s) trivial⟩,
          before.scope, rfl, consumed_call_done before.frame.lookup before.frame.cursor head consuming _,
          before.sitesOk.2 Γ' hreset, hpbrwEq ▸ before.sitesStack⟩
      exact DeepResultAt.prefix htrace hreach hiso (HeapHistory.refl H.size addresses) (by omega)
        (next H addresses external retUniq retDun iso (rslots.insert s .erased) slotVals' jUniqs jDuns
          live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function
          { source with rest := tail, env := source.env.insert (slotBase + s) .erased }
          { target with pos := target.pos + 1, env := target.env.insert (slotBase + s) 1, dsts := [] }
          mem' context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
    cases vx with
    | loc l =>
      have havailX : Γ.ctx.avail x = true := by
        rcases Own.Plain.Ctx.take_ok ht with ⟨hi, _⟩ | ⟨_, m, hm, _⟩
        · simp [Own.Plain.Ctx.avail_eq, hi]
        · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hm]
      obtain ⟨vx', _, hvx', hac⟩ := before.owned.flat.ctorOfOk x ctor.key havailX hco
      have hvxEq : vx' = .loc l := Option.some.inj (hvx'.symm.trans hvx)
      subst hvxEq
      cases hcl : H.cell? l with
      | none => simp [RVal.asCtor, hcl] at hac
      | some c =>
        cases c with
        | dead => simp [RVal.asCtor, hcl] at hac
        | live rcCell mode b =>
          obtain ⟨hmDyn, _, _, _⟩ := heap.ready.idle.live.cell l rcCell mode b hcl
          subst hmDyn
          have hbkey : b.ctor.key = ctor.key := by
            simp only [RVal.asCtor, hcl, Option.some.injEq, Prod.mk.injEq] at hac; exact hac.1
          have hbctor : b.ctor = ctor := by
            have hbc := (heap.compatible l rcCell .dyn b hcl).1.table
            have hctors : P.base.ctors = F.ctors :=
              generate_ctors (checkScopedProgramDeep_generate admission.gate)
            simp only [tablesOf, Rt.Lower.tables, consumed, hctors, hbkey] at hbc
            exact Option.some.inj (hbc.symm.trans hct)
          by_cases hrc1 : rcCell = 1
          · -- Unique in-place shell reset (`rc = 1, mode = .dyn`), via `resetDWrapper` (count-free)
            -- when `useResetD = true`, or `resetUWrapper`/`resetWrapper` otherwise.
            subst hrc1
            have hexec :
                ∃ H₁ H₂ mem' slots' lists' costW,
                  reuseCell H l (Own.Plain.resetShell ctor) = some (.loc H.size, H₁) ∧
                  dropAll H₁ (b.fields.zipIdx.filterMap fun (u, j) =>
                    if !Nat.testBit mask j then some u else none) = some H₂ ∧
                  Gen.AllocatorReady maxClass H₂ (placeFresh addresses H.size vxWord) mem'
                    (holdRoots external (.loc H.size ::
                      ((b.fields.zipIdx.filterMap fun (u, j) =>
                        if Nat.testBit mask j then some u else none) ++ (owned₁ ++ slotVals))))
                    context base bump limit slots' lists' ∧
                  Sem.Star (Lir.semStep lp)
                    { mem := memory, ctx := context,
                      stack := { fn := actualCallee, label := 0, pos := 0, env := wrapEnv } :: cont :: callers }
                    costW
                    { mem := mem', ctx := context,
                      stack := { cont with env := cont.env.insert (slotBase + s) vxWord, dsts := [] } :: callers } := by
              cases huse : useResetD with
              | true =>
                have hsiteR : (sites.getD source.fn {}).resets.get? (slotBase + s) = some true := by
                  simp only [useResetD, Bool.and_eq_true, beq_iff_eq] at huse
                  exact huse.1.2
                have hdunx : Γ.isDun x = true := (before.sitesOk.1 hsiteR).2
                obtain ⟨vd, hvd, hdu⟩ := before.owned.dunOk x hdunx
                have : vd = .loc l := Option.some.inj (hvd.symm.trans hvx); subst vd
                have hdStart : Own.Plain.DeepUniqVal F.ctors H external
                    (.loc l :: (owned₁ ++ slotVals)) (.loc l) (!Own.Plain.mapHasEnsureUnique bodies) :=
                  ⟨hdu.1.sameRefs hsrStart, hdu.2⟩
                have hactEq : actualCallee = (layoutOf P).resetDWrapper ci := by
                  simp [actualCallee, huse]
                rw [hactEq]
                exact resetD_wrapper_unique_exec hresetDWrap hfdLookup hvc hmaskLt
                  hreadyStart hcl hvxWord hbctor hdStart heap.ordered hwrap0 hwrap1 cont callers rfl
              | false =>
                have hactEq : actualCallee = callee := by simp [actualCallee, huse]
                rw [hactEq]
                exact reset_wrapper_unique_exec hcalleeFn hisULookup hdecLookup hvc hmaskLt
                  hreadyStart hcl hvxWord hbctor hwrap0 hwrap1 cont callers rfl
            obtain ⟨H₁, H₂, mem', slots', lists', costW, hrc, hda, hreadyOut, hwrapTrace⟩ := hexec
            have hevEq : sv = .loc H.size ∧ H' = H₂ := by
              simp only [Own.Plain.evalResetMask, hnotfl, Bool.false_eq_true, ↓reduceIte, hvx, hcl,
                hrc] at hev
              have hda' : dropAll H₁ (b.fields.zipIdx.filterMap fun (u, j) =>
                  if !Nat.testBit (Own.Plain.fieldsMask fields) j then some u else none) = some H₂ := hda
              simp only [hda', Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                Prod.mk.injEq] at hev
              exact ⟨hev.1.symm, hev.2.symm⟩
            obtain ⟨hsvEq, hH'Eq⟩ := hevEq
            subst hsvEq; subst H'
            have hbalOut : Balance H₂ external (.loc H.size ::
                ((b.fields.zipIdx.filterMap fun (u, j) => if Nat.testBit mask j then some u else none) ++
                  (owned₁ ++ slotVals))) :=
              Gen.balance_idle.mp hreadyOut.idle.balance
            have hsrOut := balance_sameRefs state.flat.counts hbalOut
            have hreadyFinal : Gen.AllocatorReady maxClass H₂ (placeFresh addresses H.size vxWord) mem'
                (holdRoots external (owned' ++ slotVals')) context base bump limit slots' lists' := by
              rw [holdRoots_sameRefs hsrOut]; exact hreadyOut
            have htrace : Sem.Star (Lir.semStep lp)
                { mem := memory, ctx := context, stack := target :: callers } (1 + costW)
                { mem := mem', ctx := context,
                  stack := { target with pos := target.pos + 1, env := target.env.insert (slotBase + s) vxWord, dsts := [] } :: callers } := by
              simpa [cont] using (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans hwrapTrace
            have hlLt : l < H.size := Own.Proof.cell?_some hcl
            have hshellOk : BodyOk H.size (Own.Plain.resetShell ctor) := by
              refine ⟨by simp [Own.Plain.resetShell], hpos, fun _ hm => ?_⟩
              simp [Own.Plain.resetShell] at hm
            have hshellCtorOk : BodyCtorOk (tablesOf P pairs) (Own.Plain.resetShell ctor) := by
              refine ⟨ctorOk_of_validReuse_deep admission.gate hct hnz hns hvc,
                hnotfl, fun u hu => ?_⟩
              simp only [Own.Plain.resetShell, List.mem_replicate] at hu
              rw [hu.2]; trivial
            obtain ⟨hsize1, history1⟩ := heapHistory_reuseCell_deep hcl hrc addresses vxWord
            obtain ⟨_, rfl⟩ := reuseCell_of_some hcl hrc
            have hsize2 : H₂.size = H.size + 1 :=
              (dropAll_size (reusedHeap H l (Own.Plain.resetShell ctor)) _ hda).trans hsize1
            have history : HeapHistory H.size addresses H₂.size (placeFresh addresses H.size vxWord) :=
              ⟨by omega, history1.retained⟩
            have hbal1 : Balance (reusedHeap H l (Own.Plain.resetShell ctor))
                (holdRoots external (.loc H.size ::
                  ((b.fields.zipIdx.filterMap fun (u, j) => if Nat.testBit mask j then some u else none) ++
                    (owned₁ ++ slotVals))))
                (b.fields.zipIdx.filterMap fun (u, j) => if !Nat.testBit mask j then some u else none) := by
              apply balance_hold.mp
              obtain ⟨H₁', hrc', hrb⟩ := Own.Rc.reuseCell_balance (b' := Own.Plain.resetShell ctor)
                (kept := b.fields ++ (owned₁ ++ slotVals)) hcl (hsrStart.balance before.owned.flat.counts) (by
                  intro k
                  have hrep : ∀ n, refsIn k (List.replicate n RVal.erased) = 0 := fun n => by
                    induction n with
                    | zero => rfl
                    | succ m ih => simp [List.replicate, refsIn, ih]
                  simp only [Own.Plain.resetShell, refsIn_append, hrep, Nat.zero_add])
              obtain ⟨_, rfl⟩ := reuseCell_of_some hcl hrc'
              refine Own.Plain.SameRefs.balance ?_ hrb
              intro k
              have hpart := Own.Plain.refsIn_zipIdx_partition mask b.fields 0 k
              simp only [refsIn_append, refsIn] at hpart ⊢; omega
            have hok2 : HeapOk H₂ := by
              have hok1 := heapOk_reuseCell heap.ordered hlLt hshellOk
              obtain ⟨H₃, hda₃, _, hok₃⟩ := dropAll_heapOk _ _ hbal1 hok1
              rw [hda] at hda₃; cases hda₃; exact hok₃
            have hcok2 : HeapCtorOk (tablesOf P pairs) H₂ :=
              (heapCtorOk_reuseCell heap.compatible hlLt hshellCtorOk).dropAll _ _ hda
            have hbounds' : Own.Plain.EnvBounded H₂.size (source.env.insert (slotBase + s) (.loc H.size)) :=
              envBounded_insert_deep (before.frame.bounded.mono (by omega)) (by show H.size < H₂.size; omega)
            have heap' : HeapState P pairs H₂ (placeFresh addresses H.size vxWord) mem' external
                (owned' ++ slotVals') context base bump limit regionBytes slots' lists' :=
              ⟨hreadyFinal, hok2, hcok2, heap.extent⟩
            have activation : DeepActivation F P pairs
                (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H₂
                (placeFresh addresses H.size vxWord) external live Γ' Δ sourceEnv ownedEnv owned'
                lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
                { source with rest := tail, env := source.env.insert (slotBase + s) (.loc H.size) }
                { target with pos := target.pos + 1, env := target.env.insert (slotBase + s) vxWord, dsts := [] }
                borrows uniqs duns retUniq retDun iso (rslots.insert s (.loc H.size)) slotVals'
                jUniqs jDuns (!Own.Plain.mapHasEnsureUnique bodies) slotBase (sites.getD source.fn {}) :=
              ⟨state, typed, mkAfterLayout (.loc H.size),
                ⟨before.frame.lookup, continuation.withEnvs _ _ [],
                  ((before.frame.fused noRaw).publish slotReal before.frame.bounded vxWord).ofFused,
                  RawWords.of_noRaw noRaw, hbounds',
                  before.frame.compatible.bind (slotBase + s)
                    (by show ValueCtorOk (tablesOf P pairs) (.loc H.size); trivial)⟩,
                before.scope, rfl, consumed_call_done before.frame.lookup before.frame.cursor head consuming _,
                before.sitesOk.2 Γ' hreset, hpbrwEq ▸ before.sitesStack⟩
            exact DeepResultAt.prefix htrace hreach hiso history (by omega)
              (next H₂ (placeFresh addresses H.size vxWord) external retUniq retDun iso
                (rslots.insert s (.loc H.size)) slotVals' jUniqs jDuns live Γ' Δ sourceEnv ownedEnv
                owned' lex ownedJoins sourceFunction function
                { source with rest := tail, env := source.env.insert (slotBase + s) (.loc H.size) }
                { target with pos := target.pos + 1, env := target.env.insert (slotBase + s) vxWord, dsts := [] }
                mem' context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
          · -- Shared live cell (`rc ≠ 1, mode = .dyn`, `uniq = false`).
            have huqF : uniq = false := by
              cases hu : uniq with
              | false => rfl
              | true =>
                cases rcCell with
                | zero => simp [Own.Plain.evalResetMask, hnotfl, hvx, hcl, hu] at hev
                | succ m =>
                  cases m with
                  | zero => exact absurd rfl hrc1
                  | succ _ => simp [Own.Plain.evalResetMask, hnotfl, hvx, hcl, hu] at hev
            subst huqF
            have huseF : useResetD = false := by simp [useResetD]
            have hactEq : actualCallee = callee := by simp [actualCallee, huseF]
            rw [hactEq] at hcall
            simp only [Bool.false_eq_true, ↓reduceIte] at hcalleeFn
            rcases reset_wrapper_shared_exec hcalleeFn hisULookup hincLookup hdecLookup hvc hmaskLt
                hreadyStart hcl hrc1 hvxWord hbctor hwrap0 hwrap1 cont callers rfl with
              ⟨H₁, H₂, mem', slots', lists', costW, hi, hda, hreadyOut, hwrapTrace⟩ | hfail
            · have hi' : Own.Plain.incList H (b.fields.zipIdx.filterMap fun (u, j) =>
                  if Nat.testBit (Own.Plain.fieldsMask fields) j then some u else none) = some H₁ := hi
              have hevEq : sv = .erased ∧ H' = H₂ := by
                cases rcCell with
                | zero =>
                  simp only [Own.Plain.evalResetMask, hnotfl, Bool.false_eq_true, ↓reduceIte, hvx, hcl,
                    hi', hda, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hev
                  exact ⟨hev.1.symm, hev.2.symm⟩
                | succ m =>
                  cases m with
                  | zero => exact absurd rfl hrc1
                  | succ _ =>
                    simp only [Own.Plain.evalResetMask, hnotfl, Bool.false_eq_true, ↓reduceIte, hvx, hcl,
                      hi', hda, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hev
                    exact ⟨hev.1.symm, hev.2.symm⟩
              obtain ⟨hsvEq, hH'Eq⟩ := hevEq
              subst hsvEq; subst H'
              have hbalOut : Balance H₂ external
                  ((b.fields.zipIdx.filterMap fun (u, j) => if Nat.testBit mask j then some u else none) ++
                    (owned₁ ++ slotVals)) :=
                Gen.balance_idle.mp hreadyOut.idle.balance
              have hsrOut := balance_sameRefs state.flat.counts hbalOut
              have hreadyFinal : Gen.AllocatorReady maxClass H₂ addresses mem'
                  (holdRoots external (owned' ++ slotVals')) context base bump limit slots' lists' := by
                rw [holdRoots_sameRefs hsrOut]; exact hreadyOut
              have htrace : Sem.Star (Lir.semStep lp)
                  { mem := memory, ctx := context, stack := target :: callers } (1 + costW)
                  { mem := mem', ctx := context,
                    stack := { target with pos := target.pos + 1, env := target.env.insert (slotBase + s) 1, dsts := [] } :: callers } := by
                simpa [cont] using (Sem.Star.single (Lir.semStep_next.mpr hcall)).trans hwrapTrace
              have hsize2 : H₂.size = H.size :=
                (dropAll_size H₁ [.loc l] hda).trans (incList_size hi)
              have hbal1 : Balance H₁
                  (holdRoots external
                    ((b.fields.zipIdx.filterMap fun (u, j) => if Nat.testBit mask j then some u else none) ++
                      (owned₁ ++ slotVals))) [.loc l] := by
                apply balance_hold.mp
                have hliveBrw : ∀ u ∈ (b.fields.zipIdx.filterMap fun (u, j) =>
                    if Nat.testBit mask j then some u else none), Own.Plain.BorrowVal H u := by
                  intro u hu
                  have hmem : u ∈ b.fields := Own.Plain.zipIdx_filterMap_mem_fst (Nat.testBit mask) hu
                  exact Own.Plain.BorrowVal.asCtor_field (parent := .loc l)
                    (show RVal.asCtor F.known H (.loc l) = some (b.ctor.key, b.fields) by
                      simp [RVal.asCtor, hcl]) hmem
                obtain ⟨H₁', hi'', hb₁', _, _, _⟩ := Own.Plain.incList_sound (P := fun _ => False) _
                  before.owned.flat.counts hliveBrw (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h)
                rw [hi] at hi''; cases hi''
                refine Own.Plain.SameRefs.balance ?_ hb₁'
                intro k; have h1 := hrefsX k
                simp only [List.cons_append, refsIn_append, refsIn] at h1 ⊢; omega
              have hok2 : HeapOk H₂ := by
                obtain ⟨H₃, hda₃, _, hok₃⟩ := dropAll_heapOk H₁ [.loc l] hbal1 (heapOk_incList heap.ordered hi)
                rw [hda] at hda₃; cases hda₃; exact hok₃
              have hcok2 : HeapCtorOk (tablesOf P pairs) H₂ :=
                (heapCtorOk_incList heap.compatible hi).dropAll H₁ [.loc l] hda
              have hbounds' : Own.Plain.EnvBounded H₂.size (source.env.insert (slotBase + s) .erased) :=
                envBounded_insert_deep (before.frame.bounded.mono (by omega)) trivial
              have heap' : HeapState P pairs H₂ addresses mem' external (owned' ++ slotVals')
                  context base bump limit regionBytes slots' lists' :=
                ⟨hreadyFinal, hok2, hcok2, heap.extent⟩
              have activation : DeepActivation F P pairs
                  (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H₂ addresses
                  external live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
                  (funcFirst bodies source.fn sourceFunction) function
                  { source with rest := tail, env := source.env.insert (slotBase + s) .erased }
                  { target with pos := target.pos + 1, env := target.env.insert (slotBase + s) 1, dsts := [] }
                  borrows uniqs duns retUniq retDun iso (rslots.insert s .erased) slotVals'
                  jUniqs jDuns (!Own.Plain.mapHasEnsureUnique bodies) slotBase (sites.getD source.fn {}) :=
                ⟨state, typed, mkAfterLayout .erased,
                  ⟨before.frame.lookup, continuation.withEnvs _ _ [],
                    ((before.frame.fused noRaw).bind slotReal (show valueWord addresses .erased = some 1 from rfl)).ofFused,
                    RawWords.of_noRaw noRaw, hbounds', before.frame.compatible.bind (slotBase + s) trivial⟩,
                  before.scope, rfl, consumed_call_done before.frame.lookup before.frame.cursor head consuming _,
                  before.sitesOk.2 Γ' hreset, hpbrwEq ▸ before.sitesStack⟩
              have history : HeapHistory H.size addresses H₂.size addresses := ⟨by omega, fun _ _ => rfl⟩
              exact DeepResultAt.prefix htrace hreach hiso history (by omega)
                (next H₂ addresses external retUniq retDun iso (rslots.insert s .erased) slotVals'
                  jUniqs jDuns live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function
                  { source with rest := tail, env := source.env.insert (slotBase + s) .erased }
                  { target with pos := target.pos + 1, env := target.env.insert (slotBase + s) 1, dsts := [] }
                  mem' context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
            · exact DeepResultAt.of_fails (fails_prefix_res_deep (Sem.Star.single (Lir.semStep_next.mpr hcall)) hfail)
    | lit _ => exact finishImm (fun _ h => by cases h)
    | ctor0 _ => exact finishImm (fun _ h => by cases h)
    | erased => exact finishImm (fun _ h => by cases h)
  · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
        ({ mem := memory, ctx := context, stack := target :: callers } : Lir.State) := by
      have hr := before.running; cases target; simp_all [Lir.atState]
    rw [same] at failure
    exact DeepResultAt.of_fails failure

end
end IxCC.Cfg.Rc.Native.Spec
