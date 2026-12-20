import IxCK.Kernel.Admission.UniformProof
import IxCK.Kernel.Admission.UniformTierProof
import IxCK.Kernel.Verify.Cached.StreamConsts
import IxCK.Kernel.Verify.Inductives.CheckDeclInv

/-! # Declared constants and theorem records in the authenticated uniform fold -/

namespace Ix.Kernel.Cached

open Ix.Kernel.Frontend

variable {md : Mode} {μ : CheckMode} {ev : Evidences md}
    {env final : Env md} {ds : List (WithStored md)}

theorem StoredRun.extendsPrefix (h : StoredRun μ ev env ds final) :
    PushChain env (mkFEnv final) := by
  induction h with
  | nil => exact PushChain.refl _
  | cons _ step _ ih => exact step.trans ih

/-- The installed declaration can be recovered at its actual prefix, even after
the pending checks were run against the final index. -/
theorem StoredRun.at_entry (h : StoredRun μ ev env ds final)
    {entry : WithStored md} (hm : entry ∈ ds) :
    ∃ before after F,
      checkDeclU μ (fueledOps μ F) ev before entry.1 entry.2 = .ok after ∧
      PushChain env (mkFEnv before) ∧ PushChain after (mkFEnv final) := by
  induction h with
  | nil => simp at hm
  | cons head step rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, _, _, head, PushChain.refl _, rest.extendsPrefix⟩
    · obtain ⟨before, after, F, chk, h₁, h₂⟩ := ih hm
      exact ⟨before, after, F, chk, step.trans h₁, h₂⟩

theorem StoredRun.declares (h : StoredRun μ ev Env.empty ds final)
    {d : Declaration md} (hm : d ∈ ds.map Prod.fst)
    {cv : ConstantVal md} (hcv : Declaration.Declares d cv) :
    ∃ ci, final.find? cv.name = some ci ∧
      ci.toConstantVal.levelParams = cv.levelParams ∧ AnnotOf cv.type ci.toConstantVal.type := by
  obtain ⟨⟨d', rs⟩, hd, he⟩ := List.mem_map.mp hm
  change d' = d at he
  subst d'
  obtain ⟨before, after, F, hstep, _, ext⟩ := h.at_entry hd
  have ha := checkDeclU_anchor hstep
  have hc : checkDecl μ (fueledOps μ F) ev before d = .ok after := by
    change d.anchorMismatch? = none at ha
    simp only [checkDeclU, ha] at hstep
    cases d with
    | indDecl => exact False.elim hcv
    | _ => exact hstep
  obtain ⟨c, hmem, hname, hl, ht⟩ := checkDecl_declares hc hcv
  obtain ⟨new, hnew⟩ := ext.2.1
  have hfinal : c ∈ final.consts := by
    change final.consts = _ at hnew
    rw [hnew]
    exact List.mem_append_right _ hmem
  exact ⟨c, hname ▸ find?_of_mem_nodup (h.extendsPrefix.2.2 List.nodup_nil) hfinal, hl, ht⟩

end Ix.Kernel.Cached


namespace Ix.Kernel.Reader

open Ix.Kernel.Admission (bind_ok)

/-- Transfer success of a loop that visits every element to a second read
of the same list, without relating the two accumulators. -/
private theorem loop_reads {α β σ : Type} {f : α → σ → ReadM (ForInStep σ)}
    {xs : List α} {s out : σ} (h : forIn xs s f = .ok out) (g : α → ReadM β)
    (step : ∀ x acc q, f x acc = .ok q → ∃ next v, q = .yield next ∧ g x = .ok v) :
    ∃ vs, xs.mapM g = .ok vs := by
  induction xs generalizing s with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨q, hq, h⟩ := bind_ok h
    obtain ⟨next, v, rfl, hv⟩ := step x s q hq
    obtain ⟨vs, hvs⟩ := ih (s := next) h
    exact ⟨v :: vs, by rw [List.mapM_cons, hv, hvs]; rfl⟩

private theorem loop_pushes {α β : Type} {f : α → Array β → ReadM (ForInStep (Array β))}
    {xs : List α} {s out : Array β} (h : forIn xs s f = .ok out)
    (step : ∀ x acc q, f x acc = .ok q → ∃ v, q = .yield (acc.push v)) :
    ∃ vs, out.toList = s.toList ++ vs := by
  induction xs generalizing s with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨[], by simp [h]⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨q, hq, h⟩ := bind_ok h
    obtain ⟨v, rfl⟩ := step x s q hq
    obtain ⟨vs, hvs⟩ := ih (s := s.push v) h
    exact ⟨v :: vs, by simp [hvs]⟩

private theorem readRecursor_stored {cx : Ctx md} {lps : List Ix.Kernel.LevelParam}
    {ref : Ix.Kernel.ConstRef Address} {entry : RecEntry} {v}
    (h : readRecursor cx lps ref entry = .ok v) :
    ∃ r, storedRecursorAt cx ref = .ok r := by
  unfold readRecursor at h
  split at h
  · rename_i owner j
    split at h
    · rename_i rc hc
      split at h
      · rename_i i r hr
        exact ⟨r, by simp [storedRecursorAt, hc, hr, pure, Except.pure]⟩
      · cases h
    · cases h
  · cases h

private theorem branch_ok {α : Type} {p : Prop} [Decidable p] {x y : ReadM α} {v : α}
    (h : (if p then x else y) = .ok v) :
    (p ∧ x = .ok v) ∨ (¬p ∧ y = .ok v) := by
  split at h
  · exact .inl ⟨by assumption, h⟩
  · exact .inr ⟨by assumption, h⟩

private theorem lowerBare_first {rb : BlockRead md} {r : Read md}
    {cv : CVal md} {np ni : Nat} {tail : List (CVal md × Nat × Nat)}
    (ht : rb.types.toList = (cv, np, ni) :: tail)
    (h : lowerInductiveBare rb = .ok r) :
    ∃ rest, r.decls = #[.indDecl (.indInfo cv {} :: rest) rb.numParams] := by
  unfold lowerInductiveBare at h
  obtain ⟨r₀, h₀, h⟩ := bind_ok h
  split at h
  · cases h
  · cases h
    obtain ⟨nPd, types, ctors, ctorNames, recs⟩ := rb
    dsimp only at ht ⊢
    unfold lowerInductiveDeclsBare at h₀
    dsimp only at h₀
    split at h₀
    all_goals
      rcases branch_ok h₀ with ⟨_, h₀⟩ | ⟨_, h₀⟩
      all_goals
        obtain ⟨_, _, h₀⟩ := bind_ok h₀
        have he := Except.ok.inj h₀
        subst r
        simp only [ht, List.map_cons, List.cons_append]
        exact ⟨_, rfl⟩

/-- The bare declaration reader has already resolved the first member key,
each constructor type and each recursor reference. The side-record reader
repeats only these reads. -/
private theorem readBare_owner {cx : Ctx md} {owner : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {r : Read md}
    (h : readInductiveBareDecls cx owner c ms = .ok r) :
    ∃ cv rest nP b, r.decls = #[.indDecl (.indInfo cv {} :: rest) nP] ∧
      storedBlockRecords cx owner c ms = .ok (cv.name, b) := by
  unfold readInductiveBareDecls at h
  split at h
  · rename_i shape hs
    dsimp only at h
    rcases branch_ok h with ⟨hlen, h⟩ | ⟨_, h⟩
    · split at h
      · rename_i i first hf
        rcases branch_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · rcases branch_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · obtain ⟨types, ht, h⟩ := bind_ok h
            obtain ⟨cs, hc, h⟩ := bind_ok h
            obtain ⟨recs, hr, h⟩ := bind_ok h
            have hlen' : (storedIndcs shape ms).length = shape.order.size := by
              rw [beq_iff_eq, ← Array.length_toList, Array.toList_filterMap] at hlen
              exact hlen
            have hhead : (storedIndcs shape ms).head? = some (i, first) := by
              rw [← Array.getElem?_toList, Array.toList_filterMap] at hf
              rw [List.head?_eq_getElem?]
              exact hf
            rw [← Array.forIn_toList, Array.toList_filterMap] at ht hc
            change forIn (m := ReadM) (storedIndcs shape ms) _ _ = .ok types at ht
            change forIn (m := ReadM) (storedIndcs shape ms) _ _ = .ok cs at hc
            obtain ⟨tail, ht0⟩ := List.head?_eq_some_iff.mp hhead
            rw [ht0, List.forIn_cons] at ht
            obtain ⟨q, hq, ht⟩ := bind_ok ht
            obtain ⟨key, hk, hq⟩ := bind_ok hq
            obtain ⟨ty, _, hq⟩ := bind_ok hq
            simp only [pure, Except.pure, Except.ok.injEq] at hq
            subst q
            dsimp only at ht hk
            obtain ⟨more, htypes⟩ := loop_pushes ht (by
              intro x acc q hq
              obtain ⟨_, _, hq⟩ := bind_ok hq
              obtain ⟨_, _, hq⟩ := bind_ok hq
              exact ⟨_, (Except.ok.inj hq).symm⟩)
            simp only [Array.toList_push, List.nil_append,
              List.singleton_append] at htypes
            obtain ⟨rest, hd⟩ := lowerBare_first (h := h) htypes
            obtain ⟨ctors, hctors⟩ := loop_reads hc
                (fun x => ctorRecordsRead (storedReader cx owner c ms) x.2) (by
              intro x acc q hq
              obtain ⟨out, hout, hq⟩ := bind_ok hq
              have hread : ∃ vs, ctorRecordsRead (storedReader cx owner c ms) x.2 = .ok vs := by
                unfold ctorRecordsRead
                rw [← Array.forIn_toList, Array.toList_zipIdx] at hout
                rw [← List.zipIdx_map_fst 0 x.2.ctors.toList, List.mapM_map]
                apply loop_reads hout
                intro y st q hy
                rcases branch_ok hy with ⟨_, hy⟩ | ⟨_, hy⟩
                · rcases branch_ok hy with ⟨_, hy⟩ | ⟨_, hy⟩
                  · cases hy
                  · obtain ⟨_, _, hy⟩ := bind_ok hy
                    obtain ⟨ty, hty, hy⟩ := bind_ok hy
                    rcases branch_ok hy with ⟨_, hy⟩ | ⟨_, hy⟩
                    · refine ⟨_, ctorRecordOf y.1 ty, (Except.ok.inj hy).symm, ?_⟩
                      dsimp only [Function.comp, storedReader]
                      rw [hty]
                      rfl
                    · cases hy
                · cases hy
              obtain ⟨vs, hvs⟩ := hread
              exact ⟨_, vs, (Except.ok.inj hq).symm, hvs⟩)
            rw [← Array.forIn_toList] at hr
            obtain ⟨rrs, hrrs⟩ := loop_reads hr (storedRecursorAt cx) (by
              intro ref acc q hq
              split at hq
              · obtain ⟨_, hv, hq⟩ := bind_ok hq
                obtain ⟨v, hv'⟩ := readRecursor_stored hv
                exact ⟨_, v, (Except.ok.inj hq).symm, hv'⟩
              · cases hq)
            refine ⟨_, _, _, ⟨(storedIndcs shape ms).map (indRecordOf ·.2), ctors,
              rrs.map recRecordOf⟩, hd, ?_⟩
            simp only [storedBlockRecords, hs, hhead, hlen', bne_self_eq_false,
              Bool.false_eq_true, ↓reduceIte, hk, hctors, hrrs, bind, Except.bind,
              pure, Except.pure]
          · cases h
      · cases h
    · cases h
  · cases h

/-- A successful bare read of an inductive record yields its own stored fields,
keyed by the first former of its first declaration. Appended recursor twins
leave both the first declaration and the stored fields unchanged. -/
theorem readRecordBare_inductive_stored {cx : Ctx md} {st : State md} {owner : Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {r : Read md}
    (info : c.info = .muts ms)
    (inds : ms.any (fun | .indc _ => true | _ => false) = true)
    (read : readRecordBare cx st owner c = .ok r) :
    ∃ cv rest nP b, r.decls.toList.head? = some (.indDecl (.indInfo cv {} :: rest) nP) ∧
      storedBlockRecords cx owner c ms = .ok (cv.name, b) ∧ r.records = [(cv.name, b)] := by
  have hm := readRecordBare_inductive_records info inds read
  simp only [readRecordBare, info] at read
  split at read
  case isFalse h => exact (h inds).elim
  split at read
  · cases read
  obtain ⟨ri, hri, hfin⟩ := bind_ok read
  obtain ⟨r₀, h₀, rfl⟩ := readInductiveBare_ok hri
  obtain ⟨cv, rest, nP, b, hd, hb⟩ := readBare_owner h₀
  refine ⟨cv, rest, nP, b, ?_, hb, by rw [hm, storedRecordsList, hb]⟩
  rcases finishInductiveRead_spec hfin with rfl | ⟨_, _, rfl⟩ <;> simp [hd]

end Ix.Kernel.Reader

namespace Ix.Kernel.Admission
open Ix.Kernel.Frontend (attachStored)

open Ix.Kernel.Reader

universe u
variable {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint} {env : Env .anon}

private theorem uniform_read
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env)
    {t : RoleTable} (ht : admitBinding hash binding = .ok t)
    {constants : List (Address × Ixon.Constant)} (reading : RecordsRead limits records constants) :
    ∃ ev ds, prepareUniformWith hash binding pre limits records blobs hint = .ok (ev, ds) ∧
      readUniform hash t pre constants blobs hint = .ok (ev, ds) ∧
      Cached.checkDeclsStored .verified .strict ev ds limits.fold = .ok env := by
  obtain ⟨ev, ds, hp, hc⟩ := checkUniformWith_run h
  obtain ⟨_, _, _, _, _, hb, hr, _, hu⟩ := prepareUniformWith_reading hp
  have he := (admitBinding_ok_iff _ _ _).mpr hb
  rw [ht] at he
  cases he
  obtain rfl := reading.deterministic hr
  exact ⟨ev, ds, hp, hu, hc⟩

private theorem input_entries (V : Type u) [SetTheory V]
    {t : RoleTable} {constants : Ingress.Constants} {ev : Evidences .anon}
    {ds : Array (Frontend.WithStored .anon)} {cfg : Cached.FoldConfig}
    (hu : readUniform hash t pre constants blobs hint = .ok (ev, ds))
    (hc : Cached.checkDeclsStored .verified .strict ev ds cfg = .ok env)
    {owner : Address} {c : Ixon.Constant} (hm : (owner, c) ∈ constants) :
    ∃ st r, readRecordBare (streamContext hash t pre constants blobs hint) st owner c = .ok r ∧
    ∀ d ∈ r.decls, ∃ before after F rs,
      (d, rs) ∈ ds.toList ∧ checkDeclU .verified (fueledOps .verified F)
        ev before d rs = .ok after ∧
      Cached.PushChain after (mkFEnv env) ∧
      ∀ cv caps rest nP b, d = .indDecl (.indInfo cv caps :: rest) nP →
        (cv.name, b) ∈ r.records → rs = some b := by
  obtain ⟨raw, _, _, _, _, idx, _, hw, _, _, _, hi, _, hperm⟩ := readUniform_spec hu
  obtain ⟨_, reads, _, _⟩ := readStreamBareWithStored_spec hw
  obtain ⟨st, r, read, hdecl, hstored⟩ := reads.mem_input hm
  refine ⟨st, r, read, ?_⟩
  intro d hd
  have mem : attachStored idx d ∈ ds.toList := hperm.mem_iff.mpr
    (List.mem_append_left _ (List.mem_map.mpr ⟨d, Array.mem_toList_iff.mpr (hdecl d hd), rfl⟩))
  obtain ⟨before, after, F, step, _, ext⟩ := (Cached.checkDeclsStored_sound V rfl hc).2.1.at_entry mem
  refine ⟨before, after, F, (attachStored idx d).2, ?_, step, ext, ?_⟩
  · exact mem
  rintro cv caps rest nP b rfl hrec
  exact (hi cv.name b).mpr (hstored _ hrec)

/-- Each declaration emitted by a bare input read is checked with the index
built from that input stream. If a family has a stored record under its first
member, the reference step uses that exact record. -/
theorem checkUniformWith_input (V : Type u) [SetTheory V]
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env)
    {t : RoleTable} (ht : admitBinding hash binding = .ok t)
    {constants : List (Address × Ixon.Constant)} (reading : RecordsRead limits records constants)
    {owner : Address} {c : Ixon.Constant} (hm : (owner, c) ∈ constants) :
    ∃ ev ds, prepareUniformWith hash binding pre limits records blobs hint = .ok (ev, ds) ∧
      ∃ st r, readRecordBare (streamContext hash t pre constants blobs hint) st owner c = .ok r ∧
      ∀ d ∈ r.decls, ∃ before after F rs,
        checkDeclU .verified (fueledOps .verified F)
          ev before d rs = .ok after ∧
        Cached.PushChain after (mkFEnv env) ∧
        ∀ cv caps rest nP b, d = .indDecl (.indInfo cv caps :: rest) nP →
          (cv.name, b) ∈ r.records → rs = some b := by
  obtain ⟨ev, ds, hp, hu, hc⟩ := uniform_read h ht reading
  obtain ⟨st, r, read, entries⟩ := input_entries V hu hc hm
  refine ⟨ev, ds, hp, st, r, read, ?_⟩
  intro d hd
  obtain ⟨before, after, F, rs, _, step, ext, fields⟩ := entries d hd
  exact ⟨before, after, F, rs, step, ext, fields⟩

private theorem input_inductive (V : Type u) [SetTheory V]
    {t : RoleTable} {constants : Ingress.Constants} {ev : Evidences .anon}
    {ds : Array (Frontend.WithStored .anon)} {cfg : Cached.FoldConfig}
    (hu : readUniform hash t pre constants blobs hint = .ok (ev, ds))
    (hc : Cached.checkDeclsStored .verified .strict ev ds cfg = .ok env)
    {owner : Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hm : (owner, c) ∈ constants) (info : c.info = .muts ms)
    (inds : ms.any (fun | .indc _ => true | _ => false) = true) :
    ∃ st r cv rest nP b before after F,
      readRecordBare (streamContext hash t pre constants blobs hint) st owner c = .ok r ∧
      r.decls.toList.head? = some (.indDecl (.indInfo cv {} :: rest) nP) ∧
      storedBlockRecords (streamContext hash t pre constants blobs hint) owner c ms =
        .ok (cv.name, b) ∧
      r.records = [(cv.name, b)] ∧
      (.indDecl (.indInfo cv {} :: rest) nP, some b) ∈ ds.toList ∧
      checkDeclU .verified (fueledOps .verified F) ev before
        (.indDecl (.indInfo cv {} :: rest) nP) (some b) = .ok after ∧
      Cached.PushChain after (mkFEnv env) := by
  obtain ⟨st, r, read, entries⟩ := input_entries V hu hc hm
  obtain ⟨cv, rest, nP, b, hd, hb, hr⟩ := readRecordBare_inductive_stored info inds read
  obtain ⟨before, after, F, rs, mem, step, ext, fields⟩ :=
    entries _ (Array.mem_toList_iff.mp (List.mem_of_head? hd))
  obtain rfl := fields cv {} rest nP b rfl (by simp [hr])
  exact ⟨st, r, cv, rest, nP, b, before, after, F, read, hd, hb,
    hr, mem, step, ext⟩

/-- Each decoded inductive input supplies the stored fields passed with its
first declaration. The pair occurs in the accepted fold even when prelude
preparation reorders declarations or the reader appends recursor twins. -/
theorem checkUniformWith_inductive (V : Type u) [SetTheory V]
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env)
    {t : RoleTable} (ht : admitBinding hash binding = .ok t)
    {constants : Ingress.Constants} (reading : RecordsRead limits records constants)
    {owner : Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hm : (owner, c) ∈ constants) (info : c.info = .muts ms)
    (inds : ms.any (fun | .indc _ => true | _ => false) = true) :
    ∃ ev ds, prepareUniformWith hash binding pre limits records blobs hint = .ok (ev, ds) ∧
      Cached.checkDeclsStored .verified .strict ev ds limits.fold = .ok env ∧
      ∃ st r cv rest nP b before after F,
        readRecordBare (streamContext hash t pre constants blobs hint) st owner c = .ok r ∧
        r.decls.toList.head? = some (.indDecl (.indInfo cv {} :: rest) nP) ∧
        storedBlockRecords (streamContext hash t pre constants blobs hint) owner c ms =
          .ok (cv.name, b) ∧
        r.records = [(cv.name, b)] ∧
        (.indDecl (.indInfo cv {} :: rest) nP, some b) ∈ ds.toList ∧
        checkDeclU .verified (fueledOps .verified F) ev before
          (.indDecl (.indInfo cv {} :: rest) nP) (some b) = .ok after ∧
        Cached.PushChain after (mkFEnv env) := by
  obtain ⟨ev, ds, hp, hu, hc⟩ := uniform_read h ht reading
  exact ⟨ev, ds, hp, hc, input_inductive V hu hc hm info inds⟩

/-- The tiered byte checker authenticates the complete stream. Each inductive
in its logical partition supplies the stored fields of the exact declaration
pair checked in that partition's fold. -/
theorem checkUniformTieredUsing_inductive (V : Type u) [SetTheory V]
    {prelude : RoleTable → Except String (Prelude .anon)} {ts : List (Tier.TierConst .anon)}
    (h : checkUniformTieredUsing prelude hash binding limits records blobs hint = .ok (env, ts)) :
    Authentic hash records blobs ∧ ∃ t pre constants ev ds,
      admitBinding hash binding = .ok t ∧ prelude t = .ok pre ∧
      decodeRecords limits records = .ok constants ∧
      readUniform hash t pre (partitionTier constants).1 blobs hint = .ok (ev, ds) ∧
      Cached.checkDeclsStored .verified .strict ev ds limits.fold = .ok env ∧
      ∀ owner c ms, (owner, c) ∈ (partitionTier constants).1 → c.info = .muts ms →
        ms.any (fun | .indc _ => true | _ => false) = true →
        ∃ st r cv rest nP b before after F,
          readRecordBare (streamContext hash t pre (partitionTier constants).1 blobs hint)
            st owner c = .ok r ∧
          r.decls.toList.head? = some (.indDecl (.indInfo cv {} :: rest) nP) ∧
          storedBlockRecords (streamContext hash t pre (partitionTier constants).1 blobs hint)
            owner c ms = .ok (cv.name, b) ∧
          r.records = [(cv.name, b)] ∧
          (.indDecl (.indInfo cv {} :: rest) nP, some b) ∈ ds.toList ∧
          checkDeclU .verified (fueledOps .verified F) ev before
            (.indDecl (.indInfo cv {} :: rest) nP) (some b) = .ok after ∧
          Cached.PushChain after (mkFEnv env) := by
  obtain ⟨auth, t, pre, constants, ht, hpre, hd, checked⟩ := checkUniformTieredUsing_ok h
  obtain ⟨ev, ds, hu, hc⟩ := (checkUniformTiered_ok V checked).1
  refine ⟨auth, t, pre, constants, ev, ds, ht, hpre, hd, hu, hc, ?_⟩
  intro owner c ms hm info inds
  exact input_inductive V hu hc hm info inds

theorem checkUniformWith_consts (V : Type u) [SetTheory V]
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env)
    {t : RoleTable} (ht : admitBinding hash binding = .ok t)
    {constants : List (Address × Ixon.Constant)} (reading : RecordsRead limits records constants)
    {owner : Address} {c : Ixon.Constant}
    (hm : (owner, c) ∈ constants) (hs : isSingleton c.info = true) :
    ∃ st d, SingletonRead (streamContext hash t pre constants blobs hint) st owner c d ∧
      ∀ cv, Cached.Declaration.Declares d cv →
        ∃ ci, env.find? cv.name = some ci ∧
          ci.toConstantVal.levelParams = cv.levelParams ∧ AnnotOf cv.type ci.toConstantVal.type := by
  obtain ⟨ev, ds, _, hu, hc⟩ := uniform_read h ht reading
  obtain ⟨raw, _, _, _, _, _, _, hw, _, hd, _⟩ := readUniform_spec hu
  obtain ⟨_, reads, _⟩ := readStreamBareWithStored_spec hw
  obtain ⟨st, r, read, hdecl, _⟩ := reads.mem_input hm
  have hfull : readRecord (streamContext hash t pre constants blobs hint) st owner c = .ok r := by
    unfold readRecordBare at read
    cases hi : c.info <;> simp only [hi] at read <;> first | exact read | simp [isSingleton, hi] at hs
  obtain ⟨d, hsing, hds⟩ := readRecord_singleton hs hfull
  have hmem := Frontend.mem_preparePrelude (pre := pre.ix) (hdecl d (by simp [hds]))
  rw [← hd] at hmem
  have hm' := Array.mem_toList_iff.mpr hmem
  rw [Array.toList_map] at hm'
  exact ⟨st, d, hsing, fun _ hcv => (Cached.checkDeclsStored_sound V rfl hc).2.1.declares hm' hcv⟩

/-- An authenticated theorem whose declared type reads as the False role cannot
be accepted, even if its body was checked on another worker. -/
theorem checkUniformWith_no_False_theorem (V : Type u) [SetTheory V]
    (h : checkUniformWith hash binding pre limits records blobs hint = .ok env)
    {t : RoleTable} (ht : admitBinding hash binding = .ok t)
    {constants : List (Address × Ixon.Constant)} (reading : RecordsRead limits records constants)
    {owner : Address} {c : Ixon.Constant} {d : Ixon.Definition}
    (hm : (owner, c) ∈ constants) (hc : c.info = .defn d) (hk : d.kind = .thm)
    (hty : (definitionReader (streamContext hash t pre constants blobs hint) owner c d).read d.typ =
      .ok (.const (roleKey .false) [])) : False := by
  obtain ⟨_, decl, hread, declares⟩ := checkUniformWith_consts V h ht reading hm
    (by simp [isSingleton, hc])
  cases hread with
  | defn info _ typ _ kind =>
    rw [hc] at info
    cases info
    rw [hty] at typ
    cases typ
    rw [hk] at kind
    cases kind
    obtain ⟨ci, hfind, _, hann⟩ := declares _ rfl
    have hmem : ci ∈ env.consts := List.mem_of_find?_eq_some hfind
    apply checkUniformWith_no_proof_of_False V h ci hmem
    change ci.toConstantVal.type.resetMeta = .const (roleKey .false) [] at hann
    cases he : ci.toConstantVal.type <;> simp [he, Expr.resetMeta] at hann ⊢
    exact hann
  | axio info => rw [hc] at info; cases info
  | quot info => rw [hc] at info; cases info

end Ix.Kernel.Admission
