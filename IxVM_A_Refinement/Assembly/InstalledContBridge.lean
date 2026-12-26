import IxVM_A_Refinement.Decl.ModeledBlockPos
import IxVM_A_Refinement.Assembly.FoldClause
import IxVM_A_Refinement.Assembly.TypingRecBasisFresh

/-! # Constructing `Decl.InstalledContFacts` from `FoldClauseWith`

Builds `Decl.InstalledContFacts (Core.Ctx.stored ⟨E, env, t, lim⟩)` from:
* `FoldClauseWith L t E lim env Reg` (providing `indBlocks : IndBlockFacts t E env` and
  `unresolved : env.find? Core.unresolvedKey = none`);
* `PreludePinned t` and `RecordsFor R E` (pinning the committed prelude roles and records in `E`,
  discharging `ind_ne_quot` and the 5 concrete basis inductive blocks);
* `∀ kind, ∀ ci ∈ kind.declsA, ci ∈ env.consts` (`TableShape.pins` + extension) and
  `(env.consts.map (·.name)).Nodup` (so every constant of `TableInhabit.basisEnv` is found in
  `env`). -/

set_option linter.unusedVariables false

namespace IxVM.Refinement.Typing

open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open IxVM.Consistency
open Ix.Kernel (ConstantInfo ConstantVal IndCaps Key Level Env BasisKind)
open Ix.Kernel.Semantics (NativeFam)
open IxVM.Refinement.Decl (ConstsAtLevels constsAtLevelsB constsAtLevels_of_bool InstalledContFacts)

/-! ## Record uniqueness from `EnvDecoded` and `Good` -/

private theorem record_eq_of_good {c : Core.Ctx} {cblk : _root_.Address} {cb₀ cb : Ixon.Constant}
    {bytes : ByteArray} {cs : List (Call F)}
    (hdec : Ingress.EnvDecoded c.E) (hrec : Ix.Cert.recordAt c.E cblk = some cb₀)
    (hgood : Core.Good c cs) (hhash : Hashed cs bytes)
    (haddr : IxVM.V05.blake3 bytes = cblk) (hde : IxVM.V05.Ixon.deConstantExact bytes = .ok cb) :
    cb = cb₀ := by
  obtain ⟨lc₀, hlc₀, -, hex₀, -⟩ := hdec.recordAt_deConstantExact hrec
  have hbytes : bytes = lc₀.rawBytes := by
    by_contra hne
    exact hgood.1 (.inl ⟨cblk, lc₀.rawBytes, bytes, .inl (.inl ⟨lc₀, hlc₀, rfl⟩), hhash, hne, haddr⟩)
  rw [hbytes, hex₀] at hde
  exact (Except.ok.inj hde).symm

/-! ## Basis lookups in any extension of `basisEnv` -/

private theorem env_find_of_basisEnv {env : Env .anon}
    (hpins : ∀ (kind : BasisKind), ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)), ci ∈ env.consts)
    (hnd : (env.consts.map (·.name)).Nodup) {k : Key .anon} {ci : ConstantInfo .anon}
    (hf : IxVM.Refinement.TableInhabit.basisEnv.find? k = some ci) :
    env.find? k = some ci := by
  obtain ⟨hmem, hname⟩ := basisEnv_find_mem hf
  obtain ⟨kind, hkind⟩ := IxVM.Refinement.TableInhabit.basisEnv_pinned ci hmem
  have hin : ci ∈ env.consts := hpins kind ci hkind
  have hfind := Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd ci hin
  rwa [hname] at hfind

/-! ## Decided checks on `Quot` and the 19 reserved basis names -/

private def findPreludeRow (a : _root_.Address) : Option Ixon.Constant :=
  (RoleVal.committedPreludeList.find? fun p => p.1 == a).map Prod.snd

private theorem findPreludeRow_mem {a : _root_.Address} {cm : Ixon.Constant}
    (h : findPreludeRow a = some cm) : (a, cm) ∈ RoleVal.committedPreludeList := by
  unfold findPreludeRow at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨p, hp, hcm⟩ := h
  have hmem := List.mem_of_find?_eq_some hp
  have hpa : p.1 = a :=
    beq_iff_eq.mp (List.find?_some (p := fun q : _root_.Address × Ixon.Constant => q.1 == a) hp)
  cases p with
  | mk a' cm' =>
    dsimp at hpa hcm
    subst hpa hcm
    exact hmem

private def quotRowNotIPrjB : Bool :=
  decide (Ix.Kernel.Role.quot ∈ preludeRoles) &&
  match RoleVal.committedDefaultRoleTable.addressOf? .quot with
  | some a =>
    match findPreludeRow a with
    | some cm => match cm.info with | .iPrj _ => false | _ => true
    | none => false
  | none => false

private theorem quotRowNotIPrj_ok : quotRowNotIPrjB = true := by
  decide +kernel

private def basisIndEntryOk : Key .anon → Bool
  | .role r =>
    decide (r ∈ preludeRoles) &&
    match RoleVal.committedDefaultRoleTable.addressOf? r with
    | some a =>
      match findPreludeRow a with
      | some cm =>
        match cm.info with
        | .iPrj ip =>
          ip.idx == 0 && Core.iprjAddr ip.block 0 == a &&
          match findPreludeRow ip.block with
          | some cb =>
            match cb.info with
            | .muts (ms : Array Ixon.MutConst) =>
              ms.size == 1 &&
              match ms[0]? with
              | some (Ixon.MutConst.indc ind) =>
                match IxVM.Refinement.TableInhabit.basisEnv.find? (.role r) with
                | some (.indInfo _ capsM) =>
                  capsM.all == [.role r] &&
                  capsM.nparams == ind.params.toNat &&
                  capsM.ctors.length == ind.ctors.size &&
                  (List.range ind.ctors.size).all (fun j =>
                    let addr := Core.cprjAddr ip.block 0 j
                    match capsM.ctors[j]? with
                    | some (.role rc) =>
                      decide (rc ∈ preludeRoles) &&
                      RoleVal.committedDefaultRoleTable.addressOf? rc == some addr &&
                      match IxVM.Refinement.TableInhabit.basisEnv.find? (.role rc) with
                      | some (.ctorInfo cvC nPc _) =>
                        match cvC.type.stripPis nPc with
                        | some (_, body) => constsAtLevelsB [.role r] (cvC.levelParams.map .param) body
                        | none => false
                      | _ => false
                    | _ => false)
                | _ => false
              | _ => false
            | _ => false
          | none => false
        | _ => true
      | none => false
    | none => false
  | _ => false

set_option maxRecDepth 100000 in
private theorem reservedBasisNames_indEntryOk :
    (Ix.Kernel.reservedBasisNames : List (Key .anon)).all basisIndEntryOk = true := by
  decide +kernel

private theorem preludePinned_default_eq {t : Ix.Kernel.RoleTable} (hpin : PreludePinned t)
    {r : Ix.Kernel.Role} (hr : r ∈ preludeRoles) :
    t.addressOf? r = RoleVal.committedDefaultRoleTable.addressOf? r := by
  obtain ⟨b₀, t₀, hdef, hadm, heq⟩ := hpin
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  rw [← ht₀]
  exact heq r hr

/-! ## Building `InstalledContFacts` -/

/-- Construct `Decl.InstalledContFacts` at `Core.Ctx.stored ⟨E, env, t, lim⟩` from `FoldClauseWith`,
`PreludePinned`, `RecordsFor`, and `basisEnv ⊆ env`. -/
theorem installedContFacts_of_foldClause {L : Env .anon → NativeFam .anon → Prop}
    {t : Ix.Kernel.RoleTable} {R E : Ixon.Env} {lim : Option Nat} {env : Env .anon}
    {Reg : NativeFam .anon → Prop}
    (hC : FoldClauseWith.{u} L t E lim env Reg)
    (hpin : PreludePinned t) (hE : RecordsFor R E)
    (hpins : ∀ (kind : BasisKind), ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)), ci ∈ env.consts)
    (hnd : (env.consts.map (·.name)).Nodup) :
    InstalledContFacts (Core.Ctx.stored ⟨E, env, t, lim⟩) where
  ind_ne_quot := by
    intro a cm p hcm hinfo hq
    have hne_unres : (Core.Ctx.stored ⟨E, env, t, lim⟩).κ a ≠ Core.unresolvedKey := by
      rw [hq]; decide
    have hka : Core.keyOf t a = .role .quot :=
      ((Core.Ctx.stored ⟨E, env, t, lim⟩).key_eq hne_unres).symm.trans hq
    have ha_t : t.addressOf? .quot = some a := Core.addressOf_of_keyOf hC.tableWf hka
    have hqok := quotRowNotIPrj_ok
    unfold quotRowNotIPrjB at hqok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqok
    obtain ⟨hpre, hrow⟩ := hqok
    have ha_def : RoleVal.committedDefaultRoleTable.addressOf? .quot = some a :=
      (preludePinned_default_eq hpin hpre).symm.trans ha_t
    rw [ha_def] at hrow
    dsimp only at hrow
    cases hf : findPreludeRow a with
    | none => rw [hf] at hrow; cases hrow
    | some cm₀ =>
      rw [hf] at hrow
      dsimp only at hrow
      have hrec₀ : Ix.Cert.recordAt E a = some cm₀ :=
        recordAt_of_committedPrelude hE (findPreludeRow_mem hf)
      change Ix.Cert.recordAt E a = some cm at hcm
      rw [hcm] at hrec₀
      have hcm_eq : cm = cm₀ := Option.some.inj hrec₀
      rw [← hcm_eq, hinfo] at hrow
      cases hrow
  ind_pos_lps := hC.indBlocks.ind_pos_lps
  ctor_pos_lps := hC.indBlocks.ctor_pos_lps
  muts_block := by
    intro cblk cb bytes cs hhas hgood hhash haddr hde
    obtain ⟨i₀, cm₀, ip₀, cv₀, caps₀, hfind₀, hcm₀, hip₀, hblk₀⟩ := hhas
    change env.find? ((Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.iprjAddr cblk i₀)) =
      some (.indInfo cv₀ caps₀) at hfind₀
    change Ix.Cert.recordAt E (Core.iprjAddr cblk i₀) = some cm₀ at hcm₀
    have hne_unres₀ : (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.iprjAddr cblk i₀) ≠ Core.unresolvedKey := by
      intro heq
      rw [heq, hC.unresolved] at hfind₀
      cases hfind₀
    have hk₀ : (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.iprjAddr cblk i₀) =
        Core.keyOf t (Core.iprjAddr cblk i₀) :=
      (Core.Ctx.stored ⟨E, env, t, lim⟩).key_eq hne_unres₀
    rw [hk₀] at hfind₀
    cases hres : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t (Core.iprjAddr cblk i₀)) with
    | false =>
      obtain ⟨cb', ms, ak, hcb', hms, h1, h2, h3, hpref, hmems, _⟩ :=
        hC.indBlocks.nonBasisBlocks hfind₀ hres hcm₀ hip₀
      rw [hblk₀] at hcb' hmems
      have hcb_eq : cb = cb' := record_eq_of_good hE.1 hcb' hgood hhash haddr hde
      subst hcb_eq
      refine ⟨ms, ak, hcb', hms, h1, h2, h3, hpref, fun i hi ind hind => ?_⟩
      obtain ⟨⟨cvM, capsM, hfindM, hallM, hnpM, hctM⟩, hctors⟩ := hmems i hi ind hind
      have hκM : (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.iprjAddr cblk i) =
          Core.keyOf t (Core.iprjAddr cblk i) :=
        Core.Ctx.stored_key_of_find (c := ⟨E, env, t, lim⟩) hfindM
      have hκ_all : ∀ m < ak,
          (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.iprjAddr cblk m) =
            Core.keyOf t (Core.iprjAddr cblk m) := by
        intro m hm
        obtain ⟨indM, hindM⟩ := (hpref m (by omega)).mpr hm
        obtain ⟨⟨_, _, hfm, _, _, _⟩, -⟩ := hmems m hm indM hindM
        exact Core.Ctx.stored_key_of_find (c := ⟨E, env, t, lim⟩) hfm
      have hlist_eq :
          ((List.range ak).map fun m => (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.iprjAddr cblk m)) =
            ((List.range ak).map fun m => Core.keyOf t (Core.iprjAddr cblk m)) :=
        List.map_congr_left fun m hm => hκ_all m (List.mem_range.mp hm)
      have hctors_list_eq :
          ((List.range ind.ctors.size).map fun j => (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.cprjAddr cblk i j)) =
            ((List.range ind.ctors.size).map fun j => Core.keyOf t (Core.cprjAddr cblk i j)) := by
        refine List.map_congr_left fun j hj => ?_
        obtain ⟨_, _, _, hfc, -⟩ := hctors j (List.mem_range.mp hj)
        exact Core.Ctx.stored_key_of_find (c := ⟨E, env, t, lim⟩) hfc
      refine ⟨by rw [hκM]; exact Core.Resolved.ne,
        ⟨cvM, capsM, by rw [hκM]; exact hfindM, hallM.trans hlist_eq.symm, hnpM, hctM.trans hctors_list_eq.symm⟩,
        fun j hj => ?_⟩
      obtain ⟨cvC, nPc, nFj, hfindC, hcal⟩ := hctors j hj
      have hκC : (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.cprjAddr cblk i j) =
          Core.keyOf t (Core.cprjAddr cblk i j) :=
        Core.Ctx.stored_key_of_find (c := ⟨E, env, t, lim⟩) hfindC
      refine ⟨cvC, nPc, nFj, by rw [hκC]; exact hfindC, fun pbs body hst => ?_⟩
      rw [hlist_eq]
      exact hcal pbs body hst
    | true =>
      generalize ha₀_eq : Core.iprjAddr cblk i₀ = a₀ at hfind₀ hcm₀ hres
      have hmem_res : Core.keyOf t a₀ ∈
          (Ix.Kernel.reservedBasisNames : List (Key .anon)) :=
        List.mem_of_elem_eq_true hres
      have hok : basisIndEntryOk (Core.keyOf t a₀) = true :=
        List.all_eq_true.mp reservedBasisNames_indEntryOk _ hmem_res
      cases hk : Core.keyOf t a₀ with
      | id _ => rw [hk] at hok; cases hok
      | aux _ _ => rw [hk] at hok; cases hok
      | role r =>
        rw [hk] at hok
        unfold basisIndEntryOk at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hpre, hrow⟩ := hok
        have ha_t : t.addressOf? r = some a₀ :=
          Core.addressOf_of_keyOf hC.tableWf hk
        have ha_def : RoleVal.committedDefaultRoleTable.addressOf? r = some a₀ :=
          (preludePinned_default_eq hpin hpre).symm.trans ha_t
        rw [ha_def] at hrow
        dsimp only at hrow
        cases hfr : findPreludeRow a₀ with
        | none => rw [hfr] at hrow; cases hrow
        | some cm_pre =>
          rw [hfr] at hrow
          dsimp only at hrow
          have hrec_pre : Ix.Cert.recordAt E a₀ = some cm_pre :=
            recordAt_of_committedPrelude hE (findPreludeRow_mem hfr)
          rw [hcm₀] at hrec_pre
          have hcm_eq : cm₀ = cm_pre := Option.some.inj hrec_pre
          rw [← hcm_eq, hip₀] at hrow
          dsimp only at hrow
          simp only [Bool.and_eq_true, beq_iff_eq] at hrow
          obtain ⟨⟨_, hiprj0⟩, hcb_check⟩ := hrow
          rw [hblk₀] at hiprj0 hcb_check
          cases hfrb : findPreludeRow cblk with
          | none => rw [hfrb] at hcb_check; cases hcb_check
          | some cb' =>
            rw [hfrb] at hcb_check
            dsimp only at hcb_check
            have hcb_rec : Ix.Cert.recordAt E cblk = some cb' :=
              recordAt_of_committedPrelude hE (findPreludeRow_mem hfrb)
            have hcb_eq : cb = cb' := record_eq_of_good hE.1 hcb_rec hgood hhash haddr hde
            subst hcb_eq
            cases hinfo_b : cb.info with
            | muts ms =>
              rw [hinfo_b] at hcb_check
              dsimp only at hcb_check
              simp only [Bool.and_eq_true, beq_iff_eq] at hcb_check
              obtain ⟨hms_sz, hms0⟩ := hcb_check
              cases hm0 : ms[0]? with
              | none => rw [hm0] at hms0; cases hms0
              | some mc0 =>
                rw [hm0] at hms0
                cases mc0 with
                | indc ind =>
                  cases hfb : IxVM.Refinement.TableInhabit.basisEnv.find? (.role r) with
                  | none => rw [hfb] at hms0; cases hms0
                  | some ciM =>
                    rw [hfb] at hms0
                    cases ciM with
                    | indInfo cvM capsM =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hms0
                      obtain ⟨⟨⟨hcaps_all, hcaps_np⟩, hcaps_clen⟩, hctors_ok⟩ := hms0
                      refine ⟨ms, 1, hcb_rec, rfl, by omega, by omega, by decide, ?_, ?_⟩
                      · intro i hi
                        have hi0 : i = 0 := by omega
                        subst hi0
                        exact ⟨fun _ => by omega, fun _ => ⟨ind, hm0⟩⟩
                      · intro i hi ind' hind'
                        have hi0 : i = 0 := by omega
                        subst hi0
                        rw [hm0] at hind'
                        have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj hind'.symm)
                        subst hind_eq
                        have hk_iprj0 : Core.keyOf t (Core.iprjAddr cblk 0) = .role r := by
                          rw [hiprj0]; exact hk
                        have hfindM : env.find? (Core.keyOf t (Core.iprjAddr cblk 0)) =
                            some (.indInfo cvM capsM) := by
                          rw [hk_iprj0]
                          exact env_find_of_basisEnv hpins hnd hfb
                        have hκ0 : (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.iprjAddr cblk 0) =
                            Core.keyOf t (Core.iprjAddr cblk 0) :=
                          Core.Ctx.stored_key_of_find (c := ⟨E, env, t, lim⟩) hfindM
                        have hlist :
                            ((List.range 1).map fun m =>
                              (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.iprjAddr cblk m)) =
                              [.role r] := by
                          simp [hκ0, hk_iprj0]
                        have hctor_at : ∀ j < ind'.ctors.size,
                            ∃ rc cvC nPc nFj,
                              capsM.ctors[j]? = some (.role rc) ∧
                              (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.cprjAddr cblk 0 j) = .role rc ∧
                              env.find? ((Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.cprjAddr cblk 0 j)) =
                                some (.ctorInfo cvC nPc nFj) ∧
                              ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
                                ConstsAtLevels ((List.range 1).map fun m =>
                                    (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.iprjAddr cblk m))
                                  (cvC.levelParams.map .param) body := by
                          intro j hj
                          have hcj := List.all_eq_true.mp hctors_ok j (List.mem_range.mpr hj)
                          cases hckj : capsM.ctors[j]? with
                          | none => rw [hckj] at hcj; cases hcj
                          | some ck =>
                            rw [hckj] at hcj
                            cases ck with
                            | id _ | aux _ _ => cases hcj
                            | role rc =>
                              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcj
                              obtain ⟨⟨hrc_pre, hrc_addr_def⟩, hrc_find⟩ := hcj
                              have hrc_addr_t : t.addressOf? rc = some (Core.cprjAddr cblk 0 j) :=
                                (preludePinned_default_eq hpin hrc_pre).trans hrc_addr_def
                              have hk_cprj : Core.keyOf t (Core.cprjAddr cblk 0 j) = .role rc :=
                                Core.keyOf_of_addressOf hC.tableWf hrc_addr_t
                              cases hfc : IxVM.Refinement.TableInhabit.basisEnv.find? (.role rc) with
                              | none => rw [hfc] at hrc_find; cases hrc_find
                              | some ciC =>
                                rw [hfc] at hrc_find
                                cases ciC with
                                | ctorInfo cvC nPc nFj =>
                                  have hfindC : env.find? (Core.keyOf t (Core.cprjAddr cblk 0 j)) =
                                      some (.ctorInfo cvC nPc nFj) := by
                                    rw [hk_cprj]
                                    exact env_find_of_basisEnv hpins hnd hfc
                                  have hκC : (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.cprjAddr cblk 0 j) =
                                      Core.keyOf t (Core.cprjAddr cblk 0 j) :=
                                    Core.Ctx.stored_key_of_find (c := ⟨E, env, t, lim⟩) hfindC
                                  refine ⟨rc, cvC, nPc, nFj, rfl, by rw [hκC, hk_cprj],
                                    by rw [hκC]; exact hfindC, fun pbs body hst => ?_⟩
                                  dsimp only at hrc_find
                                  rw [hst] at hrc_find
                                  dsimp only at hrc_find
                                  rw [hlist]
                                  exact constsAtLevels_of_bool hrc_find
                                | _ => cases hrc_find
                        have hcaps_ctors_eq : capsM.ctors =
                            ((List.range ind'.ctors.size).map fun j =>
                              (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.cprjAddr cblk 0 j)) := by
                          apply List.ext_getElem
                          · simp [hcaps_clen]
                          · intro j hj1 hj2
                            have hj : j < ind'.ctors.size := by simpa using hj2
                            obtain ⟨rc, _, _, _, hck, hκ, -, -⟩ := hctor_at j hj
                            simp only [List.getElem_map, List.getElem_range]
                            rw [hκ]
                            rw [List.getElem?_eq_getElem hj1] at hck
                            exact Option.some.inj hck
                        refine ⟨by rw [hκ0]; exact Core.Resolved.ne,
                          ⟨cvM, capsM, by rw [hκ0]; exact hfindM,
                            hcaps_all.trans hlist.symm, hcaps_np, hcaps_ctors_eq⟩,
                          fun j hj => ?_⟩
                        obtain ⟨_, cvC, nPc, nFj, _, _, hfc, hcal⟩ := hctor_at j hj
                        exact ⟨cvC, nPc, nFj, hfc, hcal⟩
                    | _ => cases hms0
                | defn _ | recr _ => cases hms0
            | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ =>
              rw [hinfo_b] at hcb_check; cases hcb_check

end IxVM.Refinement.Typing
