module

import IxCK.Kernel.Verify.Inductives.DirectInv
public import IxCK.Kernel.Verify.EnvGuards
public import IxCK.Kernel.Semantics.Inductives.DeclBlock
import IxCK.Kernel.Verify.Extend.Inversions
import IxCK.Kernel.Verify.ExceptBind
import IxCK.Kernel.Inductives.FieldTele
import IxCK.Kernel.Verify.Inductives.BlockWF
import IxCK.Kernel.Verify.Inductives.BlockInvAt
import IxCK.Kernel.Verify.Inductives.GenRecRun
import IxCK.Kernel.Verify.Inductives.StoredRecsInv

@[expose] public section

/-!
# The uniform install keeps the η-families closed

The declaration fold's η half at the `.indDecl` dispatch
(`declBlockRun_etaClosed`), with the stage lemmas it uses: every store
is a **fresh cons**, so `EtaFamiliesClosed.cons_nonind` applies at
every step that stores no η-claiming former.
-/

namespace Ix.Kernel.Semantics

variable {md : Mode}

open Ix.Kernel (Env Expr Key Level CheckMode ConstantVal ConstantInfo LevelParam
  fueledOps checkConstantVal
  checkStructProjTable projTableName EtaFamiliesClosed ProjEntry)

/-! ## The stage shapes, with their freshness guards -/

/-- The table stage's run: the tower table consed at a fresh table
name. -/
private theorem checkStructProjTable_shape {T C : Key md}
    {lps : List LevelParam} {nP nF : Nat} {resSort : Level}
    {guards : List Level} {off : Nat} {cvCa : ConstantVal md} {env env' : Env md}
    (h : checkStructProjTable (m := Ix.Kernel.CheckM md) T C lps nP nF
      resSort guards off cvCa env = .ok env') :
    ∃ tbl : Ix.Kernel.ProjTable md, env.find? (projTableName T) = none ∧
      tbl.structName = T ∧ env' = ⟨.projInfo tbl :: env.consts⟩ := by
  obtain ⟨bodies, -, -, -, hfresh, rfl⟩ := Ix.Kernel.checkStructProjTable_inv h
  exact ⟨_, hfresh, rfl, rfl⟩

/-! ## The table stage -/

/-- The table stage keeps the η-families closed: a fresh cons of a
table. -/
private theorem checkStructProjTable_etaClosed {T C : Key md}
    {lps : List LevelParam} {nP nF : Nat} {resSort : Level}
    {guards : List Level} {off : Nat} {cvCa : ConstantVal md} {env env₂ : Env md}
    (h : checkStructProjTable (m := Ix.Kernel.CheckM md) T C lps nP nF
      resSort guards off cvCa env = .ok env₂)
    (hE : EtaFamiliesClosed env) : EtaFamiliesClosed env₂ := by
  obtain ⟨tbl, hfresh, hsn, rfl⟩ := checkStructProjTable_shape h
  refine EtaFamiliesClosed.cons_nonind hE ?_ (fun _ _ heq => nomatch heq)
  show env.find? (projTableName tbl.structName) = none
  rw [hsn]; exact hfresh


/-! ## Lookups through the constructors' conses -/


open Ix.Kernel (Env Expr Key Level CheckMode ConstantVal ConstantInfo
  InductiveShape fueledOps checkSumCtors
   consSumCtors sumRules EtaFamiliesClosed)

/-- A name none of the consed constructors carries looks up below the
conses. -/
private theorem consSumCtors_find?_of_not_mem {nP : Nat} {n : Key md} :
    ∀ {ctorsA : List ((ConstantVal md) × Nat)} {env : Env md},
      n ∉ ctorsA.map (·.1.name) → (consSumCtors nP ctorsA env).find? n = env.find? n
  | [], _, _ => rfl
  | c :: cs, env, hn => by
    simp only [consSumCtors]
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    rw [consSumCtors_find?_of_not_mem hn.2, Ix.Kernel.Env.find?_cons, if_neg (fun h => hn.1 h.symm)]


/-!
## The uniform install keeps the η-families closed, at k members

At the run `DeclBlockRun`, MODEL-FREE: the fold threads `EtaFamiliesClosed` next
to the model, so its η half must follow from the run record alone.

The install is four cons phases, and each is read at the environment
BELOW it:
* the `k` formers (`consBlockInds`) and the constructors
  (`consBlockCtors`) are consed at names that were fresh BEFORE the
  phase (`checkConstantVal`'s guard at `env`, resp. at `env₁`), so a
  family stored before the block, and its η constructor, read through
  unchanged — no distinctness is needed for that;
* a member of the block that claims η has ONE constructor
  (`blockCapsAt`), which the constructors' phase stores at the record's
  arities; the block's constructor names are distinct (`DeclBlockRun`'s
  conjunct 0), so no later constructor cons shadows it;
* the recursors (`consBlockRecsT`) are fresh at the constructors'
  environment (`recStage_cvFacts`) and store no former (`ExtEta`);
* every projection table is a fresh cons (`checkStructProjTable_etaClosed`).
-/


open Ix.Kernel (Env Expr Key Level CheckMode ConstantVal ConstantInfo IndCaps
  BlockParts BlockShape MemberShape fueledOps EtaFamiliesClosed ExtEta exceptBind_ok
  consBlockInds consBlockCtors consSumCtors consBlockRecs checkBlockTables
  checkBlockCtors checkSumCtors blockCapsAt)

/-! ## Lookups through the formers' and the constructors' conses -/

/-- A name none of the consed formers carries reads through the
formers' conses unchanged. -/
theorem consBlockInds_find?_of_ne {p₁ : BlockShape md} {isRec : Bool} {n : Key md} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {env : Env md},
      (∀ cv ∈ cvTas, cv.name ≠ n) →
      (consBlockInds p₁ isRec cvTas i env).find? n = env.find? n
  | [], _, _, _ => rfl
  | cv :: rest, i, env, hne => by
    simp only [consBlockInds]
    rw [consBlockInds_find?_of_ne (fun c hc => hne c (List.mem_cons_of_mem _ hc)),
      Ix.Kernel.Env.find?_cons]
    exact if_neg (hne cv List.mem_cons_self)

/-- A name none of the consed constructors carries reads through the
constructors' conses unchanged. -/
theorem consBlockCtors_find?_of_ne {nP : Nat} {n : Key md} :
    ∀ {ctorsAs : List (List ((ConstantVal md) × Nat))} {env : Env md},
      (∀ ctorsA ∈ ctorsAs, n ∉ ctorsA.map (·.1.name)) →
      (consBlockCtors nP ctorsAs env).find? n = env.find? n
  | [], _, _ => rfl
  | ctorsA :: rest, env, hne => by
    simp only [consBlockCtors]
    rw [consBlockCtors_find?_of_ne (fun c hc => hne c (List.mem_cons_of_mem _ hc)),
      consSumCtors_find?_of_not_mem (hne ctorsA List.mem_cons_self)]

/-- The constructors' conses store no former: a `.indInfo` found above
them was found below them. -/
theorem consSumCtors_find?_indInfo {nP : Nat} {n : Key md} {cv : ConstantVal md} {caps : IndCaps md} :
    ∀ {ctorsA : List ((ConstantVal md) × Nat)} {env : Env md},
      (consSumCtors nP ctorsA env).find? n = some (.indInfo cv caps) →
      env.find? n = some (.indInfo cv caps)
  | [], _, h => h
  | c :: cs, env, h => by
    simp only [consSumCtors] at h
    have h' := consSumCtors_find?_indInfo h
    rw [Ix.Kernel.Env.find?_cons] at h'
    split at h'
    · exact nomatch Option.some.inj h'
    · exact h'

theorem consBlockCtors_find?_indInfo {nP : Nat} {n : Key md} {cv : ConstantVal md} {caps : IndCaps md} :
    ∀ {ctorsAs : List (List ((ConstantVal md) × Nat))} {env : Env md},
      (consBlockCtors nP ctorsAs env).find? n = some (.indInfo cv caps) →
      env.find? n = some (.indInfo cv caps)
  | [], _, h => h
  | _ :: _, _, h => by
    simp only [consBlockCtors] at h
    exact consSumCtors_find?_indInfo (consBlockCtors_find?_indInfo h)

/-- **A consed constructor is found at its own record**, when the
member's constructor names are distinct. -/
theorem consSumCtors_find?_mem {nP : Nat} :
    ∀ {ctorsA : List ((ConstantVal md) × Nat)} {env : Env md} {cA : (ConstantVal md) × Nat},
      (ctorsA.map (·.1.name)).Nodup → cA ∈ ctorsA →
      (consSumCtors nP ctorsA env).find? cA.1.name = some (.ctorInfo cA.1 nP cA.2)
  | [], _, _, _, hc => nomatch hc
  | c :: cs, env, cA, hnd, hc => by
    simp only [consSumCtors]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with rfl | hc'
    · rw [consSumCtors_find?_of_not_mem hnd.1]
      exact Ix.Kernel.Env.find?_cons_self _ _
    · exact consSumCtors_find?_mem hnd.2 hc'

/-- **A consed constructor is found at its own record** after all the
members' conses, when the block's constructor names are distinct. -/
theorem consBlockCtors_find?_mem {nP : Nat} :
    ∀ {ctorsAs : List (List ((ConstantVal md) × Nat))} {env : Env md} {ctorsA : List ((ConstantVal md) × Nat)}
      {cA : (ConstantVal md) × Nat},
      ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup → ctorsA ∈ ctorsAs → cA ∈ ctorsA →
      (consBlockCtors nP ctorsAs env).find? cA.1.name = some (.ctorInfo cA.1 nP cA.2)
  | [], _, _, _, _, hl, _ => nomatch hl
  | A :: rest, env, ctorsA, cA, hnd, hl, hc => by
    simp only [consBlockCtors]
    simp only [List.map_cons, List.flatten_cons] at hnd
    obtain ⟨hndA, hndR, hcross⟩ := List.nodup_append.mp hnd
    rcases List.mem_cons.mp hl with rfl | hl'
    · rw [consBlockCtors_find?_of_ne]
      · exact consSumCtors_find?_mem hndA hc
      · intro B hB hmem
        exact hcross _ (List.mem_map_of_mem hc) _
          (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hB, hmem⟩) rfl
    · exact consBlockCtors_find?_mem hndR hl' hc

/-! ## The constructors' stage: names, arities, freshness -/

/-- **One member's constructor loop, read at the names**: the stored
constructors carry the member's constructor names and field counts, in
order, each fresh at the environment the loop checks at. -/
theorem checkDeclCtors_names {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {env₀ env : Env md} {T : Key md}
    {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md}
    {cs ctorsA : List ((ConstantVal md) × Nat)} {sortss : List (List Level)}
    (h : Ix.Kernel.checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large
      cvTa cs = .ok (ctorsA, sortss)) :
    ctorsA.map (fun cA => (cA.1.name, cA.2)) = cs.map (fun c => (c.1.name, c.2)) ∧
    ∀ cA ∈ ctorsA, env.find? cA.1.name = none := by
  obtain ⟨hlen, -, hall⟩ := Ix.Kernel.checkDeclCtors_invAt h
  have hpos : ∀ (j : Nat) (hj : j < ctorsA.length),
      ctorsA[j].1.name = (cs[j]'(hlen ▸ hj)).1.name ∧ ctorsA[j].2 = (cs[j]'(hlen ▸ hj)).2 ∧
      env.find? ctorsA[j].1.name = none := by
    intro j hj
    obtain ⟨hnF, _, -, hrun⟩ := hall j (cs[j]'(hlen ▸ hj)) (ctorsA[j])
      (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem hj)
    obtain ⟨⟨_, hccv⟩, -, -⟩ := Ix.Kernel.checkDeclCtor_shapeAt hrun
    obtain ⟨hfC, -, -, -, -, -, _, _, _, -, -, -, -, -, hCeq⟩ :=
      Ix.Kernel.checkConstantVal_invAt hccv
    have hn : ctorsA[j].1.name = (cs[j]'(hlen ▸ hj)).1.name := by rw [hCeq]
    exact ⟨hn, hnF, by rw [hn]; exact hfC⟩
  refine ⟨?_, fun cA hcA => ?_⟩
  · apply List.ext_getElem (by simp [hlen])
    intro j h1 h2
    simp only [List.getElem_map]
    have hj : j < ctorsA.length := by simpa using h1
    obtain ⟨e1, e2, -⟩ := hpos j hj
    rw [e1, e2]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcA
    exact (hpos j hj).2.2

/-- **The members' constructor loops, read at the names**: member by
member, the stored constructors carry the members' constructor names
and field counts, each fresh at the environment the loops check at. -/
theorem checkBlockCtors_names {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {env₀ env : Env md} {q : BlockShape md} :
    ∀ {l : List (MemberShape md × (ConstantVal md))} {ctorsAs : List (List ((ConstantVal md) × Nat))}
      {sortsss : List (List (List Level))},
      checkBlockCtors ops env₀ env q l = .ok (ctorsAs, sortsss) →
      ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
        = l.map (fun mc => mc.1.ctors.map (fun c => (c.1.name, c.2))) ∧
      ∀ ctorsA ∈ ctorsAs, ∀ cA ∈ ctorsA, env.find? cA.1.name = none
  | [], ctorsAs, sortsss, h => by
    simp only [checkBlockCtors, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ h => nomatch h⟩
  | (ms, cvTa) :: rest, ctorsAs, sortsss, h => by
    unfold checkBlockCtors at h
    obtain ⟨r, hr, h⟩ := exceptBind_ok h
    obtain ⟨ctorsA, sortss⟩ := r
    try simp only at h
    obtain ⟨r', hr', h⟩ := exceptBind_ok h
    obtain ⟨restC, restS⟩ := r'
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hn1, hf1⟩ := checkDeclCtors_names hr
    obtain ⟨hn2, hf2⟩ := checkBlockCtors_names hr'
    refine ⟨by simp only [List.map_cons, hn1, hn2], ?_⟩
    intro A hA cA hcA
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact hf1 cA hcA
    · exact hf2 A hA' cA hcA

/-! ## The formers' stage: freshness -/

/-- **The k formers are consed at names fresh before the block.** -/
theorem checkBlockInds_fresh {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)}
    {env envI : Env md} {p : BlockParts md} {isRec : Bool}
    {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    (h : Ix.Kernel.checkBlockInds ops env p isRec = .ok (envI, cvTas, p₁)) :
    ∀ cv ∈ cvTas, env.find? cv.name = none := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, -, rfl, -, -, h0, hcvs, -⟩ := Ix.Kernel.checkBlockInds_shapeAt h
  have hone : ∀ {ms : MemberShape md} {cv : ConstantVal md} {s : Level},
      Ix.Kernel.checkBlockTele ops env p.nP ms = .ok (cv, s) →
      env.find? cv.name = none := by
    intro ms cv s hh
    obtain ⟨cvT, -, -, hcv, -⟩ := Ix.Kernel.checkBlockTele_shapeAt hh
    obtain ⟨hf, -, -, -, -, -, _, _, _, -, -, -, -, -, heq⟩ := Ix.Kernel.checkConstantVal_invAt hcv
    rw [heq]; exact hf
  intro cv hcv
  rcases List.mem_cons.mp hcv with rfl | hcv'
  · exact hone h0
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hcv'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    obtain ⟨hlen, hall⟩ := Ix.Kernel.checkBlockTeles_invAt hcvs
    have hil : i < rest.length := by
      rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨q', hq', hrun⟩ := hall i (rest[i]) (List.getElem?_eq_getElem hil)
    obtain rfl := Option.some.inj (hi.symm.trans hq')
    exact hone hrun


/-! ## The recursors' and the tables' phases -/

/-- **One cons at a name fresh at the BASE** extends `ExtEta` from the
base: it shadows no name the base finds and stores no former. -/
theorem extEta_snoc {env env' : Env md} {c₀ : ConstantInfo md} (hx : ExtEta env env')
    (hfresh : env.find? c₀.name = none) (hnotind : ∀ cv caps, c₀ ≠ .indInfo cv caps) :
    ExtEta env ⟨c₀ :: env'.consts⟩ := by
  refine ⟨fun n ci hf hnr => ?_, fun T cvT caps hf => ?_⟩
  · have hne : c₀.name ≠ n := fun hh => by rw [hh, hf] at hfresh; exact nomatch hfresh
    rw [Ix.Kernel.Env.find?_cons, if_neg hne]
    exact hx.1 n ci hf hnr
  · rw [Ix.Kernel.Env.find?_cons] at hf
    split at hf
    · exact absurd (Option.some.inj hf) (hnotind cvT caps)
    · exact hx.2 T cvT caps hf


/-- **The recursors' conses at their MAJORS are an `ExtEta` extension**
(`consBlockRecsT`, the family the install conses), when every
recursor name is fresh at the constructors' environment. -/
theorem consBlockRecsT_extEta {find? : Key md → Option (ConstantInfo md)} {res : Expr md → Bool}
    {q : BlockShape md} {envC : Env md} :
    ∀ {m : Nat} {out : List ((ConstantVal md) × Ix.Kernel.TargetMajor md × List (Expr md))} {env : Env md},
      ExtEta envC env → (∀ r ∈ Ix.Kernel.tgtRs out, envC.find? r.1.name = none) →
      ExtEta envC (Ix.Kernel.consBlockRecsT find? res q m out env)
  | _, [], _, hx, _ => hx
  | m, (cv, M, rhss) :: rest, env, hx, hfr => by
    simp only [Ix.Kernel.consBlockRecsT]
    have hfr' : ∀ r ∈ Ix.Kernel.tgtRs ((cv, M, rhss) :: rest), envC.find? r.1.name = none := hfr
    simp only [Ix.Kernel.tgtRs, List.map_cons, List.forall_mem_cons] at hfr'
    exact consBlockRecsT_extEta (extEta_snoc hx hfr'.1 (fun _ _ heq => nomatch heq))
      (fun r hr => hfr'.2 r hr)

/-- **The tables' phase keeps the η-families closed**: at every
structure-like member one fresh table cons, nothing at any other. -/
theorem checkBlockTables_etaClosed {q : BlockShape md} :
    ∀ {l : List (MemberShape md × List ((ConstantVal md) × Nat) × List (List Level) × Level)}
      {env env₂ : Env md},
      EtaFamiliesClosed env → checkBlockTables (m := Ix.Kernel.CheckM md) q l env = .ok env₂ →
      EtaFamiliesClosed env₂
  | [], env, env₂, hE, h => by
    simp only [checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hE
  | (ms, ctorsA, sortss, s) :: rest, env, env₂, hE, h => by
    unfold checkBlockTables at h
    obtain ⟨env', henv', h⟩ := exceptBind_ok h
    refine checkBlockTables_etaClosed ?_ h
    revert henv'
    split
    · split
      · intro hh; exact checkStructProjTable_etaClosed hh hE
      · intro hh
        simp only [pure, Except.pure, Except.ok.injEq] at hh
        exact hh ▸ hE
    · intro hh
      simp only [pure, Except.pure, Except.ok.injEq] at hh
      exact hh ▸ hE

/-! ## The whole run -/

/-- **The uniform install keeps the η-families closed, at k members**,
from the run record alone, at every setting of both gates. -/
theorem declBlockRun_etaClosed {μ : CheckMode} {F : Nat} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {p₀ : BlockParts md} (hE : EtaFamiliesClosed env)
    (h : DeclBlockRun μ F env block p₀ env₂) : EtaFamiliesClosed env₂ := by
  obtain ⟨hndC, -, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms, kinds, nfs,
    pos, st, isorts, rs, rs', hInd, hp, hCtors, -, -, -, -, -, -, hRec, hSt, -, hTbl⟩ := h
  subst hp
  obtain ⟨_, _, _, _, _, -, -, hp₁, rfl, -, -, -⟩ := Ix.Kernel.checkBlockInds_shape hInd
  have hlenCv : cvTas.length = p₁.members.length := by
    rw [Ix.Kernel.checkBlockInds_length hInd, hp₁]; rfl
  -- the three freshness facts and the stored constructors' names
  have hfT := checkBlockInds_fresh hInd
  obtain ⟨hnames₀, hfC⟩ := checkBlockCtors_names hCtors
  have hnames : ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
      = p₁.members.map (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
    have hz : (p₁.members.zip cvTas).map Prod.fst = p₁.members :=
      List.map_fst_zip (Nat.le_of_eq hlenCv.symm)
    calc _ = ((p₁.members.zip cvTas).map Prod.fst).map
            (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
          rw [hnames₀, List.map_map]; rfl
      _ = _ := by rw [hz]
  have hndAll : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    have hmap : ctorsAs.map (·.map (·.1.name))
        = p₁.members.map (fun ms => ms.ctors.map (·.1.name)) := by
      have := congrArg (List.map (List.map Prod.fst)) hnames
      simpa [List.map_map, Function.comp_def] using this
    have hall : p₁.allCtors = p₀.allCtors := by
      rw [hp₁]; rfl
    rw [hmap]
    have : p₁.allCtors.map (·.1.name)
        = (p₁.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by
      rw [Ix.Kernel.BlockShape.allCtors, List.map_flatten, List.map_map]
      rfl
    rw [← this, hall]
    exact hndC
  -- ## the constructors' environment is closed
  have hEC : EtaFamiliesClosed (consBlockCtors p₁.nP ctorsAs
      (consBlockInds p₁ isRec cvTas 0 env)) := by
    intro T cvT caps hf he hr
    have hf₁ := consBlockCtors_find?_indInfo hf
    rcases Ix.Kernel.find?_consBlockInds_indInfo hf₁ with ⟨j, hj, -, hcaps⟩ | hf₀
    · -- a member of the block: its one constructor is stored
      subst hcaps
      rw [Nat.zero_add] at he ⊢
      have hjl : j < p₁.members.length := by
        rw [← hlenCv]; exact (List.getElem?_eq_some_iff.mp hj).1
      have hgetD : p₁.members.getD j default = p₁.members[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
      have hj' : (ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2))))[j]?
          = some (p₁.members[j].ctors.map (fun c => (c.1.name, c.2))) := by
        rw [hnames, List.getElem?_map, List.getElem?_eq_getElem hjl]; rfl
      rw [List.getElem?_map] at hj'
      obtain ⟨ctorsA, hcA, hcAeq⟩ := Option.map_eq_some_iff.mp hj'
      match hcs : p₁.members[j].ctors with
      | [c] =>
        rw [hcs] at hcAeq
        match ctorsA, hcAeq with
        | [cA], hcAeq =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
            and_true] at hcAeq
          refine ⟨c.1.name, cA.1, by rw [blockCapsAt, hgetD, hcs], ?_⟩
          rw [blockCapsAt, hgetD, hcs]
          show (consBlockCtors p₁.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find? c.1.name
            = some (.ctorInfo cA.1 p₁.nP c.2)
          rw [← hcAeq.1, ← hcAeq.2]
          exact consBlockCtors_find?_mem hndAll (List.mem_of_getElem? hcA) List.mem_cons_self
        | [], hcAeq => simp at hcAeq
        | _ :: _ :: _, hcAeq => simp at hcAeq
      | [] => rw [blockCapsAt, hgetD, hcs] at he; exact nomatch he
      | _ :: _ :: _ => rw [blockCapsAt, hgetD, hcs] at he; exact nomatch he
    · -- a family stored before the block: its η constructor reads through
      obtain ⟨C, cvC, hC, hfC₀⟩ := hE T cvT caps hf₀ he hr
      refine ⟨C, cvC, hC, ?_⟩
      have hf₁C : (consBlockInds p₁ isRec cvTas 0 env).find? C
          = some (.ctorInfo cvC caps.etaParams caps.etaFields) := by
        rw [consBlockInds_find?_of_ne]
        · exact hfC₀
        · intro cv hcv hh
          have := hfT cv hcv
          rw [hh, hfC₀] at this
          exact nomatch this
      rw [consBlockCtors_find?_of_ne]
      · exact hf₁C
      · intro A hA hmem
        obtain ⟨cA, hcA, hn⟩ := List.mem_map.mp hmem
        have := hfC A hA cA hcA
        rw [hn, hf₁C] at this
        exact nomatch this
  -- ## the recursors (at their majors), then the tables
  have hfresh := Ix.Kernel.genRecCheck_out_fresh (Ix.Kernel.checkBlockRec_gen hRec).1
  obtain ⟨-, -, -, -, -, -, hnames, -⟩ := Ix.Kernel.checkStoredRecs_inv hSt
  refine checkBlockTables_etaClosed ?_ hTbl
  refine EtaFamiliesClosed.keep hEC (consBlockRecsT_extEta (ExtEta.refl _) fun r hr => ?_)
  obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hr
  have hmem : o'.1.name ∈ rs.map (·.1.name) := by
    rw [← hnames]; exact List.mem_map.mpr ⟨o', ho', rfl⟩
  obtain ⟨o, ho, hno⟩ := List.mem_map.mp hmem
  rw [← hno]
  exact hfresh o ho

end Ix.Kernel.Semantics
