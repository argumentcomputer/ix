import IxCC.Cfg.Rc.Proof.Array.CellsInstrSpecs
import IxCC.Cfg.Rc.Proof.Array.CellsBindContinue
import IxCC.Cfg.Rc.Proof.Array.CellsPrimModel
import IxCC.Cfg.Rc.Proof.Array.CellsPrimResult
import IxCC.Cfg.Rc.Proof.Array.CellsStepWord
import IxCC.Cfg.Rc.Proof.Array.CellsArgResult
import IxCC.Cfg.Rc.Proof.Array.CellsEntryAct
import IxCC.Cfg.Rc.Proof.Array.CellsAdmissionFacts
import IxCC.Cfg.Rc.Proof.Array.CellsHeapSteps
import IxCC.Cfg.Rc.Proof.ProgramSound

/-! # The word-primitive row of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_word_result`: `WordResultSpec` (`x := word w op args; k`), through `cells_prim_model`,
`CellsCursor.step_word`, and `cells_bind_continue`.

The boxing gate reads `NatCells.regShapes`, which overlays join-point parameters onto the
certificate's variable map; `regShapes_var_of_instr` shows the two coincide at any instruction
binder of a function with unique definitions (`programDefsNodup`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Register shapes at instruction binders -/

private theorem foldl_insert_get?_ne {α : Type} (x : Nat) :
    ∀ (ps : List (Nat × α)) (m : Src.NatMap α), (∀ p ∈ ps, p.1 ≠ x) →
      (ps.foldl (fun m (y, σ) => m.insert y σ) m).get? x = m.get? x
  | [], _, _ => rfl
  | (y, σ) :: ps, m, hne => by
    have hxy : x ≠ y := (hne (y, σ) List.mem_cons_self).symm
    rw [List.foldl_cons,
      foldl_insert_get?_ne x ps _ (fun p hp => hne p (List.mem_cons_of_mem _ hp)),
      Src.NatMap.get?_insert_ne _ _ hxy]

private theorem regShapes_foldl_get?_of_not_mem (fs : Fir.Shape.FunShapes) (x : Fir.Var) :
    ∀ (jps : List (Fir.JoinId × List Fir.Var)) (m : Src.NatMap Shape.Shape),
      (∀ j ps, (j, ps) ∈ jps → x ∉ ps) →
      (jps.foldl (fun m (j, xs) =>
        (xs.zip (fs.join j)).foldl (fun m (y, σ) => m.insert y σ) m) m).get? x = m.get? x
  | [], _, _ => rfl
  | (j, xs) :: jps, m, hnot => by
    rw [List.foldl_cons, regShapes_foldl_get?_of_not_mem fs x jps _
      (fun j' ps' hmem => hnot j' ps' (List.mem_cons_of_mem _ hmem))]
    refine foldl_insert_get?_ne x (xs.zip (fs.join j)) m (fun p hp => ?_)
    intro hEq
    have hx : x ∈ xs := hEq ▸ (List.of_mem_zip hp).1
    exact hnot j xs List.mem_cons_self hx

/-- At any register that is not a join parameter of `fd`, `NatCells.regShapes` reads the
certificate's own shape `var x`. -/
theorem regShapes_getD_of_not_joinParam (L : Raw.ArrLayout) (f : Fir.FunId) (fd : Fir.Fun)
    {x : Fir.Var} (hnot : ∀ j ps, (j, ps) ∈ Raw.joinParams fd.body → x ∉ ps) :
    (NatCells.regShapes L f fd).getD x .any = (L.cert.fn f).var x := by
  simp only [NatCells.regShapes, Fir.Shape.FunShapes.var, Src.NatMap.getD]
  rw [regShapes_foldl_get?_of_not_mem (L.cert.fn f) x (Raw.joinParams fd.body) _ hnot]

mutual
/-- Every join point of `c`'s erasure has a block in the lowered CFG whose parameter registers are
that join point's parameters. -/
theorem skeleton_joinParams_in_blocks {B : Cfg.Proof.Blocks} {self limit : Nat}
    {ctors : List Lam.CtorInfo} {slotBase : Nat} :
    ∀ {c : Own.Plain.Code} {first : Nat} {J : Cfg.Lower.JScope} {cur : Cfg.BlockId}
      {params : List (Fir.Var × Own.PSig)} {acc : List Cfg.Instr} {next : Cfg.BlockId},
      Cfg.Proof.Impl B self J cur params acc next (skeleton limit first c ctors slotBase) →
      ∀ j ps, (j, ps) ∈ Raw.joinParams (Own.Plain.eraseCode c) →
        ∃ idx b, B idx = some b ∧ b.params.map Prod.fst = ps
  | .act _ k, _, _, _, _, _, _, h, j, ps, hmem =>
    skeleton_joinParams_in_blocks (c := k) h j ps hmem
  | .bind _ _ k, _, _, _, _, _, _, h, j, ps, hmem =>
    skeleton_joinParams_in_blocks (c := k) h j ps hmem
  | .ensureUnique _ _ k, _, _, _, _, _, _, h, j, ps, hmem =>
    skeleton_joinParams_in_blocks (c := k) h j ps hmem
  | .reset _ _ _ _ _ k, _, _, _, _, _, _, h, j, ps, hmem =>
    skeleton_joinParams_in_blocks (c := k) h j ps hmem
  | .reuse _ _ _ _ _ k, _, _, _, _, _, _, h, j, ps, hmem =>
    skeleton_joinParams_in_blocks (c := k) h j ps hmem
  | .dropSlot _ k, _, _, _, _, _, _, h, j, ps, hmem =>
    skeleton_joinParams_in_blocks (c := k) h j ps hmem
  | .jp _ _ _ _ b k, _, _, _, _, _, _, h, j, ps, hmem => by
    simp only [Own.Plain.eraseCode, Raw.joinParams, List.cons_append, List.mem_cons,
      List.mem_append] at hmem
    rcases hmem with hEq | hmem | hmem
    · simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨t, ht⟩ := Cfg.Proof.impl_head h.2
      exact ⟨_, _, ht, by simp [Function.comp_def]⟩
    · exact skeleton_joinParams_in_blocks (c := b) h.2 j ps hmem
    · exact skeleton_joinParams_in_blocks (c := k) h.1 j ps hmem
  | .case _ _ _, _, _, _, _, _, _, h, j, ps, hmem => by
    simp only [Own.Plain.eraseCode, Raw.joinParams, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact skeletonAlts_joinParams_in_blocks h.2.1 j ps hmem
    · exact skeletonOpt_joinParams_in_blocks h.2.2 j ps hmem
  | .jmp _ _, _, _, _, _, _, _, _, _, _, hmem => by
    simp [Own.Plain.eraseCode, Raw.joinParams] at hmem
  | .ret _, _, _, _, _, _, _, _, _, _, hmem => by
    simp [Own.Plain.eraseCode, Raw.joinParams] at hmem
  | .tcall _ _, _, _, _, _, _, _, _, _, _, hmem => by
    simp [Own.Plain.eraseCode, Raw.joinParams] at hmem
  | .trap, _, _, _, _, _, _, _, _, _, hmem => by
    simp [Own.Plain.eraseCode, Raw.joinParams] at hmem

theorem skeletonAlts_joinParams_in_blocks {B : Cfg.Proof.Blocks} {self limit : Nat}
    {ctors : List Lam.CtorInfo} {slotBase : Nat} :
    ∀ {alts : List Own.Plain.Alt} {first : Nat} {J : Cfg.Lower.JScope} {next : Cfg.BlockId},
      Cfg.Proof.ImplArms B self J next (skeletonAlts limit first alts ctors slotBase) →
      ∀ j ps, (j, ps) ∈ Raw.joinParamsAlts (Own.Plain.eraseAlts alts) →
        ∃ idx b, B idx = some b ∧ b.params.map Prod.fst = ps
  | [], _, _, _, _, _, _, hmem => by
    simp [Own.Plain.eraseAlts, Raw.joinParamsAlts] at hmem
  | .mk _ _ :: _, _, _, _, h, j, ps, hmem => by
    simp only [Own.Plain.eraseAlts, Raw.joinParamsAlts, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact skeleton_joinParams_in_blocks h.1 j ps hmem
    · exact skeletonAlts_joinParams_in_blocks h.2 j ps hmem

theorem skeletonOpt_joinParams_in_blocks {B : Cfg.Proof.Blocks} {self limit : Nat}
    {ctors : List Lam.CtorInfo} {slotBase : Nat} :
    ∀ {d : Option Own.Plain.Code} {first : Nat} {J : Cfg.Lower.JScope} {next : Cfg.BlockId},
      Cfg.Proof.ImplOpt B self J next (skeletonOpt limit first d ctors slotBase) →
      ∀ j ps, (j, ps) ∈ Raw.joinParamsOpt (Own.Plain.eraseOpt d) →
        ∃ idx b, B idx = some b ∧ b.params.map Prod.fst = ps
  | none, _, _, _, _, _, _, hmem => by
    simp [Own.Plain.eraseOpt, Raw.joinParamsOpt] at hmem
  | some _, _, _, _, h, j, ps, hmem =>
    skeleton_joinParams_in_blocks h j ps hmem
end

/-- Consuming a function preserves every block's parameter list by index. -/
theorem consumeFunction_block_params {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat}
    {original actual : Cfg.Fun} {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeFunction P l L f original uniqSets allowReuse natCells = .ok actual)
    {idx : Nat} {b : Cfg.Block} (hb : original.blocks[idx]? = some b) :
    ∃ b', actual.blocks[idx]? = some b' ∧ b'.params = b.params := by
  unfold ArrayNative.consumeFunction at h
  cases hmap : original.blocks.mapM (fun b => do
      let body ← b.body.mapM (fun i => ArrayNative.consume P l L f i uniqSets allowReuse natCells)
      pure { b with body }) with
  | error e => rw [hmap] at h; cases h
  | ok blocks =>
    rw [hmap] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst actual
    obtain ⟨b', hb', hget⟩ := (Rt.Proof.except_mapM hmap).2 hb
    cases hbody : b.body.mapM
        (fun i => ArrayNative.consume P l L f i uniqSets allowReuse natCells) with
    | error e => rw [hbody] at hb'; cases hb'
    | ok body' =>
      rw [hbody] at hb'
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb'
      subst hb'
      exact ⟨{ b with body := body' }, hget, rfl⟩

/-- At any instruction binder `x` of a function in an admitted cells compile, `NatCells.regShapes`
agrees with the certificate's `var x`: single-definition (`programDefsNodup`) excludes `x` from
every block parameter list, and therefore from every join-point parameter list. -/
theorem regShapes_var_of_instr {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {f : Nat} {sfd : Fir.Fun} {fd : Cfg.Fun} {block : Cfg.Block} {x : Fir.Var} {r : Own.Rhs}
    (sourceLookup : F.fun? f = some sfd) (lookup : (consumed P pairs).fun? f = some fd)
    (hb : block ∈ fd.blocks) (hi : Cfg.Instr.bind x r ∈ block.body) :
    (NatCells.regShapes (cellsL F P) f sfd).getD x .any = ((cellsL F P).cert.fn f).var x := by
  have hfF : f < F.size := checkScopedProgramN_dense adm.scopedProgram sourceLookup
  have hfP : f < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  obtain ⟨orig, act, hPorig, hcons, hact⟩ := cellsConsumeAll_entry adm.consuming hfP
  rw [lookup] at hact; cases hact
  obtain ⟨orig', table, hPorig', -, hEntry⟩ :=
    generate_entry (checkScopedProgramN_generate adm.scopedProgram) hfF
  rw [hPorig] at hPorig'; cases hPorig'
  obtain ⟨sfd', body, hsfd', hbody, horig, -, -⟩ := hEntry
  rw [sourceLookup] at hsfd'; cases hsfd'
  obtain ⟨body', hbody', herase, -⟩ :=
    (checkScopedProgramN_ownedParts adm.scopedProgram).2.2.1 f sfd hfF sourceLookup
  rw [hbody] at hbody'; cases hbody'
  have hnd : (fd.blocks.flatMap Cfg.Check.blockDefs).Nodup :=
    WordDefs.defsNodup_sound
      (WordDefs.programDefsNodup_fun (lowerFunctions_defsNodup adm.lowering) hfP lookup)
  have hxInstr : x ∈ Cfg.Check.instrDefs block := List.mem_map.mpr ⟨_, hi, rfl⟩
  refine regShapes_getD_of_not_joinParam (cellsL F P) f sfd (fun j ps hmem hx => ?_)
  rw [← herase] at hmem
  have himpl := Cfg.Proof.function_impl f
    { Own.immFun sfd with
      body := skeleton F.size (sfd.vars + Own.Plain.slotBound body) body F.ctors sfd.vars
      vars := sfd.vars + Own.Plain.slotBound body + actionCount body }
  obtain ⟨idx, b, hbIdx, hparams⟩ := skeleton_joinParams_in_blocks himpl j ps hmem
  have horigIdx : orig.blocks[idx]? = some b := by
    rw [horig]
    exact hbIdx
  obtain ⟨b', hb'Idx, hparams'⟩ := consumeFunction_block_params hcons horigIdx
  have hxParam : x ∈ b'.params.map Prod.fst := by
    rw [hparams', hparams]; exact hx
  exact param_not_instrDef hnd hb'Idx hxParam block hb hxInstr

/-! ## Generic step wrapper and word-operation facts -/

/-- The boxing bound of `x := word w op as` from `BoxInstrOk` and the coincidence of `regShapes`
with the certificate at `x`. -/
theorem wordBox_of_boxInstrOk {R : Rt.NatCells.CellTables} {L : Raw.ArrLayout}
    {S : Src.NatMap Shape.Shape} {W : WordDefs.WordDefs} {f : Fir.FunId} {x : Fir.Var}
    {w : Src.Width} {op : Src.WordOp} {as : List Fir.Arg}
    (hbox : NatCells.BoxInstrOk R.toRawTables L S W f
      (.bind x (.fir (.prim (.word w op) as))))
    {H : Own.Heap true} {v : Own.RVal} {logical : Fir.Val}
    (hS : S.getD x .any = (L.cert.fn f).var x)
    (hden : Own.Proof.Den H v logical)
    (hvalOk : Fir.Shape.ValOk L.cert Fir.Shape.arrEnc ((L.cert.fn f).var x) logical) :
    WordDefs.wordResult op = true → op.resultWidth w = .w64 → R.varWidth f x = none →
      ∀ n, v = .lit (.nat n) → n < 2 ^ 63 := by
  intro hres hw64 hraw n hvn
  have hle : ((L.cert.fn f).var x).le (.natLt (2 ^ 63)) = true := by
    rw [← hS]
    exact hbox hres hw64 hraw
  obtain ⟨m, hm, hin, -⟩ := ValOk_of_den_natLt_cells hden hvalOk hle
  subst hvn
  simp only [Own.RVal.natIn, Option.some.injEq] at hin
  omega

/-- **`WantFit` at a raw destination** from `keepsRaw`, the denotation and certified shape of the
result, and its word-literal invariant. -/
theorem wantFit_of_keeps {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {cert certL : Fir.Shape.ShapeCert} {f : Nat} {x : Fir.Var} {H : Own.Heap true}
    {v : Own.RVal} {logical : Fir.Val}
    (hcert : certL = cert)
    (keeps : ∀ w, R.varWidth f x = some w →
      NatCells.keepsRaw w ((cert.fn f).var x) (W.mem f x) = true)
    (hden : Own.Proof.Den H v logical)
    (hvalOk : Fir.Shape.ValOk certL Fir.Shape.arrEnc ((certL.fn f).var x) logical)
    (hword : W.mem f x = true → NatCells.WordLits.IsWord v) :
    RawW.WantFit (R.varWidth f x) v := by
  subst hcert
  cases hwx : R.varWidth f x with
  | none => trivial
  | some sw =>
    obtain ⟨n, hn, hlt, -⟩ := instr_rawFit (keeps sw hwx) hden hvalOk hword
    exact ⟨n, hn, fun _ => hlt⟩

/-- **`CellsCursor.step_word` at `source`**, over plain tables `R`: builds `WantFit` inside and
drops the per-slot witness so no width-matching predicate appears in the row composition. -/
theorem cells_word_step {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {fd : Cfg.Fun} {x : Lir.VReg} {w : Src.Width} {op : Src.WordOp} {as : List Fir.Arg}
    {rest' : List Cfg.Instr}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp
      { source with rest := .bind x (.fir (.prim (.word w op) as)) :: rest' } target)
    {Q : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk Q lay L W source.fn fd)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    (real : x < bound)
    {t : Rt.Rc.Array.Ops.Fns} (halloc : R.leafAlloc = some t.alloc)
    (hfns : FnsOk lp t (.packed .w64))
    {ok : Own.Body → Prop} (hnat : ∀ m, Own.natCellMin ≤ m → ok (Own.natBody m))
    {H H' : Own.Heap true} {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) source.env H (.prim (.word w op) as) =
      .ok (v, H'))
    (hbnd : Own.Plain.EnvBounded H.size source.env)
    {cert certL : Fir.Shape.ShapeCert} {logical : Fir.Val}
    (hcert : certL = cert)
    (keeps : ∀ sw, R.varWidth source.fn x = some sw →
      NatCells.keepsRaw sw ((cert.fn source.fn).var x) (W.mem source.fn x) = true)
    (hden : Own.Proof.Den H' v logical)
    (hvalOk : Fir.Shape.ValOk certL Fir.Shape.arrEnc ((certL.fn source.fn).var x) logical)
    (hbox : WordDefs.wordResult op = true → op.resultWidth w = .w64 →
      R.varWidth source.fn x = none → ∀ n, v = .lit (.nat n) → n < 2 ^ 63)
    {mem : X86.Memory} {ext : Nat → Nat} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists', ∃ after : Lir.Frame, ∃ c,
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context target.fn target.label target.pos target.env callers) c
        (Lir.atState mem' context after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := rest', env := source.env.insert x v } after ∧
      SlowStep ok H addresses mem H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        context base bump' limit regionBytes slots' lists' ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := rest', env := source.env.insert x v } after.env) ∨
    FailsHeap lp
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  obtain ⟨block, pre, blockLookup, hbody⟩ := CellsCursor.body_at
    (source := { source with rest := .bind x (.fir (.prim (.word w op) as)) :: rest' })
    lookup cursor
  have hb : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.prim (.word w op) as)) ∈ block.body := by
    rw [← hbody]; simp
  have hword := FunOk.isWord_of_plainPrim hfun hb hi rfl heval
  have hfit := wantFit_of_keeps hcert keeps hden hvalOk hword
  rcases CellsCursor.step_word
      (source := { source with rest := .bind x (.fir (.prim (.word w op) as)) :: rest' })
      lookup cursor hfun (rel.withRest _) supply hdefs himmT rfl real halloc hfns hnat
      heval hbnd hfit hbox inv callers with
    ⟨mem', addresses', bump', slots', lists', after, c, hdsts, trace, hcur, hss, henv, -⟩ |
    failed
  · exact .inl ⟨mem', addresses', bump', slots', lists', after, c, hdsts, trace, hcur, hss, henv⟩
  · exact .inr failed

/-- A block whose last instruction is a word primitive is not fused (`compareOf` is `none`). -/
theorem notFusable_of_word {T : Tables} {uses : Src.NatMap Nat} {b : Cfg.Block}
    {pre : List Cfg.Instr} {x : Nat} {w : Src.Width} {op : Src.WordOp} {as : List Fir.Arg}
    (hbody : pre ++ [Cfg.Instr.bind x (.fir (.prim (.word w op) as))] = b.body) :
    fusable T uses b = none := by
  cases hf : fusable T uses b with
  | none => rfl
  | some q =>
    obtain ⟨init, c, a, a'⟩ := q
    obtain ⟨_, op', _, _, equal, _, hcmp, _⟩ := fused_last hf hbody
    simp only [Cfg.Instr.bind.injEq, Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq] at equal
    obtain ⟨_, rfl, _⟩ := equal
    simp [compareOf] at hcmp

/-- The result of a word primitive is always a natural literal or a leaf cell, hence trivially
constructor-compatible (`ArrValueCtorOk`). -/
theorem arrValueCtorOk_of_evalRhs_word {T : Own.Tables} {T' : RTables} {ρ : Own.Env}
    {H H' : Own.Heap true} {w : Src.Width} {op : Src.WordOp} {as : List Fir.Arg} {v : Own.RVal}
    (heval : Own.Plain.evalRhs T ρ H (.prim (.word w op) as) = .ok (v, H')) :
    ArrValueCtorOk T' v := by
  obtain ⟨_, _, n, -, -, -, -, htoNat, hother⟩ := evalRhs_word heval
  by_cases hop : op = .toNat
  · have hpl := htoNat hop
    unfold Own.Plain.placeNat at hpl
    split at hpl
    · have hv : v = .lit (.nat n) := (congrArg Prod.fst hpl).symm
      rw [hv]; trivial
    · have hv : v = .loc H.size := (congrArg Prod.fst hpl).symm
      rw [hv]; trivial
  · rw [(hother hop).1]; trivial

/-! ## Per-activation composition and top-level theorem -/

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat} {sourceJoins : List Fir.JEntry}

/-- **`x := word w op args; k` at one activation**, through `cells_prim_model`, `cells_word_step`
and `cells_bind_continue`. -/
theorem cells_word_at (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)))
    {x : Fir.Var} {w : Src.Width} {op : Src.WordOp} {args : List Fir.Arg} {k : Own.Plain.Code}
    (next : CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {H : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {uniqVars : Src.NatSet} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {ownedJoins : List Own.Plain.JEntry} {sourceFunction : Fir.Fun}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word} {callers : List Lir.Frame}
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x (.prim (.word w op) args) k)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins
        (Own.Plain.eraseCode (.bind x (.prim (.word w op) args) k)))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  have harr : ∀ aop, Lam.Prim.word w op ≠ .arr aop := fun _ h => by cases h
  rw [show Own.Plain.eraseCode (.bind x (.prim (.word w op) args) k) =
      .bind x (.prim (.word w op) args) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_prim]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim (.word w op) args)
      (by simp [Fir.Rhs.isArrPrim, Lam.Prim.isArr]) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  rw [evaluation, Sem.Result.bind_ok]
  have scope : x ∉ live ∧
      Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim (.word w op) args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  obtain ⟨Γ', v, H', owned', typed, hc, state, reach, hpriv, refs, -, heval, hden, vs, -,
    hvsSrc, -⟩ := cells_prim_model adm before fresh rfl evaluation
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hfun := facts.funOk source.fn function hrange lookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_binding_lt adm.scopedProgram sourceLookup before.layout trivial
  obtain ⟨t, halloc, hfa⟩ := prog.leaf
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true)
    (cellsConsume_prim P (layoutOf P) (cellsL F P) source.fn x harr args
      (arrUniqSetsOf F bodies borrows uniqs true)) hmap
  subst hcrest
  obtain ⟨block, pre, blockLookup, hbody⟩ := CellsCursor.body_at
    (source := { source with rest := .bind x (.fir (.prim (.word w op) args)) :: rest' })
    lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.prim (.word w op) args)) ∈ block.body := by
    rw [← hbody]; simp
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
  obtain ⟨hnextCode, hvalOk⟩ := cellsShape_prim_bind before.shape hwf evaluation
  have hS := regShapes_var_of_instr adm sourceLookup lookup hb hi
  have hbox := wordBox_of_boxInstrOk (R := cellsTablesOf F P pairs slow)
    (facts.boxOk source.fn function sourceFunction hrange lookup sourceLookup block hb _ hi)
    hS hden hvalOk
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  have hep : Own.Plain.evalPrim (ownTables (cellsTablesOf F P pairs slow).base) H
      (.word w op) vs = .ok (v, H') := by
    have h := heval
    rw [Own.Plain.evalRhs_prim_true _ _ _ rfl, hvsSrc] at h
    exact h
  rcases cells_word_step (R := cellsTablesOf F P pairs slow) (W := cellsW F P)
      lookup cursor hfun before.frame.env supply hdefs himmT real halloc hfa
      (fun _ => arrBodyCtorOk_natBody P pairs) heval before.frame.bounded rfl
      (cells_hkeeps (pairs := pairs) (slow := slow)) hden hvalOk hbox inv callers with
    ⟨mem', addresses', bump', slots', lists', after, c, hdsts, trace, hcur, hss, henv⟩ | failed
  · have hlb : LiveBack H H' := by
      rcases evalPrim_cases hep with ⟨hH, -⟩ | ⟨n, -, hH, -⟩
      · rw [hH]; exact LiveBack.refl H
      · rw [hH]; exact LiveBack.of_alloc H .rc _
    have hbnd' : Own.Plain.Bounded H'.size v := by
      rcases evalPrim_cases hep with ⟨-, hnl⟩ | ⟨n, -, hH, hv⟩
      · cases v with
        | loc l => exact absurd rfl (hnl l)
        | lit _ | ctor0 _ | erased => trivial
      · subst hH hv
        show H.size < (H.alloc .rc (Own.natBody n)).2.size
        rw [Own.Proof.alloc_size]
        omega
    have hepP : Own.Plain.evalPrim P.base.tables H (.word w op) vs = .ok (v, H') := by
      have h := hep
      rw [cellsTablesOf_base, arrTablesOf_ownTables] at h
      exact h
    have hrepOk : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        (((cellsL F P).cert.fn source.fn).var x) v :=
      prim_valRepOk adm.noArrCtor hepP hden hvalOk
    have hbindStep : Own.Plain.bindStep Γ x (.prim (.word w op) args) borrows uniqs F.ctors true =
        .ok Γ' := by
      show Own.Plain.primStep Γ (Own.Plain.primSig F.ctors (.word w op) args.length true) x args =
        .ok Γ'
      rw [Own.Plain.primSig_of_not_arr _ rfl]
      exact hc
    have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
        fusable (cellsTablesOf F P pairs slow).base (useCounts function) block' = none := by
      intro htail block' hblock'
      subst htail
      rw [blockLookup] at hblock'; cases hblock'
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
      subst hrest'
      exact notFusable_of_word hbody
    have inv' := hss.inv
    rw [← holdRoots_bind (slotVals := slotVals) refs] at inv'
    exact cells_bind_continue (r := .prim (.word w op) args) next sourceLookup before continuation
      bodyScope hnextCode state typed (uok_prim_true harr hc before.uok)
      (before.projNotIn.of_bindStep (r := .prim (.word w op) args) (nc := true)
        (projOf_none_of_fresh before.owned fresh).1 hbindStep)
      (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
        rw [rset_bindStep (r := .prim (.word w op) args) (nc := true) hbindStep] at hs; exact hs))
      (primStep_lamSig_avail_sub hc) heap.arr.ready heap.arr.ordered
      (CellsHeapState.of_slowHeap inv').1 hbnd'
      (fun _ => arrValueCtorOk_of_evalRhs_word heval) hvalOk hden hrepOk reach hpriv
      (hss.history hlb.1) hlb hss.kinds
      (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
          exact trace)
      hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
      (fun block' hblock' => match tail with
        | [] => FusedDoneCells.of_notFusable (hnf rfl block' hblock')
        | _ :: _ => FusedDoneCells.of_rest (by simp))
      (fun block' hblock' => match tail with
        | [] => TestedWord.of_notFusable (hnf rfl block' hblock')
        | _ :: _ => TestedWord.of_rest (by simp))
  · exact CellsResultAt.of_failsHeap (by rw [hinit]; exact failed)

/-- **`x := word w op args; k` on the cells route** (`WordResultSpec`). -/
theorem cells_word_result (facts : CellsFunFacts F bodies P pairs slow) :
    WordResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro x w op args adm prog sourceJoins k next H addresses external retUniq priv rslots slotVals
    jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction
    function source target memory context base bump limit regionBytes slots lists callers
    sourceLookup before heap
  exact cells_word_at facts adm prog next sourceLookup before heap

end

end IxCC.Cfg.Rc.Proof.Array.Cells
