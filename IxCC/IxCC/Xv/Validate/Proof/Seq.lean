import IxCC.Xv.Validate.Proof.Inst

/-!
# Chains: rows in sequence where earlier rows define

A chain (`Inst.chain`) is several rows run back to back on one core, each
reading only flags an earlier row of the chain defined. Unlike a fused pair's
producer, an earlier row may define. Xv reads every use before any row runs;
Xl runs the rows in place on the operands' registers, so a later row must not
read a register an earlier row has written. The validator checks exactly that
on locations (`seqLocsOk`). Under it:

* the rows correspond (`rows_corr_seq`): `rows_corr` with its hypothesis
  "every part but the last defines nothing" replaced by "no part defines a
  register a later part uses", on both cores, and with both frames concluded;
* Xv's run of the bound rows is matched by Xl's (`execBound_sim_seq`, under
  `RowFactsSeq`, which is `RowFacts` with `onlyLast` replaced by the sequencing
  fact `seq`);
* the validator's transfer for a chain is sound (`chain_sound`).

`rows_corr`, `RowFacts`, `execBound_sim`, `rowFacts_of_checks` and `rows_sound`
are unchanged; `execBound_sim_seq` and `rowFactsSeq_of_checks` are their
proofs with the one hypothesis replaced.
-/

namespace IxCC.Xv

open IxCC.Lir (VReg Word Env)
open X86 (GPR)
open IxCC.Xv.Validate (Wide)
open IxCC.Xv.Xl (placeL xlLocs xlNamed xlCells xlFree xlTable WriteOk)

variable {α : Type}

/-! ## Binding a chain's parts -/

/-- A chain's bound rows consume its arguments' registers as uses and its
definitions as definitions, part by part. -/
theorem bindParts_regs :
    ∀ {parts : List (X86.Op × List α × List (XArg α))} {bss : List (X86.Op × List (Bound α))},
      bindParts parts = some bss →
        (bss.flatMap Prod.snd).flatMap Bound.uses = parts.flatMap (fun p => xargsRegs p.2.2) ∧
        (bss.flatMap Prod.snd).flatMap Bound.defs = parts.flatMap (fun p => p.2.1)
  | [], bss, h => by
      simp at h
      subst h
      simp
  | part :: parts, bss, h => by
      rw [bindParts_cons] at h
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨bs, hbs, bss', hbss', rfl⟩ := h
      have r := bindRow_regs hbs
      have ih := bindParts_regs hbss'
      refine ⟨?_, ?_⟩ <;> simp [List.flatMap_append, r.1, r.2, ih.1, ih.2]

/-- Each bound part of a chain is a bound row. -/
theorem bindParts_shape :
    ∀ {parts : List (X86.Op × List α × List (XArg α))} {bss : List (X86.Op × List (Bound α))},
      bindParts parts = some bss → ∀ q ∈ bss, ∃ defs args, bindRow q.1 defs args = some q.2
  | [], bss, h => by
      simp at h
      subst h
      simp
  | part :: parts, bss, h => by
      rw [bindParts_cons] at h
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨bs, hbs, bss', hbss', rfl⟩ := h
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨_, _, hbs⟩
      · exact bindParts_shape hbss' q hq

/-! ## Registers of definitions -/

/-- A definition of an assigned bound sits in one of its scratch registers or
in its implicit register. -/
theorem Bound.def_reg {b : Bound (α × GPR)} (ha : b.Assigned) {d : α × GPR} (hd : d ∈ b.defs) :
    d.2 ∈ b.taken ∨ b.fixed? = some d.2 := by
  cases b with
  | output s x =>
    simp only [Bound.defs, List.mem_singleton] at hd
    subst hd
    simp [Bound.taken]
  | tied s a x =>
    simp only [Bound.defs, List.mem_singleton] at hd
    subst hd
    simp only [Bound.Assigned] at ha
    simp [Bound.taken, ha]
  | fixedDef i x =>
    simp only [Bound.defs, List.mem_singleton] at hd
    subst hd
    simp only [Bound.Assigned] at ha
    simp [Bound.fixed?, ha]
  | fixedTied i a x =>
    simp only [Bound.defs, List.mem_singleton] at hd
    subst hd
    simp only [Bound.Assigned] at ha
    simp [Bound.fixed?, ha.2]
  | _ => simp [Bound.defs] at hd

/-- A fixed definition sits in its register's location. -/
theorem fixed_def_loc {b : Bound ((VReg × Loc) × GPR)} (ha : b.Assigned)
    (hp : Xl.Bound.placeable ((b.map Prod.fst).map Prod.snd) = true) {d : (VReg × Loc) × GPR}
    (hd : d ∈ b.defs) (hf : b.fixed? = some d.2) : d.1.2 = .reg d.2 := by
  cases b with
  | fixedDef i x =>
    simp only [Bound.defs, List.mem_singleton] at hd
    subst hd
    simp only [Bound.Assigned] at ha
    simp only [Bound.map, Xl.Bound.placeable, beq_iff_eq] at hp
    rw [hp, ha]
  | fixedTied i a x =>
    simp only [Bound.defs, List.mem_singleton] at hd
    subst hd
    simp only [Bound.Assigned] at ha
    simp only [Bound.map, Xl.Bound.placeable, Bool.and_eq_true, beq_iff_eq] at hp
    rw [hp.2, ha.2]
  | output s x => simp [Bound.fixed?] at hf
  | tied s a x => simp [Bound.fixed?] at hf
  | _ => simp [Bound.defs] at hd

/-- A member that is not in `dropLast` is the last. -/
theorem mem_getLast_of_not_dropLast {β : Type} :
    ∀ {l : List β} {q : β}, q ∈ l → q ∉ l.dropLast → l.getLast? = some q
  | [], _, h, _ => by simp at h
  | [x], q, h, _ => by
      simp only [List.mem_singleton] at h
      subst h
      rfl
  | x :: y :: l, q, h, hn => by
      simp only [List.dropLast_cons_cons, List.mem_cons, not_or] at hn
      rcases List.mem_cons.1 h with rfl | h
      · exact absurd rfl hn.1
      · rw [List.getLast?_cons_cons]
        exact mem_getLast_of_not_dropLast h hn.2

/-! ## Rows in sequence -/

/-- `rows_corr` where earlier parts may define: no part defines a register a
later part uses, on either core, and no definition is the context register.
Both frames are part of the conclusion (the induction needs them). -/
theorem rows_corr_seq {val : α → Word} {g : α → GPR} :
    ∀ {aps : List (APart α)} {margs₁ margs₂ : List (X86.Op × List X86.Arg)} {c₁ c₂ c₁' : X86.Core}
      {fl fl' : X86.ByteEval.Flags},
      aps.mapM APart.args = some margs₁ → (aps.map (APart.reassign g)).mapM APart.args = some margs₂ →
      (∀ ap ∈ aps, PartShape ap ∧ (X86.desc ap.1).stack = .none ∧ (X86.desc ap.1).vecSem = none ∧
        ∀ i ∈ (X86.desc ap.1).implicit, i.role.reads = true ∨ Wide i.width) →
      (∀ ap ∈ aps, ∀ b ∈ ap.2, b.Assigned ∧ (b.reassign g).Assigned) →
      aps.Pairwise (fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses, d.2 ≠ u.2) →
      aps.Pairwise (fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses, g d.1 ≠ g u.1) →
      (∀ d ∈ (aps.flatMap (·.2)).flatMap Bound.defs, d.2 ≠ .r15 ∧ g d.1 ≠ .r15) →
      c₁.memory = c₂.memory → c₁.readReg .r15 = c₂.readReg .r15 →
      (∀ q ∈ (aps.flatMap (·.2)).flatMap Bound.uses, c₁.readReg q.2 = val q.1) →
      (∀ q ∈ (aps.flatMap (·.2)).flatMap Bound.uses, c₂.readReg (g q.1) = val q.1) →
      (∀ b ∈ aps.flatMap (·.2), b.narrowOutput = true → ∀ q ∈ b.defs, c₁.readReg q.2 = 0) →
      (∀ b ∈ aps.flatMap (·.2), b.narrowOutput = true → ∀ q ∈ b.defs, c₂.readReg (g q.1) = 0) →
      (((aps.flatMap (·.2)).flatMap Bound.defs).map (·.2)).Nodup →
      (((aps.flatMap (·.2)).flatMap Bound.defs).map fun q => g q.1).Nodup →
      margs₁.foldlM rowStep (c₁, fl) = some (c₁', fl') →
      ∃ c₂', margs₂.foldlM rowStep (c₂, fl) = some (c₂', fl') ∧ c₁'.memory = c₂'.memory ∧
        (∀ q ∈ (aps.flatMap (·.2)).flatMap Bound.defs, c₁'.readReg q.2 = c₂'.readReg (g q.1)) ∧
        (∀ r, r ∉ ((aps.flatMap (·.2)).flatMap Bound.defs).map (·.2) → c₁'.readReg r = c₁.readReg r) ∧
        (∀ r, r ∉ ((aps.flatMap (·.2)).flatMap Bound.defs).map (fun q => g q.1) →
          c₂'.readReg r = c₂.readReg r)
  | [], margs₁, margs₂, c₁, c₂, c₁', fl, fl', h₁, h₂, _, _, _, _, _, hmem, _, _, _, _, _, _, _, hrun => by
      simp only [List.mapM_nil, pure, Option.some.injEq, List.map_nil] at h₁ h₂
      subst h₁ h₂
      simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨c₂, rfl, hmem, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
  | ap :: rest, margs₁, margs₂, c₁, c₂, c₁', fl, fl', h₁, h₂, hsh, hass, hseq₁, hseq₂, h15, hmem, hctx,
      hv₁, hv₂, hz₁, hz₂, hn₁, hn₂, hrun => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at h₁
      obtain ⟨a₁, ha₁, ms₁, hms₁, rfl⟩ := h₁
      simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at h₂
      obtain ⟨a₂, ha₂, ms₂, hms₂, rfl⟩ := h₂
      simp only [APart.args, Option.map_eq_map, Option.map_eq_some_iff] at ha₁
      obtain ⟨args₁, hargs₁, rfl⟩ := ha₁
      rw [APart.reassign_args, Option.map_eq_map, Option.map_eq_some_iff] at ha₂
      obtain ⟨args₂, hargs₂, rfl⟩ := ha₂
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
      obtain ⟨⟨d₁, fl₁⟩, hstep, hrest⟩ := hrun
      obtain ⟨hshape, hstack, hvec, hwide⟩ := hsh ap List.mem_cons_self
      have hmemb : ∀ b ∈ ap.2, b ∈ (ap :: rest).flatMap (·.2) := fun b hb =>
        List.mem_flatMap.2 ⟨ap, List.mem_cons_self, hb⟩
      have hmemr : ∀ b ∈ rest.flatMap (·.2), b ∈ (ap :: rest).flatMap (·.2) := fun b hb => by
        simp only [List.flatMap_cons]; exact List.mem_append_right _ hb
      have hfl : ((ap :: rest).flatMap (·.2)).flatMap Bound.defs =
          ap.2.flatMap Bound.defs ++ (rest.flatMap (·.2)).flatMap Bound.defs := by
        simp [List.flatMap_append]
      have hfu : ((ap :: rest).flatMap (·.2)).flatMap Bound.uses =
          ap.2.flatMap Bound.uses ++ (rest.flatMap (·.2)).flatMap Bound.uses := by
        simp [List.flatMap_append]
      rw [hfl] at hn₁ hn₂ h15
      rw [hfu] at hv₁ hv₂
      simp only [List.map_append] at hn₁ hn₂
      obtain ⟨d₂, hstep₂, hmem', hdefs, hfr₁, hfr₂⟩ := part_corr (val := val) hshape hstack hvec hwide
        (fun b hb => (hass ap List.mem_cons_self b hb).1) (fun b hb => (hass ap List.mem_cons_self b hb).2)
        hargs₁ hargs₂ hmem hctx (fun q hq => hv₁ q (List.mem_append_left _ hq))
        (fun q hq => hv₂ q (List.mem_append_left _ hq)) (fun b hb => hz₁ b (hmemb b hb))
        (fun b hb => hz₂ b (hmemb b hb)) (List.nodup_append.1 hn₁).1 (List.nodup_append.1 hn₂).1
        (by simpa [rowStep] using hstep)
      obtain ⟨hhead₁, htail₁⟩ := List.pairwise_cons.1 hseq₁
      obtain ⟨hhead₂, htail₂⟩ := List.pairwise_cons.1 hseq₂
      have hlater : ∀ q ∈ (rest.flatMap (·.2)).flatMap Bound.uses,
          ∃ ap' ∈ rest, q ∈ ap'.2.flatMap Bound.uses := fun q hq => by
        obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.1 hq
        obtain ⟨ap', hap', hbap⟩ := List.mem_flatMap.1 hb
        exact ⟨ap', hap', List.mem_flatMap.2 ⟨b, hbap, hqb⟩⟩
      -- a later part's use is off this part's definitions, on both cores
      have hu₁ : ∀ q ∈ (rest.flatMap (·.2)).flatMap Bound.uses, d₁.readReg q.2 = c₁.readReg q.2 := by
        intro q hq
        obtain ⟨ap', hap', hq'⟩ := hlater q hq
        refine hfr₁ q.2 fun hm => ?_
        obtain ⟨d, hd, e⟩ := List.mem_map.1 hm
        exact hhead₁ ap' hap' d hd q hq' e
      have hu₂ : ∀ q ∈ (rest.flatMap (·.2)).flatMap Bound.uses,
          d₂.readReg (g q.1) = c₂.readReg (g q.1) := by
        intro q hq
        obtain ⟨ap', hap', hq'⟩ := hlater q hq
        refine hfr₂ (g q.1) fun hm => ?_
        obtain ⟨d, hd, e⟩ := List.mem_map.1 hm
        exact hhead₂ ap' hap' d hd q hq' e
      -- a later definition is off this part's definitions
      have hd₁ : ∀ q ∈ (rest.flatMap (·.2)).flatMap Bound.defs, d₁.readReg q.2 = c₁.readReg q.2 := by
        intro q hq
        exact hfr₁ q.2 fun hm => (List.nodup_append.1 hn₁).2.2 q.2 hm q.2 (List.mem_map_of_mem hq) rfl
      have hd₂ : ∀ q ∈ (rest.flatMap (·.2)).flatMap Bound.defs,
          d₂.readReg (g q.1) = c₂.readReg (g q.1) := by
        intro q hq
        exact hfr₂ (g q.1) fun hm => (List.nodup_append.1 hn₂).2.2 (g q.1) hm (g q.1)
          (List.mem_map_of_mem (f := fun q => g q.1) hq) rfl
      have h15₁ : d₁.readReg .r15 = c₁.readReg .r15 := hfr₁ _ fun hm => by
        obtain ⟨d, hd, e⟩ := List.mem_map.1 hm
        exact (h15 d (List.mem_append_left _ hd)).1 e
      have h15₂ : d₂.readReg .r15 = c₂.readReg .r15 := hfr₂ _ fun hm => by
        obtain ⟨d, hd, e⟩ := List.mem_map.1 hm
        exact (h15 d (List.mem_append_left _ hd)).2 e
      obtain ⟨c₂', hrun₂, hmem'', hdefs', hfr₁', hfr₂'⟩ := rows_corr_seq (val := val) (g := g) hms₁ hms₂
        (fun a ha => hsh a (List.mem_cons_of_mem _ ha))
        (fun a ha => hass a (List.mem_cons_of_mem _ ha))
        htail₁ htail₂ (fun d hd => h15 d (List.mem_append_right _ hd))
        hmem' (by rw [h15₁, h15₂, hctx])
        (fun q hq => by rw [hu₁ q hq]; exact hv₁ q (List.mem_append_right _ hq))
        (fun q hq => by rw [hu₂ q hq]; exact hv₂ q (List.mem_append_right _ hq))
        (fun b hb hn q hq => by
          rw [hd₁ q (List.mem_flatMap.2 ⟨b, hb, hq⟩)]; exact hz₁ b (hmemr b hb) hn q hq)
        (fun b hb hn q hq => by
          rw [hd₂ q (List.mem_flatMap.2 ⟨b, hb, hq⟩)]; exact hz₂ b (hmemr b hb) hn q hq)
        (List.nodup_append.1 hn₁).2.1 (List.nodup_append.1 hn₂).2.1 hrest
      refine ⟨c₂', ?_, hmem'', ?_, ?_, ?_⟩
      · simp only [List.foldlM_cons, Option.bind_eq_bind]
        rw [show rowStep (c₂, fl) (ap.1, args₂) = some (d₂, fl₁) from hstep₂]
        exact hrun₂
      · intro q hq
        rw [hfl] at hq
        rcases List.mem_append.1 hq with hq | hq
        · rw [hfr₁' q.2 fun hm => (List.nodup_append.1 hn₁).2.2 q.2 (List.mem_map_of_mem hq) q.2 hm rfl,
            hfr₂' (g q.1) fun hm => (List.nodup_append.1 hn₂).2.2 (g q.1)
              (List.mem_map_of_mem (f := fun q => g q.1) hq) (g q.1) hm rfl]
          exact hdefs q hq
        · exact hdefs' q hq
      · intro r hr
        rw [hfl, List.map_append] at hr
        rw [hfr₁' r fun hm => hr (List.mem_append_right _ hm), hfr₁ r fun hm => hr (List.mem_append_left _ hm)]
      · intro r hr
        rw [hfl, List.map_append] at hr
        rw [hfr₂' r fun hm => hr (List.mem_append_right _ hm), hfr₂ r fun hm => hr (List.mem_append_left _ hm)]

/-! ## The row simulation -/

/-- `RowFacts` with `onlyLast` replaced by the sequencing fact `seq`: no part
defines a location a later part uses. -/
structure RowFactsSeq (parts : List (X86.Op × List (Bound (VReg × Loc)))) (zf : Bool) (fr : Xl.Frame) :
    Prop where
  shape : ∀ q ∈ parts, ∃ defs args, bindRow q.1 defs args = some q.2
  stack : ∀ q ∈ parts, (X86.desc q.1).stack = .none
  vec : ∀ q ∈ parts, (X86.desc q.1).vecSem = none
  wide : ∀ q ∈ parts, ∀ i ∈ (X86.desc q.1).implicit, i.role.reads = true ∨ Wide i.width
  narrow : ∀ q ∈ parts, ∀ b ∈ q.2, b.narrowOutput = true → zf = true ∧ parts.getLast? = some q
  seq : parts.Pairwise fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses, u.2 ≠ d.2
  placeable : ∀ b ∈ parts.flatMap Prod.snd, Xl.Bound.placeable (b.map Prod.snd) = true
  addr : ∀ b ∈ parts.flatMap Prod.snd, ∀ u ∈ b.addrRegs, u.2.isCell = false
  useReg : ∀ u ∈ (parts.flatMap Prod.snd).flatMap Bound.uses, ∀ r, u.2 = .reg r → Xl.reserved r = false
  defOk : ∀ d ∈ (parts.flatMap Prod.snd).flatMap Bound.defs, WriteOk fr d.2
  defLocs : (((parts.flatMap Prod.snd).flatMap Bound.defs).map (·.2)).Nodup
  defRegs : (((parts.flatMap Prod.snd).flatMap Bound.defs).map (·.1)).Nodup
  early : ∀ b ∈ parts.flatMap Prod.snd, b.narrowOutput = true → ∀ d ∈ b.defs,
    ∀ u ∈ (parts.flatMap Prod.snd).flatMap Bound.uses, u.2 ≠ d.2
  cells : (xlCells ((parts.flatMap Prod.snd).map (Bound.map Prod.snd))).length ≤
    (xlFree ((parts.flatMap Prod.snd).map (Bound.map Prod.snd))).length

/-- `execBound_sim` under `RowFactsSeq` (its proof, with `rows_corr_seq` for
`rows_corr` and the sequencing facts on both cores for `onlyLast`). -/
theorem execBound_sim_seq {parts : List (X86.Op × List (Bound (VReg × Loc)))} {zf : Bool}
    {ρ ρ' : Env} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    {flags : X86.ByteEval.Flags}
    (hf : RowFactsSeq parts zf fr) (hsize : regs.size = 16)
    (hagree : ∀ u ∈ (parts.flatMap Prod.snd).flatMap Bound.uses,
      ∃ w, ρ[u.1]? = some w ∧ Xl.read regs fr u.2 = some w)
    (hxv : execBound (parts.map fun q => (q.1, q.2.map (Bound.map Prod.fst))) ρ mem ctx =
      some (ρ', mem', flags)) :
    ∃ regs' fr', Xl.execBound (parts.map fun q => (q.1, q.2.map (Bound.map Prod.snd))) regs fr mem ctx zf =
        some (regs', fr', mem', flags) ∧ regs'.size = 16 ∧ Xl.Frame.SameCtl fr fr' ∧
      (∀ d ∈ (parts.flatMap Prod.snd).flatMap Bound.defs,
        ∃ w, ρ'[d.1]? = some w ∧ Xl.read regs' fr' d.2 = some w) ∧
      (∀ x, x ∉ ((parts.flatMap Prod.snd).flatMap Bound.defs).map (·.1) → ρ'[x]? = ρ[x]?) ∧
      (∀ l, l ∉ ((parts.flatMap Prod.snd).flatMap Bound.defs).map (·.2) →
        Xl.read regs' fr' l = Xl.read regs fr l) := by
  obtain ⟨aps, margs₁, core₁, core₁', hmap, hass, hargs₁, hrun₁, hcm, hmem', hctx₁, htk, htkS, huse₁,
    hout₁, hρ'⟩ := execBound_spec (f := Prod.fst) hxv
  obtain ⟨hshape, hstack, hvec, hwide, hnarrow, hseq, hplace, haddr, huseR, hdefOk, hdefLocs, hdefRegs,
    hearly, hcells⟩ := hf
  -- The paired bounds and their assignment
  obtain ⟨AB, hAB⟩ : ∃ AB, aps.flatMap (fun q => q.2) = AB := ⟨_, rfl⟩
  rw [hAB] at htk htkS huse₁ hout₁ hρ'
  have hPB : parts.flatMap Prod.snd = AB.map (Bound.map Prod.fst) := by
    rw [← hAB, ← hmap, List.flatMap_map, List.map_flatMap]
  rw [hPB] at hplace haddr huseR hdefOk hdefLocs hdefRegs hearly hcells hagree ⊢
  rw [uses_map_flat] at huseR hearly hagree
  rw [defs_map_flat] at hdefOk hdefLocs hdefRegs ⊢
  simp only [List.map_map] at hdefLocs hdefRegs ⊢
  -- Xl's view
  obtain ⟨LB, hLBdef⟩ : ∃ LB, (AB.map (Bound.map Prod.fst)).map (Bound.map Prod.snd) = LB := ⟨_, rfl⟩
  rw [hLBdef] at hcells
  have hLB : (parts.map fun q => (q.1, q.2.map (Bound.map Prod.snd))).flatMap Prod.snd = LB := by
    rw [← hLBdef, ← hPB, List.flatMap_map, List.map_flatMap]
  let g : VReg × Loc → GPR := fun p => placeL LB p.2
  let val : VReg × Loc → Word := fun p => (ρ[p.1]?).getD 0
  have hmemAB : ∀ b ∈ AB, b.map Prod.fst ∈ AB.map (Bound.map Prod.fst) := fun b hb =>
    List.mem_map_of_mem hb
  have hplace' : ∀ b ∈ AB, Xl.Bound.placeable ((b.map Prod.fst).map Prod.snd) = true := fun b hb =>
    hplace _ (hmemAB b hb)
  have huseLoc : ∀ q ∈ AB.flatMap Bound.uses, q.1.2 ∈ xlLocs LB := fun q hq => by
    rw [← hLBdef]
    exact use_mem_xlLocs (by rw [uses_map_flat]; exact List.mem_map_of_mem hq)
  have hdefLoc : ∀ q ∈ AB.flatMap Bound.defs, q.1.2 ∈ xlLocs LB := fun q hq => by
    rw [← hLBdef]
    exact def_mem_xlLocs (by rw [defs_map_flat]; exact List.mem_map_of_mem hq)
  -- Locations of the Xl bounds
  have hlocs : ∀ l ∈ xlLocs LB, (∃ q ∈ AB.flatMap Bound.uses, q.1.2 = l) ∨
      (∃ q ∈ AB.flatMap Bound.defs, q.1.2 = l) := by
    intro l hl
    rw [← hLBdef] at hl
    rcases mem_xlLocs hl with ⟨u, hu, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [uses_map_flat] at hu
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
      exact .inl ⟨q, hq, rfl⟩
    · rw [defs_map_flat] at hd
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
      exact .inr ⟨q, hq, rfl⟩
  have hreserved : ∀ l ∈ xlLocs LB, ∀ r, l = .reg r → Xl.reserved r = false := by
    intro l hl r hr
    rcases hlocs l hl with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact huseR q.1 (List.mem_map_of_mem hq) r hr
    · have := hdefOk q.1 (List.mem_map_of_mem hq)
      rw [hr] at this
      exact this
  -- Zeroed registers
  obtain ⟨zeroed, hzdef⟩ : ∃ z, Xl.zeroedRegs (parts.map fun q => (q.1, q.2.map (Bound.map Prod.snd))) zf = z :=
    ⟨_, rfl⟩
  have hzeroed : ∀ r ∈ zeroed, ∃ b ∈ AB, b.narrowOutput = true ∧ ∃ q ∈ b.defs, q.1.2 = .reg r := by
    intro r hr
    rw [← hzdef] at hr
    unfold Xl.zeroedRegs at hr
    split at hr
    · simp only [List.mem_filterMap, List.mem_flatMap, List.mem_filter] at hr
      obtain ⟨l, ⟨b, ⟨hb, hn⟩, hl⟩, hlr⟩ := hr
      cases hlast : (parts.map fun q => (q.1, q.2.map (Bound.map Prod.snd))).getLast? with
      | none => simp [hlast] at hb
      | some lp =>
        rw [hlast] at hb
        simp only [Option.map_some, Option.getD_some] at hb
        have hlp : lp ∈ parts.map fun q => (q.1, q.2.map (Bound.map Prod.snd)) :=
          List.mem_of_getLast? hlast
        have hb' : b ∈ LB := by
          rw [← hLB]; exact List.mem_flatMap.2 ⟨lp, hlp, hb⟩
        rw [← hLBdef] at hb'
        obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.1 hb'
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb₁
        rw [Bound.defs_map, Bound.defs_map] at hl
        obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hl
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq₁
        refine ⟨b₀, hb₀, by simpa using hn, q₀, hq₀, ?_⟩
        cases h : q₀.1.2 <;> simp [h, Xl.Loc.reg?] at hlr
        rw [hlr]
    · simp at hr
  have hzNamed : ∀ r ∈ zeroed, r ∈ xlNamed LB := by
    intro r hr
    obtain ⟨b, hb, -, q, hq, hqr⟩ := hzeroed r hr
    exact Xl.mem_xlNamed.2 (hqr ▸ hdefLoc q (List.mem_flatMap.2 ⟨b, hb, hq⟩))
  have hzUse : ∀ r ∈ zeroed, ∀ q ∈ AB.flatMap Bound.uses, q.1.2 ≠ .reg r := by
    intro r hr q hq e
    obtain ⟨b, hb, hn, d, hd, hdr⟩ := hzeroed r hr
    refine hearly (b.map Prod.fst) (hmemAB b hb) (by simpa using hn) d.1 ?_ q.1 (List.mem_map_of_mem hq)
      (e.trans hdr.symm)
    rw [Bound.defs_map]; exact List.mem_map_of_mem hd
  -- Guards
  have hG1 : LB.all Xl.Bound.placeable = true := by
    rw [List.all_eq_true]
    intro b hb
    rw [← hLBdef] at hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact hplace b' hb'
  have hG2 : (xlNamed LB).all (!Xl.reserved ·) = true := by
    rw [List.all_eq_true]
    intro r hr
    simp [hreserved _ (Xl.mem_xlNamed.1 hr) r rfl]
  have hG4 : ∃ vs, Xl.readAll regs fr (LB.flatMap Bound.uses) = some vs := by
    unfold Xl.readAll
    refine mapM_isSome fun l hl => ?_
    rw [← hLBdef, uses_map_flat, uses_map_flat] at hl
    simp only [List.map_map, List.mem_map] at hl
    obtain ⟨q, hq, rfl⟩ := hl
    obtain ⟨w, -, hw⟩ := hagree q.1 (List.mem_map_of_mem hq)
    simp [hw]
  have hG5 : (zeroed.all fun r => !(LB.flatMap Bound.uses).contains (.reg r)) = true := by
    rw [List.all_eq_true]
    intro r hr
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
    cases hc : (LB.flatMap Bound.uses).contains (.reg r)
    · rfl
    · have hm := List.contains_iff_mem.1 hc
      rw [← hLBdef, uses_map_flat, uses_map_flat] at hm
      simp only [List.map_map, List.mem_map] at hm
      obtain ⟨q, hq, e⟩ := hm
      exact absurd e (hzUse r hr q hq)
  -- The Xl placement of each operand
  have hplaceIn : ∀ l ∈ xlLocs LB, Xl.placeIn (xlTable LB) l = some (placeL LB l) :=
    fun l hl => Xl.placeIn_locs hcells hl
  -- Machine arguments
  have hmargs : (parts.map fun q => (q.1, q.2.map (Bound.map Prod.snd))).mapM
      (Xl.partArgs (Xl.placeIn (xlTable LB))) = (aps.map (APart.reassign g)).mapM APart.args := by
    rw [← hmap, List.map_map]
    refine (mapM_map_congr (h := fun ap => (ap.reassign g).args) fun ap hap => ?_).trans
      (mapM_map_congr fun _ _ => rfl).symm
    rw [partArgs_eq, APart.reassign_args]
    simp only [Function.comp_apply]
    congr 1
    have hsub : ∀ b ∈ ap.2, b ∈ AB := fun b hb => hAB ▸ List.mem_flatMap.2 ⟨ap, hap, hb⟩
    rw [Xl.slotArgs_rename (h := placeL LB)]
    · congr 1
      simp only [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply, Bound.map_map]
      rfl
    · intro b hb x hx
      obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.1 hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb₁
      rw [Xl.Bound.placed_map, Xl.Bound.placed_map] at hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      apply hplaceIn
      rcases List.mem_append.1 (Xl.Bound.placed_sub hq) with hq' | hq'
      · exact huseLoc q (List.mem_flatMap.2 ⟨b', hsub b' hb', hq'⟩)
      · exact hdefLoc q (List.mem_flatMap.2 ⟨b', hsub b' hb', hq'⟩)
    · intro b hb x hx
      obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.1 hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb₁
      rw [Xl.Bound.addrRegs_map, Xl.Bound.addrRegs_map] at hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have hcell := haddr (b'.map Prod.fst) (hmemAB b' (hsub b' hb')) q.1 (by
        rw [Xl.Bound.addrRegs_map]; exact List.mem_map_of_mem hq)
      cases h : q.1.2 <;> simp [h, Loc.isCell] at hcell
      simp [Xl.Loc.reg?, Xl.placeL_reg]
  obtain ⟨margs₂, hmargs₂⟩ : ∃ margs₂, (aps.map (APart.reassign g)).mapM APart.args = some margs₂ := by
    refine mapM_isSome fun ap hap => ?_
    obtain ⟨ap₀, hap₀, rfl⟩ := List.mem_map.1 hap
    have hsub : ∀ b ∈ ap₀.2, b ∈ AB := fun b hb => hAB ▸ List.mem_flatMap.2 ⟨ap₀, hap₀, hb⟩
    rw [APart.reassign_args]
    obtain ⟨as, has⟩ := slotArgs_isSome (bs := ap₀.2.map (Bound.map fun q => g q.1)) (by
      intro b hb r hr
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      rw [Xl.Bound.addrRegs_map] at hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      have hcell := haddr (b'.map Prod.fst) (hmemAB b' (hsub b' hb')) q.1 (by
        rw [Xl.Bound.addrRegs_map]; exact List.mem_map_of_mem hq)
      cases h : q.1.2 with
      | reg r' =>
        have := hreserved _ (huseLoc q (List.mem_flatMap.2 ⟨b', hsub b' hb',
          Xl.Bound.addrRegs_sub hq⟩)) r' h
        simp only [g, h, Xl.placeL_reg]
        intro e; subst e; simp [Xl.reserved] at this
      | _ => simp [h, Loc.isCell] at hcell)
    simp [has]
  -- Each part, as a part of `parts`
  have hpart : ∀ ap ∈ aps, (ap.1, ap.2.map (Bound.map Prod.fst)) ∈ parts := fun ap hap => by
    rw [← hmap]; exact List.mem_map_of_mem (f := fun q => (q.1, q.2.map (Bound.map Prod.fst))) hap
  have hinAB : ∀ b ∈ AB, ∃ ap ∈ aps, b ∈ ap.2 := fun b hb => by
    rw [← hAB] at hb; exact List.mem_flatMap.1 hb
  -- Registers of uses are never the context register
  have hne15 : ∀ q ∈ AB.flatMap Bound.uses, q.2 ≠ .r15 := by
    intro q hq
    obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.1 hq
    by_cases hfu : q ∈ b.freeUses
    · have hk : q.2 ∈ b.taken := by
        rw [Bound.taken_eq]; exact List.mem_map_of_mem (List.mem_append_left _ hfu)
      intro e
      exact Xl.r15_not_scratch (e ▸ (htkS b hb q.2 hk).1)
    · obtain ⟨ap, hap, hbap⟩ := hinAB b hb
      have hloc := fixed_use_loc (hass ap hap b hbap) (hplace' b hb) hqb hfu
      have := huseR q.1 (List.mem_map_of_mem hq) q.2 hloc
      intro e; rw [e] at this; simp [Xl.reserved] at this
  -- The rows
  have hsh : ∀ ap ∈ aps, PartShape ap ∧ (X86.desc ap.1).stack = .none ∧ (X86.desc ap.1).vecSem = none ∧
      ∀ i ∈ (X86.desc ap.1).implicit, i.role.reads = true ∨ Wide i.width := by
    intro ap hap
    obtain ⟨defs, args, hb⟩ := hshape _ (hpart ap hap)
    exact ⟨PartShape.of_map rfl hb, hstack _ (hpart ap hap), hvec _ (hpart ap hap), hwide _ (hpart ap hap)⟩
  have hasg : ∀ ap ∈ aps, ∀ b ∈ ap.2, b.Assigned ∧ (b.reassign g).Assigned := fun ap hap b hb =>
    ⟨hass ap hap b hb, reassign_assigned (hplace' b (hAB ▸ List.mem_flatMap.2 ⟨ap, hap, hb⟩))⟩
  have hn₂ : ((AB.flatMap Bound.defs).map fun q => g q.1).Nodup := by
    have : ((AB.flatMap Bound.defs).map fun q => g q.1) =
        ((AB.flatMap Bound.defs).map fun q => q.1.2).map (placeL LB) := by
      rw [List.map_map]; rfl
    rw [this]
    refine nodup_map_on (fun x hx y hy e => Xl.placeL_inj hcells ?_ ?_ e) ?_
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact hdefLoc q hq
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact hdefLoc q hq
    · simpa [Function.comp_def] using hdefLocs
  have hn₁ : ((AB.flatMap Bound.defs).map (·.2)).Nodup :=
    defRegs_nodup (g := g) (fun b hb => by
        obtain ⟨ap, hap, hbap⟩ := hinAB b hb; exact hass ap hap b hbap)
      (fun b hb => reassign_assigned (hplace' b hb)) htk
      (fun b hb r hr b' hb' i hi => (htkS b hb r hr).2 b' hb' i hi) hn₂
  have hzero₂ : ∀ b ∈ AB, b.narrowOutput = true → ∀ q ∈ b.defs,
      Xl.rowRegisters regs fr ctx (xlTable LB) zeroed (g q.1) = 0 := by
    intro b hb hn q hq
    obtain ⟨ap, hap, hbap⟩ := hinAB b hb
    have hq' : q.1 ∈ (b.map Prod.fst).defs := by rw [Bound.defs_map]; exact List.mem_map_of_mem hq
    obtain ⟨r, hr⟩ := narrow_loc_reg (hplace' b hb) (by simpa using hn) hq'
    obtain ⟨hzf, hlastp⟩ := hnarrow _ (hpart ap hap) (b.map Prod.fst)
      (List.mem_map_of_mem hbap) (by simpa using hn)
    have hrz : r ∈ zeroed := by
      rw [← hzdef]
      unfold Xl.zeroedRegs
      simp only [hzf, ↓reduceIte, List.getLast?_map, hlastp, Option.map_some, Option.getD_some]
      simp only [List.mem_filterMap, List.mem_flatMap, List.mem_filter]
      refine ⟨.reg r, ⟨(b.map Prod.fst).map Prod.snd, ⟨List.mem_map_of_mem (List.mem_map_of_mem hbap),
        by simpa using hn⟩, ?_⟩, rfl⟩
      rw [Bound.defs_map, ← hr]; exact List.mem_map_of_mem hq'
    have hres := hdefOk q.1 (List.mem_map_of_mem (List.mem_flatMap.2 ⟨b, hb, hq⟩))
    rw [hr] at hres
    have hr15 : r ≠ .r15 := by intro e; subst e; simp [WriteOk, Xl.reserved] at hres
    show Xl.rowRegisters regs fr ctx (xlTable LB) zeroed (placeL LB q.1.2) = 0
    rw [hr, Xl.placeL_reg]
    exact Xl.rowRegisters_zeroed hr15 hrz
  -- No part defines a location a later part uses (the validator's sequencing check)
  have hseqA : aps.Pairwise fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses,
      u.1.2 ≠ d.1.2 := by
    rw [← hmap, List.pairwise_map] at hseq
    refine hseq.imp fun {p q} h d hd u hu => ?_
    simp only [defs_map_flat, uses_map_flat] at h
    exact h d.1 (List.mem_map_of_mem hd) u.1 (List.mem_map_of_mem hu)
  -- so on Xl's row registers, which are the locations' registers
  have hseq₂ : aps.Pairwise fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses,
      g d.1 ≠ g u.1 := by
    refine hseqA.imp_of_mem fun {p q} hp hq h d hd u hu e => h d hd u hu ?_
    have hdAB : d ∈ AB.flatMap Bound.defs := by
      obtain ⟨b, hb, hdb⟩ := List.mem_flatMap.1 hd
      exact List.mem_flatMap.2 ⟨b, hAB ▸ List.mem_flatMap.2 ⟨p, hp, hb⟩, hdb⟩
    have huAB : u ∈ AB.flatMap Bound.uses := by
      obtain ⟨b, hb, hub⟩ := List.mem_flatMap.1 hu
      exact List.mem_flatMap.2 ⟨b, hAB ▸ List.mem_flatMap.2 ⟨q, hq, hb⟩, hub⟩
    exact Xl.placeL_inj hcells (huseLoc u huAB) (hdefLoc d hdAB) e.symm
  -- and on Xv's scratch and implicit registers: free operands sit in distinct
  -- scratch registers, implicit ones in their own registers, which are their locations
  have hseq₁ : aps.Pairwise fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses,
      d.2 ≠ u.2 := by
    have htkP : aps.Pairwise fun p q => ∀ x ∈ p.2.flatMap Bound.taken, ∀ y ∈ q.2.flatMap Bound.taken,
        x ≠ y := by
      have htk' := htk
      rw [← hAB, List.flatMap_assoc, List.nodup_iff_pairwise_ne, List.pairwise_flatMap] at htk'
      exact htk'.2
    refine (hseqA.and htkP).imp_of_mem fun {p q} hp hq h d hd u hu e => ?_
    obtain ⟨bd, hbd, hdb⟩ := List.mem_flatMap.1 hd
    obtain ⟨bu, hbu, hub⟩ := List.mem_flatMap.1 hu
    have hbdAB : bd ∈ AB := hAB ▸ List.mem_flatMap.2 ⟨p, hp, hbd⟩
    have hbuAB : bu ∈ AB := hAB ▸ List.mem_flatMap.2 ⟨q, hq, hbu⟩
    rcases Bound.def_reg (hass p hp bd hbd) hdb with hdt | hdf
    · by_cases hfu : u ∈ bu.freeUses
      · have hut : u.2 ∈ bu.taken := by
          rw [Bound.taken_eq]; exact List.mem_map_of_mem (List.mem_append_left _ hfu)
        exact h.2 d.2 (List.mem_flatMap.2 ⟨bd, hbd, hdt⟩) u.2 (List.mem_flatMap.2 ⟨bu, hbu, hut⟩) e
      · obtain ⟨i, hi, hui⟩ := Bound.uses_fixed (hass q hq bu hbu) hub hfu
        exact (htkS bd hbdAB d.2 hdt).2 bu hbuAB i hi (e.trans hui)
    · by_cases hfu : u ∈ bu.freeUses
      · have hut : u.2 ∈ bu.taken := by
          rw [Bound.taken_eq]; exact List.mem_map_of_mem (List.mem_append_left _ hfu)
        exact (htkS bu hbuAB u.2 hut).2 bd hbdAB d.2 hdf e.symm
      · have hdl := fixed_def_loc (hass p hp bd hbd) (hplace' bd hbdAB) hdb hdf
        have hul := fixed_use_loc (hass q hq bu hbu) (hplace' bu hbuAB) hub hfu
        exact h.1 d hd u hu (by rw [hul, hdl, e])
  -- No definition is the context register, at Xv or at Xl
  have h15 : ∀ d ∈ AB.flatMap Bound.defs, d.2 ≠ .r15 ∧ g d.1 ≠ .r15 := by
    intro d hd
    obtain ⟨b, hb, hdb⟩ := List.mem_flatMap.1 hd
    obtain ⟨ap, hap, hbap⟩ := hinAB b hb
    have hw := hdefOk d.1 (List.mem_map_of_mem hd)
    refine ⟨?_, ?_⟩
    · rcases Bound.def_reg (hass ap hap b hbap) hdb with hdt | hdf
      · intro e; exact Xl.r15_not_scratch (e ▸ (htkS b hb d.2 hdt).1)
      · have hdl := fixed_def_loc (hass ap hap b hbap) (hplace' b hb) hdb hdf
        rw [hdl] at hw
        intro e; rw [e] at hw; simp [WriteOk, Xl.reserved] at hw
    · show placeL LB d.1.2 ≠ .r15
      cases hl : d.1.2 with
      | reg r =>
        rw [Xl.placeL_reg]
        rw [hl] at hw
        intro e; subst e; simp [WriteOk, Xl.reserved] at hw
      | _ =>
        have hc : placeL LB d.1.2 ∈ xlFree LB :=
          Xl.xlTable_snd_free (Xl.placeL_cell hcells (hdefLoc d hd) (by rw [hl]; rfl))
        rw [hl] at hc
        intro e; rw [e] at hc
        exact Xl.r15_not_scratch (Xl.xlFree_scratch hc)
  rw [execRows_eq] at hrun₁
  obtain ⟨core₂', hrun₂, hmemc, hdefc, -, -⟩ := rows_corr_seq (val := val) (g := g)
    (c₂ := { registers := Xl.rowRegisters regs fr ctx (xlTable LB) zeroed, memory := mem }) hargs₁ hmargs₂ hsh hasg hseq₁ hseq₂
    (by rw [hAB]; exact h15)
    hcm (by rw [hctx₁]; exact (Xl.rowRegisters_r15 regs fr ctx (xlTable LB) zeroed).symm)
    (by
      rw [hAB]
      intro q hq
      obtain ⟨w, hw, hc⟩ := huse₁ q hq (hne15 q hq)
      rw [hc]; simp [val, hw])
    (by
      rw [hAB]
      intro q hq
      obtain ⟨w, hw, hread⟩ := hagree q.1 (List.mem_map_of_mem hq)
      show Xl.rowRegisters regs fr ctx (xlTable LB) zeroed (placeL LB q.1.2) = val q.1
      rw [Xl.rowRegisters_use hcells hzNamed (huseLoc q hq)
        (fun r hr => huseR q.1 (List.mem_map_of_mem hq) r hr)
        (fun r hr hrz => hzUse r hrz q hq hr), hread]
      simp [val, hw])
    (by
      rw [hAB]
      intro b hb hn q hq
      rw [Bound.narrowOutput_defs hn] at hq
      exact hout₁ b hb q hq)
    (by rw [hAB]; exact hzero₂)
    (by rw [hAB]; exact hn₁) (by rw [hAB]; exact hn₂) hrun₁
  rw [hAB] at hdefc
  -- Writing back
  have hrb := readback_eq (place := Xl.placeIn (xlTable LB)) (h := placeL LB) (bs := AB.map (Bound.map Prod.fst))
    hplace (fun b hb d hd => by
      apply hplaceIn
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      rw [Bound.defs_map] at hd
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
      exact hdefLoc q (List.mem_flatMap.2 ⟨b', hb', hq⟩)) (fun r => Xl.placeL_reg LB r)
  rw [hLBdef, defs_map_flat] at hrb
  obtain ⟨regs', fr', hwb, hs', hctl, hread, hother⟩ := writeBacks_spec (core := core₂')
    (L := (AB.flatMap Bound.defs).map fun q => (q.1.2, placeL LB q.1.2)) hsize
    (by simpa [List.map_map, Function.comp_def] using hdefLocs)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hdefOk q.1 (List.mem_map_of_mem hq))
  refine ⟨regs', fr', ?_, hs', hctl, ?_, ?_, ?_⟩
  · obtain ⟨vs, hvs⟩ := hG4
    rw [Xl.execBound_eq, hLB, hzdef, optGuard_eq hG1, Option.bind_some, optGuard_eq hG2,
      Option.bind_some, optGuard_eq hcells, Option.bind_some, hvs, Option.bind_some, optGuard_eq hG5,
      Option.bind_some, hmargs, hmargs₂, Option.bind_some, execRows_eq, hrun₂, Option.bind_some]
    simp only [hrb, List.map_map, Function.comp_def] at hwb ⊢
    rw [hwb, Option.bind_some, hmem', hmemc]
  · intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
    refine ⟨core₁'.readReg q.2, ?_, ?_⟩
    · rw [hρ']
      apply readBack_mem (by simpa [List.map_map, Function.comp_def] using hdefRegs)
        (q.1.1, q.2) (List.mem_map.2 ⟨q, hq, rfl⟩)
    · rw [hread (q.1.2, placeL LB q.1.2) (List.mem_map.2 ⟨q, hq, rfl⟩), hdefc q hq]
  · intro x hx
    rw [hρ']
    exact readBack_other (by simpa [List.map_map, Function.comp_def] using hx)
  · intro l hl
    exact hother l (by simpa [List.map_map, Function.comp_def] using hl)

end IxCC.Xv

namespace IxCC.Xv.Validate

open IxCC.Lir (VReg Word Env Operand Kind Pos Con)
open IxCC.Xv.Xl (placeL xlLocs xlNamed xlCells xlFree xlTable WriteOk)
open IxCC.Xv

/-- `rowFacts_of_checks` with `onlyLast` replaced by the sequencing fact. -/
theorem rowFactsSeq_of_checks {c : Ctx} {fr : Xl.Frame} (hin : fr.inArgs.size = c.stackParams)
    {parts : List (X86.Op × List (Bound (VReg × Loc)))} {z : Bool}
    (hshape : ∀ q ∈ parts, ∃ defs args, bindRow q.1 defs args = some q.2)
    (hstack : ∀ q ∈ parts, (X86.desc q.1).stack = .none)
    (hvec : ∀ q ∈ parts, (X86.desc q.1).vecSem = none)
    (hwide : ∀ q ∈ parts, ∀ i ∈ (X86.desc q.1).implicit, i.role.reads = true ∨ Wide i.width)
    (hnarrow : ∀ q ∈ parts, ∀ b ∈ q.2, b.narrowOutput = true → z = true ∧ parts.getLast? = some q)
    (hseq : parts.Pairwise fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses, u.2 ≠ d.2)
    (hops : OperandFacts c (pairsOf (boundOperands (parts.flatMap Prod.snd) z)) true) :
    RowFactsSeq parts z fr := by
  have locOf : ∀ p ∈ pairsOf (boundOperands (parts.flatMap Prod.snd) z), locCode c p.2 = none :=
    hops.loc
  have useLoc : ∀ u ∈ (parts.flatMap Prod.snd).flatMap Bound.uses, locCode c u.2 = none := by
    intro u hu
    obtain ⟨o, -, rfl, hp⟩ := use_pair (z := z) hu
    exact locOf _ (usesOf_mem hp)
  have defLoc : ∀ d ∈ (parts.flatMap Prod.snd).flatMap Bound.defs, locCode c d.2 = none := by
    intro d hd
    obtain ⟨o, -, rfl, hp⟩ := def_pair (z := z) hd
    exact locOf _ (defsOf_mem hp)
  have regOk : ∀ l, locCode c l = none → ∀ r, l = .reg r → Xl.reserved r = false := by
    intro l hl r e
    subst e
    simp only [locCode] at hl
    split at hl
    · rename_i ha; exact reserved_false_of_allocatableIn ha
    · cases hl
  refine ⟨hshape, hstack, hvec, hwide, hnarrow, hseq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- placeable
    intro b hb
    cases b with
    | input s a =>
      cases a with
      | r q =>
        have := con_of_use hops hb (o := useAt (readCon s) q) (by simp [boundUses])
        simp only [useAt_con, useAt_v] at this
        simpa [Bound.map, XArg.map, Xl.Bound.placeable] using conOk_readCon this
      | _ => rfl
    | output s x =>
      by_cases hn : z = true ∧ (Bound.output s x).narrowOutput = true
      · obtain ⟨j, hj⟩ : ∃ j, earlyDefAt .reg x ∈ boundDefs z j [Bound.output s x] := ⟨0, by
          simp [boundDefs, hn.1, hn.2]⟩
        have hm := mem_boundDefs z (b := Bound.output s x) (fun i j => rfl)
          (by simpa [boundDefs] using hj) 0 hb
        have := con_of_def hops hm
        simp only [earlyDefAt_con, earlyDefAt_v] at this
        simp [Bound.map, Xl.Bound.placeable, conOk_reg this]
      · have hm := mem_boundDefs z (b := Bound.output s x) (o := defAt (writeCon s) x) (fun i j => rfl)
          (by simp [boundDefs, hn]) 0 hb
        have := con_of_def hops hm
        simp only [defAt_con, defAt_v] at this
        simpa [Bound.map, Xl.Bound.placeable] using conOk_writeCon this
    | tied s a x =>
      have hu := con_of_use hops hb (o := useAt (writeCon s) a) (by simp [boundUses])
      simp only [useAt_con, useAt_v] at hu
      have ht := tie_loc hops hb
      simp only [Bound.map, Xl.Bound.placeable, ht, beq_self_eq_true, Bool.true_and]
      have := conOk_writeCon hu
      rw [ht] at this
      exact this
    | memory s m => rfl
    | fixedUse i a =>
      have := con_of_use hops hb (o := useAt (.fixed i.reg) a) (by simp [boundUses])
      simp only [useAt_con, useAt_v] at this
      simp [Bound.map, Xl.Bound.placeable, conOk_fixed this]
    | fixedDef i x =>
      have hm := mem_boundDefs z (b := Bound.fixedDef i x) (o := defAt (.fixed i.reg) x) (fun i j => rfl)
        (by simp [boundDefs]) 0 hb
      have := con_of_def hops hm
      simp only [defAt_con, defAt_v] at this
      simp [Bound.map, Xl.Bound.placeable, conOk_fixed this]
    | fixedTied i a x =>
      have hu := con_of_use hops hb (o := useAt (.fixed i.reg) a) (by simp [boundUses])
      simp only [useAt_con, useAt_v] at hu
      have hm := mem_boundDefs z (b := Bound.fixedTied i a x) (o := defAt (.fixed i.reg) x) (fun i j => rfl)
        (by simp [boundDefs]) 0 hb
      have := con_of_def hops hm
      simp only [defAt_con, defAt_v] at this
      simp [Bound.map, Xl.Bound.placeable, conOk_fixed hu, conOk_fixed this]
  · -- address registers
    intro b hb u hu
    have hreg : ∀ (m : Amode (VReg × Loc)), u ∈ m.regs → (∀ q ∈ m.regs, useAt .reg q ∈ boundUses [b]) →
        u.2.isCell = false := fun m hm hall => by
      have := con_of_use hops hb (hall u hm)
      simp only [useAt_con, useAt_v] at this
      exact conOk_reg this
    cases b with
    | input s a =>
      cases a with
      | m m => exact hreg m hu fun q hq => by simp [boundUses]; exact ⟨q.1, q.2, hq, rfl⟩
      | _ => simp [Bound.addrRegs] at hu
    | memory s m => exact hreg m hu fun q hq => by simp [boundUses]; exact ⟨q.1, q.2, hq, rfl⟩
    | _ => simp [Bound.addrRegs] at hu
  · intro u hu r e
    exact regOk _ (useLoc u hu) r e
  · intro d hd
    have hl := defLoc d hd
    cases h : d.2 with
    | reg r => simp only [WriteOk]; exact regOk _ hl r h
    | slot i => trivial
    | inArg i =>
      rw [h] at hl
      simp only [locCode] at hl
      simp only [WriteOk, hin]
      split at hl <;> simp_all
    | outArg i => rw [h] at hl; simp [locCode] at hl
  · -- distinct definition locations
    have := hops.defLocs
    rw [defsOf_pairs] at this
    unfold pairsOf at this
    rw [List.map_map, ← boundDefs_v z 0, List.map_map] at *
    exact this
  · have := hops.defRegs
    rw [defsOf_pairs] at this
    unfold pairsOf at this
    rw [List.map_map, ← boundDefs_v z 0, List.map_map] at *
    exact this
  · -- early definitions avoid the uses
    intro b hb hn d hd u hu e
    obtain ⟨hz, -⟩ : z = true ∧ True := by
      obtain ⟨q, hq, hbq⟩ := List.mem_flatMap.1 hb
      exact ⟨(hnarrow q hq b hbq hn).1, trivial⟩
    cases b with
    | output s x =>
      simp only [Bound.defs, List.mem_singleton] at hd
      subst hd
      have hm := mem_boundDefs z (b := Bound.output s d) (o := earlyDefAt .reg d) (fun i j => rfl)
        (by simp [boundDefs, hz, hn]) 0 hb
      have hp : (opMap Prod.fst (earlyDefAt .reg d), d.2) ∈ defsOf (pairsOf (boundOperands
          (parts.flatMap Prod.snd) z)) := by
        rw [defsOf_pairs]; exact mem_pairsOf hm
      obtain ⟨o, -, rfl, hup⟩ := use_pair (z := z) hu
      exact hops.early _ hp rfl _ hup e
    | _ => simp [Bound.narrowOutput] at hn
  · -- cells
    refine cells_fit (L := (pairsOf (boundOperands (parts.flatMap Prod.snd) z)).map (·.2)) ?_ ?_
      (hops.cells rfl)
    · intro l
      rw [pairs_snd, List.mem_append]
      constructor
      · rintro (h | h)
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
          exact use_mem_xlLocs hu
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
          exact def_mem_xlLocs hd
      · intro h
        rcases mem_xlLocs h with ⟨u, hu, rfl⟩ | ⟨d, hd, rfl⟩
        · exact .inl (List.mem_map_of_mem hu)
        · exact .inr (List.mem_map_of_mem hd)
    · intro r hr
      obtain ⟨p, hp, e⟩ := List.mem_map.1 hr
      exact regOk _ (locOf p hp) r e


/-! ## The validator's checks of a chain -/

/-- A pair with its operand held to a register (`regOnly`). -/
def regPair (p : Operand VReg × Loc) : Operand VReg × Loc := (regOnly p.1, p.2)

theorem conOk_regOnly {o : Operand VReg} {l : Loc} (h : conOk (regOnly o).con l = true) :
    conOk o.con l = true := by
  rcases o with ⟨v, k, pos, con⟩
  cases con <;> first | rfl | exact h

theorem tieOk_regPair (ps : Pairs) (p : Operand VReg × Loc) :
    tieOk (ps.map regPair) (regPair p) = tieOk ps p := by
  rcases p with ⟨⟨v, k, pos, con⟩, l⟩
  cases con with
  | reuse i =>
    simp only [tieOk, regPair, regOnly, List.getElem?_map]
    cases ps[i]? with
    | none => rfl
    | some q =>
      rcases q with ⟨⟨v', k', pos', con'⟩, l'⟩
      cases con' <;> rfl
  | _ => rfl

theorem filter_regPair (q : Operand VReg × Loc → Bool) (hq : ∀ p, q (regPair p) = q p) :
    ∀ (ps : Pairs), (ps.map regPair).filter q = (ps.filter q).map regPair
  | [] => rfl
  | p :: ps => by
      simp only [List.map_cons, List.filter_cons, hq]
      by_cases h : q p = true <;> simp [h, filter_regPair q hq ps]

theorem usesOf_regPair (ps : Pairs) : usesOf (ps.map regPair) = (usesOf ps).map regPair := by
  unfold usesOf
  exact filter_regPair _ (fun p => by rcases p with ⟨⟨v, k, pos, con⟩, l⟩; cases con <;> rfl) ps

theorem defsOf_regPair (ps : Pairs) : defsOf (ps.map regPair) = (defsOf ps).map regPair := by
  unfold defsOf
  exact filter_regPair _ (fun p => by rcases p with ⟨⟨v, k, pos, con⟩, l⟩; cases con <;> rfl) ps

/-- Holding operands to registers only strengthens the operand checks. -/
theorem OperandFacts.of_regOnly {c : Ctx} {ps : Pairs} {row : Bool}
    (h : OperandFacts c (ps.map regPair) row) : OperandFacts c ps row := by
  have hm : ∀ p ∈ ps, regPair p ∈ ps.map regPair := fun p hp => List.mem_map_of_mem hp
  refine ⟨fun p hp => h.loc (regPair p) (hm p hp), fun p hp => conOk_regOnly (h.con (regPair p) (hm p hp)),
    fun p hp => by rw [← tieOk_regPair]; exact h.tie (regPair p) (hm p hp), ?_, ?_, ?_, ?_⟩
  · have := h.defLocs
    rw [defsOf_regPair, List.map_map] at this
    simpa [Function.comp_def, regPair] using this
  · have := h.defRegs
    rw [defsOf_regPair, List.map_map] at this
    simpa [Function.comp_def, regPair] using this
  · intro p hp hpe u hu
    have := h.early (regPair p) (by rw [defsOf_regPair]; exact List.mem_map_of_mem hp)
      (by simpa [regPair] using hpe) (regPair u) (by rw [usesOf_regPair]; exact List.mem_map_of_mem hu)
    simpa [regPair] using this
  · intro hr
    have := h.cells hr
    simpa [List.map_map, Function.comp_def, regPair] using this

theorem usesHold_regPair {a : AState} {ps : Pairs} (h : usesHold a (ps.map regPair) = true) :
    usesHold a ps = true := by
  unfold usesHold at h ⊢
  rw [usesOf_regPair] at h
  rw [List.all_eq_true] at h ⊢
  intro p hp
  have := h (regPair p) (List.mem_map_of_mem hp)
  rcases p with ⟨⟨v, k, pos, con⟩, l⟩
  cases con <;> exact this

theorem defsOfPairs_regPair (ps : Pairs) : defsOfPairs (ps.map regPair) = defsOfPairs ps := by
  unfold defsOfPairs
  rw [defsOf_regPair, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  rcases p with ⟨⟨v, k, pos, con⟩, l⟩
  cases con <;> rfl

/-- `rows_sound` for rows whose earlier parts may define, under the sequencing
fact, with operands held to registers. -/
theorem rows_sound_seq {c : Ctx} {a a' : AState} {parts : List (X86.Op × List (Bound (VReg × Loc)))}
    {z : Bool}
    (hv : stepOperands c a (((boundOperands (parts.flatMap Prod.snd) z).map regOnly).map (opMap Prod.fst))
      ((boundOperands (parts.flatMap Prod.snd) z).map (·.v.2)) true = .ok a')
    (hshape : ∀ q ∈ parts, ∃ defs args, bindRow q.1 defs args = some q.2)
    (hstack : ∀ q ∈ parts, (X86.desc q.1).stack = .none)
    (hvec : ∀ q ∈ parts, (X86.desc q.1).vecSem = none)
    (hwide : ∀ q ∈ parts, ∀ i ∈ (X86.desc q.1).implicit, i.role.reads = true ∨ Wide i.width)
    (hnarrow : ∀ q ∈ parts, ∀ b ∈ q.2, b.narrowOutput = true → z = true ∧ parts.getLast? = some q)
    (hseq : parts.Pairwise fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses, u.2 ≠ d.2)
    {ρ ρ' : Env} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    {flags : X86.ByteEval.Flags}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16) (hin : fr.inArgs.size = c.stackParams)
    (hxv : execBound (parts.map fun q => (q.1, q.2.map (Bound.map Prod.fst))) ρ mem ctx =
      some (ρ', mem', flags)) :
    ∃ regs' fr', Xl.execBound (parts.map fun q => (q.1, q.2.map (Bound.map Prod.snd))) regs fr mem ctx z =
        some (regs', fr', mem', flags) ∧ regs'.size = 16 ∧ Xl.Frame.SameCtl fr fr' ∧
      a'.Agree ρ' (Xl.read regs' fr') := by
  have hls : (boundOperands (parts.flatMap Prod.snd) z).map (·.v.2) =
      ((boundOperands (parts.flatMap Prod.snd) z).map regOnly).map (·.v.2) := by
    simp [List.map_map, Function.comp_def]
  rw [hls] at hv
  obtain ⟨-, hcode, hholds, rfl⟩ := stepOperands_ok hv
  have hpr : pairsOf ((boundOperands (parts.flatMap Prod.snd) z).map regOnly) =
      (pairsOf (boundOperands (parts.flatMap Prod.snd) z)).map regPair := by
    simp [pairsOf, regPair, List.map_map, Function.comp_def]
  rw [zip_pairs, hpr] at hcode hholds ⊢
  rw [defsOfPairs_regPair]
  have hops := OperandFacts.of_regOnly (operandCode_none hcode)
  have hholds' := usesHold_regPair hholds
  have hf := rowFactsSeq_of_checks hin hshape hstack hvec hwide hnarrow hseq hops
  have hagree' : ∀ u ∈ (parts.flatMap Prod.snd).flatMap Bound.uses,
      ∃ w, ρ[u.1]? = some w ∧ Xl.read regs fr u.2 = some w := by
    intro u hu
    obtain ⟨o, -, rfl, hp⟩ := use_pair (z := z) hu
    have := List.all_eq_true.1 hholds' _ hp
    exact hagree.holds (by simpa using this)
  obtain ⟨regs', fr', hxl, hs, hctl, hdefs, hρ, hℓ⟩ := execBound_sim_seq hf hsize hagree' hxv
  refine ⟨regs', fr', hxl, hs, hctl, ?_⟩
  rw [defsOfPairs_pairs]
  exact hagree.define (fun v l h => hdefs (v, l) h) hρ (fun l hl _ => hℓ l hl)

/-! ## A chain -/

theorem Inst.map_eq_chain {pi : Inst (VReg × Loc)} {parts : List (X86.Op × List VReg × List (XArg VReg))}
    (h : pi.map Prod.fst = .chain parts) :
    ∃ pparts, pi = .chain pparts ∧ pparts.map (partMap Prod.fst) = parts := by
  cases pi <;> simp [Inst.map] at h
  exact ⟨_, rfl, h⟩

/-- The row-shape check of a chain: every row stack-free with wide implicit
writes, and no narrow destination before the last row. -/
theorem chainShape_facts :
    ∀ {parts : List (X86.Op × List VReg × List (XArg VReg))} {bss : List (X86.Op × List (Bound VReg))},
      chainShapeOk parts = true → bindParts parts = some bss →
        (∀ q ∈ bss, (X86.desc q.1).stack = .none ∧ (X86.desc q.1).vecSem = none ∧
          ∀ i ∈ (X86.desc q.1).implicit, i.role.reads = true ∨ Wide i.width) ∧
        (∀ q ∈ bss.dropLast, ∀ b ∈ q.2, b.narrowOutput = false)
  | [], bss, _, h => by
      simp at h
      subst h
      simp
  | part :: rest, bss, hs, h => by
      simp only [chainShapeOk, Bool.and_eq_true] at hs
      rw [bindParts_cons] at h
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨bs, hbs, bss', hbss', rfl⟩ := h
      obtain ⟨hstk, hvec, hw, hn⟩ := rowShape_facts hs.1
      have ih := chainShape_facts hs.2 hbss'
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hstk, hvec, hw⟩
        · exact ih.1 q hq
      · cases rest with
        | nil =>
          rw [bindParts_nil, Option.some.injEq] at hbss'
          subst hbss'
          simp at hq
        | cons p rest' =>
          cases bss' with
          | nil => simp at hq
          | cons y ys =>
            rw [List.dropLast_cons_cons] at hq
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hn bs hbs rfl
            · exact ih.2 q hq

/-- The sequencing check: no row's definition location is a later row's use
location. -/
theorem seqLocsOk_pairwise :
    ∀ {bss : List (List (Bound Loc))}, seqLocsOk bss = true →
      bss.Pairwise fun p q => ∀ d ∈ p.flatMap Bound.defs, ∀ u ∈ q.flatMap Bound.uses, u ≠ d
  | [], _ => List.Pairwise.nil
  | bs :: rest, h => by
      simp only [seqLocsOk, Bool.and_eq_true, List.all_eq_true] at h
      refine List.pairwise_cons.2 ⟨fun q hq d hd u hu e => ?_, seqLocsOk_pairwise h.2⟩
      have := h.1 q hq d hd
      rw [← e, List.contains_iff_mem.2 hu] at this
      simp at this

/-- The validator's transfer for a chain is sound: Xl runs the substituted
chain with the same memory, and the new abstract state agrees. -/
theorem chain_sound {c : Ctx} {a a' : AState} {parts : List (X86.Op × List VReg × List (XArg VReg))}
    {ls : List Loc} {x : Inst Loc}
    (hv : stepInst c a (.chain parts) ls = .ok a')
    (hsub : (Inst.chain parts).substitute ls = some x)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16) (hin : fr.inArgs.size = c.stackParams)
    (hxv : (Inst.chain parts).execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    ∃ regs' fr', Xl.execInst regs fr xmms mem ctx x = some (regs', fr', xmms', mem') ∧ regs'.size = 16 ∧
      Xl.Frame.SameCtl fr fr' ∧ a'.Agree ρ' (Xl.read regs' fr') := by
  simp only [stepInst] at hv
  have hshp : chainShapeOk parts = true := by
    cases h : chainShapeOk parts
    · simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
    · rfl
  simp only [hshp, ↓reduceIte] at hv
  have hsq : chainSeqOk (.chain parts) ls = true := by
    cases h : chainSeqOk (.chain parts) ls
    · simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
    · rfl
  simp only [hsq, ↓reduceIte] at hv
  simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff] at hxv
  obtain ⟨bss, hbss, ⟨ρ₁, mem₁, fl⟩, hrun, he⟩ := hxv
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨pi, hfst, hsnd, hcons⟩ := Inst.pair_of_substitute hsub
  obtain ⟨pparts, rfl, rfl⟩ := Inst.map_eq_chain hfst
  subst hsnd
  have hbss' := hbss
  rw [bindParts_map] at hbss'
  obtain ⟨pbss, hpbss, rfl⟩ : ∃ pbss, bindParts pparts = some pbss ∧
      bss = pbss.map fun q => (q.1, q.2.map (Bound.map Prod.fst)) := by
    cases h : bindParts pparts with
    | none => rw [h] at hbss'; simp at hbss'
    | some pbss =>
      rw [h, Option.map_some, Option.some.injEq] at hbss'
      exact ⟨pbss, rfl, hbss'.symm⟩
  have hregs := bindParts_regs hpbss
  have hls : ls = (boundOperands (pbss.flatMap Prod.snd) true).map (·.v.2) := by
    have := locs_of_pair hsub hcons
    rw [← this]
    have e₁ : (boundUses (pbss.flatMap Prod.snd)).map (fun x => x.v.2) =
        ((pbss.flatMap Prod.snd).flatMap Bound.uses).map Prod.snd := by
      rw [← boundUses_v, List.map_map]; rfl
    have e₂ : (boundDefs true 0 (pbss.flatMap Prod.snd)).map (fun x => x.v.2) =
        ((pbss.flatMap Prod.snd).flatMap Bound.defs).map Prod.snd := by
      rw [← boundDefs_v true 0, List.map_map]; rfl
    simp only [Inst.consumed, boundOperands, List.map_append]
    rw [e₁, e₂, hregs.1, hregs.2]
  have hops : (Inst.chain (pparts.map (partMap Prod.fst))).operands =
      ((boundOperands (pbss.flatMap Prod.snd) true).map regOnly).map (opMap Prod.fst) := by
    have := Inst.operands_map Prod.fst (Inst.chain pparts)
    simp only [Inst.map] at this
    rw [this]
    simp [Inst.operands, hpbss]
  rw [hops, hls] at hv
  -- the row shapes, on the Xv rows and so on the paired ones
  have hfacts := chainShape_facts hshp hbss
  have hmemP : ∀ q ∈ pbss, (q.1, q.2.map (Bound.map Prod.fst)) ∈
      pbss.map fun q => (q.1, q.2.map (Bound.map Prod.fst)) := fun q hq => List.mem_map_of_mem hq
  have hnl : ∀ q ∈ pbss.dropLast, ∀ b ∈ q.2, b.narrowOutput = false := by
    intro q hq b hb
    have hq' : (q.1, q.2.map (Bound.map Prod.fst)) ∈ (pbss.map fun q => (q.1, q.2.map (Bound.map Prod.fst))).dropLast := by
      rw [← List.map_dropLast]; exact List.mem_map_of_mem hq
    have := hfacts.2 _ hq' (b.map Prod.fst) (List.mem_map_of_mem hb)
    simpa using this
  -- the sequencing check, on the paired parts
  have hsq' : seqLocsOk ((pbss.map fun q => (q.1, q.2.map (Bound.map Prod.snd))).map Prod.snd) = true := by
    simpa [chainSeqOk, hsub, Inst.map, bindParts_map, hpbss] using hsq
  have hseqP : pbss.Pairwise fun p q => ∀ d ∈ p.2.flatMap Bound.defs, ∀ u ∈ q.2.flatMap Bound.uses,
      u.2 ≠ d.2 := by
    have h := seqLocsOk_pairwise hsq'
    rw [List.map_map, List.pairwise_map] at h
    refine h.imp fun {p q} h d hd u hu => ?_
    simp only [Function.comp_apply, defs_map_flat, uses_map_flat] at h
    exact h d.2 (List.mem_map_of_mem hd) u.2 (List.mem_map_of_mem hu)
  obtain ⟨regs', fr', hxl, hs, hctl, hag⟩ := rows_sound_seq (parts := pbss) (z := true)
    (by simpa using hv) (bindParts_shape hpbss)
    (fun q hq => (hfacts.1 _ (hmemP q hq)).1)
    (fun q hq => (hfacts.1 _ (hmemP q hq)).2.1)
    (fun q hq => (hfacts.1 _ (hmemP q hq)).2.2)
    (fun q hq b hb hn => ⟨rfl, mem_getLast_of_not_dropLast hq fun hd => by rw [hnl q hd b hb] at hn; cases hn⟩)
    hseqP hagree hsize hin hrun
  refine ⟨regs', fr', ?_, hs, hctl, hag⟩
  simp only [Inst.map, Xl.execInst, Option.bind_eq_bind, bindParts_map, hpbss, Option.map_some, Option.bind_some]
  rw [hxl]
  rfl

end IxCC.Xv.Validate
