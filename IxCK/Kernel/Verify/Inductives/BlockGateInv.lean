module

public import IxCK.Kernel.Inductives.BlockGateLean
public import IxCK.Kernel.Verify.ExceptBind

public section

/-!
# The installer's entry, inverted at its admission checks

An accepted run of `checkBlockGated gate` at the executed monad (`CheckM md`)
is the distinct-names check, the four call points of `gate` each returning,
the pass (`checkBlockPass`, inverted in `BlockInv.lean`) and the tail
(`checkBlockTail`, same file) — `checkBlockGated_inv`.

The executed entry `checkBlock recs?` fixes the gate to `leanGate recs?`, so an
accepted `checkBlock` run is one at which every admission check of
`IxCK/Kernel/Inductives/BlockGateLean.lean` returned `ok`
(`checkBlock_inv`):
- G2 (`uniformOccs`) and the syntactic parameter reading (`paramsSyntactic`)
  on the declared constructors (`gateDeclared_inv`);
- the installer's `is_rec` is Lean's (`gateRawRec_inv`);
- G3 (`auxClasses`), G7 (`oneRecPerClass`), G5 (`elimLevel`), G1
  (`recordPins`, with the stored records present and tied to the
  declaration), G4 (the auxiliary rewrite, and the inductive hypotheses
  Lean's recursive fields name equal to the ones the recursors' minors carry)
  and the member-freeness scan (`memberFree`) (`gatePass_inv`);
- G6 (`recursorsEq`, the stream's recursors annotated at the installed
  block's environment) and, at every member, the installed former's eta,
  unit-likeness and K flags each implying Lean's (`gateInstalled_inv`).
-/

namespace Ix.Kernel

open Ix.Kernel.Inductives.Gate

variable {md : Mode}

/-! ## The verdict adapters -/

theorem gateVerdict_ok {c : String} {v : Verdict} {u : Unit}
    (h : (gateVerdict c v : CheckM md Unit) = .ok u) : v = .ok := by
  cases v with
  | ok => rfl
  | reject _ => exact nomatch h
  | decline _ => exact nomatch h

theorem gateExcept_ok {α : Type} {c : String} {r : Except Verdict α} {a : α}
    (h : (gateExcept c r : CheckM md α) = .ok a) : r = .ok a := by
  cases r with
  | ok a' => cases h; rfl
  | error v =>
    cases v with
    | ok => exact nomatch h
    | reject _ => exact nomatch h
    | decline _ => exact nomatch h

/-- An accepted `mapM` in `Except`: one output per input, positionally, each
the function's accepted value. -/
theorem exceptMapM_ok {ε α β : Type} {f : α → Except ε β} :
    ∀ {l : List α} {out : List β}, l.mapM f = .ok out →
      out.length = l.length ∧ ∀ (i : Nat) (a : α), l[i]? = some a →
        ∃ b, out[i]? = some b ∧ f a = .ok b
  | [], out, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i a hi => nomatch hi⟩
  | a :: l, out, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := exceptBind_ok h
    obtain ⟨bs, hbs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hlen, hall⟩ := exceptMapM_ok hbs
    refine ⟨by simp [hlen], fun i a' hi => ?_⟩
    cases i with
    | zero =>
      obtain rfl : a = a' := by simpa using hi
      exact ⟨b, rfl, hb⟩
    | succ i => simpa using hall i a' (by simpa using hi)

theorem exceptMapM_ok_mem {ε α β : Type} {f : α → Except ε β} {l : List α} {out : List β}
    (h : l.mapM f = .ok out) : ∀ a ∈ l, ∃ b, f a = .ok b := by
  intro a ha
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  obtain ⟨b, -, hb⟩ := (exceptMapM_ok h).2 i a hi
  exact ⟨b, hb⟩

/-- An accepted `forM` in `Except`: the function accepted every element. -/
theorem exceptForM_ok {ε α : Type} {f : α → Except ε Unit} :
    ∀ {l : List α} {u : Unit}, l.forM f = .ok u → ∀ a ∈ l, f a = .ok ()
  | [], _, _ => fun a ha => nomatch ha
  | a :: l, u, h => by
    unfold List.forM at h
    obtain ⟨⟨⟩, ha, h⟩ := exceptBind_ok h
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | hm
    · exact ha
    · exact exceptForM_ok h a' hm

/-! ## The call points -/

/-- **`BlockGate.declared` of `leanGate`, inverted**: G2 and the syntactic
parameter reading returned `ok` on the declared constructors. -/
theorem gateDeclared_inv {p₀ : BlockParts md} {u : Unit}
    (h : (gateDeclared p₀ : CheckM md Unit) = .ok u) :
    uniformOccs p₀.memberNames p₀.lps.length p₀.nP (p₀.allCtors.map (·.1.type)) = .ok ∧
    ∃ ms0, p₀.members.head? = some ms0 ∧
      paramsSyntactic p₀.nP ms0.cvT.type (p₀.allCtors.map (·.1.type)) = .ok := by
  unfold gateDeclared at h
  obtain ⟨_, hG2, h⟩ := exceptBind_ok h
  refine ⟨gateVerdict_ok hG2, ?_⟩
  cases hms : p₀.members.head? with
  | none => rw [hms] at h; exact nomatch h
  | some ms0 =>
    rw [hms] at h
    exact ⟨ms0, rfl, gateVerdict_ok h⟩

/-- **`BlockGate.rawRec` of `leanGate`, inverted**: the installer's `is_rec`
verdict is Lean's raw `is_rec` on the declared constructors. -/
theorem gateRawRec_inv {p₀ : BlockParts md} {isRec : Bool} {u : Unit}
    (h : (gateRawRec p₀ isRec : CheckM md Unit) = .ok u) :
    isRec = rawIsRec p₀.memberNames (p₀.allCtors.map (·.1.type)) := by
  unfold gateRawRec at h
  by_cases hc : (isRec == rawIsRec p₀.memberNames (p₀.allCtors.map (·.1.type))) = true
  · exact eq_of_beq hc
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h

/-- **`BlockGate.pass` of `leanGate`, inverted**: G3, G7, G5, G1 (the stored
records present and tied to the declaration), G4 and the member-freeness scan
each returned `ok`, at the values the pass hands the gate. -/
theorem gatePass_inv {recs? : Option (BlockRecords md)} {ops : CheckerOps md (CheckM md)}
    {block : List (ConstantInfo md)} {q : BlockPass md (Env md)} {u : Unit}
    (h : gatePass recs? ops block q = .ok u) :
    ∃ (ms0 : MemberShape md) (cvTs : List (ConstantVal md))
      (cs : List (ConstantVal md × Nat × Nat))
      (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) (rc0 : RecShape md)
      (aux : List (AuxType md)),
      q.p.members.head? = some ms0 ∧ blockSplit block = some (cvTs, cs, rs) ∧
      q.p.recs.head? = some rc0 ∧
      -- G3
      auxClasses q.p.memberNames q.p.nP (q.p.allCtors.map (·.1.type))
        (gateContainerView q.env₁.find? q.p.memberNames) q.rd.classes.length rc0.cvR.type
        = .ok aux ∧
      -- G7
      oneRecPerClass q.p.memberNames q.p.nP
        (q.p.nP + (q.p.memberNames.length + aux.length)
          + (q.p.numCtors + (aux.map (·.ctorBodies.length)).sum))
        aux (gateContainerView q.env₁.find? q.p.memberNames) (q.p.recs.map (·.cvR.type))
        = .ok ∧
      -- G5
      elimLevel q.p.large q.p.resSort (q.p.memberNames.length + aux.length) ms0.ctors.length
        q.p.nP ((ms0.ctors.head?.map (·.1.type)).getD (.sort .zero))
        ((q.sortsss.head?.bind (·.head?)).getD []) = .ok ∧
      ∃ (ps : List (Expr md)) (tb : Expr md) (auxIdx : List Nat) (recs : BlockRecords md),
        openPisAtFvars q.p.nP ms0.cvT.type 0 = some (ps, tb) ∧
        aux.mapM (fun a => gateWhnfPis ops q.env₁ gateFuel q.p.nP
          (a.type.instantiateList ps.reverse)) = .ok auxIdx ∧
        -- G1
        recs? = some recs ∧ gateRecordsTied recs q.p.members cs rs = true ∧
        recordPins
          { nP := q.p.nP, nLvls := q.p.lps.length, memberIdx := q.p.members.map (·.nIdx),
            auxIdx, auxCtorFields := aux.map (·.ctorFields), large := q.p.large,
            k := kTarget q.p.resSort (q.p.memberNames.length + aux.length) ms0.ctors.length
              q.p.nP ((ms0.ctors.head?.map (·.1.type)).getD (.sort .zero)) }
          recs.inds recs.ctors recs.recs = .ok ∧
        -- G4
        ((List.range aux.length).map (gateAuxKey ms0.cvT.name)).all
          (fun key => (q.env₁.find? key).isNone) = true ∧
        (∃ (memberRw : List (List (Expr md))) (auxRw : List (List (Expr md)))
            (ihss : List (List (List (Nat × Nat)))),
          q.p.members.mapM (fun ms => ms.ctors.mapM fun c =>
              (gateExcept "G4" (auxRewrite q.p.memberNames
                (gateContainerView q.env₁.find? q.p.memberNames) q.p.lps.length q.p.nP aux
                ((List.range aux.length).map (gateAuxKey ms0.cvT.name)) c.1.type)
                : CheckM md (Expr md))) = .ok memberRw ∧
          (∀ ms ∈ q.p.members, ∀ c ∈ ms.ctors, ∃ t,
            auxRewrite q.p.memberNames (gateContainerView q.env₁.find? q.p.memberNames)
              q.p.lps.length q.p.nP aux
              ((List.range aux.length).map (gateAuxKey ms0.cvT.name)) c.1.type = .ok t) ∧
          aux.mapM (fun a => a.ctorBodies.mapM fun b => do
              let body ← (gateExcept "G4" (rewriteNested q.p.memberNames
                (gateContainerView q.env₁.find? q.p.memberNames) q.p.lps.length q.p.nP aux
                ((List.range aux.length).map (gateAuxKey ms0.cvT.name)) 0 b)
                : CheckM md (Expr md))
              pure (rewrapParams ms0.cvT.type body q.p.nP)) = .ok auxRw ∧
          (memberRw ++ auxRw).mapM (fun tys => tys.mapM (gateCtorIHs ops
              ⟨(aux.zip ((List.range aux.length).map (gateAuxKey ms0.cvT.name))).map
                (fun (a, key) => .axiomInfo ⟨key, q.p.lps, rewrapParams ms0.cvT.type a.type q.p.nP⟩)
                ++ q.env₁.consts⟩
              (q.p.memberNames ++ (List.range aux.length).map (gateAuxKey ms0.cvT.name))
              q.p.lps.length q.p.nP (q.p.members.map (·.nIdx) ++ auxIdx))) = .ok ihss ∧
          ihss = (List.range (q.p.memberNames.length + aux.length)).map (gateMinorIHs q.rd)) ∧
        -- member-freeness
        memberFree q.p.memberNames q.nfs.flatten = .ok := by
  unfold gatePass at h
  cases hms : q.p.members.head? with
  | none => simp only [hms] at h; exact nomatch h
  | some ms0 =>
  simp only [hms] at h
  cases hsp : blockSplit block with
  | none => simp only [hsp] at h; exact nomatch h
  | some sp =>
  obtain ⟨cvTs, cs, rs⟩ := sp
  simp only [hsp] at h
  cases hrc : q.p.recs.head? with
  | none => simp only [hrc] at h; exact nomatch h
  | some rc0 =>
  simp only [hrc] at h
  obtain ⟨aux, hG3, h⟩ := exceptBind_ok h
  obtain ⟨_, hG7, h⟩ := exceptBind_ok h
  obtain ⟨_, hG5, h⟩ := exceptBind_ok h
  cases hps : openPisAtFvars q.p.nP ms0.cvT.type 0 with
  | none => simp only [hps] at h; exact nomatch h
  | some pt =>
  obtain ⟨ps, tb⟩ := pt
  simp only [hps] at h
  obtain ⟨auxIdx, hIdx, h⟩ := exceptBind_ok h
  cases hrecs : recs? with
  | none => simp only [hrecs] at h; exact nomatch h
  | some recs =>
  simp only [hrecs] at h
  by_cases htied : gateRecordsTied recs q.p.members cs rs = true
  case neg => simp only [htied, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  simp only [htied, ↓reduceIte] at h
  obtain ⟨_, hG1, h⟩ := exceptBind_ok h
  by_cases hkeys : ((List.range aux.length).map (gateAuxKey ms0.cvT.name)).all
      (fun key => (q.env₁.find? key).isNone) = true
  case neg => simp only [hkeys, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  simp only [hkeys, ↓reduceIte] at h
  obtain ⟨memberRw, hmRw, h⟩ := exceptBind_ok h
  obtain ⟨auxRw, haRw, h⟩ := exceptBind_ok h
  obtain ⟨ihss, hihss, h⟩ := exceptBind_ok h
  by_cases hih : (ihss == (List.range (q.p.memberNames.length + aux.length)).map
      (gateMinorIHs q.rd)) = true
  case neg => simp only [hih, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
  simp only [hih, ↓reduceIte] at h
  refine ⟨ms0, cvTs, cs, rs, rc0, aux, rfl, rfl, rfl, gateExcept_ok hG3, gateVerdict_ok hG7,
    gateVerdict_ok hG5, ps, tb, auxIdx, recs, hps, hIdx, rfl, htied, gateVerdict_ok hG1, hkeys,
    ⟨memberRw, auxRw, ihss, hmRw, ?_, haRw, hihss, eq_of_beq hih⟩, gateVerdict_ok h⟩
  · intro ms hms c hc
    obtain ⟨cs', hcs'⟩ := exceptMapM_ok_mem hmRw ms hms
    obtain ⟨t, ht⟩ := exceptMapM_ok_mem hcs' c hc
    exact ⟨t, gateExcept_ok ht⟩

/-- **`BlockGate.installed` of `leanGate`, inverted**: G6 returned `ok` on the
stored recursors against the generated ones installed under their keys, and
at every member the installed former's eta, unit-likeness and K flags each
imply Lean's. -/
theorem gateInstalled_inv {ops : CheckerOps md (CheckM md)} {block : List (ConstantInfo md)}
    {q : BlockPass md (Env md)} {env' : Env md} {u : Unit}
    (h : gateInstalled ops block q env' = .ok u) :
    ∃ (cvTs : List (ConstantVal md)) (cs : List (ConstantVal md × Nat × Nat))
      (rs : List (ConstantVal md × Nat × Nat × List (RecRule md)))
      (input gen : List (RecTerms md)) (ms0 : MemberShape md),
      blockSplit block = some (cvTs, cs, rs) ∧
      -- the stream's recursors, annotated at the installed block's environment
      input.length = rs.length ∧
      (∀ (i : Nat) (r : ConstantVal md × Nat × Nat × List (RecRule md)), rs[i]? = some r →
        ∃ ty rhss, ops.annotate env' 0 r.1.type = .ok ty ∧ rhss.length = r.2.2.2.length ∧
          (∀ (j : Nat) (x : RecRule md), r.2.2.2[j]? = some x →
            ∃ a, ops.annotate env' 0 x.rhs = .ok a ∧ rhss[j]? = some (x.nfields, a)) ∧
          input[i]? = some { type := ty, rules := rhss }) ∧
      -- G6
      recursorsEq input gen = .ok ∧
      gen.length = rs.length ∧
      (∀ (i : Nat) (r : ConstantVal md × Nat × Nat × List (RecRule md)), rs[i]? = some r →
        ∃ cvG mI rP rulesG, env'.find? r.1.name = some (.recInfo cvG mI rP rulesG) ∧
          gen[i]? = some { type := cvG.type, rules := rulesG.map fun x => (x.nfields, x.rhs) }) ∧
      q.p.members.head? = some ms0 ∧
      ∀ ms ∈ q.p.members, ∃ cvI caps, env'.find? ms.cvT.name = some (.indInfo cvI caps) ∧
        (caps.eta = true → nonRecStructure
          (rawIsRec q.p.memberNames (q.p.allCtors.map (·.1.type))) ms.ctors.length ms.nIdx
            = true) ∧
        (caps.unitlike = true → unitLike
          (rawIsRec q.p.memberNames (q.p.allCtors.map (·.1.type))) ms.ctors.length ms.nIdx
            ((ms.ctors.head?.map (·.2)).getD 0) = true) ∧
        (caps.ruleK = true → kTarget q.p.resSort q.p.recs.length ms0.ctors.length q.p.nP
          ((ms0.ctors.head?.map (·.1.type)).getD (.sort .zero)) = true) := by
  unfold gateInstalled at h
  cases hsp : blockSplit block with
  | none => simp only [hsp] at h; exact nomatch h
  | some sp =>
  obtain ⟨cvTs, cs, rs⟩ := sp
  simp only [hsp] at h
  obtain ⟨input, hinput, h⟩ := exceptBind_ok h
  obtain ⟨gen, hgen, h⟩ := exceptBind_ok h
  obtain ⟨_, hG6, h⟩ := exceptBind_ok h
  cases hms : q.p.members.head? with
  | none => simp only [hms] at h; exact nomatch h
  | some ms0 =>
  simp only [hms] at h
  obtain ⟨hlenI, hallI⟩ := exceptMapM_ok hinput
  obtain ⟨hlen, hall⟩ := exceptMapM_ok hgen
  refine ⟨cvTs, cs, rs, input, gen, ms0, rfl, hlenI, ?_, gateVerdict_ok hG6, hlen, ?_, rfl, ?_⟩
  · intro i r hi
    obtain ⟨t, ht, hf⟩ := hallI i r hi
    obtain ⟨cv, a, b, rules⟩ := r
    dsimp only at hf
    obtain ⟨ty, hty, hf⟩ := exceptBind_ok hf
    obtain ⟨rhss, hrhss, hf⟩ := exceptBind_ok hf
    cases hf
    obtain ⟨hlenR, hallR⟩ := exceptMapM_ok hrhss
    refine ⟨ty, rhss, hty, hlenR, fun j x hj => ?_, ht⟩
    obtain ⟨y, hy, hx⟩ := hallR j x hj
    obtain ⟨a', ha', hx⟩ := exceptBind_ok hx
    cases hx
    exact ⟨a', ha', hy⟩
  · intro i r hi
    obtain ⟨g, hg, hf⟩ := hall i r hi
    obtain ⟨cv, a, b, c⟩ := r
    dsimp only at hf
    split at hf
    · rename_i cvG mI rP rulesG hfind
      cases hf
      exact ⟨cvG, mI, rP, rulesG, hfind, hg⟩
    · exact nomatch hf
  · intro ms hmem
    have hf := exceptForM_ok h ms hmem
    split at hf
    · rename_i cvI caps hfind
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hf
      split at hf
      · exact nomatch hf
      rename_i c1
      split at hf
      · exact nomatch hf
      rename_i c2
      split at hf
      · exact nomatch hf
      rename_i c3
      refine ⟨cvI, caps, hfind, ?_, ?_, ?_⟩
      · simpa using c1
      · simpa using c2
      · simpa using c3
    · exact nomatch hf

/-! ## The entry -/

/-- **An accepted run of the installer at any gate**: the distinct names,
every call point of the gate returning, the pass and the tail. -/
theorem checkBlockGated_inv {gate : BlockGate md (CheckM md)} {ops : CheckerOps md (CheckM md)}
    {env env' : Env md} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : checkBlockGated gate ops env block p₀ = .ok env') :
    (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup ∧
    gate.declared block p₀ = .ok () ∧
    gate.rawRec block p₀ (blockRawRec p₀) = .ok () ∧
    ∃ q, checkBlockPass ops env p₀ (blockRawRec p₀) = .ok q ∧
      gate.pass ops block q = .ok () ∧
      checkBlockTail ops block q = .ok env' ∧
      gate.installed ops block q env' = .ok () := by
  unfold checkBlockGated at h
  by_cases hnd : (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup
  case neg => simp only [hnd, ↓reduceIte] at h; exact nomatch h
  simp only [hnd] at h
  obtain ⟨⟨⟩, hdecl, h⟩ := exceptBind_ok h
  obtain ⟨⟨⟩, hraw, h⟩ := exceptBind_ok h
  obtain ⟨q, hpass, h⟩ := exceptBind_ok h
  obtain ⟨⟨⟩, hgp, h⟩ := exceptBind_ok h
  obtain ⟨env'', htail, h⟩ := exceptBind_ok h
  obtain ⟨⟨⟩, hinst, h⟩ := exceptBind_ok h
  cases h
  exact ⟨hnd.1, hnd.2, hdecl, hraw, q, hpass, hgp, htail, hinst⟩

/-- **An accepted run of the executed entry `checkBlock`**: the distinct
names, every admission check of `leanGate` returning `ok` (the four call
points, each inverted above), the pass and the tail. -/
theorem checkBlock_inv {recs? : Option (BlockRecords md)} {ops : CheckerOps md (CheckM md)}
    {env env' : Env md} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (h : checkBlock recs? ops env block p₀ = .ok env') :
    (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup ∧
    gateDeclared (m := CheckM md) p₀ = .ok () ∧
    gateRawRec (m := CheckM md) p₀ (blockRawRec p₀) = .ok () ∧
    ∃ q, checkBlockPass ops env p₀ (blockRawRec p₀) = .ok q ∧
      gatePass recs? ops block q = .ok () ∧
      checkBlockTail ops block q = .ok env' ∧
      gateInstalled ops block q env' = .ok () :=
  checkBlockGated_inv h

end Ix.Kernel
