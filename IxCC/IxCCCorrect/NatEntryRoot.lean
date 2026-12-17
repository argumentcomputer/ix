import IxCCGrounding.NatEntryRoot
import IxCCGrounding.NoTrapL
import IxCC.Ground.PipelineT
import IxCCCorrect.GroundArrayLT
import IxCCCorrect.UniqueNat
import IxCCCorrect.GroundExt
import IxCCCorrect.GroundRoot
import IxCCCorrect.GroundShapeT

/-!
# The `Nat` library entries compute their primitives (`IxCCCorrect.NatEntryRoot`)

When the production checker `groundNatEntries` (`IxCC.Ground.Pipeline`) accepts the entries a
counted-cells compile calls, each entry's source function computes its primitive on naturals
(`groundNatEntries_src_sound`): run on the literals `ns`, an answer that reads back as a natural
is the primitive's natural result, and one that reads as a `Bool` is its `Bool` result.

The proof, in any model of the admitted environment:
* the entry's run on literals and the kernel application of the entry to the literals denote one
  set (`rootSound_faithWK` at a `Nat` result, `rootCanon_faithWK` at a `Bool` result, both over
  `allPK_of_checkBigNatL`), the entry being among the instance walk's seeds;
* the entry's stored equation makes that set the primitive's result (`natEntryStored_model`);
* the recursors of `Nat` and `Bool` separate numerals (`litSet_inj_rec`) and the two `Bool`
  constructors (`bool_true_ne_false_iota`).

The checker decides those recursors by `natRecPB` and `boolRecPB`, copies of `natRecB` and
`boolRecB` equal to them (`natRecPB_eq`, `boolRecPB_eq`). It is partial correctness: the
statement is about an answer the entry returns.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Grounding
open IxCC.Src (Value CId Program Levels)

universe u

theorem lamDomsP_eq (n : Nat) (e : KExpr) : lamDomsP n e = lamDoms n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => cases e <;> simp [lamDomsP, lamDoms, ih]

theorem natRecPB_eq (env : KEnv) : natRecPB env = natRecB env := by
  unfold natRecPB natRecB
  simp only [lamDomsP_eq]
  rfl

theorem boolRecPB_eq (env : KEnv) : boolRecPB env = boolRecB env := by
  unfold boolRecPB boolRecB
  simp only [lamDomsP_eq]
  rfl

/-! ## The checker's parts -/

/-- With no `.limb` entry in the closure, the limb check holds at any keys. -/
theorem limbB_of_noLimbPB {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {Sl : List CId} (limbAux : LimbAuxKeys) (h : noLimbPB p Sl = true) :
    limbB p env κ lpsOf Sl limbAux = true := by
  unfold limbB
  simp only [Bool.not_eq_true', List.any_eq_false, ite_eq_left_iff]
  intro hc
  exfalso
  apply hc
  intro c hm
  have h1 := List.all_eq_true.mp h c hm
  revert h1
  cases p.table.resolveOf c with
  | none => simp
  | some r => cases r <;> simp

/-- The entries' `BigNat` check is the grounding library's, at any limb keys. -/
theorem groundCheckBigNatL_of_natEntry {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : Src.Relevance.Ann} {Sl : List CId} {aux : ArrayAuxKeys}
    (limbAux : LimbAuxKeys)
    (h : groundCheckBigNatCoreL p env κ lpsOf ann Sl (natEntryArrLimbB aux) = true) :
    groundCheckBigNatL p env κ lpsOf ann Sl aux limbAux = true := by
  unfold groundCheckBigNatCoreL at h
  simp only [natEntryArrLimbB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hparts, hlt⟩, harr, hnl⟩, hpu⟩ := h
  unfold groundCheckBigNatL checkPartsBigNatL
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false]
  refine ⟨?_, hpu⟩
  rintro x (hx | rfl | rfl | rfl)
  · exact hparts x hx
  · exact harr
  · exact limbB_of_noLimbPB limbAux hnl
  · exact hlt

/-- The entry core check implies the array-only production check `groundCheckArrL`. -/
theorem groundCheckArrL_of_natEntry {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : Src.Relevance.Ann} {Sl : List CId} {aux : ArrayAuxKeys}
    (h : groundCheckBigNatCoreL p env κ lpsOf ann Sl (natEntryArrLimbB aux) = true) :
    groundCheckArrL p env κ lpsOf ann Sl aux = true := by
  unfold groundCheckBigNatCoreL at h
  simp only [natEntryArrLimbB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hparts, hlt⟩, harr, hnl⟩, hpu⟩ := h
  unfold groundCheckArrL checkPartsArrL
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false]
  refine ⟨?_, hpu⟩
  rintro x (hx | rfl | rfl | rfl)
  · exact hparts x hx
  · exact harr
  · exact hnl
  · exact hlt

/-- An accepting `groundNatEntries` has no entry, or passed `groundOkNatEntriesB`. -/
theorem groundNatEntries_ok {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {E : List (Lam.Prim × CId × CId)}
    (h : groundNatEntries k src ann E = .ok ()) :
    E = [] ∨ ∃ (lpsOf : CId → List Nat) (Sl : List CId) (Inst : List (CId × Levels))
      (aux : ArrayAuxKeys),
      groundOkNatEntriesB src ann E (keyMap k.rd) lpsOf Sl k.acc.env Inst aux = true := by
  cases E with
  | nil => exact .inl rfl
  | cons x xs =>
    refine .inr ?_
    simp only [groundNatEntries] at h
    by_cases hb : budgetB src k.acc.env (keyMap k.rd) (natEntryClosure src (x :: xs)) = true
    · simp only [hb, ↓reduceIte] at h
      by_cases hg : groundOkNatEntriesB src ann (x :: xs) (keyMap k.rd)
          (lpsMap k.acc.env (keyMap k.rd)) (natEntryClosure src (x :: xs)) k.acc.env
          (instWithArraysP src ((instWalk src ((x :: xs).map (·.2.1)) instFuel).getD []))
          ((arrayAuxOfEnv? k.acc.env
            (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption)).getD
            arrayAuxDummy) = true
      · exact ⟨_, _, _, _, hg⟩
      · simp only [hg] at h
        exact absurd h (fun h' => by cases h')
    · simp only [hb] at h
      exact absurd h (fun h' => by cases h')

/-- One entry's part of the check, unfolded. -/
theorem natEntryOk_sound {src : Program} {ann : Src.Relevance.Ann} {κ : CId → KKey}
    {Sl : List CId} {env : KEnv} {op : Lam.Prim} {e thm : CId}
    (h : natEntryOkB src ann κ Sl env (op, e, thm) = true) :
    natEntryStoredB env op (κ e) (κ thm) = true ∧
      ((Src.Table.natEntryBool op = false ∧
          rootCheck src env κ Sl ann e (List.replicate op.arity .nat) .nat = true) ∨
        (∃ D, Src.Table.natEntryBool op = true ∧
          rootCheck src env κ Sl ann e (List.replicate op.arity .nat) (.enum D) = true ∧
          boolPinOkB src κ D boolTrueName src.known.boolTrue = true ∧
          boolPinOkB src κ D boolFalseName src.known.boolFalse = true)) := by
  simp only [natEntryOkB, Bool.and_eq_true] at h
  obtain ⟨hs, h⟩ := h
  refine ⟨hs, ?_⟩
  unfold natEntryResTy at h
  cases hb : Src.Table.natEntryBool op
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    exact .inl ⟨rfl, h⟩
  · cases hD : src.known.bool with
    | none => simp [hb, hD] at h
    | some D =>
      simp only [hb, hD, ↓reduceIte, Option.map_some, Bool.and_eq_true] at h
      exact .inr ⟨D, rfl, h.1.1, h.1.2, h.2⟩

/-- A pinned `Bool` constructor the check accepted: keyed `k`, declared a constructor of `D`
without parameters or fields. -/
theorem boolPinOk_some {p : Program} {κ : CId → KKey} {D : CId} {k : KKey} {c : CId}
    (h : boolPinOkB p κ D k (some c) = true) :
    κ c = k ∧ ∃ (s : Bool) (lv i : Nat) (ty : Src.Term), p.decl? c = some (.ctor s lv D i 0 0 ty) := by
  simp only [boolPinOkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk, h2⟩ := h
  refine ⟨hk, ?_⟩
  cases hd : p.decl? c with
  | none => rw [hd] at h2; cases h2
  | some d =>
    rw [hd] at h2
    cases d with
    | ctor s lv D' i np nf ty =>
      cases np <;> cases nf <;> simp at h2
      subst h2
      exact ⟨s, lv, i, ty, rfl⟩
    | _ => simp at h2

/-- A value `asBool?` reads is the pinned constructor of its answer. -/
theorem asBool_pinned {p : Program} {v : Value} {b : Bool} (h : p.asBool? v = some b) :
    ∃ c, v = .con c [] [] [] ∧
      (if b then p.known.boolTrue else p.known.boolFalse) = some c := by
  unfold Program.asBool? at h
  split at h
  · rename_i c
    refine ⟨c, rfl, ?_⟩
    split at h
    · rename_i ht
      cases h
      simpa using (beq_iff_eq.mp ht).symm
    · split at h
      · rename_i hf
        cases h
        simpa using (beq_iff_eq.mp hf).symm
      · cases h
  · cases h

/-- An entry's primitive (one `natEntryPrimOp?` names) on as many naturals as its arity, and the
kind of its result: a natural exactly when the entry's result type is not `Bool`. -/
theorem natEntry_sem {op : Lam.Prim} {ns : List Nat} {r : Src.PrimResult} {o : Src.PrimOp}
    (ho : Src.Table.natEntryPrimOp? op = some o) (h : op.sem ns = some r) :
    ns.length = op.arity ∧ (Src.Table.natEntryBool op = false → ∃ n, r = .nat n) ∧
      (Src.Table.natEntryBool op = true → ∃ c, r = .bool c) := by
  cases op
  case word => simp [Src.Table.natEntryPrimOp?] at ho
  case arr => simp [Src.Table.natEntryPrimOp?] at ho
  all_goals
    match ns, h with
    | [], h => simp [Lam.Prim.sem] at h
    | [a], h =>
      first
      | (simp only [Lam.Prim.sem, Option.some.injEq] at h
         subst h
         simp [Lam.Prim.arity, Src.Table.natEntryBool, IxCC.Src.PrimOp.eval2])
      | simp [Lam.Prim.sem] at h
    | [a, b], h =>
      first
      | (simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Option.some.injEq] at h
         subst h
         simp [Lam.Prim.arity, Src.Table.natEntryBool, IxCC.Src.PrimOp.eval2])
      | simp [Lam.Prim.sem] at h
    | _ :: _ :: _ :: _, h => simp [Lam.Prim.sem] at h

/-- Limb keys at which nothing is read (the entries' check admits no limb entry). -/
def noLimbKeys : LimbAuxKeys :=
  { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
            cond := natName },
    kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
    kLog2Thm := natName }

/-! ## The entries compute their primitives -/

section Sem

variable {V : Type u} [Ix.Kernel.SetTheory V]

/-- **The entries `groundNatEntries` accepts compute their primitives**, in any model of the
admitted environment: an entry of `op` run on the literals `ns` that returns `v` returns the
primitive's result, where `v` reads back as a natural (at a natural result) or as a `Bool` (at a
`Bool` result). -/
theorem groundNatEntries_src_sound {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {E : List (Lam.Prim × CId × CId)}
    (M : Model V k.acc.env) (h : groundNatEntries k src ann E = .ok ())
    {op : Lam.Prim} {e thm : CId} (he : (op, e, thm) ∈ E)
    {ns : List Nat} {r : Src.PrimResult} (hsem : op.sem ns = some r)
    {fuel : Nat} {v : Value} (hrun : IxCC.Src.run src fuel e (ns.map Value.lit) = .ok v) :
    (∀ n w, r = .nat n → IxCC.Src.readbackAll src v = some (.nat w) → w = n) ∧
    (∀ c b, r = .bool c → src.asBool? v = some b → b = c) := by
  rcases groundNatEntries_ok h with hE | ⟨lpsOf, Sl, Inst, aux, hok⟩
  · subst hE; cases he
  obtain ⟨hchk, hnc, hld, hinst, hhr, harr, hEq, hBB, hNR, hBR, hent⟩ :=
    groundOkNatEntriesB_sound hok
  have hchk' := groundCheckBigNatL_of_natEntry noLimbKeys hchk
  have hchkA := groundCheckArrL_of_natEntry hchk
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check hinst
  have hmem : e ∈ E.map (·.2.1) := List.mem_map.mpr ⟨_, he, rfl⟩
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS (sansKS_of_checkBigNatL hchk')
      (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk')) (caseRecK_of_checkBigNatL hchk')
  have hAll := allPK_of_groundCheckArrL_ctor (M := M) hchkA hnc hld hinst hhr harr
  have hEB := eqBasis_of_check hEq
  have hB : BoolBasis k.acc.env := boolBasis_of_check (by rw [← boolBasisPB_eq]; exact hBB)
  have hNRS := natRecStored_of_check (by rw [← natRecPB_eq]; exact hNR)
  have hBRS := boolRecStored_of_check (by rw [← boolRecPB_eq]; exact hBR)
  obtain ⟨hst, hkind⟩ := natEntryOk_sound (hent _ he)
  obtain ⟨⟨o, ho, -⟩, -, -⟩ := natEntryStored_of_check hst
  obtain ⟨hlen, hsN, hsB⟩ := natEntry_sem ho hsem
  have hmodel := natEntryStored_model M hLN.core.nat_accel hN hB hEB hst oneLv hsem
  rw [← List.foldl_map] at hmodel
  have hF := natFacts M hN oneLv
  let ρ0 : BVarIdx → V := fun _ => empty
  have hA : FoArgs src (keyMap k.rd) (List.replicate op.arity .nat) (ns.map Value.lit)
      (ns.map fun n => (litE n : KExpr)) := by
    rw [← hlen]; exact foArgs_nats src (keyMap k.rd) ns
  have hXof : ∀ res, RootFacts src k.acc.env (keyMap k.rd) ann (· ∈ Sl) e
      (List.replicate op.arity .nat) res →
      Denotes M.cval k.acc.env oneLv ρ0
        (Expr.mkAppN (.const (keyMap k.rd e) []) (ns.map fun n => (litE n : KExpr)))
        ((ns.map (litSet M oneLv)).foldl app (M.cval (keyMap k.rd e) oneLv)) := by
    intro res hR
    obtain ⟨ci, hfr, hlr, -⟩ := hR.stored
    exact (den_mkAppN _).mpr ⟨_, _, (den_const0 hfr hlr).mpr rfl, denotesList_lits M hF ρ0 ns, rfl⟩
  rcases hkind with ⟨hb, hrc⟩ | ⟨D, hb, hrc, hpt, hpf⟩
  · have hR := rootFacts_of_check hrc
    refine ⟨fun n w hr hrb => ?_, fun c b hr _ => ?_⟩
    · have hd := rootSound_faithWK hLN.core hfaith hN hR hAll ⟨hR.ok.1, .inl hR.ok, hseeds e hmem⟩ hA
        hrun hrb trivial (FoObs.nat w) oneLv ρ0 _ (hXof _ hR)
      have h1 := (lit_den M hF ρ0 w _).mp hd
      rw [hmodel, hr] at h1
      exact (litSet_inj_rec M hN hNRS h1).symm
    · obtain ⟨n, hn⟩ := hsN hb
      rw [hn] at hr
      cases hr
  · have hR := rootFacts_of_check hrc
    refine ⟨fun n w hr _ => ?_, fun c b hr hb' => ?_⟩
    · obtain ⟨c, hc⟩ := hsB hb
      rw [hc] at hr
      cases hr
    · obtain ⟨cc, rfl, hpin⟩ := asBool_pinned hb'
      have hpin' : boolPinOkB src (keyMap k.rd) D (if b then boolTrueName else boolFalseName)
          (some cc) = true := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpin ⊢; rw [← hpin]; exact hpf
        · simp only [↓reduceIte] at hpin ⊢; rw [← hpin]; exact hpt
      obtain ⟨hk, s, lv, i, ty, hdc⟩ := boolPinOk_some hpin'
      have hcan : CanonAt src (.enum D) (.con cc [] [] []) := ⟨cc, [], [], s, lv, i, ty, rfl, hdc⟩
      have hd := rootCanon_faithWK hLN.core hfaith hN hR hAll ⟨hR.ok.1, .inl hR.ok, hseeds e hmem⟩ hA
        hrun hcan oneLv ρ0 _ (hXof _ hR)
      simp only [canonTerm, hk] at hd
      have hXb : (ns.map (litSet M oneLv)).foldl app (M.cval (keyMap k.rd e) oneLv) =
          boolSet M oneLv b := by
        cases b
        · obtain ⟨cv, hf, hl, -⟩ := hB.bFalse
          exact (den_const0 hf hl).mp hd
        · obtain ⟨cv, hf, hl, -⟩ := hB.bTrue
          exact (den_const0 hf hl).mp hd
      rw [hmodel, hr] at hXb
      exact boolSet_inj (bool_true_ne_false_iota M hB hBRS oneLv) hXb.symm

end Sem

/-! ## The entries return readable answers -/

/-- **An entry's answers read back**: run on as many literals as `op` takes, whatever the entry
returns reads back as an observation. -/
def EntryResultShape (src : Program) (op : Lam.Prim) (e : CId) : Prop :=
  ∀ ns : List Nat, ns.length = op.arity → ∀ k v,
    IxCC.Src.run src k e (ns.map Value.lit) = .ok v → ∃ o, IxCC.Src.readbackAll src v = some o

/-- **An entry with a shape at `Nat^arity → res` returns a literal or a field-less constructor**,
for any root `e` the certificate lists (`SrcShape.run_okT`, `ValOkT.nat_inv`,
`ValOkT.enum_inv`). -/
theorem entryCanon_of_shapeT {src : Program} {sc : SrcShape.Cert}
    (hc : SrcShape.certOkT src sc = true) {e : CId} {n : Nat} {res : FoTy}
    (hs : shapeRootB src sc e n res = true) {ns : List Nat} (hn : ns.length = n) {k : Nat}
    {v : Value} (hrun : IxCC.Src.run src k e (ns.map Value.lit) = .ok v) :
    (∃ m, v = .lit m) ∨ ∃ c ls, v = .con c ls [] [] := by
  subst hn
  have hsig := SrcShape.sigOkT_of_certT hc
  cases res with
  | nat =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases SrcShape.run_okT hsig ns hs.1 k with h | h | ⟨w, h, hw⟩
    · rw [hrun] at h; cases h
    · rw [hrun] at h; cases h
    · rw [hrun] at h
      cases h
      exact .inl hw.nat_inv
  | enum D =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases SrcShape.run_okT hsig ns hs.1 k with h | h | ⟨w, h, hw⟩
    · rw [hrun] at h; cases h
    · rw [hrun] at h; cases h
    · rw [hrun] at h
      cases h
      obtain ⟨c, ls, -, rfl, -, -⟩ := hw.enum_inv
      exact .inr ⟨c, ls, rfl⟩

/-- **The shape check discharges `EntryResultShape`.** -/
theorem entryResultShape_of_shapeT {src : Program} {sc : SrcShape.Cert}
    (hc : SrcShape.certOkT src sc = true) {op : Lam.Prim} {e : CId} {res : FoTy}
    (hs : shapeRootB src sc e op.arity res = true) : EntryResultShape src op e := by
  intro ns hn k v hrun
  rcases entryCanon_of_shapeT hc hs hn hrun with ⟨m, rfl⟩ | ⟨c, ls, rfl⟩
  · exact ⟨_, rfl⟩
  · simp [IxCC.Src.readbackAll, IxCC.Src.readback, IxCC.Src.readbackFields]

/-- An entry `groundNatEntries` accepts takes as many naturals as its primitive's arity. -/
theorem groundNatEntries_arity {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {E : List (Lam.Prim × CId × CId)}
    (h : groundNatEntries k src ann E = .ok ()) {op : Lam.Prim} {e thm : CId}
    (he : (op, e, thm) ∈ E) {ns : List Nat} {r : Src.PrimResult} (hsem : op.sem ns = some r) :
    ns.length = op.arity := by
  rcases groundNatEntries_ok h with hE | ⟨lpsOf, Sl, Inst, aux, hok⟩
  · subst hE; cases he
  have hent := (groundOkNatEntriesB_sound hok).2.2.2.2.2.2.2.2.2.2
  obtain ⟨hst, -⟩ := natEntryOk_sound (hent _ he)
  obtain ⟨⟨o, ho, -⟩, -, -⟩ := natEntryStored_of_check hst
  exact (natEntry_sem ho hsem).1

/-- **At a natural result, an entry with a shape returns the primitive's result**: with a shape
certificate listing the entry at `Nat^arity → Nat`, whatever it returns on literals reads back as
the primitive's natural. -/
theorem groundNatEntries_src_sound_nat {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Program} {ann : Src.Relevance.Ann}
    {E : List (Lam.Prim × CId × CId)} (M : Model V k.acc.env)
    (h : groundNatEntries k src ann E = .ok ()) {op : Lam.Prim} {e thm : CId}
    (he : (op, e, thm) ∈ E) {sc : SrcShape.Cert} (hc : SrcShape.certOkT src sc = true)
    (hs : shapeRootB src sc e op.arity .nat = true) {ns : List Nat} {n : Nat}
    (hsem : op.sem ns = some (.nat n)) {fuel : Nat} {v : Value}
    (hrun : IxCC.Src.run src fuel e (ns.map Value.lit) = .ok v) :
    IxCC.Src.readbackAll src v = some (.nat n) := by
  have hlen := groundNatEntries_arity h he hsem
  have hsig := SrcShape.sigOkT_of_certT hc
  simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
  rw [← hlen] at hs
  rcases SrcShape.run_okT hsig ns hs.1 fuel with h' | h' | ⟨w, h', hw⟩
  · rw [hrun] at h'; cases h'
  · rw [hrun] at h'; cases h'
  · rw [hrun] at h'
    cases h'
    obtain ⟨m, rfl⟩ := hw.nat_inv
    have hrb : IxCC.Src.readbackAll src (.lit m) = some (.nat m) := rfl
    rw [(groundNatEntries_src_sound M h he hsem hrun).1 n m rfl hrb]
    rfl

/-! ## Trap-freedom of `groundNatEntriesT` -/

/-- Unpack an accepting `groundNatEntriesT` into the exact `groundOkNatEntriesB` and `trapFreeGate`
witnesses on `k.acc.env` over `natEntryClosure src E`. -/
theorem groundNatEntriesT_ok {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {E : List (Lam.Prim × CId × CId)}
    {ltKeys : List (CId × Ixon.Address)}
    (h : groundNatEntriesT k src ann E ltKeys = .ok ()) :
    E = [] ∨
      let κ := keyMap k.rd
      let Sl := natEntryClosure src E
      let key : Ixon.Address → Option KKey :=
        fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
      let aux := (arrayAuxOfEnv? k.acc.env key).getD arrayAuxDummy
      let lt : CId → Option KKey := fun c => (ltKeys.lookup c).bind key
      ∃ (lpsOf : CId → List Nat) (Inst : List (CId × Levels)),
        groundOkNatEntriesB src ann E κ lpsOf Sl k.acc.env Inst aux = true ∧
        Sl.all (strictLetsLB src k.acc.env κ) = true ∧
        arrayLtAllB src k.acc.env κ aux.ak aux.lo lt Sl = true ∧
        emptyRecsAllB src k.acc.env κ Sl = true ∧
        emptyCasesAllB src k.acc.env κ Sl = true := by
  cases E with
  | nil => exact .inl rfl
  | cons x xs =>
    refine .inr ?_
    unfold groundNatEntriesT at h
    cases hg : groundNatEntries k src ann (x :: xs) with
    | error e => rw [hg] at h; cases h
    | ok u =>
      cases u
      rw [hg] at h
      dsimp only at h
      obtain ⟨hl, hlt, hrec, hcase⟩ := trapFreeGate_ok h
      simp only [groundNatEntries] at hg
      by_cases hb : budgetB src k.acc.env (keyMap k.rd) (natEntryClosure src (x :: xs)) = true
      · simp only [hb, ↓reduceIte] at hg
        by_cases hok : groundOkNatEntriesB src ann (x :: xs) (keyMap k.rd)
            (lpsMap k.acc.env (keyMap k.rd)) (natEntryClosure src (x :: xs)) k.acc.env
            (instWithArraysP src ((instWalk src ((x :: xs).map (·.2.1)) instFuel).getD []))
            ((arrayAuxOfEnv? k.acc.env
              (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption)).getD
              arrayAuxDummy) = true
        · exact ⟨_, _, hok, hl, hlt, hrec, hcase⟩
        · simp only [hok] at hg; cases hg
      · simp only [hb] at hg; cases hg

/-- **Every `Nat` library entry accepted by `groundNatEntriesT` never traps**, at any clock, on
`Nat` literals of its primitive's arity, in any model of `k.acc.env`. -/
theorem groundNatEntriesT_noTrap_model {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Program} {ann : Src.Relevance.Ann}
    {E : List (Lam.Prim × CId × CId)} {ltKeys : List (CId × Ixon.Address)}
    (M : Model V k.acc.env) (h : groundNatEntriesT k src ann E ltKeys = .ok ())
    {op : Lam.Prim} {e thm : CId} (he : (op, e, thm) ∈ E)
    {ns : List Nat} (hlen : ns.length = op.arity) :
    ∀ fuel, IxCC.Src.run src fuel e (ns.map Value.lit) ≠ .trap := by
  rcases groundNatEntriesT_ok h with hE | ⟨lpsOf, Inst, hok, hl, hlt, hrec, hcase⟩
  · subst hE; cases he
  obtain ⟨hchk, hnc, hld, hinst, hhr, harr, -, -, -, -, hent⟩ :=
    groundOkNatEntriesB_sound hok
  have hchk' := groundCheckBigNatL_of_natEntry noLimbKeys hchk
  have hchkA := groundCheckArrL_of_natEntry hchk
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check hinst
  have hmem : e ∈ E.map (·.2.1) := List.mem_map.mpr ⟨_, he, rfl⟩
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS (sansKS_of_checkBigNatL hchk')
      (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk')) (caseRecK_of_checkBigNatL hchk')
  have H := fundHypsKS_of_groundCheckArrL_ctor (M := M) (strict := true) hchkA hnc hld hinst hhr harr
    (fun _ => hl)
  have hO := trapOrigins_of_checkBigNatL (M := M) (Ok := OkInCtor src ann Inst) hLN.core hchk'
    (arrayLt_of_check hlt) (emptyRecs_of_check hrec) (emptyCases_of_check hcase)
  obtain ⟨-, hkind⟩ := natEntryOk_sound (hent _ he)
  have hRexists : ∃ res, RootFacts src k.acc.env (keyMap k.rd) ann
      (· ∈ natEntryClosure src E) e (List.replicate op.arity .nat) res := by
    rcases hkind with ⟨-, hrc⟩ | ⟨D, -, hrc, -, -⟩
    · exact ⟨.nat, rootFacts_of_check hrc⟩
    · exact ⟨.enum D, rootFacts_of_check hrc⟩
  obtain ⟨res, hR⟩ := hRexists
  rw [← hlen] at hR
  have hOkR : OkInCtor src ann Inst e [] := ⟨hR.ok.1, .inl hR.ok, hseeds e hmem⟩
  let φ : LevelParam → Nat := fun _ => 0
  let ρ : BVarIdx → V := fun _ => empty
  obtain ⟨ci, hfr, hlr, htr⟩ := hR.stored
  obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored e hR.mem
  rw [hfr] at hf2
  cases hf2
  have hlv : LvAt φ (lpsOf e) [] := by rw [← hlps, hlr]; intro i q hq; simp at hq
  have hF0 := natFacts M hN φ
  have hchain : AppChain (M.cval (keyMap k.rd e) φ) (ns.map (litSet M φ)) := by
    obtain ⟨TT, hTT, hmemT⟩ := mem_key M hfr φ ρ
    rw [htr] at hTT
    exact appChain_of_fits _ _ hTT hmemT (fits_nats M hF0 (keyMap k.rd) _ ns ρ) (by simp)
      (fun b hb => by
        simp only [List.mem_map] at hb
        obtain ⟨_, _, rfl⟩ := hb
        simp [regime])
  intro fuel
  unfold IxCC.Src.run
  cases hec : IxCC.Src.evalConst src fuel [] e with
  | ok f =>
    have hrelf := (allPK H fuel).evalConst [] e f φ hec hR.mem hOkR hlv
    exact (noTrapK H hO fuel).applyAll f _ _ _ hrelf (relSlots_lits hN φ ns) hchain
  | trap => exact absurd hec (noTrap_const H hO hR.mem hOkR hlv fuel)
  | timeout => simp
  | resource _ => simp
  | stuck => simp

/-- **Every `Nat` library entry accepted by `groundNatEntriesT` never traps**, discharging the
environment model directly from `k.acc` in any set theory `V`. -/
theorem groundNatEntriesT_noTrap (V : Type u) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Program} {ann : Src.Relevance.Ann}
    {E : List (Lam.Prim × CId × CId)} {ltKeys : List (CId × Ixon.Address)}
    (h : groundNatEntriesT k src ann E ltKeys = .ok ())
    {op : Lam.Prim} {e thm : CId} (he : (op, e, thm) ∈ E)
    {ns : List Nat} (hlen : ns.length = op.arity) :
    ∀ fuel, IxCC.Src.run src fuel e (ns.map Value.lit) ≠ .trap := by
  obtain ⟨M⟩ := acceptedEnv_model V k.acc
  exact groundNatEntriesT_noTrap_model M h he hlen

end IxCC.Correct
