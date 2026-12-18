import IxCCCorrect.GroundArrayL
import IxCCCorrect.AdmitsKernel
import IxCCGrounding.NoTrapL
import IxCC.Ground.PipelineT
import IxCCCorrect.GroundExt
import IxCCCorrect.NatEntryRoot

/-!
# The array grounding never traps (`IxCCCorrect.GroundArrayLT`)

`GroundedNatAL` with the trap-free decisions (`GroundedStrict`: the strict `let` check, an
in-range theorem at every `getInternal` entry, the empty shape at every empty eliminator) gives a
root that never traps at any clock (`GroundedNatAL.noTrap`): the fundamental lemma at strict
(`fundHypsKS_of_groundCheckArrL_ctor`) with the closed trap origins (`trapOrigins_of_checkArrL`)
gives `noTrapK` on the `selEnv` model. `groundShapeCheckSrcAT_sound` gives both from production
`groundShapeCheckSrcAT`, and `groundShapeCheckSrcAT_noTrap` the conclusion on the kernel's
accepted environment, whose model the acceptance carries.

A standard-input root is the same with a `ByteArray` argument (`GroundedByteA.noTrap`): the byte
string's canonical value is related at strict (`relV_byteArrayVal`), and
`groundShapeCheckStdinAT_noTrap` gives the conclusion from production `groundShapeCheckStdinAT`.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Result)
open IxCC.Grounding

universe u w

/-- **The trap-free decisions on `selEnv` of the closure `Sl`**: every constant of `Sl` meets the
strict `let` check on Route M's walk, every `getInternal` entry has a stored in-range theorem, and
every eliminator of an empty kind has the empty shape. -/
structure GroundedStrict (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId)
    (aux : ArrayAuxKeys) : Prop where
  lets : Sl.all (strictLetsLB p (selEnv p env κ Sl) κ) = true
  arrayLt : ∀ c ∈ Sl, ∀ thm, p.table.resolveOf c = some (.array .getInternal thm) →
    ∃ kLt, arrayLtStmtOkB (selEnv p env κ Sl) aux.ak aux.lo (κ c) kLt = true
  emptyRecs : ∀ r ∈ Sl, p.table.recKindOf r = some .empty →
    emptyRecB p (selEnv p env κ Sl) κ r = true
  emptyCases : ∀ c ∈ Sl, ∀ r, p.table.resolveOf c = some (.case r) →
    p.table.recKindOf r = some .empty → emptyCasesB p (selEnv p env κ Sl) κ c = true

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- `Nat` literals fit a telescope of `Nat` binders. -/
theorem fits_nats (M : Model V env) {φ : LevelParam → Nat} (hF0 : NatFacts M φ)
    (κ : CId → KKey) (C : KExpr) : ∀ (ns : List Nat) (E : BVarIdx → V),
    Fits M.cval env φ E
      (piTele ((List.replicate ns.length FoTy.nat).map
        fun t => (t.kexpr κ, { pw := PropWhen.never })) C)
      (ns.map (litSet M φ)) (pushAll (ns.map (litSet M φ)) E) C
  | [], E => by rw [List.map_nil, pushAll_nil]; exact .nil
  | n :: ns, E => by
    have h2 := fits_nats M hF0 κ C ns (push (litSet M φ n) E)
    rw [← pushAll_cons] at h2
    exact .cons ((hF0.natD E _).mpr rfl) (lit_mem M hF0 n) (by simpa using h2)

/-- `Nat` literal slots are related to their literal sets, in either mode. -/
theorem relSlots_lits {strict : Bool} {M : Model V env} {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {S : CId → Prop} {Ok : CId → Levels → Prop} (hN : NatBasis env)
    (φ : LevelParam → Nat) : ∀ ns : List Nat,
    RelSlotsS strict M p κ lpsOf S Ok ((ns.map Value.lit).map .val) (ns.map (litSet M φ))
  | [] => .nil
  | n :: ns => .cons (.val (relV_lit_intro hN φ n)) (relSlots_lits hN φ ns)

/-- **The root on literals never traps**, at any clock, under the Route M array check and the
trap-free decisions, in any model of the environment. -/
theorem GroundedNatAL.noTrap {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)}
    {aux : ArrayAuxKeys} {root : CId} {res : FoTy} {ns : List Nat}
    (h : GroundedNatAL p env κ lpsOf ann Sl Inst aux root (List.replicate ns.length FoTy.nat) res)
    (hS : GroundedStrict p env κ Sl aux) (M : Model V env) :
    ∀ k, IxCC.Src.run p k root (ns.map Value.lit) ≠ .trap := by
  obtain ⟨M', -⟩ := model_selRetype M (selRetype_selEnv p env κ Sl)
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check h.inst
  have hLN := lawsNoCanon_of_model M' (litDefs_of_check h.litDefs)
  let dummyLimb : LimbAuxKeys :=
    { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
              cond := natName },
      kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
      kLog2Thm := natName }
  obtain ⟨hbn, -⟩ := groundCheckArrL_implies_bigNatL dummyLimb h.check
  have hsans := sansKS_of_checkBigNatL hbn
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hbn))
      (caseRecK_of_checkBigNatL hbn)
  have H := fundHypsKS_of_groundCheckArrL_ctor (M := M') (strict := true) h.check h.noCanon
    h.litDefs h.inst h.headRegime h.arrOk (fun _ => hS.lets)
  have hO := trapOrigins_of_checkArrL (M := M') (Ok := OkInCtor p ann Inst) hLN.core h.check
    hS.arrayLt hS.emptyRecs hS.emptyCases
  have hroot : (root, ([] : Levels)) ∈ Inst := hseeds root (List.mem_singleton_self _)
  have hOkR : OkInCtor p ann Inst root [] := ⟨h.root.ok.1, .inl h.root.ok, hroot⟩
  let φ : LevelParam → Nat := fun _ => 0
  let ρ : BVarIdx → V := fun _ => empty
  obtain ⟨ci, hfr, hlr, htr⟩ := h.root.stored
  obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored root h.root.mem
  rw [hfr] at hf2
  cases hf2
  have hlv : LvAt φ (lpsOf root) [] := by rw [← hlps, hlr]; intro i q h; simp at h
  have hF0 := natFacts M' hN φ
  have hchain : AppChain (M'.cval (κ root) φ) (ns.map (litSet M' φ)) := by
    obtain ⟨TT, hTT, hmem⟩ := mem_key M' hfr φ ρ
    rw [htr] at hTT
    exact appChain_of_fits _ _ hTT hmem (fits_nats M' hF0 κ _ ns ρ) (by simp)
      (fun b hb => by
        simp only [List.mem_map] at hb
        obtain ⟨_, _, rfl⟩ := hb
        simp [regime])
  intro k
  unfold IxCC.Src.run
  cases hec : IxCC.Src.evalConst p k [] root with
  | ok f =>
    have hrelf := (allPK H k).evalConst [] root f φ hec h.root.mem hOkR hlv
    exact (noTrapK H hO k).applyAll f _ _ _ hrelf (relSlots_lits hN φ ns) hchain
  | trap => exact absurd hec (noTrap_const H hO h.root.mem hOkR hlv k)
  | timeout => simp
  | resource _ => simp
  | stuck => simp
/-- **The standard-input root never traps**, at any clock, on the canonical value of any byte
string, under the Route M array check and the trap-free decisions, in any model of the
environment. -/
theorem GroundedByteA.noTrap {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {Inst : List (CId × Levels)} {aux : ArrayAuxKeys} {root : CId} {res : FoTy}
    (h : GroundedByteA p env sch κ lpsOf ann Sl Inst aux root res)
    (hS : GroundedStrict p env κ Sl aux) (M : Model V env) {bs : List UInt8} {vBa : Value}
    (hBa : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa) :
    ∀ k, IxCC.Src.run p k root [vBa] ≠ .trap := by
  obtain ⟨M', -⟩ := model_selRetype M (selRetype_selEnv p env κ Sl)
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check h.inst
  have hLN := lawsNoCanon_of_model M' (litDefs_of_check h.litDefs)
  let dummyLimb : LimbAuxKeys :=
    { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
              cond := natName },
      kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
      kLog2Thm := natName }
  obtain ⟨hbn, -⟩ := groundCheckArrL_implies_bigNatL dummyLimb h.check
  have hsans := sansKS_of_checkBigNatL hbn
  obtain ⟨hfaith, -, -, -⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hbn))
      (caseRecK_of_checkBigNatL hbn)
  have H := fundHypsKS_of_groundCheckArrL_ctor (M := M') (strict := true) h.check h.noCanon
    h.litDefs h.inst h.headRegime h.arrOk (fun _ => hS.lets)
  have hO := trapOrigins_of_checkArrL (M := M') (Ok := OkInCtor p ann Inst) hLN.core h.check
    hS.arrayLt hS.emptyRecs hS.emptyCases
  have hroot : (root, ([] : Levels)) ∈ Inst := hseeds root (List.mem_singleton_self _)
  have hOkR : OkInCtor p ann Inst root [] := ⟨h.root.ok.1, .inl h.root.ok, hroot⟩
  let φ : LevelParam → Nat := fun _ => 0
  let ρ : BVarIdx → V := fun _ => empty
  obtain ⟨ci, hfr, hlr, htr⟩ := h.root.stored
  obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored root h.root.mem
  rw [hfr] at hf2
  cases hf2
  have hlv : LvAt φ (lpsOf root) [] := by rw [← hlps, hlr]; intro i q h; simp at h
  obtain ⟨hNatSt, hBA⟩ := h.root.argTypes .byteArray (by simp)
  obtain ⟨ciBI, hfBI, hlBI, _⟩ := hBA.baInd
  obtain ⟨hRelBa, hMemBa⟩ := relV_byteArrayVal M' hLN.core.cval_params hLN.core.nat_accel
    M'.graded hNatSt hBA h.ctors φ hBa true
  have hchain : AppChain (M'.cval (κ root) φ) [byteArraySet M' sch κ φ bs] := by
    obtain ⟨TT, hTT, hmem⟩ := mem_key M' hfr φ ρ
    rw [htr] at hTT
    have hFit : Fits M'.cval (selEnv p env κ Sl) φ ρ
        (piTele [((FoTyExt.byteArray).kexpr sch κ, { pw := PropWhen.never })]
          (res.toExt.kexpr sch κ))
        [byteArraySet M' sch κ φ bs] (push (byteArraySet M' sch κ φ bs) ρ)
        (res.toExt.kexpr sch κ) :=
      .cons ((den_const0 hfBI hlBI).mpr rfl) hMemBa .nil
    exact appChain_of_fits _ _ hTT hmem hFit (by simp) (fun b hb => by
      simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hb
      subst hb
      simp [regime])
  intro k
  unfold IxCC.Src.run
  cases hec : IxCC.Src.evalConst p k [] root with
  | ok f =>
    have hrelf := (allPK H k).evalConst [] root f φ hec h.root.mem hOkR hlv
    exact (noTrapK H hO k).applyAll f _ _ _ hrelf (.cons (.val hRelBa) .nil) hchain
  | trap => exact absurd hec (noTrap_const H hO h.root.mem hOkR hlv k)
  | timeout => simp
  | resource _ => simp
  | stuck => simp

end Sem

/-- **`groundCheckA_sound` at its witnesses**: acceptance gives `GroundedNatAL` at the closure,
key map, instances and array keys `groundCheckA` computes. -/
theorem groundCheckA_soundW {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {target : Ixon.Address} {abi : Abi}
    (h : groundCheckA k src checked ann view target = .ok abi) :
    ∃ (root : CId) (res : FoTy), src.roots.head? = some (target, root) ∧
      resTy src root = some res ∧
      GroundedNatAL src k.acc.env (keyMap k.rd) (lpsMap k.acc.env (keyMap k.rd)) ann
        (slWithArraysP src (closureOf src root))
        (instWithArraysP src ((instWalk src [root] instFuel).getD []))
        ((arrayAuxOfEnv? k.acc.env
          (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption)).getD arrayAuxDummy)
        root (List.replicate (arityOf src root) FoTy.nat) res := by
  unfold groundCheckA at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h; dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h; dsimp only at h
      split at h
      · split at h
        · rename_i hbud hok
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := groundOkBAL_sound hok
          subst h8
          exact ⟨root, res, rfl, hres, ⟨h2, h3, h4, h5, h6, h7, rootFacts_of_check h1⟩⟩
        · cases h
      · cases h

/-- `trapFreeOn` accepted: the trap-free decisions hold on `selEnv` of `Sl`, at the kernel's key
map and array keys. -/
theorem trapFreeOn_sound {k : Src.KernelFront.Kernel} {src : Program}
    {ltKeys : List (CId × Ixon.Address)} {Sl : List CId}
    (h : trapFreeOn k src ltKeys Sl = .ok ()) :
    GroundedStrict src k.acc.env (keyMap k.rd) Sl
      ((arrayAuxOfEnv? k.acc.env
        (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption)).getD arrayAuxDummy) := by
  unfold trapFreeOn at h
  obtain ⟨hl, hlt, hrec, hcase⟩ := trapFreeGate_ok h
  exact ⟨hl, arrayLt_of_check hlt, emptyRecs_of_check hrec, emptyCases_of_check hcase⟩

/-- **Soundness of `groundShapeCheckSrcAT`**: `groundShapeCheckSrcA` accepts with the same ABI,
and at the root, closure and keys it checks, `GroundedNatAL` and `GroundedStrict` hold. -/
theorem groundShapeCheckSrcAT_sound {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {sc : SrcShape.Cert} {ltKeys : List (CId × Ixon.Address)} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckSrcAT k src checked ann view sc ltKeys target = .ok abi) :
    groundShapeCheckSrcA k src checked ann view sc target = .ok abi ∧
    ∃ (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (Inst : List (CId × Levels))
      (aux : ArrayAuxKeys) (root : CId) (res : FoTy),
      src.roots.head? = some (target, root) ∧ resTy src root = some res ∧
      GroundedNatAL src k.acc.env κ lpsOf ann Sl Inst aux root
        (List.replicate (arityOf src root) FoTy.nat) res ∧
      GroundedStrict src k.acc.env κ Sl aux := by
  unfold groundShapeCheckSrcAT at h
  cases hA : groundShapeCheckSrcA k src checked ann view sc target with
  | error e => rw [hA] at h; cases h
  | ok abi' =>
    rw [hA] at h; dsimp only at h
    have hg : groundCheckA k src checked ann view target = .ok abi' := by
      unfold groundShapeCheckSrcA at hA
      cases hg : groundCheckA k src checked ann view target with
      | error e => rw [hg] at hA; cases hA
      | ok a =>
        rw [hg] at hA; dsimp only at hA
        split at hA
        · cases hA
        · split at hA
          · cases hA
          · split at hA
            · split at hA
              · cases hA; rfl
              · cases hA
            · cases hA
    obtain ⟨root, res, hr, hres, hG⟩ := groundCheckA_soundW hg
    rw [hr] at h; dsimp only at h
    split at h
    · rename_i hgate
      cases h
      exact ⟨rfl, _, _, _, _, _, root, res, hr, hres, hG, trapFreeOn_sound hgate⟩
    · cases h

/-- **The accepted root never traps**: when `groundShapeCheckSrcAT` accepts, root 0 on `Nat`
literals of its arity never traps at any clock, in every set theory (the acceptance carries the
environment's model). -/
theorem groundShapeCheckSrcAT_noTrap {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {sc : SrcShape.Cert} {ltKeys : List (CId × Ixon.Address)} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckSrcAT k src checked ann view sc ltKeys target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf src root →
        ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap := by
  obtain ⟨-, κ, lpsOf, Sl, Inst, aux, root, res, hr, -, hG, hS⟩ := groundShapeCheckSrcAT_sound h
  refine ⟨root, hr, fun ns hlen => ?_⟩
  obtain ⟨M⟩ := acceptedEnv_model V k.acc
  rw [← hlen] at hG
  exact hG.noTrap hS M

/-! ### Standard-input roots -/

/-- The schema `byteSchemaOf?` builds matches the identifiers it was built from, and its `UInt8`
type slot is the identifiers' `UInt8` type. -/
theorem byteSchemaOf?_facts {src : Program} {ids : Exe.ByteArrayIds} {sch : ExtSchemaP}
    (h : byteSchemaOf? src ids = some sch) :
    IdsMatchSchema ids sch.toGrounding ∧
      u8TypeSlot sch.toGrounding = .val (.irr (some (.const ids.u8Ind [])) [] []) := by
  unfold byteSchemaOf? at h
  cases hw : wordOpId src .w8 .ofNat with
  | none => simp [hw] at h
  | some u8OfNat =>
    simp only [hw, bind, Option.bind, pure, Option.some.injEq] at h
    subst h
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **`groundCheckStdinA` at its witnesses**: acceptance gives `GroundedByteA` at the schema,
closure, key map, instances and array keys `groundCheckStdinA` computes. -/
theorem groundCheckStdinA_soundW {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {ids : Exe.ByteArrayIds} {target : Ixon.Address} {abi : Abi}
    (h : groundCheckStdinA k src checked ann view ids target = .ok abi) :
    ∃ (root : CId) (res : FoTy) (sch : ExtSchemaP),
      src.roots.head? = some (target, root) ∧ resTy src root = some res ∧
      byteSchemaOf? src ids = some sch ∧
      GroundedByteA src k.acc.env sch.toGrounding (keyMap k.rd)
        (lpsMap k.acc.env (keyMap k.rd)) ann (closureOfStdin src root ids)
        (instOfStdin src ids ((instWalk src [root] instFuel).getD []))
        ((arrayAuxOfEnv? k.acc.env
          (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption)).getD arrayAuxDummy)
        root res := by
  unfold groundCheckStdinA at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h; dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h; dsimp only at h
      cases hsch : byteSchemaOf? src ids with
      | none => rw [hsch] at h; cases h
      | some sch =>
        rw [hsch] at h; dsimp only at h
        split at h
        · split at h
          · rename_i _ hok
            unfold groundOkStdinProdBA at hok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRext, hCtors⟩, hArrL⟩, hNC⟩, hLD⟩, hInst⟩, hHR⟩, hArrOk⟩,
              haddr⟩, -⟩, -⟩, -⟩ := hok
            subst haddr
            rw [rootCheckExtPB_eq] at hRext
            have hResToExt : (FoTy.toExtP res).toGrounding = res.toExt := by
              cases res <;> rfl
            rw [hResToExt] at hRext
            have hCtors' : byteArrayCtorsCtorB src
                (selEnv src k.acc.env (keyMap k.rd) (closureOfStdin src root ids))
                sch.toGrounding (keyMap k.rd) (lpsMap k.acc.env (keyMap k.rd)) ann
                (closureOfStdin src root ids)
                (instOfStdin src ids ((instWalk src [root] instFuel).getD [])) = true := hCtors
            exact ⟨root, res, sch, rfl, hres, rfl, ⟨hArrL, hNC, hLD, hInst, hHR, hArrOk,
              rootFactsExt_of_check hRext, byteArrayCtorsCtor_of_check hCtors'⟩⟩
          · cases h
        · cases h

/-- What `groundShapeCheckStdinA` accepts, `groundCheckStdinA` accepts with the same ABI. -/
theorem groundCheckStdinA_of_shape {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckStdinA k src checked ann view ids sc target = .ok abi) :
    groundCheckStdinA k src checked ann view ids target = .ok abi := by
  unfold groundShapeCheckStdinA at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h; dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h; dsimp only at h
      cases hc : SrcShape.certOkT src sc with
      | false => simp [hc] at h
      | true =>
        simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hite : ∀ {b : Bool} {e : String} {x : Except String Abi},
            (if (!b) = true then Except.error e else x) = .ok abi → x = .ok abi := by
          intro b e x h'
          cases b
          · simp at h'
          · simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h'
        exact hite h

/-- **Soundness of `groundShapeCheckStdinAT`**: `groundShapeCheckStdinA` accepts with the same
ABI, and at the root, schema, closure and keys it checks, `GroundedByteA` and `GroundedStrict`
hold. -/
theorem groundShapeCheckStdinAT_sound {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert} {ltKeys : List (CId × Ixon.Address)}
    {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckStdinAT k src checked ann view ids sc ltKeys target = .ok abi) :
    groundShapeCheckStdinA k src checked ann view ids sc target = .ok abi ∧
    ∃ (sch : ExtSchema) (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId)
      (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (root : CId) (res : FoTy),
      src.roots.head? = some (target, root) ∧ IdsMatchSchema ids sch ∧
      u8TypeSlot sch = .val (.irr (some (.const ids.u8Ind [])) [] []) ∧
      GroundedByteA src k.acc.env sch κ lpsOf ann Sl Inst aux root res ∧
      GroundedStrict src k.acc.env κ Sl aux := by
  unfold groundShapeCheckStdinAT at h
  cases hA : groundShapeCheckStdinA k src checked ann view ids sc target with
  | error e => rw [hA] at h; cases h
  | ok abi' =>
    rw [hA] at h; dsimp only at h
    obtain ⟨root, res, sch, hr, -, hsch, hG⟩ :=
      groundCheckStdinA_soundW (groundCheckStdinA_of_shape hA)
    obtain ⟨hids, hslot⟩ := byteSchemaOf?_facts hsch
    rw [hr] at h; dsimp only at h
    split at h
    · rename_i hgate
      cases h
      exact ⟨rfl, _, _, _, _, _, _, root, res, hr, hids, hslot, hG, trapFreeOn_sound hgate⟩
    · cases h

/-- **The accepted standard-input root never traps**: when `groundShapeCheckStdinAT` accepts,
root 0 on the `ByteArray` value of any byte string never traps at any clock, in every set theory
(the acceptance carries the environment's model). -/
theorem groundShapeCheckStdinAT_noTrap {k : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert} {ltKeys : List (CId × Ixon.Address)}
    {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckStdinAT k src checked ann view ids sc ltKeys target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ (bs : List UInt8) (vBa : Value),
        Recheck.srcByteArray? src ids (.val (.irr (some (.const ids.u8Ind [])) [] []))
          (.val (.irr (some (.const ids.u8Ind [])) [] [])) bs = some vBa →
        ∀ fuel, IxCC.Src.run src fuel root [vBa] ≠ .trap := by
  obtain ⟨-, sch, κ, lpsOf, Sl, Inst, aux, root, res, hr, hids, hslot, hG, hS⟩ :=
    groundShapeCheckStdinAT_sound h
  refine ⟨root, hr, fun bs vBa hBa => ?_⟩
  rw [← hslot, srcByteArray?_eq_byteArrayVal? hids] at hBa
  obtain ⟨M⟩ := acceptedEnv_model V k.acc
  exact hG.noTrap hS M hBa

/-! ### `Nat` library entries -/

private theorem groundCheckArrL_of_natEntry {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : Src.Relevance.Ann} {Sl : List CId} {aux : ArrayAuxKeys}
    (h : groundCheckBigNatCoreL p env κ lpsOf ann Sl (natEntryArrLimbB aux) = true) :
    groundCheckArrL p env κ lpsOf ann Sl aux = true := by
  unfold groundCheckBigNatCoreL natEntryArrLimbB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hparts, hlt⟩, ⟨harr, hnl⟩⟩, hpu⟩ := h
  unfold groundCheckArrL checkPartsArrL
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true]
  exact ⟨⟨hparts, harr, hnl, hlt⟩, hpu⟩

private theorem optOkInCtorPB_of_optOkInPB {p : Program} {ann : Src.Relevance.Ann}
    {Inst : List (CId × Levels)} {oc : Option CId} {ls : Levels}
    (h : optOkInPB p ann Inst oc ls = true) :
    optOkInCtorPB p ann Inst oc ls = true := by
  cases oc with
  | none => rfl
  | some c =>
    simp only [optOkInPB] at h
    simp [optOkInCtorPB, okInCtorPB, h]

private theorem arrOkCtorPB_of_bigNatOkPB {p : Program} {ann : Src.Relevance.Ann}
    {Inst : List (CId × Levels)} (h : bigNatOkPB p ann Inst = true) :
    arrOkCtorPB p ann Inst = true := by
  unfold bigNatOkPB at h
  simp only [Bool.and_eq_true] at h
  unfold arrOkCtorPB
  simp only [Bool.and_eq_true]
  exact ⟨⟨optOkInCtorPB_of_optOkInPB h.1.1.1, optOkInCtorPB_of_optOkInPB h.1.1.2⟩,
    optOkInCtorPB_of_optOkInPB h.1.2⟩

/-- **Every accepted `Nat` library entry never traps**: when `groundNatEntriesT` accepts, each
entry `(op, e, thm) ∈ E` evaluated on `op.arity` `Nat` literals never traps at any clock, in every
set theory. -/
theorem groundNatEntriesT_noTrap {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {E : List (Lam.Prim × CId × CId)}
    {ltKeys : List (CId × Ixon.Address)}
    (h : groundNatEntriesT k src ann E ltKeys = .ok ())
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∀ op e thm, (op, e, thm) ∈ E →
      ∀ ns : List Nat, ns.length = op.arity →
        ∀ fuel, IxCC.Src.run src fuel e (ns.map Value.lit) ≠ .trap := by
  cases E with
  | nil => intro _ _ _ hm; cases hm
  | cons x xs =>
    unfold groundNatEntriesT at h
    cases hg : groundNatEntries k src ann (x :: xs) with
    | error err => rw [hg] at h; cases h
    | ok u =>
      cases u
      rw [hg] at h
      obtain ⟨hl, hlt, hrec, hcase⟩ := trapFreeGate_ok h
      have hok : groundOkNatEntriesB src ann (x :: xs) (keyMap k.rd)
          (lpsMap k.acc.env (keyMap k.rd)) (natEntryClosure src (x :: xs)) k.acc.env
          ((instWalk src ((x :: xs).map (·.2.1)) instFuel).getD [])
          ((arrayAuxOfEnv? k.acc.env
            (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption)).getD
            arrayAuxDummy) = true := by
        simp only [groundNatEntries] at hg
        by_cases hb : budgetB src k.acc.env (keyMap k.rd) (natEntryClosure src (x :: xs)) = true
        · simp only [hb, ↓reduceIte] at hg
          by_cases hok' : groundOkNatEntriesB src ann (x :: xs) (keyMap k.rd)
              (lpsMap k.acc.env (keyMap k.rd)) (natEntryClosure src (x :: xs)) k.acc.env
              ((instWalk src ((x :: xs).map (·.2.1)) instFuel).getD [])
              ((arrayAuxOfEnv? k.acc.env
                (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption)).getD
                arrayAuxDummy) = true
          · exact hok'
          · simp only [hok', Bool.false_eq_true, ↓reduceIte] at hg
            cases hg
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hg
          cases hg
      let κ := keyMap k.rd
      let Sl := natEntryClosure src (x :: xs)
      let lpsOf := lpsMap k.acc.env κ
      let Inst := (instWalk src ((x :: xs).map (·.2.1)) instFuel).getD []
      let key : Ixon.Address → Option KKey :=
        fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
      let aux := (arrayAuxOfEnv? k.acc.env key).getD arrayAuxDummy
      obtain ⟨hchk, hnc, hld, hinst, hhr, hbok, -, -, -, -, hent⟩ :=
        groundOkNatEntriesB_sound hok
      have hArrL := groundCheckArrL_of_natEntry hchk
      have hArrOk := arrOkCtorPB_of_bigNatOkPB hbok
      obtain ⟨M⟩ := acceptedEnv_model V k.acc
      obtain ⟨hseeds, -, -⟩ := instFacts_of_check hinst
      have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
      let dummyLimb : LimbAuxKeys :=
        { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
                  cond := natName },
          kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
          kLog2Thm := natName }
      obtain ⟨hbn, -⟩ := groundCheckArrL_implies_bigNatL dummyLimb hArrL
      have hsans := sansKS_of_checkBigNatL hbn
      obtain ⟨hfaith, hN, -, -⟩ :=
        coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hbn))
          (caseRecK_of_checkBigNatL hbn)
      have H := fundHypsKS_of_groundCheckArrL_ctor (M := M) (strict := true) hArrL hnc hld hinst
        hhr hArrOk (fun _ => hl)
      have hO := trapOrigins_of_checkArrL (M := M) (Ok := OkInCtor src ann Inst) hLN.core hArrL
        (arrayLt_of_check hlt) (emptyRecs_of_check hrec) (emptyCases_of_check hcase)
      intro op e thm he ns hlen fuel
      obtain ⟨-, hkind⟩ := natEntryOk_sound (hent _ he)
      have hR : ∃ res, RootFacts src k.acc.env κ ann (· ∈ Sl) e
          (List.replicate op.arity FoTy.nat) res := by
        rcases hkind with ⟨-, hrc⟩ | ⟨D, -, hrc, -, -⟩
        · exact ⟨.nat, rootFacts_of_check hrc⟩
        · exact ⟨.enum D, rootFacts_of_check hrc⟩
      obtain ⟨res, hrootF⟩ := hR
      have hmem : e ∈ (x :: xs).map (·.2.1) := List.mem_map.mpr ⟨_, he, rfl⟩
      have heInst : (e, ([] : Levels)) ∈ Inst := hseeds e hmem
      have hOkE : OkInCtor src ann Inst e [] := ⟨hrootF.ok.1, .inl hrootF.ok, heInst⟩
      let φ : LevelParam → Nat := fun _ => 0
      let ρ : BVarIdx → V := fun _ => empty
      obtain ⟨ci, hfr, hlr, htr⟩ := hrootF.stored
      obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored e hrootF.mem
      rw [hfr] at hf2
      cases hf2
      have hlv : LvAt φ (lpsOf e) [] := by
        change LvAt φ (lpsMap k.acc.env (keyMap k.rd) e) []
        rw [← hlps, hlr]
        intro i q hq
        simp at hq
      have hF0 := natFacts M hN φ
      have hchain : AppChain (M.cval (κ e) φ) (ns.map (litSet M φ)) := by
        obtain ⟨TT, hTT, hmemT⟩ := mem_key M hfr φ ρ
        rw [htr, ← hlen] at hTT
        exact appChain_of_fits _ _ hTT hmemT (fits_nats M hF0 κ _ ns ρ) (by simp)
          (fun b hb => by
            simp only [List.mem_map] at hb
            obtain ⟨_, _, rfl⟩ := hb
            simp [regime])
      unfold IxCC.Src.run
      cases hec : IxCC.Src.evalConst src fuel [] e with
      | ok f =>
        have hrelf := (allPK H fuel).evalConst [] e f φ hec hrootF.mem hOkE hlv
        exact (noTrapK H hO fuel).applyAll f _ _ _ hrelf (relSlots_lits hN φ ns) hchain
      | trap => exact absurd hec (noTrap_const H hO hrootF.mem hOkE hlv fuel)
      | timeout => simp
      | resource _ => simp
      | stuck => simp

end IxCC.Correct
