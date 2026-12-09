import IxCCCorrect.GroundArrayL
import IxCCCorrect.AdmitsKernel
import IxCCGrounding.NoTrapL
import IxCC.Ground.PipelineT

/-!
# The array grounding at `Nat` arguments never traps (`IxCCCorrect.GroundArrayLT`)

`GroundedNatAL` with the trap-free decisions (`GroundedStrict`: the strict `let` check, an
in-range theorem at every `getInternal` entry, the empty shape at every empty eliminator) gives a
root that never traps at any clock (`GroundedNatAL.noTrap`): the fundamental lemma at strict
(`fundHypsKS_of_groundCheckArrL_ctor`) with the closed trap origins (`trapOrigins_of_checkArrL`)
gives `noTrapK` on the `selEnv` model. `groundShapeCheckSrcAT_sound` gives both from production
`groundShapeCheckSrcAT`, and `groundShapeCheckSrcAT_noTrap` the conclusion on the kernel's
accepted environment, whose model the acceptance carries.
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
    · rename_i hl
      split at h
      · rename_i hlt
        split at h
        · rename_i hrec
          split at h
          · rename_i hcase
            cases h
            exact ⟨rfl, _, _, _, _, _, root, res, hr, hres, hG,
              ⟨hl, arrayLt_of_check hlt, emptyRecs_of_check hrec, emptyCases_of_check hcase⟩⟩
          · cases h
        · cases h
      · cases h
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

end IxCC.Correct
