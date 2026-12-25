import IxCC.Rt.Rc.Proof.StreamCells
import IxCC.Recheck.Rc.Proof.CellsBytesSound

/-! # End-to-End DR3 `StreamShell` (`--stream`) Soundness for Certified Counted Cells

Proves end-to-end `Src` (`CheckedProgram`) → `X86.ObjectEval.call` behavioural refinement for
both unoptimized (`runCellsStream`) and `--opt` + GC (`runOptCellsStream`) counted-cells DR3
streaming replay paths (`X86.Exe.StreamShell`, `ByteArray → ByteArray` and `ByteArray → Bool`/enum):

1. **Seeded FIR preservation (`seedStreamFir_sim`, `HasStreamSeed`, `boxRun_seeded_stream_sim`)**:
   proves that `seedStreamFir` preserves `Fir.run` at `rootFn` with exact clock (`Sim Eq id`),
   establishes `Fir.Shape.ValsOk` at `rootFn` for every `bs : List UInt8` across every round of
   `Cfg.Rc.NatCells.Box.run`, and proves `Box.run` preserves `Fir.run` on `[firByteArr bs]`.
2. **Front-end & replay decomposition (`runCellsStreamFront_parts`, `src_fir_stream_cells`,
   `runCellsStream_parts`, `runOptCellsStream_parts`)**: lifts `Src` → `Lam` → `Anf` →
   `Fir.lowerArr` → `FirOpt.runRaw` → `seedStreamFir` → `Box.run` → `plainLowerFir` on
   `srcByteArray?` (`[firByteArr bs]`).
3. **End-to-end x86-64 object soundness (`soundCellsStream_object_sim`,
   `soundOptCellsStream_object_sim`, `soundCellsStream_byteArray`,
   `soundOptCellsStream_byteArray`, `soundCellsStream_enum`, `soundOptCellsStream_enum`)**:
   proves that calling `a.backend.object` at `streamSymbol r.symbol` on a valid immortal
   `.packed .w8` `StaticArrCell` holding `bs` apart from the allocator (`StaticApart`):
   - refines `Src.run a.src k r.const [vBa]` end to end;
   - for `.packed .w8` `ByteArray` results (`arrRetKind rootFn = .packed .w8`), produces either
     `wOut = 1` (when `outBs = []`) or a live `.packed .w8` `ArrCell` in the final x86-64 memory
     `mOut` holding `outBs.map byteU64` (matching `StreamShell`'s `.byteArray` epilogue verbatim);
   - for field-less enumeration results (covering `Bool`), refines the viewed source observation
     via `Rt.readback` (`L.observe`). -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Sem (Result Behaviour ClockMono Sim Obs behaviour)
open IxCC.X86 (Driver Word Memory Core Linked LinkedAt)
open IxCC.X86.ObjectEval (Lifted call call_mono)
open IxCC.Xv.Stacking.Proof (EntryInv EntryBase mainReps wrapperArgs ArgsFit)
open IxCC.Rt.Proof (ownTables)
open IxCC.Rt.Rc.Array (ListLayout ArrCell StaticArrCell StaticApart)
open IxCC.Rt.Rc.Proof (byteU64 firByteArr CellsStreamOutput wrapCellsStreamProgram_spec
  wrapCellsStreamProgram_eval_transfer streamByteArrEntry_sim_fir_cells_out arrCell_of_lifted)
open IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Array IxCC.Cfg.Rc.Proof.Array.Cells

/-! ## Section 1: `seedStreamFir` Simulation & `HasStreamSeed` Invariant across `Box.run` -/

/-- Metadata and function-table preservation of `seedStreamFir`. -/
theorem seedStreamFir_meta (rootFn : Fir.FunId) (P : Fir.Program) :
    (seedStreamFir rootFn P).ctors = P.ctors ∧
    (seedStreamFir rootFn P).known = P.known ∧
    P.size ≤ (seedStreamFir rootFn P).size ∧
    ∀ g fd, P.fun? g = some fd → (seedStreamFir rootFn P).fun? g = some fd := by
  unfold seedStreamFir
  cases h0 : P.exports[0]? with
  | none => exact ⟨rfl, rfl, Nat.le_refl _, fun _ _ h => h⟩
  | some r0 =>
    cases hr : P.fun? rootFn with
    | none => exact ⟨rfl, rfl, Nat.le_refl _, fun _ _ h => h⟩
    | some rf =>
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hcond
        obtain ⟨⟨_, _⟩, hnone⟩ := hcond
        refine ⟨rfl, rfl, Nat.le_succ _, ?_⟩
        intro g fd hg
        show (P.funs.insert P.size _).get? g = some fd
        have hne : g ≠ P.size := fun heq => by
          subst heq
          exact absurd (hg.symm.trans hnone) (by simp)
        rw [Src.NatMap.get?_insert_ne _ _ hne]
        exact hg
      · exact ⟨rfl, rfl, Nat.le_refl _, fun _ _ h => h⟩

private theorem refines_match_s {r₁ r₂ : Result Fir.Val} {f₁ f₂ : Fir.Val → Result Fir.Val}
    (hr : Result.Refines Eq r₁ r₂)
    (hf : ∀ v, r₁ = .ok v → r₂ = .ok v → Result.Refines Eq (f₁ v) (f₂ v)) :
    Result.Refines Eq
      (match (generalizing := false) r₁ with
       | .ok v => f₁ v
       | .timeout => .timeout
       | .resource r => .resource r
       | .trap => .trap
       | .stuck => .stuck)
      (match (generalizing := false) r₂ with
       | .ok v => f₂ v
       | .timeout => .timeout
       | .resource r => .resource r
       | .trap => .trap
       | .stuck => .stuck) := by
  cases hr with
  | ok h => subst h; exact hf _ rfl rfl
  | stuck => exact .stuck
  | timeout => exact .timeout
  | trap => exact .trap
  | resource => exact .resource _

private theorem fir_evalRhs_ext {P Q : Fir.Program}
    (hct : Q.ctors = P.ctors) (hkn : Q.known = P.known)
    (ρ : Fir.Env) (r : Fir.Rhs) :
    Fir.evalRhs P ρ r = Fir.evalRhs Q ρ r := by
  cases r with
  | arg _ | ctor _ _ | call _ _ => rfl
  | proj _ _ _ => simp [Fir.evalRhs, hkn]
  | prim _ _ =>
    simp only [Fir.evalRhs]
    cases Fir.evalArgs ρ _ with
    | none => rfl
    | some _ => simp [Fir.primResult, Fir.boolVal, Fir.Program.ctorInfo?, hct, hkn]

private theorem fir_eval_ext_step {P Q : Fir.Program}
    (hct : Q.ctors = P.ctors) (hkn : Q.known = P.known)
    (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (Fir.evalCall P k g vs) (Fir.evalCall Q k g vs))
    (hSmall : ∀ k0, k = k0 + 1 → ∀ ρ J c,
      Result.Refines Eq (Fir.eval P k0 ρ J c) (Fir.eval Q k0 ρ J c)) :
    ∀ (m : Nat) (c : Fir.Code) (ρ : Fir.Env) (J : List Fir.JEntry),
      c.size + Fir.jweight J ≤ m →
      Result.Refines Eq (Fir.eval P k ρ J c) (Fir.eval Q k ρ J c) := by
  intro m
  induction m with
  | zero => intro c _ J hm; cases c <;> simp [Fir.Code.size] at hm
  | succ m ih =>
    intro c ρ J hm
    cases c with
    | bind x r body =>
      cases r with
      | call g as =>
        simp only [Fir.eval]
        cases Fir.evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          exact refines_match_s (hCall g vs) fun v _ _ =>
            ih body (ρ.insert x v) J (by simp [Fir.Code.size] at hm; omega)
      | arg a =>
        simp only [Fir.eval, fir_evalRhs_ext hct hkn]
        exact refines_match_s (Result.Refines.refl fun _ => rfl) fun v _ _ =>
          ih body (ρ.insert x v) J (by simp [Fir.Code.size] at hm; omega)
      | ctor ci as =>
        simp only [Fir.eval, fir_evalRhs_ext hct hkn]
        exact refines_match_s (Result.Refines.refl fun _ => rfl) fun v _ _ =>
          ih body (ρ.insert x v) J (by simp [Fir.Code.size] at hm; omega)
      | proj y ck i =>
        simp only [Fir.eval, fir_evalRhs_ext hct hkn]
        exact refines_match_s (Result.Refines.refl fun _ => rfl) fun v _ _ =>
          ih body (ρ.insert x v) J (by simp [Fir.Code.size] at hm; omega)
      | prim op as =>
        simp only [Fir.eval, fir_evalRhs_ext hct hkn]
        exact refines_match_s (Result.Refines.refl fun _ => rfl) fun v _ _ =>
          ih body (ρ.insert x v) J (by simp [Fir.Code.size] at hm; omega)
    | jp j ps rec b body =>
      simp only [Fir.eval]
      exact ih body ρ
        ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J)
        (by simp [Fir.Code.size, Fir.jweight, Fir.JEntry.weight] at hm ⊢; omega)
    | jmp j as =>
      simp only [Fir.eval]
      cases hlu : Fir.lookupJ j J with
      | none => exact .stuck
      | some er =>
        obtain ⟨e, rest⟩ := er
        cases Fir.evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          dsimp only
          split
          · cases hch : e.charged with
            | true =>
              simp only [↓reduceDIte]
              cases k with
              | zero => exact .timeout
              | succ k0 => exact hSmall k0 rfl _ _ _
            | false =>
              simp only [Bool.false_eq_true, ↓reduceDIte]
              have hw := Fir.lookupJ_weight j hlu
              simp only [Fir.JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hw
              exact ih e.body (Fir.bindAll e.env e.params vs) (e.after rest)
                (by rw [Fir.JEntry.jweight_after]; simp [Fir.Code.size] at hm; omega)
          · exact .stuck
    | case x alts d =>
      simp only [Fir.eval, hkn]
      cases ρ.get? x with
      | none => exact .stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact .stuck
        | some kv =>
          dsimp only
          have halts : ∀ (as' : List Fir.Alt),
              Fir.Code.altsSize as' + Fir.Code.optSize d + Fir.jweight J < m + 1 →
              Result.Refines Eq (Fir.evalAlts P k ρ J kv.1 as' d)
                (Fir.evalAlts Q k ρ J kv.1 as' d) := by
            intro as'
            induction as' with
            | nil =>
              intro ha
              unfold Fir.evalAlts
              cases d with
              | none => exact .stuck
              | some dc => exact ih dc ρ J (by simp [Fir.Code.altsSize, Fir.Code.optSize] at ha; omega)
            | cons alt rest iha =>
              intro ha
              cases alt with
              | mk key' body =>
                unfold Fir.evalAlts
                split
                · exact ih body ρ J (by simp [Fir.Code.altsSize] at ha; omega)
                · exact iha (by simp [Fir.Code.altsSize] at ha; have := Fir.Code.size_pos body; omega)
          exact halts alts (by simp [Fir.Code.size] at hm; omega)
    | ret a => simp only [Fir.eval]; exact Result.Refines.refl fun _ => rfl
    | tcall g as =>
      simp only [Fir.eval]
      cases Fir.evalArgs ρ as with
      | none => exact .stuck
      | some vs => exact hCall g vs
    | trap => simp only [Fir.eval]; exact .trap

private theorem fir_evalCall_ext {P Q : Fir.Program}
    (hct : Q.ctors = P.ctors) (hkn : Q.known = P.known)
    (hfun : ∀ g fd, P.fun? g = some fd → Q.fun? g = some fd) :
    ∀ k, (∀ g vs, Result.Refines Eq (Fir.evalCall P k g vs) (Fir.evalCall Q k g vs)) ∧
      (∀ ρ J c, Result.Refines Eq (Fir.eval P k ρ J c) (Fir.eval Q k ρ J c)) := by
  intro k
  induction k with
  | zero =>
    have hcall : ∀ g vs, Result.Refines Eq (Fir.evalCall P 0 g vs) (Fir.evalCall Q 0 g vs) := by
      intro g vs
      rw [Fir.evalCall_eq, Fir.evalCall_eq]
      cases hg : P.fun? g with
      | none => exact .stuck
      | some fd =>
        rw [hfun g fd hg]
        simp only [Result.ofOption, Result.bind_ok, Fir.callFun]
        split
        · exact .timeout
        · exact .stuck
    exact ⟨hcall, fun ρ J c => fir_eval_ext_step hct hkn 0 hcall (fun _ h => by cases h)
      (c.size + Fir.jweight J) c ρ J (Nat.le_refl _)⟩
  | succ k0 ih =>
    have hcall : ∀ g vs, Result.Refines Eq (Fir.evalCall P (k0 + 1) g vs)
        (Fir.evalCall Q (k0 + 1) g vs) := by
      intro g vs
      rw [Fir.evalCall_eq, Fir.evalCall_eq]
      cases hg : P.fun? g with
      | none => exact .stuck
      | some fd =>
        rw [hfun g fd hg]
        simp only [Result.ofOption, Result.bind_ok, Fir.callFun]
        split
        · exact ih.2 _ [] fd.body
        · exact .stuck
    exact ⟨hcall, fun ρ J c => fir_eval_ext_step hct hkn (k0 + 1) hcall
      (fun k' hk => by cases hk; exact ih.2) (c.size + Fir.jweight J) c ρ J (Nat.le_refl _)⟩

/-- `seedStreamFir` preserves `Fir.run` at every function and argument list with exact clock. -/
theorem seedStreamFir_sim (rootFn : Fir.FunId) (P : Fir.Program) (g : Fir.FunId)
    (vs : List Fir.Val) :
    Sim Eq id (fun k => Fir.run P k g vs) (fun k => Fir.run (seedStreamFir rootFn P) k g vs) := by
  obtain ⟨hct, hkn, _, hfun⟩ := seedStreamFir_meta rootFn P
  have href : ∀ k, Result.Refines Eq (Fir.run P k g vs) (Fir.run (seedStreamFir rootFn P) k g vs) :=
    fun k => (fir_evalCall_ext hct hkn hfun k).1 g vs
  refine ⟨fun k _ => ⟨k, href k⟩, fun k hk => ?_⟩
  have h := href k
  dsimp only [id] at hk
  rw [hk] at h
  generalize hq : Fir.run (seedStreamFir rootFn P) k g vs = q at h
  cases h with
  | timeout => exact .inl rfl
  | resource fl => exact .inr ⟨fl, rfl⟩

/-- Program invariant certifying the presence of the synthetic `.packed .w8` seed caller
`v0 := arrReplicate 1 255; v1 := call rootFn [v0]; ...` across `Box.run` and `AlphaRename.run`. -/
def HasStreamSeed (rootFn : Fir.FunId) (Q : Fir.Program) : Prop :=
  ∃ seedFn seedFun v0 v1 k,
    Q.fun? seedFn = some seedFun ∧
    seedFun.params = [] ∧
    seedFun.body =
      .bind v0 (.prim (.arr .replicate) [.lit (.nat 1), .lit (.nat 255)])
        (.bind v1 (.call rootFn [.var v0]) k)

/-- `seedStreamFir` establishes `HasStreamSeed rootFn` whenever `P.exports[0]? = some rootFn`,
`P.fun? rootFn = some rf` with `rf.params.length = 1`, and `P.fun? P.size = none`. -/
theorem hasStreamSeed_seedStreamFir {rootFn : Fir.FunId} {P : Fir.Program} {rf : Fir.Fun}
    (hex0 : P.exports[0]? = some rootFn) (hrf : P.fun? rootFn = some rf)
    (hpar1 : rf.params.length = 1) (hfresh : P.fun? P.size = none) :
    HasStreamSeed rootFn (seedStreamFir rootFn P) := by
  unfold seedStreamFir
  rw [hex0, hrf]
  have hcond : (rootFn == rootFn && rf.params.length == 1 && (P.fun? P.size).isNone) = true := by
    simp [hpar1, hfresh]
  simp only [hcond, ↓reduceIte]
  refine ⟨P.size,
    { key := rf.key
      params := []
      body := .bind 0 (.prim (.arr .replicate) [.lit (.nat 1), .lit (.nat 255)])
        (.bind 1 (.call rootFn [.var 0]) (.ret (.var 1)))
      vars := 2
      joins := 0 },
    0, 1, .ret (.var 1), ?_, rfl, rfl⟩
  show (P.funs.insert P.size _).get? P.size = some _
  exact Src.NatMap.get?_insert_self P.funs P.size _

/-- Any shape `σ` certified for `.prim (.arr .replicate) [.lit (.nat 1), .lit (.nat 255)]` accepts
`firByteArr bs` for every `bs : List UInt8`. -/
theorem valOk_of_rhsOk_replicate255 {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {σ : Shape.Shape}
    (h : Fir.Shape.RhsOk P cert fs (.prim (.arr .replicate) [.lit (.nat 1), .lit (.nat 255)]) σ)
    (bs : List UInt8) :
    Fir.Shape.ValOk cert Fir.Shape.arrEnc σ (firByteArr bs) := by
  generalize hr : (Fir.Rhs.prim (.arr .replicate) [.lit (.nat 1), .lit (.nat 255)]) = r at h
  induction h with
  | arg _ | ctorData _ _ _ | ctorEnum _ _ | ctorFn _ | ctorAny
  | projData _ _ _ _ | projNatLt _ _ | projNat _ _ | projAny
  | arrOfList _ _ _ _ _ | arrToList _ _ _ _ _ | call _ => cases hr
  | primAny => exact .any _
  | primBool hbp _ _ _ _ _ =>
    cases hr
    simp [Fir.Shape.isBoolPrim] at hbp
  | prim _ hprim =>
    cases hr
    cases hprim with
    | natAny _ => exact .any _
  | arr hargs harr =>
    cases hr
    cases harr with
    | replicate hle =>
      cases hargs with
      | cons _ hrest =>
        cases hrest with
        | cons ha2 _ =>
          cases ha2 with
          | nat h256 =>
            refine .arr (xs := bs.map fun b => Fir.Val.lit (.nat b.toNat)) ?_ ?_ (fun _ hm => by cases hm)
            · simp [Fir.Shape.arrEnc, Fir.Val.asArr, firByteArr, Fir.arrInfo]
            · intro x hx
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
              exact Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert _ _ _ hle
                (Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert (.natLt 256) _ _ h256
                  (.natLt b.toNat_lt))
    | arrAny _ _ _ _ =>
      refine .arr (xs := bs.map fun b => Fir.Val.lit (.nat b.toNat)) ?_ (fun _ _ => .any _)
        (fun _ hm => by cases hm)
      simp [Fir.Shape.arrEnc, Fir.Val.asArr, firByteArr, Fir.arrInfo]
    | any => exact .any _
  | weaken _ hle ih =>
    exact Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert _ _ _ hle (ih hr)

/-- Any certified call `RhsOk ... (.call g args) σ` implies `ArgsOk fs args (cert.fn g).params`. -/
theorem argsOk_of_rhsOk_call {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {g : Fir.FunId} {args : List Fir.Arg} {σ : Shape.Shape}
    (h : Fir.Shape.RhsOk P cert fs (.call g args) σ) :
    Fir.Shape.ArgsOk fs args (cert.fn g).params := by
  generalize hr : Fir.Rhs.call g args = r at h
  induction h with
  | call hargs => cases hr; exact hargs
  | weaken _ _ ih => exact ih hr
  | _ => cases hr

/-- A `HasStreamSeed rootFn Q` witness plus `arrLayoutOk (plainLowerFir Q) L = true` yields
`ValsOk L.cert arrEnc (L.cert.fn rootFn).params [firByteArr bs]` for every `bs`, and proves the
seed variable `v0` is never bounded below `2^64`. -/
theorem valsOk_of_hasStreamSeed {rootFn : Fir.FunId} {Q : Fir.Program} {L : Cfg.Rc.Raw.ArrLayout}
    (hseed : HasStreamSeed rootFn Q)
    (hL : Cfg.Rc.Raw.arrLayoutOk (Own.Plain.plainLowerFir Q) L = true) :
    (∀ bs : List UInt8,
      Fir.Shape.ValsOk L.cert Fir.Shape.arrEnc (L.cert.fn rootFn).params [firByteArr bs]) ∧
    ∃ seedFn seedFun v0 v1 k,
      Q.fun? seedFn = some seedFun ∧
      seedFun.params = [] ∧
      seedFun.body =
        .bind v0 (.prim (.arr .replicate) [.lit (.nat 1), .lit (.nat 255)])
          (.bind v1 (.call rootFn [.var v0]) k) ∧
      ((L.cert.fn seedFn).var v0).le (.natLt (2 ^ 64)) = false := by
  obtain ⟨seedFn, seedFun, v0, v1, k, hfun, hps, hbody⟩ := hseed
  have hchk := (Cfg.Rc.Proof.Array.arrLayoutOk_parts hL).checked
  obtain ⟨hfn, hpb, hF⟩ := Cfg.Rc.NatCells.Box.plainLowerFir_fun? Q seedFn
  have hfun' : (Own.Plain.plainLowerFir Q).fun? seedFn = some (hfn seedFun) := by
    rw [hF, hfun]; rfl
  have hcode := (hchk.funs seedFn (hfn seedFun) hfun').2
  rw [(hpb seedFun).2, hbody] at hcode
  cases hcode with
  | bind hRhs0 hcode1 =>
    cases hcode1 with
    | bind hRhs1 _ =>
      have hv0 : ∀ bs : List UInt8,
          Fir.Shape.ValOk L.cert Fir.Shape.arrEnc ((L.cert.fn seedFn).var v0) (firByteArr bs) :=
        valOk_of_rhsOk_replicate255 hRhs0
      have hnotLt : ((L.cert.fn seedFn).var v0).le (.natLt (2 ^ 64)) = false := by
        cases hle : ((L.cert.fn seedFn).var v0).le (.natLt (2 ^ 64)) with
        | false => rfl
        | true =>
          have hbad := Fir.Proof.Shape.leSound Fir.Shape.arrEnc L.cert _ _ (firByteArr []) hle (hv0 [])
          cases hbad
      have hargs := argsOk_of_rhsOk_call hRhs1
      generalize hpsEq : (L.cert.fn rootFn).params = ps at hargs ⊢
      cases hargs with
      | cons ha0 hnil =>
        cases hnil with
        | nil =>
          cases ha0 with
          | var hle0 =>
            refine ⟨fun bs => .cons
              (Fir.Proof.Shape.leSound Fir.Shape.arrEnc L.cert _ _ _ hle0 (hv0 bs)) .nil,
              seedFn, seedFun, v0, v1, k, hfun, hps, hbody, hnotLt⟩

private theorem boxProg_preserves_hasStreamSeed_at {rootFn : Fir.FunId} {Q : Fir.Program}
    {L : Cfg.Rc.Raw.ArrLayout} (hseed : HasStreamSeed rootFn Q)
    (hL : Cfg.Rc.Raw.arrLayoutOk (Own.Plain.plainLowerFir Q) L = true) :
    HasStreamSeed rootFn (Cfg.Rc.NatCells.Box.boxProg Q L) := by
  obtain ⟨_, seedFn, seedFun, v0, v1, k, hfun, hps, hbody, hnotLt⟩ :=
    valsOk_of_hasStreamSeed hseed hL
  let F := Own.Plain.plainLowerFir Q
  let st := Cfg.Rc.NatCells.Box.roundState F L Q
  have hstCert := Cfg.Rc.NatCells.Box.roundState_cert F L Q
  have hW0 : st.2.1.mem seedFn v0 = false := by
    cases hm : st.2.1.mem seedFn v0 with
    | false => rfl
    | true => exact absurd (hstCert.2.1 seedFn v0 hm) (by rw [hnotLt]; decide)
  have hbf := Cfg.Rc.NatCells.Box.boxFun_fst F st.1 st.2.1 seedFn seedFun
    st.2.2.1 st.2.2.2.1 st.2.2.2.2
  let c : Cfg.Rc.NatCells.Box.Ctx :=
    { F, L := st.1, W := st.2.1, f := seedFn, shapes := Cfg.Rc.NatCells.regShapes st.1 seedFn seedFun,
      U := st.2.2.1, H := st.2.2.2.1, promote := st.2.2.2.2 }
  have hfunBox : (Cfg.Rc.NatCells.Box.boxProg Q L).fun? seedFn =
      some (Cfg.Rc.NatCells.Box.boxFun F st.1 st.2.1 seedFn seedFun
        st.2.2.1 st.2.2.2.1 st.2.2.2.2).1 := by
    rw [Cfg.Rc.NatCells.Box.boxProg_fun?, hfun]; rfl
  have hpsBox : (Cfg.Rc.NatCells.Box.boxFun F st.1 st.2.1 seedFn seedFun
      st.2.2.1 st.2.2.2.1 st.2.2.2.2).1.params = [] := by
    rw [hbf.1, hps]
  have hbodyBox : ∃ v1' k', (Cfg.Rc.NatCells.Box.boxFun F st.1 st.2.1 seedFn seedFun
      st.2.2.1 st.2.2.2.1 st.2.2.2.2).1.body =
      .bind v0 (.prim (.arr .replicate) [.lit (.nat 1), .lit (.nat 255)])
        (.bind v1' (.call rootFn [.var v0]) k') := by
    rw [hbf.2, hbody]
    let base := max seedFun.vars (Own.Plain.NatDemand.freshBase seedFun)
    change ∃ v1' k', (Cfg.Rc.NatCells.Box.boxCode c [] _ base).1 = _
    unfold Cfg.Rc.NatCells.Box.boxCode
    cases hpr : c.promote with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Cfg.Rc.NatCells.Box.boxCodeCore,
        Cfg.Rc.NatCells.Box.boxBind]
      have hba1 : ∀ ts n, Cfg.Rc.NatCells.Box.boxArgs c ts [.lit (.nat 1), .lit (.nat 255)] n =
          ([], [.lit (.nat 1), .lit (.nat 255)], n) := fun ts n => by
        simp [Cfg.Rc.NatCells.Box.boxArgs, Cfg.Rc.NatCells.Box.coerceIf,
          Cfg.Rc.NatCells.Box.Ctx.isW]
      have hau : ∀ k0 n, Cfg.Rc.NatCells.Box.arrUnbox c k0 .replicate
          [.lit (.nat 1), .lit (.nat 255)] n = ([], [.lit (.nat 1), .lit (.nat 255)], n) := by
        intro k0 n
        unfold Cfg.Rc.NatCells.Box.arrUnbox
        split
        · have hnu : c.needsUnbox (.lit (.nat 255)) = false := by
            simp [Cfg.Rc.NatCells.Box.Ctx.needsUnbox, Cfg.Rc.WordDefs.packedValueOk,
              Cfg.Rc.WordDefs.wordArg]
          simp [hnu, Cfg.Rc.NatCells.Box.coerceIf]
        · rfl
      have hba2 : ∀ ts n, Cfg.Rc.NatCells.Box.boxArgs c ts [.var v0] n =
          ([], [.var v0], n) := fun ts n => by
        simp [Cfg.Rc.NatCells.Box.boxArgs, Cfg.Rc.NatCells.Box.coerceIf,
          Cfg.Rc.NatCells.Box.Ctx.isW, c, hW0]
      rw [hba1, hau, hba2]
      dsimp only
      simp only [List.nil_append, Cfg.Rc.NatCells.Box.wrap, List.foldr_cons, List.foldr_nil]
      split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    | true =>
      simp only [↓reduceIte, Cfg.Rc.NatCells.Box.unboxCode]
      have hnpu : c.needsParamUnbox (.var v0) = false := by
        unfold Cfg.Rc.NatCells.Box.Ctx.needsParamUnbox
        change (!Cfg.Rc.WordDefs.wordArg st.2.1 seedFn (.var v0) &&
          ((st.1.cert.fn seedFn).var v0).le (.natLt (2 ^ 64))) = false
        rw [hstCert.1, hnotLt, Bool.and_false]
      have hua : ∀ (hoisted : Src.NatMap Fir.Var) ts n,
          Cfg.Rc.NatCells.Box.unboxArgs c hoisted ts [.var v0] n = ([], [.var v0], n) := by
        intro hoisted ts n
        simp [Cfg.Rc.NatCells.Box.unboxArgs, hnpu]
      rw [hua]
      dsimp only
      simp only [List.nil_append, Cfg.Rc.NatCells.Box.wrap, List.foldr_cons, List.foldr_nil]
      exact ⟨_, _, rfl⟩
  obtain ⟨v1', k', hbd'⟩ := hbodyBox
  exact ⟨seedFn, _, v0, v1', k', hfunBox, hpsBox, hbd'⟩

private theorem boxProg_preserves_hasStreamSeed {rootFn : Fir.FunId} {Q : Fir.Program}
    (hseed : HasStreamSeed rootFn Q) :
    HasStreamSeed rootFn (Cfg.Rc.NatCells.Box.boxProg Q
      (Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q))) := by
  unfold Cfg.Rc.ArrayNative.verifiedArrLayoutCells
  dsimp only
  split
  · rename_i hL
    exact boxProg_preserves_hasStreamSeed_at hseed hL
  · rw [Cfg.Rc.NatCells.Box.boxProg_trivial]
    exact hseed

private theorem litProg_preserves_hasStreamSeed (F : Fir.Program) (L : Cfg.Rc.Raw.ArrLayout)
    (W : Cfg.Rc.WordDefs.WordDefs) {rootFn : Fir.FunId} {Q : Fir.Program}
    (hseed : HasStreamSeed rootFn Q) :
    HasStreamSeed rootFn (Cfg.Rc.NatCells.Box.litProg F L W Q) := by
  obtain ⟨seedFn, seedFun, v0, v1, k, hfun, hps, hbody⟩ := hseed
  have hfunLit : (Cfg.Rc.NatCells.Box.litProg F L W Q).fun? seedFn =
      some (Cfg.Rc.NatCells.Box.litFun F L W seedFn seedFun).1 := by
    rw [Cfg.Rc.NatCells.Box.litProg_fun?, hfun]; rfl
  have hbodyLit : ∃ k', (Cfg.Rc.NatCells.Box.litFun F L W seedFn seedFun).1.body =
      .bind v0 (.prim (.arr .replicate) [.lit (.nat 1), .lit (.nat 255)])
        (.bind v1 (.call rootFn [.var v0]) k') := by
    unfold Cfg.Rc.NatCells.Box.litFun
    dsimp only
    rw [hbody]
    simp only [Cfg.Rc.NatCells.Box.litCode, Cfg.Rc.NatCells.Box.litBind]
    have hbl1 : Cfg.Rc.NatCells.Box.bigLit (.lit (.nat 1)) = false := by
      simp [Cfg.Rc.NatCells.Box.bigLit, Rt.natWord, Rt.natLimit]
    have hbl255 : Cfg.Rc.NatCells.Box.bigLit (.lit (.nat 255)) = false := by
      simp [Cfg.Rc.NatCells.Box.bigLit, Rt.natWord, Rt.natLimit]
    have hblv0 : Cfg.Rc.NatCells.Box.bigLit (.var v0) = false := rfl
    have hla1 : ∀ ts n, Cfg.Rc.NatCells.Box.litArgs ts [.lit (.nat 1), .lit (.nat 255)] n =
        ([], [.lit (.nat 1), .lit (.nat 255)], n) := fun ts n => by
      simp [Cfg.Rc.NatCells.Box.litArgs, Cfg.Rc.NatCells.Box.coerceIf, hbl1, hbl255]
    have hla2 : ∀ ts n, Cfg.Rc.NatCells.Box.litArgs ts [.var v0] n = ([], [.var v0], n) :=
      fun ts n => by simp [Cfg.Rc.NatCells.Box.litArgs, Cfg.Rc.NatCells.Box.coerceIf, hblv0]
    rw [hla1, hla2]
    dsimp only
    simp only [List.nil_append, Cfg.Rc.NatCells.Box.wrap, List.foldr_cons, List.foldr_nil]
    exact ⟨_, rfl⟩
  obtain ⟨k', hbd'⟩ := hbodyLit
  exact ⟨seedFn, (Cfg.Rc.NatCells.Box.litFun F L W seedFn seedFun).1, v0, v1, k',
    hfunLit, hps, hbd'⟩

private theorem alphaRename_preserves_hasStreamSeed {rootFn : Fir.FunId} {Q : Fir.Program}
    (hseed : HasStreamSeed rootFn Q) :
    HasStreamSeed rootFn (Own.Plain.AlphaRename.run Q) := by
  obtain ⟨seedFn, seedFun, v0, v1, k, hfun, hps, hbody⟩ := hseed
  have hfun' : (Own.Plain.AlphaRename.run Q).fun? seedFn =
      some (Own.Plain.AlphaRename.renameFun seedFn seedFun) := by
    rw [Own.Plain.AlphaRename.run_fun?, hfun]; rfl
  unfold Own.Plain.AlphaRename.renameFun at hfun'
  split at hfun'
  · rw [hps, hbody] at hfun'
    simp only [Own.Plain.AlphaRename.allocParams, Own.Plain.AlphaRename.renCode,
      Own.Plain.AlphaRename.renRhs, Own.Plain.AlphaRename.renArgs,
      Own.Plain.AlphaRename.renArg, List.map_cons, List.map_nil] at hfun'
    have hget : (Src.NatMap.insert .leaf v0 0).getD v0 0 = 0 := by
      simp [Src.NatMap.getD, Src.NatMap.get?_insert_self]
    rw [hget] at hfun'
    exact ⟨seedFn, _, 0, 1, _, hfun', rfl, rfl⟩
  · exact ⟨seedFn, seedFun, v0, v1, k, hfun', hps, hbody⟩

private theorem boxRound_seeded_stream_sim {rootFn : Fir.FunId} {Q : Fir.Program}
    (hseed : HasStreamSeed rootFn Q) (bs : List UInt8) :
    Sim Eq id
      (fun k => Fir.run Q k rootFn [firByteArr bs])
      (fun k => Fir.run (Cfg.Rc.NatCells.Box.round Q).1 k rootFn [firByteArr bs]) ∧
    HasStreamSeed rootFn (Cfg.Rc.NatCells.Box.round Q).1 := by
  have s1 : Sim Eq id (fun k => Fir.run Q k rootFn [firByteArr bs])
      (fun k => Fir.run (Cfg.Rc.NatCells.Box.boxProg Q
        (Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q))) k rootFn [firByteArr bs]) := by
    unfold Cfg.Rc.ArrayNative.verifiedArrLayoutCells
    dsimp only
    split
    · rename_i hL
      refine Cfg.Rc.NatCells.Box.sim_of_soe fun k => ?_
      rw [← Own.Plain.FirOpt.run_plainLowerFir Q k rootFn [firByteArr bs]]
      exact Cfg.Rc.NatCells.Box.call_sim (Cfg.Rc.NatCells.Box.roundEnv Q _ hL) k rootFn
        [firByteArr bs] ((valsOk_of_hasStreamSeed hseed hL).1 bs)
    · rw [Cfg.Rc.NatCells.Box.boxProg_trivial]
      exact Cfg.Rc.NatCells.Box.sim_of_soe fun _ => Cfg.Rc.NatCells.Box.SoE.refl _
  let st := Cfg.Rc.NatCells.Box.roundState (Own.Plain.plainLowerFir Q)
    (Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q)) Q
  have s2 := Cfg.Rc.NatCells.Box.sim_of_soe fun k =>
    Cfg.Rc.NatCells.Box.litCall_sim
      (Cfg.Rc.NatCells.Box.litEnv (Own.Plain.plainLowerFir Q) st.1 st.2.1
        (Cfg.Rc.NatCells.Box.boxProg Q
          (Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q))))
      k rootFn [firByteArr bs]
  refine ⟨(Sim.comp (Fir.run_mono (Cfg.Rc.NatCells.Box.round Q).1 rootFn [firByteArr bs]) s1 s2).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2, ?_⟩
  exact litProg_preserves_hasStreamSeed _ st.1 st.2.1 (boxProg_preserves_hasStreamSeed hseed)

/-- Call-level simulation for `Cfg.Rc.NatCells.Box.run` at the seeded internal stream root
`rootFn` on `[firByteArr bs]` for every `bs : List UInt8`. -/
theorem boxRun_seeded_stream_sim {rootFn : Fir.FunId} {Q : Fir.Program}
    (hseed : HasStreamSeed rootFn Q) (bs : List UInt8) :
    Sim Eq id
      (fun k => Fir.run Q k rootFn [firByteArr bs])
      (fun k => Fir.run (Cfg.Rc.NatCells.Box.run Q) k rootFn [firByteArr bs]) := by
  unfold Cfg.Rc.NatCells.Box.run
  suffices h : ∀ fuel (P : Fir.Program), HasStreamSeed rootFn P →
      Sim Eq id (fun k => Fir.run P k rootFn [firByteArr bs])
        (fun k => Fir.run (Cfg.Rc.NatCells.Box.run.go fuel P) k rootFn [firByteArr bs]) from
    h 4 Q hseed
  intro fuel
  induction fuel with
  | zero => intro P _; exact Cfg.Rc.NatCells.Box.sim_of_soe fun _ => Cfg.Rc.NatCells.Box.SoE.refl _
  | succ fuel ih =>
    intro P hP
    unfold Cfg.Rc.NatCells.Box.run.go
    dsimp only
    split
    · obtain ⟨s1, hseed1⟩ := boxRound_seeded_stream_sim hP bs
      have s2 : Sim Eq id (fun k => Fir.run P k rootFn [firByteArr bs])
          (fun k => Fir.run (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round P).1) k
            rootFn [firByteArr bs]) :=
        (Sim.comp (Fir.run_mono _ rootFn [firByteArr bs]) s1
          (Own.Plain.AlphaRename.run_call_sim (Cfg.Rc.NatCells.Box.round P).1 rootFn [firByteArr bs])).mono
          fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
      have s3 := ih _ (alphaRename_preserves_hasStreamSeed hseed1)
      exact (Sim.comp (Fir.run_mono _ rootFn [firByteArr bs]) s2 s3).mono
        fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
    · exact Cfg.Rc.NatCells.Box.sim_of_soe fun _ => Cfg.Rc.NatCells.Box.SoE.refl _

/-! ## Section 2: `runCellsStreamFront`, `runCellsStream`, `runOptCellsStream` Decomposition -/

/-- Full step-by-step witness of an accepted `runCellsStreamFront` replay. -/
structure CellsStreamFrontParts (cfg : Config) (P : Src.Program) (c : CellsCert)
    (E : List NatLib.Entry) (nUser : Nat) (diags : List (Option Lam.Prim × String))
    (ll : ListLayout) (f : CellsFront) (rootFn : Fir.FunId) : Prop where
  front : Recheck.front cfg P c.base = .ok (f.src, f.checked)
  erase : ∃ st, Lam.erase f.src f.checked = .ok (f.lam, st)
  anf : Recheck.anfOf c.base f.src f.lam Recheck.NatCells.cellsMaxBackWork = .ok f.anf
  fir : Fir.lowerArr f.anf = .ok f.rawFir
  rawOptExp0 : (Own.Plain.FirOpt.runRaw cfg.copyGate f.rawFir).exports[0]? = some rootFn
  rawOptParam1 : ∃ rf, (Own.Plain.FirOpt.runRaw cfg.copyGate f.rawFir).fun? rootFn = some rf ∧
    rf.params.length = 1
  rawOptFresh : (Own.Plain.FirOpt.runRaw cfg.copyGate f.rawFir).fun?
    (Own.Plain.FirOpt.runRaw cfg.copyGate f.rawFir).size = none
  optFirEq : f.optFir = seedStreamFir rootFn (Own.Plain.FirOpt.runRaw cfg.copyGate f.rawFir)
  boxedFirEq : f.boxedFir = Cfg.Rc.NatCells.Box.run f.optFir
  firEq : f.fir = Own.Plain.plainLowerFir f.boxedFir
  admit : Own.Plain.Certificate.admitNatCells f.fir c.own = .ok f.admittedOwn
  generate : Cfg.Rc.generate f.fir f.admittedOwn.bodies = some f.cfg
  scopedOk : Cfg.Rc.checkScopedProgramN true f.fir f.admittedOwn.bodies f.cfg
    f.admittedOwn.borrows f.admittedOwn.uniqs = true
  slowChecked : NatLib.slowChecked f.fir E nUser diags = .ok f.slow
  lowerPublic : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } f.fir f.admittedOwn.bodies
    f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs ll true f.slow = .ok f.lowered
  entriesEq : f.natLibEntries = E
  nUserEq : f.nUser = nUser

/-- Unpack an accepted `runCellsStreamFront` into every front-half step equation. -/
theorem runCellsStreamFront_parts {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {f : CellsFront} {rootFn : Fir.FunId}
    (h : runCellsStreamFront cfg P c E nUser diags ll = .ok (f, rootFn)) :
    CellsStreamFrontParts cfg P c E nUser diags ll f rootFn := by
  unfold runCellsStreamFront at h
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hfr : Recheck.front cfg P c.base with
  | error e => simp [hfr] at h
  | ok sc =>
    obtain ⟨src, checked⟩ := sc
    simp only [hfr] at h
    cases her : Lam.erase src checked with
    | error e => simp [her] at h
    | ok ls =>
      obtain ⟨lam, st⟩ := ls
      simp only [her] at h
      cases hanf : Recheck.anfOf c.base src lam Recheck.NatCells.cellsMaxBackWork with
      | error e => simp [hanf] at h
      | ok anf =>
        simp only [hanf] at h
        cases hfir : Fir.lowerArr anf with
        | error e => simp [hfir] at h
        | ok rawFir =>
          simp only [hfir] at h
          cases hex0 : (Own.Plain.FirOpt.runRaw cfg.copyGate rawFir).exports[0]? with
          | none => simp [hex0] at h
          | some r0 =>
            simp only [hex0] at h
            cases hcond : (((Own.Plain.FirOpt.runRaw cfg.copyGate rawFir).fun? r0).map
                (·.params.length) == some 1 &&
                ((Own.Plain.FirOpt.runRaw cfg.copyGate rawFir).fun?
                  (Own.Plain.FirOpt.runRaw cfg.copyGate rawFir).size).isNone) with
            | false => simp [hcond] at h
            | true =>
              simp only [hcond, ↓reduceIte] at h
              simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hcond
              obtain ⟨hpar1Opt, hfresh⟩ := hcond
              have hpar1 : ∃ rf, (Own.Plain.FirOpt.runRaw cfg.copyGate rawFir).fun? r0 = some rf ∧
                  rf.params.length = 1 := by
                cases hrf : (Own.Plain.FirOpt.runRaw cfg.copyGate rawFir).fun? r0 with
                | none => simp [hrf] at hpar1Opt
                | some rf =>
                  rw [hrf] at hpar1Opt
                  simp only [Option.map_some, Option.some.injEq] at hpar1Opt
                  exact ⟨rf, rfl, hpar1Opt⟩
              generalize hopt : seedStreamFir r0 (Own.Plain.FirOpt.runRaw cfg.copyGate rawFir) = optFir at h
              generalize hbox : Cfg.Rc.NatCells.Box.run optFir = boxedFir at h
              generalize hfirE : Own.Plain.plainLowerFir boxedFir = fir at h
              cases hadm : Own.Plain.Certificate.admitNatCells fir c.own with
              | error e => simp [hadm] at h
              | ok admittedOwn =>
                simp only [hadm] at h
                cases hgen : Cfg.Rc.generate fir admittedOwn.bodies with
                | none => simp [hgen] at h
                | some cand =>
                  simp only [hgen] at h
                  cases hsc : Cfg.Rc.checkScopedProgramN true fir admittedOwn.bodies cand
                      admittedOwn.borrows admittedOwn.uniqs with
                  | false => simp [hsc] at h
                  | true =>
                    simp only [hsc, ↓reduceIte] at h
                    cases hslow : NatLib.slowChecked fir E nUser diags with
                    | error e => simp [hslow] at h
                    | ok slow =>
                      simp only [hslow] at h
                      cases hlow : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } fir
                          admittedOwn.bodies cand admittedOwn.borrows admittedOwn.uniqs
                          ll true slow with
                      | error e => simp [hlow] at h
                      | ok lowered =>
                        simp only [hlow, Except.ok.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        exact
                          { front := hfr
                            erase := ⟨st, her⟩
                            anf := hanf
                            fir := hfir
                            rawOptExp0 := hex0
                            rawOptParam1 := hpar1
                            rawOptFresh := hfresh
                            optFirEq := hopt.symm
                            boxedFirEq := hbox.symm
                            firEq := hfirE.symm
                            admit := hadm
                            generate := hgen
                            scopedOk := hsc
                            slowChecked := hslow
                            lowerPublic := hlow
                            entriesEq := rfl
                            nUserEq := rfl }

/-- Extract `CellsAdmission` from an accepted `runCellsStreamFront`. -/
theorem runCellsStreamFront_admission {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {f : CellsFront} {rootFn : Fir.FunId}
    (h : runCellsStreamFront cfg P c E nUser diags ll = .ok (f, rootFn)) :
    ∃ main pairs functions,
      CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs
        ll f.slow main pairs functions :=
  CellsAdmission.of_lowerPublic (runCellsStreamFront_parts h).lowerPublic

private theorem forall2_getElem?_zero_s {α β : Type} {R : α → β → Prop} {xs : List α}
    {ys : List β} (h : Lam.Erase.Proof.Forall2 R xs ys) {a : α} (ha : xs[0]? = some a) :
    ∃ b, ys[0]? = some b ∧ R a b := by
  cases h with
  | nil => simp at ha
  | cons hab _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    exact ⟨_, rfl, hab⟩

private theorem valCanonical_firByteArr (F : Fir.Program) (bs : List UInt8) :
    Own.Plain.ProjHoist.ValCanonical F (firByteArr bs) := by
  refine .ctor (by simp [Fir.arrInfo, Fir.CtorInfo.arity]) (Or.inl rfl) ?_
  intro v hv
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
  exact .lit (.nat b.toNat)

/-- **DR3 `--stream` `Src` → `f.fir` refinement on `srcByteArray?` (`[firByteArr bs]`)**. -/
theorem src_fir_stream_cells {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {f : CellsFront} {rootFn : Fir.FunId}
    (hf : runCellsStreamFront cfg P c E nUser diags ll = .ok (f, rootFn))
    {r : Root} {ids : Exe.ByteArrayIds}
    (hsrc0 : f.src.roots[0]? = some (r.addr, r.const))
    (hids : Exe.rootByteArrayIds? f.src r = some ids)
    {vBa : Src.Value} {bs : List UInt8}
    (hvr : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G vBa
      (Anf.lamOfFO (anfByteArr bs))) :
    Behaviour.Refines (SourceArrFirWitness f.anf)
      (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsCells f.src f.checked))
      (behaviour fun k => Fir.run f.fir k rootFn [firByteArr bs]) := by
  have fp := runCellsStreamFront_parts hf
  obtain ⟨st, herase⟩ := fp.erase
  obtain ⟨_, hdecl1⟩ := rootByteArrayIds?_spec hids
  -- 1. Src → Lam
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  have hmap0 : (f.src.roots.map (·.2))[0]? = some r.const := by simp [hsrc0]
  obtain ⟨gLam, hlam0, hsimLam⟩ := forall2_getElem?_zero_s hF2 hmap0
  have hSrcLamSim : Sim (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G) id
      (fun k => Src.run f.src k r.const [vBa])
      (fun k => Lam.run f.lam k gLam [Anf.lamOfFO (anfByteArr bs)]) :=
    hsimLam [vBa] [Anf.lamOfFO (anfByteArr bs)] (.cons (hvr G) .nil)
  have hSrcLamRef : Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsCells f.src f.checked))
      (Anf.lamBehavAt f.lam 0 [Anf.lamOfFO (anfByteArr bs)]) := by
    have hbeh := (hSrcLamSim.map_eq (g₁ := srcObsCells f.src f.checked) (g₂ := Lam.Erase.Proof.obsV)
      fun _ _ h => Lam.Erase.Proof.vr_obs h).refines
      (ClockMono.bind (Src.run_mono f.src r.const [vBa]) fun _ => ClockMono.const _)
      (ClockMono.bind (Lam.run_mono (P := f.lam) gLam [Anf.lamOfFO (anfByteArr bs)]) fun _ => ClockMono.const _)
    unfold Anf.lamBehavAt Anf.lamRunAt
    simp only [hlam0]
    exact hbeh
  -- 2. Lam → Anf
  obtain ⟨pre, hpre, hcl⟩ := anfOf_ok fp.anf
  obtain ⟨decl, hdecl, hclos⟩ := closuresOf_ok hcl
  have hfoList : ∀ v ∈ [anfByteArr bs], Anf.isFirstOrderVal v = true := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact isFirstOrderVal_anfByteArr bs
  have hLamPre : Behaviour.Refines Eq
      (Anf.lamBehavAt f.lam 0 [Anf.lamOfFO (anfByteArr bs)])
      (Anf.behavAt pre 0 [anfByteArr bs]) :=
    Anf.Pipeline.Proof.run_refines_fo hpre 0 [anfByteArr bs] hfoList
  have hdecl0 : ∀ n, decl[0]? = some n → ([anfByteArr bs] : List Anf.Val).length = n := by
    intro n hn
    obtain ⟨addr', c', hr', hd'⟩ := declaredCounts_get hdecl hn
    rw [hsrc0, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨-, rfl⟩ := hr'
    rw [hdecl1, Option.some.injEq] at hd'
    simpa using hd'
  have hPreAnf : Anf.RefinesFOAt pre f.anf 0 [anfByteArr bs] :=
    Anf.Pipeline.Proof.closures_refines_fo (Anf.Pipeline.Proof.run_wf hpre) hclos 0
      [anfByteArr bs] hfoList hdecl0
  have hSrcAnf : Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsCells f.src f.checked))
      (Anf.behavAt f.anf 0 [anfByteArr bs]) :=
    ((hSrcLamRef.trans hLamPre).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2).trans hPreAnf
      |>.mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  -- 3. Anf → rawFir → rawOptFir → optFir (seedStreamFir) → boxedFir (Box.run) → fir
  let rawOptFir := Own.Plain.FirOpt.runRaw cfg.copyGate f.rawFir
  have hrawExp0 : f.rawFir.exports[0]? = some rootFn := by
    have h := fp.rawOptExp0
    rw [Own.Plain.FirOpt.runRaw_exports] at h
    exact h
  have hanf0 : f.anf.roots[0]? = some rootFn := by
    rw [← (Fir.Proof.lowerArr_fields fp.fir).2.1]; exact hrawExp0
  have hfirOk := Fir.Proof.lowerArr_ok fp.fir
  have hfnLt : rootFn < f.anf.size := hfirOk.2.2.2.1 rootFn (List.mem_of_getElem? hanf0)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lowerArr_global fp.fir hfnLt
  obtain ⟨fdRaw, hfdRaw, hfunRaw⟩ := (Fir.Proof.arrSetting_of fp.fir).funs hgd hfnLt
  obtain ⟨_, _, hfpRaw⟩ := Fir.Proof.functionArr_ok hfunRaw
  have hrawExp : rootFn ∈ f.rawFir.exports := List.mem_of_getElem? hrawExp0
  obtain ⟨fdOpt, hfdOpt, hlenOpt⟩ :=
    firOptRunRaw_export_fun_params (A := cfg.copyGate) f.rawFir hrawExp hfdRaw
  obtain ⟨rfOpt, hrfOpt, hrfOptLen⟩ := fp.rawOptParam1
  have hfdEq : fdOpt = rfOpt := Option.some.inj (hfdOpt.symm.trans hrfOpt)
  have hgd1 : gd.ps.length = 1 := by
    subst hfdEq
    have : fdRaw.params.length = gd.ps.length := by simp [hfpRaw]
    omega
  have hAnfRaw : Sim (Fir.Proof.ArrVR f.anf) (fun k => Fir.tickBound f.anf * (k + 1))
      (fun k => Anf.run f.anf k rootFn [anfByteArr bs])
      (fun k => Fir.run f.rawFir k rootFn [firByteArr bs]) :=
    Fir.Proof.arrRun_sim fp.fir hfnLt hgd (.cons (arrVR_anfByteArr f.anf bs) .nil) (by simp [hgd1])
  have hAnfRawRef := hAnfRaw.refines (Anf.run_mono f.anf rootFn [anfByteArr bs])
    (Fir.run_mono f.rawFir rootFn [firByteArr bs])
  have hcanArg : ∀ v ∈ [firByteArr bs], Own.Plain.ProjHoist.ValCanonical f.rawFir v := by
    intro v hv; rw [List.mem_singleton] at hv; subst hv
    exact valCanonical_firByteArr f.rawFir bs
  have hRawOptRef : Behaviour.Refines Eq
      (behaviour fun k => Fir.run f.rawFir k rootFn [firByteArr bs])
      (behaviour fun k => Fir.run rawOptFir k rootFn [firByteArr bs]) :=
    firOptRunRaw_export_call_refines (A := cfg.copyGate) f.rawFir rootFn hrawExp
      [firByteArr bs] hcanArg
  have hSeedRef : Behaviour.Refines Eq
      (behaviour fun k => Fir.run rawOptFir k rootFn [firByteArr bs])
      (behaviour fun k => Fir.run f.optFir k rootFn [firByteArr bs]) := by
    rw [fp.optFirEq]
    exact (seedStreamFir_sim rootFn rawOptFir rootFn [firByteArr bs]).refines
      (Fir.run_mono rawOptFir rootFn [firByteArr bs])
      (Fir.run_mono (seedStreamFir rootFn rawOptFir) rootFn [firByteArr bs])
  have hSeedInv : HasStreamSeed rootFn f.optFir := by
    rw [fp.optFirEq]
    exact hasStreamSeed_seedStreamFir fp.rawOptExp0 hrfOpt hrfOptLen fp.rawOptFresh
  have hOptBoxRef : Behaviour.Refines Eq
      (behaviour fun k => Fir.run f.optFir k rootFn [firByteArr bs])
      (behaviour fun k => Fir.run f.boxedFir k rootFn [firByteArr bs]) := by
    rw [fp.boxedFirEq]
    exact (boxRun_seeded_stream_sim hSeedInv bs).refines
      (Fir.run_mono f.optFir rootFn [firByteArr bs])
      (Fir.run_mono (Cfg.Rc.NatCells.Box.run f.optFir) rootFn [firByteArr bs])
  have hBoxFirEq : (fun k => Fir.run f.fir k rootFn [firByteArr bs]) =
      fun k => Fir.run f.boxedFir k rootFn [firByteArr bs] := by
    rw [fp.firEq]
    exact funext fun k => Own.Plain.FirOpt.run_plainLowerFir f.boxedFir k rootFn [firByteArr bs]
  have hRawFirRef : Behaviour.Refines Eq
      (behaviour fun k => Fir.run f.rawFir k rootFn [firByteArr bs])
      (behaviour fun k => Fir.run f.fir k rootFn [firByteArr bs]) := by
    rw [hBoxFirEq]
    exact ((hRawOptRef.trans hSeedRef).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2).trans hOptBoxRef
      |>.mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have hAnfFirRef0 : Behaviour.Refines (Fir.Proof.ArrVR f.anf)
      (behaviour fun k => Anf.run f.anf k rootFn [anfByteArr bs])
      (behaviour fun k => Fir.run f.fir k rootFn [firByteArr bs]) :=
    (hAnfRawRef.trans hRawFirRef).mono fun _ _ ⟨_, h1, h2⟩ => h2 ▸ h1
  have hAnfFirRef : Behaviour.Refines (SourceArrFirWitness f.anf)
      (Anf.behavAt f.anf 0 [anfByteArr bs])
      (behaviour fun k => Fir.run f.fir k rootFn [firByteArr bs]) := by
    have hmap : behaviour (fun k => (Anf.run f.anf k rootFn [anfByteArr bs]).map Anf.obsV) =
        (behaviour fun k => Anf.run f.anf k rootFn [anfByteArr bs]).then (fun v => .ok (Anf.obsV v)) :=
      Sem.behaviour_bind (Anf.run_mono f.anf rootFn [anfByteArr bs]) _ (fun _ => by simp)
    unfold Anf.behavAt Anf.runAt
    simp only [hanf0]
    rw [hmap]
    generalize behaviour (fun k => Anf.run f.anf k rootFn [anfByteArr bs]) = b1 at hAnfFirRef0 ⊢
    generalize behaviour (fun k => Fir.run f.fir k rootFn [firByteArr bs]) = b2 at hAnfFirRef0 ⊢
    cases hAnfFirRef0 with
    | terminates hvr' => exact .terminates ⟨_, rfl, .inl hvr'⟩
    | diverges => exact .diverges
    | trap => exact .trap
    | stuck => exact .stuck
    | resource fl => exact .resource fl
  exact (hSrcAnf.trans hAnfFirRef).mono fun _ _ ⟨_, h1, h2⟩ => h1 ▸ h2

/-- Parametric `EntriesCover` hypothesis for a counted-cells DR3 `--stream` artifact `a` at
`rootFn`, quantified over the internal `CellsAdmission` witness. -/
def CellsReplayStreamEntriesCover (cfg : Config) (ll : ListLayout) (a : CellsArtifact)
    (rootFn : Fir.FunId) : Prop :=
  ∀ {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func},
    CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows a.admittedOwn.uniqs
      ll a.slow main pairs functions →
    EntriesCover (cellsTablesOf a.fir a.cfg pairs a.slow).slow
      (cellsPtrEqStage a.fir a.cfg pairs a.admittedOwn.borrows a.slow
        (Cfg.Rc.ArrayInline.cellsUserRoots a.slow (Spec.rootsOf { names := cfg.names } a.cfg))
        rootFn ll)
      (ownTables (cellsTablesOf a.fir a.cfg pairs a.slow).base)
      (ArrBodyCtorOk (arrTablesOf a.cfg pairs))

/-- Trivial `CellsReplayStreamEntriesCover` when no `Nat` primitive has a slow library entry. -/
theorem cellsReplayStreamEntriesCover_of_none {cfg : Config} {ll : ListLayout} {a : CellsArtifact}
    {rootFn : Fir.FunId} (hnone : ∀ op, a.slow.entry op = none) :
    CellsReplayStreamEntriesCover cfg ll a rootFn :=
  fun _ => cellsEntriesCover_of_none hnone

private theorem backendCheckSymbols_of_recheck_s {es : List Xv.Stacking.Export}
    (hsym : Recheck.checkSymbols es = .ok ()) :
    Backend.checkSymbols es = .ok () := by
  unfold Recheck.checkSymbols at hsym
  unfold Backend.checkSymbols
  split at hsym
  · rename_i hs0; simp only [Recheck.sharedSymbol?] at hs0; rw [hs0]; rfl
  · cases hsym

/-- Full witness of an accepted unoptimized `runCellsStream` replay. -/
structure CellsStreamParts (cfg : Config) (P : Src.Program) (c : CellsCert)
    (E : List NatLib.Entry) (nUser : Nat) (diags : List (Option Lam.Prim × String))
    (ll : ListLayout) (a : CellsArtifact) (rootFn : Fir.FunId) (entryFn : Lir.FunId)
    (entrySym : String) : Prop where
  frontOk : runCellsStreamFront cfg P c E nUser diags ll = .ok (a.front, rootFn)
  frontParts : CellsStreamFrontParts cfg P c E nUser diags ll a.front rootFn
  wrap : wrapCellsStreamProgram a.front rootFn = some (a.optLir, entryFn, entrySym)
  compactEq : a.compactLir = a.optLir
  select : Xv.Select.selectFor cfg.isa a.optLir = .ok a.xv
  validate : Xv.Validate.run (cellsBackendConfigBytes cfg a.front entryFn c.base).env a.xv
    c.base.alloc = .ok a.xl
  emit : Backend.emit a.xl (cellsBackendConfigBytes cfg a.front entryFn c.base) = .ok a.backend
  apart : Backend.SymbolsApart a.backend
  rootsEq : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
    ((List.range a.src.roots.length).zip
      (a.src.roots.zip ((rootFn :: a.cfg.base.exports.tail).zip a.lowered.runtime.roots)))

/-- Unpack an accepted unoptimized `runCellsStream` replay. -/
theorem runCellsStream_parts {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {rootFn : Fir.FunId}
    (h : runCellsStream cfg P c E nUser diags ll = .ok (a, rootFn)) :
    ∃ entryFn entrySym, CellsStreamParts cfg P c E nUser diags ll a rootFn entryFn entrySym := by
  unfold runCellsStream at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsStreamFront cfg P c E nUser diags ll with
  | error e => simp [hf] at h
  | ok pair =>
    obtain ⟨f, rFn⟩ := pair
    simp only [hf] at h
    cases hw : wrapCellsStreamProgram f rFn with
    | none => simp [hw] at h
    | some triple =>
      obtain ⟨prog', entryFn, entrySym⟩ := triple
      simp only [hw] at h
      cases hs : Xv.Select.selectFor cfg.isa prog' with
      | error e => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program (cellsBackendConfigBytes cfg f entryFn c.base).env xv
            c.base.alloc with
        | error e => simp [hv] at h
        | ok u =>
          cases u
          simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv c.base.alloc with
          | error e => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (cellsBackendConfigBytes cfg f entryFn c.base) with
            | error e => simp [hl] at h
            | ok tup =>
              obtain ⟨stacked, program, exports⟩ := tup
              simp only [hl] at h
              cases hsym : Recheck.checkSymbols stacked.exports with
              | error e => simp [hsym] at h
              | ok u' =>
                cases u'
                simp only [hsym] at h
                cases hfin : Backend.finish xl.main stacked program exports
                    (cellsProvenance cfg f) with
                | error e => simp [hfin] at h
                | ok backend =>
                  simp only [hfin, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨entryFn, entrySym,
                    { frontOk := hf
                      frontParts := runCellsStreamFront_parts hf
                      wrap := hw
                      compactEq := rfl
                      select := hs
                      validate := by dsimp only [CellsArtifact.front]; unfold Xv.Validate.run; rw [hv]; exact ha
                      emit := Backend.emit_of_lay_finish rfl hl
                        (backendCheckSymbols_of_recheck_s hsym) hfin
                      apart := by
                        show (backend.stacked.exports.map (·.symbol)).Nodup
                        rw [Recheck.finish_stacked hfin]
                        exact Recheck.checkSymbols_ok hsym
                      rootsEq := rfl }⟩

/-- Full witness of an accepted optimized + GC `runOptCellsStream` replay. -/
structure CellsOptStreamParts (cfg : Config) (P : Src.Program) (c : CellsOptCert)
    (E : List NatLib.Entry) (nUser : Nat) (diags : List (Option Lam.Prim × String))
    (ll : ListLayout) (a : CellsArtifact) (rootFn : Fir.FunId) (prog' : Lir.Program)
    (entryFn : Lir.FunId) (entrySym : String) : Prop where
  frontOk : runCellsStreamFront cfg P c.cells E nUser diags ll = .ok (a.front, rootFn)
  frontParts : CellsStreamFrontParts cfg P c.cells E nUser diags ll a.front rootFn
  wrap : wrapCellsStreamProgram a.front rootFn = some (prog', entryFn, entrySym)
  optStage : OptReplay.optStage (OptReplay.optDeny cfg a.cfg.base (stubCellsProgram prog'))
    (stubCellsProgram prog') c.trace = .ok a.optLir
  compactEq : Lir.Gc.compactExports a.optLir = (a.compactLir, a.gcMap)
  select : Xv.Select.selectFor cfg.isa a.compactLir = .ok a.xv
  validate : Xv.Validate.run (cellsOptBackendConfigBytes cfg a.front entryFn c.cells.base a.gcMap).env
    a.xv c.cells.base.alloc = .ok a.xl
  emit : Backend.emit a.xl (cellsOptBackendConfigBytes cfg a.front entryFn c.cells.base a.gcMap) =
    .ok a.backend
  apart : Backend.SymbolsApart a.backend
  rootsEq : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
    ((List.range a.src.roots.length).zip
      (a.src.roots.zip ((rootFn :: a.cfg.base.exports.tail).zip a.lowered.runtime.roots)))

/-- Unpack an accepted optimized `runOptCellsStream` replay. -/
theorem runOptCellsStream_parts {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {rootFn : Fir.FunId}
    (h : runOptCellsStream cfg P c E nUser diags ll = .ok (a, rootFn)) :
    ∃ prog' entryFn entrySym,
      CellsOptStreamParts cfg P c E nUser diags ll a rootFn prog' entryFn entrySym := by
  unfold runOptCellsStream at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsStreamFront cfg P c.cells E nUser diags ll with
  | error e => simp [hf] at h
  | ok pair =>
    obtain ⟨f, rFn⟩ := pair
    simp only [hf] at h
    cases hw : wrapCellsStreamProgram f rFn with
    | none => simp [hw] at h
    | some triple =>
      obtain ⟨prog', entryFn, entrySym⟩ := triple
      simp only [hw] at h
      cases ho : OptReplay.optStage
          (OptReplay.optDeny cfg f.cfg.base (stubCellsProgram prog'))
          (stubCellsProgram prog') c.trace with
      | error e => simp [ho] at h
      | ok optLir =>
        simp only [ho] at h
        cases hgc : Lir.Gc.compactExports optLir with
        | mk compactLir gcMap =>
          simp only [hgc] at h
          cases hs : Xv.Select.selectFor cfg.isa compactLir with
          | error e => simp [hs] at h
          | ok xv =>
            simp only [hs] at h
            cases hv : Xv.Validate.program
                (cellsOptBackendConfigBytes cfg f entryFn c.cells.base gcMap).env xv
                c.cells.base.alloc with
            | error e => simp [hv] at h
            | ok u =>
              cases u
              simp only [hv] at h
              cases ha : Xv.Alloc.applyProgram xv c.cells.base.alloc with
              | error e => simp [ha] at h
              | ok xl =>
                simp only [ha] at h
                cases hl : Backend.lay xl
                    (cellsOptBackendConfigBytes cfg f entryFn c.cells.base gcMap) with
                | error e => simp [hl] at h
                | ok tup =>
                  obtain ⟨stacked, program, exports⟩ := tup
                  simp only [hl] at h
                  cases hsym : Recheck.checkSymbols stacked.exports with
                  | error e => simp [hsym] at h
                  | ok u' =>
                    cases u'
                    simp only [hsym] at h
                    cases hfin : Backend.finish xl.main stacked program exports
                        (cellsOptProvenance cfg f) with
                    | error e => simp [hfin] at h
                    | ok backend =>
                      simp only [hfin, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      exact ⟨prog', entryFn, entrySym,
                        { frontOk := hf
                          frontParts := runCellsStreamFront_parts hf
                          wrap := hw
                          optStage := ho
                          compactEq := hgc
                          select := hs
                          validate := by dsimp only [CellsArtifact.front]; unfold Xv.Validate.run; rw [hv]; exact ha
                          emit := Backend.emit_of_lay_finish rfl hl
                            (backendCheckSymbols_of_recheck_s hsym) hfin
                          apart := by
                            show (backend.stacked.exports.map (·.symbol)).Nodup
                            rw [Recheck.finish_stacked hfin]
                            exact Recheck.checkSymbols_ok hsym
                          rootsEq := rfl }⟩

private theorem cellsStream_head_root_of_parts {cfg : Config} {a : CellsArtifact}
    {rootFn : Fir.FunId}
    (hroots : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip ((rootFn :: a.cfg.base.exports.tail).zip a.lowered.runtime.roots))))
    {r : Root} (hhead : a.roots.head? = some r) :
    ∃ r0Fn sym,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      a.lowered.runtime.roots[0]? = some (r0Fn, sym) ∧
      r.symbol = sym := by
  rw [hroots, List.head?_eq_getElem?] at hhead
  unfold Recheck.rootsOf at hhead
  cases hsr : a.src.roots with
  | nil => simp [hsr] at hhead
  | cons p0 srRest =>
    cases hlr : a.lowered.runtime.roots with
    | nil => simp [hsr, hlr] at hhead
    | cons q0 lrRest =>
      obtain ⟨addr0, const0⟩ := p0
      obtain ⟨r0Fn, sym⟩ := q0
      simp only [hsr, hlr, List.length_cons, List.range_succ_eq_map,
        List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at hhead
      subst hhead
      exact ⟨r0Fn, sym, by simp, by simp, rfl⟩

/-! ## Section 3: Machine-Object Output Relations & End-to-End DR3 `--stream` Theorems -/

/-- Caller contract for invoking a DR3 `--stream` export `<sym>.stream` on an initialized arena
(`AllocatorReady`) and an immortal `.packed .w8` `StaticArrCell` holding `bs` apart from the
allocator (`StaticApart`). -/
structure StreamCallContract (a : CellsArtifact) (mem : Memory) (core₀ : Core)
    (base retAddr ctx baseAddr limit ioPtr : Word) (cap regionBytes : Nat) (bs : List UInt8) : Prop where
  ready : Rt.Rc.Gen.AllocatorReady Rt.Rc.maxClass ({} : Own.Heap true) (fun _ => none) mem
    (fun _ => 0) ctx baseAddr baseAddr limit [] (fun _ => [])
  extent : limit.toNat - baseAddr.toNat ≤ regionBytes
  static : StaticArrCell mem ioPtr cap (.packed .w8) (bs.map byteU64)
  apart : StaticApart ctx limit ioPtr (.packed .w8) cap
  entryBase : EntryBase core₀ retAddr mem ctx
  argReg : core₀.readReg .rsi = ioPtr
  retOut : a.backend.encoded.text.size ≤ (retAddr - base).toNat

/-- Machine-level output relation for a DR3 `--stream` export call (`Word × Memory`) relative to
the FIR value `logical`:
* carries `CellsObservedOutput` + `Lifted Backend.StackFinal` + `Lir.SamePerms` (for enum/general
  readback);
* whenever `retShape = .arr e len` with `e.elemKind = .packed .w8` and `logical = firByteArr outBs`,
  guarantees `StreamShell`'s `.byteArray` epilogue contract directly in the final machine memory
  `mOut`: `wOut = 1` when `outBs = []`, or a live `.packed .w8` `ArrCell mOut wOut rc cls cap
  (.packed .w8) (outBs.map byteU64)` with `1 ≤ rc` when `outBs ≠ []`. -/
structure StreamObjectRel (P : Cfg.Rc.Program) (pairs : List (Nat × Cfg.Fun))
    (retShape : Shape.Shape) (mem0 : Memory) (ctx baseAddr limit : Word) (regionBytes : Nat)
    (logical : Fir.Val) (out : Word × Memory) : Prop where
  observed : ∃ xm,
    Lifted Backend.StackFinal ([out.1], xm) out ∧
    Lir.SamePerms mem0 xm ∧
    CellsObservedOutput P pairs ctx baseAddr limit regionBytes logical ([out.1], xm)
  byteArray : ∀ {e : Shape.Shape} {len : Option Nat} {outBs : List UInt8},
    retShape = .arr e len → e.elemKind = .packed .w8 → logical = firByteArr outBs →
    (outBs = [] ∧ out.1 = 1) ∨
    (outBs ≠ [] ∧ ∃ rc cls cap, 1 ≤ rc ∧
      ArrCell out.2 out.1 rc cls cap (.packed .w8) (outBs.map byteU64))

private theorem streamObjectRel_of_lifted {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)}
    {retShape : Shape.Shape} {mem0 : Memory} {ctx baseAddr limit : Word} {regionBytes : Nat}
    {logical : Fir.Val} {lirOut : List Word × Memory} {out : Word × Memory}
    (hstream : CellsStreamOutput P pairs retShape ctx baseAddr limit regionBytes logical lirOut)
    (hlift : Lifted Backend.StackFinal lirOut out)
    (hperm : Lir.SamePerms mem0 lirOut.2) :
    StreamObjectRel P pairs retShape mem0 ctx baseAddr limit regionBytes logical out := by
  obtain ⟨vals, xm⟩ := lirOut
  obtain ⟨wOut, mOut⟩ := out
  have hvalEq : vals = [wOut] := (Recheck.lifted_final hlift).1
  subst hvalEq
  refine ⟨⟨xm, hlift, hperm, hstream.observed⟩, ?_⟩
  intro e len outBs hsh hek hlog
  obtain ⟨w, hwEq, hba⟩ := hstream.byteArray hsh hek hlog
  simp only [List.cons.injEq, and_true] at hwEq
  subst hwEq
  rcases hba with ⟨hnil, hw1⟩ | ⟨hne, rc, cls, cap, hrc, hcell⟩
  · exact .inl ⟨hnil, hw1⟩
  · exact .inr ⟨hne, rc, cls, cap, hrc, arrCell_of_lifted hlift hcell⟩

/-- Unpack `arrRetKind rootFn = .packed .w8` into a `.packed .w8` certified return shape. -/
theorem arrRetKind_packed_w8 {L : Cfg.Rc.Raw.ArrLayout} {rootFn : Fir.FunId}
    (h : L.arrRetKind rootFn = .packed .w8) :
    ∃ e len, (L.cert.fn rootFn).ret = .arr e len ∧ e.elemKind = .packed .w8 := by
  unfold Cfg.Rc.Raw.ArrLayout.arrRetKind Cfg.Rc.Raw.ArrLayout.shapeArrKind at h
  cases hret : (L.cert.fn rootFn).ret with
  | arr e len =>
    rw [hret] at h
    refine ⟨e, len, rfl, ?_⟩
    cases hk : e.elemKind with
    | boxed => simp [hk, Cfg.Rc.Raw.shapeElemKindToRt] at h
    | packed w =>
      cases w <;> simp [hk, Cfg.Rc.Raw.shapeElemKindToRt] at h ⊢
  | any | irr | nat | natLt _ | word _ | enum _ | data _ | fn _ _ | inter _ _ =>
    rw [hret] at h; cases h

private theorem wrapperArgs_one_word_s {core₀ : Core} {ioPtr : Word}
    (hrsi : core₀.readReg .rsi = ioPtr) :
    wrapperArgs [.word] core₀ = [ioPtr] := by
  simp [wrapperArgs, Xv.Stacking.sysvArgs, Xv.Stacking.Proof.tagged, hrsi]

private theorem argsFit_one_word_s (core₀ : Core) :
    ArgsFit [.word] core₀ := by
  intro r rep hm hnat
  simp [Xv.Stacking.sysvArgs] at hm
  rw [hm.2] at hnat
  cases hnat

/-- **Master unoptimized DR3 `--stream` object simulation (`runCellsStream`)**:
given an accepted `runCellsStream` replay and a `StreamCallContract` on `bs : List UInt8`:
1. `Src.run a.src k r.const [vBa]` refines `Fir.run a.fir k rootFn [firByteArr bs]`, AND
2. `X86.ObjectEval.call a.backend.object (streamSymbol r.symbol) base core₀ flags` simulates
   `Fir.run a.fir k rootFn [firByteArr bs]` with `StreamObjectRel` (giving BOTH the
   `.byteArray` `ArrCell`/`w = 1` wire invariant and `CellsObservedOutput`). -/
theorem soundCellsStream_object_sim {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {rootFn : Fir.FunId}
    (h : runCellsStream cfg P c E nUser diags ll = .ok (a, rootFn))
    (hcov : CellsReplayStreamEntriesCover cfg ll a rootFn)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : byteArrLayoutOkCells a ids = true)
    {mem : Memory} {core₀ : Core} {base retAddr ctx baseAddr limit ioPtr : Word}
    {flags : X86.ByteEval.Flags} {cap regionBytes : Nat}
    (pArr pList : Src.Slot) (bs : List UInt8)
    (hcall : StreamCallContract a mem core₀ base retAddr ctx baseAddr limit ioPtr cap regionBytes bs) :
    ∃ vBa pairs clockMap,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines (SourceArrFirWitness a.anf)
        (behaviour fun k => (Src.run a.src k r.const [vBa]).map (srcObsCells a.src a.checked))
        (behaviour fun k => Fir.run a.fir k rootFn [firByteArr bs]) ∧
      Sim (StreamObjectRel a.cfg pairs (((cellsL a.fir a.cfg).cert.fn rootFn).ret)
            mem ctx baseAddr limit regionBytes)
        clockMap
        (fun k => Fir.run a.fir k rootFn [firByteArr bs])
        (fun k => call a.backend.object (streamSymbol r.symbol) base core₀ flags k) := by
  obtain ⟨entryFn, entrySym, hp⟩ := runCellsStream_parts h
  obtain ⟨main, pairs, functions, adm⟩ := runCellsStreamFront_admission hp.frontOk
  obtain ⟨_, sym, hsrc0, hlr0, hsym⟩ := cellsStream_head_root_of_parts hp.rootsEq hhead
  obtain ⟨_, symW, _, _, _, _, hlr0W, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hEntryIdx,
    hEntrySymEq, -, hEntryF, -, -, -⟩ := wrapCellsStreamProgram_spec hp.wrap
  have hlr0W' : a.lowered.runtime.roots[0]? = some (_, symW) := hlr0W
  rw [hlr0] at hlr0W'; simp only [Option.some.injEq, Prod.mk.injEq] at hlr0W'
  obtain ⟨-, rfl⟩ := hlr0W'
  have hEntrySym : entrySym = streamSymbol r.symbol := by rw [hEntrySymEq, hsym]
  obtain ⟨hHA, hPins, hW8, hBa, hArrP, hNilP, hConsP⟩ := byteArrLayoutOkCells_unpack hlay
  obtain ⟨vBa, hvBa, -⟩ := srcByteArray?_vr_arr (G := fun _ _ => False)
    hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
  have hvrAll : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.src a.checked) G vBa
      (Anf.lamOfFO (anfByteArr bs)) := by
    intro G
    obtain ⟨vBa', hvBa', hvr'⟩ := srcByteArray?_vr_arr (G := G)
      hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
    rw [hvBa] at hvBa'; cases hvBa'
    rw [lamOfFO_anfByteArr]; exact hvr'
  have hSrcFir := src_fir_stream_cells hp.frontOk hsrc0 hids hvrAll
  have hentries := hcov adm
  obtain ⟨cmLir, hLirSim⟩ := streamByteArrEntry_sim_fir_cells_out adm hp.frontParts.lowerPublic
    hp.frontParts.generate hp.wrap hentries hcall.ready hcall.extent hcall.static hcall.apart
  let bcfg := cellsBackendConfigBytes cfg a.front entryFn c.base
  obtain ⟨xf, hxf, hxfc, -⟩ := Backend.xl_funcFor hp.select hp.validate hEntryF
  have hrepsEntry : mainReps { a.xl with main := entryFn } bcfg.reps = [.word] := by
    simp only [mainReps, hxf, Xv.Stacking.exportReps, bcfg, cellsBackendConfigBytes,
      CellsFront.repsBytes, beq_self_eq_true, ↓reduceIte, Option.getD_some]
  have hinv : EntryInv { a.xl with main := entryFn } bcfg.reps core₀ retAddr [ioPtr] mem ctx :=
    { toEntryBase := hcall.entryBase
      args := by rw [hrepsEntry, wrapperArgs_one_word_s hcall.argReg]
      fit := by rw [hrepsEntry]; exact argsFit_one_word_s core₀ }
  have hBack := (Backend.call_sim_exportFor hp.select hp.validate hp.emit hp.apart hxf
    (hxfc.trans rfl) [ioPtr] mem ctx core₀ base retAddr flags hinv hcall.retOut).and_source
    (P := fun v => Lir.SamePerms mem v.2) fun _ _ hok => Lir.eval_perms hok
  rw [hEntrySym] at hBack
  have hComp := Sem.Sim.comp (call_mono a.backend.object (streamSymbol r.symbol) base core₀ flags)
    hLirSim hBack
  exact ⟨vBa, pairs, _, hsrc0, hvBa, hSrcFir,
    hComp.mono fun _ _ ⟨_, hst, hlift, hperm⟩ => streamObjectRel_of_lifted hst hlift hperm⟩

/-- **Master optimized + GC DR3 `--stream` object simulation (`runOptCellsStream`)**:
same end-to-end guarantee through `OptReplay.optStage` and `Lir.Gc.compactExports` (which drops
the synthetic seed function completely). -/
theorem soundOptCellsStream_object_sim {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {rootFn : Fir.FunId}
    (h : runOptCellsStream cfg P c E nUser diags ll = .ok (a, rootFn))
    (hcov : CellsReplayStreamEntriesCover cfg ll a rootFn)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : byteArrLayoutOkCells a ids = true)
    {mem : Memory} {core₀ : Core} {base retAddr ctx baseAddr limit ioPtr : Word}
    {flags : X86.ByteEval.Flags} {cap regionBytes : Nat}
    (pArr pList : Src.Slot) (bs : List UInt8)
    (hcall : StreamCallContract a mem core₀ base retAddr ctx baseAddr limit ioPtr cap regionBytes bs) :
    ∃ vBa pairs clockMap,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines (SourceArrFirWitness a.anf)
        (behaviour fun k => (Src.run a.src k r.const [vBa]).map (srcObsCells a.src a.checked))
        (behaviour fun k => Fir.run a.fir k rootFn [firByteArr bs]) ∧
      Sim (StreamObjectRel a.cfg pairs (((cellsL a.fir a.cfg).cert.fn rootFn).ret)
            mem ctx baseAddr limit regionBytes)
        clockMap
        (fun k => Fir.run a.fir k rootFn [firByteArr bs])
        (fun k => call a.backend.object (streamSymbol r.symbol) base core₀ flags k) := by
  obtain ⟨prog', entryFn, entrySym, hp⟩ := runOptCellsStream_parts h
  obtain ⟨main, pairs, functions, adm⟩ := runCellsStreamFront_admission hp.frontOk
  obtain ⟨_, sym, hsrc0, hlr0, hsym⟩ := cellsStream_head_root_of_parts hp.rootsEq hhead
  obtain ⟨_, symW, _, _, _, _, hlr0W, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hEntryIdx,
    hEntrySymEq, -, hEntryF, -, -, -⟩ := wrapCellsStreamProgram_spec hp.wrap
  have hlr0W' : a.lowered.runtime.roots[0]? = some (_, symW) := hlr0W
  rw [hlr0] at hlr0W'; simp only [Option.some.injEq, Prod.mk.injEq] at hlr0W'
  obtain ⟨-, rfl⟩ := hlr0W'
  have hEntrySym : entrySym = streamSymbol r.symbol := by rw [hEntrySymEq, hsym]
  obtain ⟨hHA, hPins, hW8, hBa, hArrP, hNilP, hConsP⟩ := byteArrLayoutOkCells_unpack hlay
  obtain ⟨vBa, hvBa, -⟩ := srcByteArray?_vr_arr (G := fun _ _ => False)
    hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
  have hvrAll : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.src a.checked) G vBa
      (Anf.lamOfFO (anfByteArr bs)) := by
    intro G
    obtain ⟨vBa', hvBa', hvr'⟩ := srcByteArray?_vr_arr (G := G)
      hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
    rw [hvBa] at hvBa'; cases hvBa'
    rw [lamOfFO_anfByteArr]; exact hvr'
  have hSrcFir := src_fir_stream_cells hp.frontOk hsrc0 hids hvrAll
  have hentries := hcov adm
  obtain ⟨cmLir, hLirSim⟩ := streamByteArrEntry_sim_fir_cells_out adm hp.frontParts.lowerPublic
    hp.frontParts.generate hp.wrap hentries hcall.ready hcall.extent hcall.static hcall.apart
  have hEntryC : (streamByteArrEntry entrySym
      (Cfg.Rc.ArrayNative.u8KindFns a.front.layout).extract rootFn).conv = .sysvExport entrySym := rfl
  have hEntryF' := stubCellsProgram_get_sysvExport hEntryF hEntryC
  have hEntryLt : entryFn < prog'.funcs.size := (Array.getElem?_eq_some_iff.mp hEntryF).1
  have hEntryLt' : entryFn < (stubCellsProgram prog').funcs.size := by
    rw [stubCellsProgram, NatCells.stubCellsProgram, Lir.Gc.stubUnreachable_size]
    exact hEntryLt
  obtain ⟨Ge, hGe, hGeconv, -⟩ := OptReplay.optStage_func hp.optStage hEntryF'
  obtain ⟨entry', Ge', hmapEntry, hGe', hGe'conv, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hGe (hGeconv.trans hEntryC)
  have hcomp1 : (Lir.Gc.compactExports a.optLir).1 = a.compactLir := by rw [hp.compactEq]
  have hcomp2 : (Lir.Gc.compactExports a.optLir).2 = a.gcMap := by rw [hp.compactEq]
  have hsel' : Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports a.optLir).1 = .ok a.xv := by
    rw [hcomp1]; exact hp.select
  let bcfg := cellsOptBackendConfigBytes cfg a.front entryFn c.cells.base a.gcMap
  obtain ⟨xf, hxf, hxfc, -⟩ := Backend.xl_funcFor hsel' hp.validate hGe'
  have hrepsEntry : bcfg.reps entry' = some [.word] := by
    show Lir.Gc.remapReps a.gcMap (a.front.repsBytes entryFn) entry' = some [.word]
    rw [← hcomp2]
    unfold Lir.Gc.compactExports at hmapEntry ⊢
    rw [Lir.Gc.remapReps_at hmapEntry]
    simp [CellsFront.repsBytes]
  have hinv : EntryInv { a.xl with main := entry' } bcfg.reps core₀ retAddr [ioPtr] mem ctx :=
    { toEntryBase := hcall.entryBase
      args := by
        show [ioPtr] = wrapperArgs (mainReps { a.xl with main := entry' } bcfg.reps) core₀
        simp only [mainReps, hxf, Xv.Stacking.exportReps, hrepsEntry, Option.getD_some]
        exact (wrapperArgs_one_word_s hcall.argReg).symm
      fit := by
        show ArgsFit (mainReps { a.xl with main := entry' } bcfg.reps) core₀
        simp only [mainReps, hxf, Xv.Stacking.exportReps, hrepsEntry, Option.getD_some]
        exact argsFit_one_word_s core₀ }
  have hBack0 := OptReplay.call_sim_export_optStage_gc hp.optStage hEntryLt' hGe
    (hGeconv.trans hEntryC) hmapEntry hsel' hp.validate hp.emit hp.apart hxf (hxfc.trans hGe'conv)
    [ioPtr] mem ctx core₀ base retAddr flags hinv hcall.retOut
  have hev : ∀ clock,
      Lir.eval { stubCellsProgram prog' with main := entryFn } clock [ioPtr] mem ctx =
      Lir.eval { prog' with main := entryFn } clock [ioPtr] mem ctx :=
    fun clock => stubCellsProgram_eval_sysvExport hEntryF hEntryC clock _ _ _
  have hBack : Sim (fun v u => Lifted Backend.StackFinal v u ∧ Lir.SamePerms mem v.2)
      (fun k => Lir.Opt.traceClock c.trace ((a.backend.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun k => Lir.eval { prog' with main := entryFn } k [ioPtr] mem ctx)
      (fun k => call a.backend.object (streamSymbol r.symbol) base core₀ flags k) := by
    have h1 := hBack0.and_source (P := fun v => Lir.SamePerms mem v.2) fun _ _ hok => Lir.eval_perms hok
    simpa only [hev, hEntrySym] using h1
  have hComp := Sem.Sim.comp (call_mono a.backend.object (streamSymbol r.symbol) base core₀ flags)
    hLirSim hBack
  exact ⟨vBa, pairs, _, hsrc0, hvBa, hSrcFir,
    hComp.mono fun _ _ ⟨_, hst, hlift, hperm⟩ => streamObjectRel_of_lifted hst hlift hperm⟩

/-- DR3 `.byteArray` wire invariant on `(wOut, mOut) : Word × Memory` for output bytes `outBs`:
either `outBs = [] ∧ wOut = 1` or `outBs ≠ []` and `wOut` points to a live `.packed .w8`
`ArrCell` in `mOut` holding `outBs.map byteU64`. -/
def StreamByteArrayWire (outBs : List UInt8) (out : Word × Memory) : Prop :=
  (outBs = [] ∧ out.1 = 1) ∨
  (outBs ≠ [] ∧ ∃ rc cls cap, 1 ≤ rc ∧
    ArrCell out.2 out.1 rc cls cap (.packed .w8) (outBs.map byteU64))

/-- **End-to-end `ByteArray → ByteArray` DR3 `--stream` soundness (`runCellsStream`)**:
whenever `(cellsArrL a.fir).arrRetKind rootFn = .packed .w8` and `Fir.run a.fir` produces
`firByteArr outBs`, calling `a.backend.object` at `streamSymbol r.symbol` refines `firByteArr outBs`
to a `(wOut, mOut)` satisfying `StreamByteArrayWire outBs` (matching `StreamShell`'s `.byteArray`
epilogue verbatim), composed with `Src.run a.src` refinement via `SourceArrFirWitness`. -/
theorem soundCellsStream_byteArray {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {rootFn : Fir.FunId}
    (h : runCellsStream cfg P c E nUser diags ll = .ok (a, rootFn))
    (hcov : CellsReplayStreamEntriesCover cfg ll a rootFn)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : byteArrLayoutOkCells a ids = true)
    (hretW8 : (cellsArrL a.fir).arrRetKind rootFn = .packed .w8)
    {mem : Memory} {core₀ : Core} {base retAddr ctx baseAddr limit ioPtr : Word}
    {flags : X86.ByteEval.Flags} {cap regionBytes : Nat}
    (pArr pList : Src.Slot) (bs : List UInt8)
    (hcall : StreamCallContract a mem core₀ base retAddr ctx baseAddr limit ioPtr cap regionBytes bs) :
    ∃ vBa,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines (SourceArrFirWitness a.anf)
        (behaviour fun k => (Src.run a.src k r.const [vBa]).map (srcObsCells a.src a.checked))
        (behaviour fun k => Fir.run a.fir k rootFn [firByteArr bs]) ∧
      Behaviour.Refines (fun logical out =>
          ∀ outBs, logical = firByteArr outBs → StreamByteArrayWire outBs out)
        (behaviour fun k => Fir.run a.fir k rootFn [firByteArr bs])
        (behaviour fun k => call a.backend.object (streamSymbol r.symbol) base core₀ flags k) := by
  obtain ⟨vBa, pairs, cm, hsrc0, hvBa, hSrcFir, hObjSim⟩ :=
    soundCellsStream_object_sim h hcov hhead hids hlay pArr pList bs hcall
  obtain ⟨e, len, hretEq, hek⟩ := arrRetKind_packed_w8 hretW8
  have hretEq' : ((cellsL a.fir a.cfg).cert.fn rootFn).ret = .arr e len := by
    rw [cellsL_cert]; exact hretEq
  refine ⟨vBa, hsrc0, hvBa, hSrcFir, ?_⟩
  exact (hObjSim.mono fun _ _ hrel (outBs : List UInt8) hlog =>
      hrel.byteArray (outBs := outBs) hretEq' hek hlog).refines
    (Fir.run_mono a.fir rootFn [firByteArr bs])
    (call_mono a.backend.object (streamSymbol r.symbol) base core₀ flags)

/-- **End-to-end optimized + GC `ByteArray → ByteArray` DR3 `--stream` soundness
(`runOptCellsStream`)**. -/
theorem soundOptCellsStream_byteArray {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {rootFn : Fir.FunId}
    (h : runOptCellsStream cfg P c E nUser diags ll = .ok (a, rootFn))
    (hcov : CellsReplayStreamEntriesCover cfg ll a rootFn)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : byteArrLayoutOkCells a ids = true)
    (hretW8 : (cellsArrL a.fir).arrRetKind rootFn = .packed .w8)
    {mem : Memory} {core₀ : Core} {base retAddr ctx baseAddr limit ioPtr : Word}
    {flags : X86.ByteEval.Flags} {cap regionBytes : Nat}
    (pArr pList : Src.Slot) (bs : List UInt8)
    (hcall : StreamCallContract a mem core₀ base retAddr ctx baseAddr limit ioPtr cap regionBytes bs) :
    ∃ vBa,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines (SourceArrFirWitness a.anf)
        (behaviour fun k => (Src.run a.src k r.const [vBa]).map (srcObsCells a.src a.checked))
        (behaviour fun k => Fir.run a.fir k rootFn [firByteArr bs]) ∧
      Behaviour.Refines (fun logical out =>
          ∀ outBs, logical = firByteArr outBs → StreamByteArrayWire outBs out)
        (behaviour fun k => Fir.run a.fir k rootFn [firByteArr bs])
        (behaviour fun k => call a.backend.object (streamSymbol r.symbol) base core₀ flags k) := by
  obtain ⟨vBa, pairs, cm, hsrc0, hvBa, hSrcFir, hObjSim⟩ :=
    soundOptCellsStream_object_sim h hcov hhead hids hlay pArr pList bs hcall
  obtain ⟨e, len, hretEq, hek⟩ := arrRetKind_packed_w8 hretW8
  have hretEq' : ((cellsL a.fir a.cfg).cert.fn rootFn).ret = .arr e len := by
    rw [cellsL_cert]; exact hretEq
  refine ⟨vBa, hsrc0, hvBa, hSrcFir, ?_⟩
  exact (hObjSim.mono fun _ _ hrel (outBs : List UInt8) hlog =>
      hrel.byteArray (outBs := outBs) hretEq' hek hlog).refines
    (Fir.run_mono a.fir rootFn [firByteArr bs])
    (call_mono a.backend.object (streamSymbol r.symbol) base core₀ flags)

/-- **End-to-end `ByteArray → Bool`/enum DR3 `--stream` soundness (`runCellsStream`)**:
exact viewed-source `Behaviour.Refines Eq` under `Rt.readback` (`L.observe`). -/
theorem soundCellsStream_enum {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {rootFn : Fir.FunId}
    (h : runCellsStream cfg P c E nUser diags ll = .ok (a, rootFn))
    (hcov : CellsReplayStreamEntriesCover cfg ll a rootFn)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : byteArrLayoutOkCells a ids = true)
    {sig : Rt.Sig} {idx : Nat} {ctors : List (List Rt.FoTy)}
    (hrty : r.ty = some (sig, .ind idx))
    (hind : sig.inds[idx]? = some ctors) (hfl : ctors.all List.isEmpty = true)
    {L : Linked} {rL : Linked.Root}
    (hrTy : rL.ty = r.ty)
    {mem : Memory} {core₀ : Core} {retAddr baseAddr limit ioPtr : Word}
    {flags : X86.ByteEval.Flags} {cap : Nat}
    (hmemPerm : Lir.SamePerms L.driver.lirMem mem)
    (pArr pList : Src.Slot) (bs : List UInt8)
    (hcall : StreamCallContract a mem core₀ L.driver.base retAddr L.driver.ctx baseAddr limit ioPtr
      cap L.driver.size.toNat bs) :
    ∃ vBa,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
          Sem.viewResult (treeViewOf a.anf.ctors (fun _ => r.ty)) 0 (srcObsCells a.src a.checked v))
        (behaviour fun k => (call a.backend.object (streamSymbol r.symbol) L.driver.base core₀
          flags k).map fun out => L.observe rL out.1 out.2) := by
  obtain ⟨vBa, pairs, cm, hsrc0, hvBa, hSrcFir, hObjSim⟩ :=
    soundCellsStream_object_sim h hcov hhead hids hlay pArr pList bs hcall
  have hObsSim : Sim (CellsBigObsRel rL.ty) cm
      (fun k => Fir.run a.fir k rootFn [firByteArr bs])
      (fun k => (call a.backend.object (streamSymbol r.symbol) L.driver.base core₀ flags k).map
        fun out => L.observe rL out.1 out.2) :=
    (hObjSim.map_right fun out => L.observe rL out.1 out.2).mono fun logical obs ⟨out, hrel, hEq⟩ => by
      subst hEq
      obtain ⟨xm, hlift, hperm, hObs⟩ := hrel.observed
      have hperm' : Lir.SamePerms L.driver.lirMem xm :=
        ⟨hperm.1.trans hmemPerm.1, hperm.2.trans hmemPerm.2⟩
      exact cellsObservedOutput_linkedObserve_enum (D := L.driver) rfl (hrTy.trans hrty)
        hind hfl hObs hlift hperm'
  have hFirRef := hObsSim.refines (Fir.run_mono a.fir rootFn [firByteArr bs])
    (ClockMono.bind (call_mono a.backend.object (streamSymbol r.symbol) L.driver.base core₀ flags)
      fun _ => ClockMono.const _)
  rw [hrTy] at hFirRef
  exact ⟨vBa, hsrc0, hvBa, compose_source_viewed_cells hSrcFir hFirRef⟩

/-- **End-to-end optimized + GC `ByteArray → Bool`/enum DR3 `--stream` soundness
(`runOptCellsStream`)**: exact viewed-source `Behaviour.Refines Eq` under `Rt.readback`
(`L.observe`). -/
theorem soundOptCellsStream_enum {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {rootFn : Fir.FunId}
    (h : runOptCellsStream cfg P c E nUser diags ll = .ok (a, rootFn))
    (hcov : CellsReplayStreamEntriesCover cfg ll a rootFn)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : byteArrLayoutOkCells a ids = true)
    {sig : Rt.Sig} {idx : Nat} {ctors : List (List Rt.FoTy)}
    (hrty : r.ty = some (sig, .ind idx))
    (hind : sig.inds[idx]? = some ctors) (hfl : ctors.all List.isEmpty = true)
    {L : Linked} {rL : Linked.Root}
    (hrTy : rL.ty = r.ty)
    {mem : Memory} {core₀ : Core} {retAddr baseAddr limit ioPtr : Word}
    {flags : X86.ByteEval.Flags} {cap : Nat}
    (hmemPerm : Lir.SamePerms L.driver.lirMem mem)
    (pArr pList : Src.Slot) (bs : List UInt8)
    (hcall : StreamCallContract a mem core₀ L.driver.base retAddr L.driver.ctx baseAddr limit ioPtr
      cap L.driver.size.toNat bs) :
    ∃ vBa,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
          Sem.viewResult (treeViewOf a.anf.ctors (fun _ => r.ty)) 0 (srcObsCells a.src a.checked v))
        (behaviour fun k => (call a.backend.object (streamSymbol r.symbol) L.driver.base core₀
          flags k).map fun out => L.observe rL out.1 out.2) := by
  obtain ⟨vBa, pairs, cm, hsrc0, hvBa, hSrcFir, hObjSim⟩ :=
    soundOptCellsStream_object_sim h hcov hhead hids hlay pArr pList bs hcall
  have hObsSim : Sim (CellsBigObsRel rL.ty) cm
      (fun k => Fir.run a.fir k rootFn [firByteArr bs])
      (fun k => (call a.backend.object (streamSymbol r.symbol) L.driver.base core₀ flags k).map
        fun out => L.observe rL out.1 out.2) :=
    (hObjSim.map_right fun out => L.observe rL out.1 out.2).mono fun logical obs ⟨out, hrel, hEq⟩ => by
      subst hEq
      obtain ⟨xm, hlift, hperm, hObs⟩ := hrel.observed
      have hperm' : Lir.SamePerms L.driver.lirMem xm :=
        ⟨hperm.1.trans hmemPerm.1, hperm.2.trans hmemPerm.2⟩
      exact cellsObservedOutput_linkedObserve_enum (D := L.driver) rfl (hrTy.trans hrty)
        hind hfl hObs hlift hperm'
  have hFirRef := hObsSim.refines (Fir.run_mono a.fir rootFn [firByteArr bs])
    (ClockMono.bind (call_mono a.backend.object (streamSymbol r.symbol) L.driver.base core₀ flags)
      fun _ => ClockMono.const _)
  rw [hrTy] at hFirRef
  exact ⟨vBa, hsrc0, hvBa, compose_source_viewed_cells hSrcFir hFirRef⟩

end IxCC.Recheck.RcReplay
