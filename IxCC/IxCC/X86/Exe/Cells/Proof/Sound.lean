import IxCC.X86.Exe.Cells.Proof.GlueModel

/-!
# Soundness of the cells shell

`cells_shell_sound`: every finite trace of the cells executable, loaded with arguments that are
C strings of nonzero bytes, satisfies `PlainShowsBig`, the counterpart of
`Plain.plain_shell_sound` for `Nat`s of any size.

The run is followed block by block: the startup (`exe_confine_run`), the argument loop
(`cells_args_run`), `cx_init`'s call and return (`cells_callInit_at`, `AtCall.lifts`,
`cells_init_back`), the placement of the arguments (`PlaceRunSpec`), the root's call and return
(`cells_callRoot_at`, `AtCall.lifts`, `cells_root_back`), the result's dispatch
(`cells_result_path`) and, for an even word at `Nat`, the readback and rendering of a cell
(`readNat_run`, `renderBig_run`, `cells_output_big`). The model's call (`LinkedAt.callBig`) runs
`cx_init` and the root at one clock: the clock is the trace's bound at `cx_init`'s call, raised
past the trace's bound at the root's call (`ObjectEval.call_mono`). The root's call in the model
starts from the placement's bytes, the machine's from those with the argument slots written; the
slots lie outside the call's mapping (`rootCall_map_congr`). A run stopped by a memory fault has
an empty trace, which every outcome of the model admits (`resArms_nil`).

The placement run is the premise `PlaceRunSpec`.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.Sem (Result Obs Resource)
open IxCC.X86.Exe.Plain (PlainCallMatchesBig PlainCallMatches objPlainCallBig PrintsResult ReportsMsg
  PlainOutcome writeSeq_nil PlainRootMatches plainResultOk failMessage parseArgsListBig PlainShowsBig)

/-! ## The placement run -/

/-- A byte of one of the five argument slots at `stackTop`. -/
def PlaceSlotByte (L : Layout) (a : Word) : Prop :=
  ∃ i < 5, ∃ j < 8, a = UInt64.ofNat (L.stackTop + 8 * i) + UInt64.ofNat j

/-- The placement blocks' run, from block `B.place0` after a status-0 `cx_init`: when
`placeArgs` fails, to the heap message with the file and every byte outside the region and the
slots kept; when it places, to the root's call with the slots holding the argument words and
every other byte the placed memory's, which is the input memory outside the region; or a
memory fault. -/
def PlaceRunSpec : Prop :=
  ∀ {input : X86.Exe.Input} (ce : Certified input) {D : Driver}
    (_hDr : D.region = UInt64.ofNat input.layout.regionStart)
    (_hDs : D.size = UInt64.ofNat input.layout.region)
    {sp0 : Word} {args : List (List Nat)} (_hargs : ArgsOk args) {ns : List Nat}
    (_hp : parseArgsListBig args = .ok ns) (_hlen : args.length = input.arity)
    {core : Core} {fl : ByteEval.Flags} (_hA : ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns core),
    (match X86.placeArgs D core.memory.bytes ns with
     | none => ∃ n core' fl',
        ByteEval.run ce.bytes fetchBase n ⟨core, (cellsAt ce).addr B.place0 0, fl⟩ =
          .ok ⟨core', (cellsAt ce).addr (X86.Exe.B.message .heap) 0, fl'⟩ ∧
        FileIn (cellsAt ce) core'.memory ∧
        ∀ a, D.inRegion a = false → ¬ PlaceSlotByte input.layout a →
          core'.memory.bytes a = core.memory.bytes a
     | some (ws, m) => ∃ n core' fl',
        ByteEval.run ce.bytes fetchBase n ⟨core, (cellsAt ce).addr B.place0 0, fl⟩ =
          .ok ⟨core', (cellsAt ce).addr X86.Exe.B.callRoot 0, fl'⟩ ∧
        core'.readReg .rbp = UInt64.ofNat input.layout.stackTop ∧
        core'.readReg .r13 = UInt64.ofNat input.layout.stackTop ∧
        core'.readReg .r14 = UInt64.ofNat input.layout.regionStart ∧
        core'.readReg .rsp = UInt64.ofNat input.layout.shellTop ∧
        (∀ k < 5, core'.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * k)) = ws.getD k 0) ∧
        FileIn (cellsAt ce) core'.memory ∧
        (∀ a, ¬ PlaceSlotByte input.layout a → core'.memory.bytes a = m.bytes a) ∧
        ∀ a, D.inRegion a = false → m.bytes a = core.memory.bytes a) ∨
    ∃ m, FaultsWithin ce.bytes ⟨core, (cellsAt ce).addr B.place0 0, fl⟩ m

/-! ## The arms at one model result -/

/-- `CallArms` at the model result `res` of one call. -/
def ResArms (result : ResultKind) (arity : Nat) (res : Result (Option Obs)) (ρ : List Sys) : Prop :=
  (∃ v, PlainCallMatchesBig result res (.value v) ∧
    (PrintsResult result v ρ ∨ 2 ^ 63 ≤ v ∧ ReportsMsg arity .heap ρ)) ∨
  (PlainCallMatchesBig result res .notValue ∧ ReportsMsg arity .notValue ρ) ∨
  (∃ m, PlainCallMatchesBig result res (.fail m) ∧ ReportsMsg arity m ρ) ∨
  (PlainCallMatchesBig result res .timeout ∧ ρ = []) ∨
  PlainCallMatchesBig result res .stuck

theorem ResArms.lift {linked : Driver → Driver.Site → LinkedAt} {textSize arity : Nat}
    {result : ResultKind} {ns : List Nat} {ρ : List Sys} {D : Driver} {site : Driver.Site}
    {r : Linked.Root} {k : Nat}
    (hroot : (linked D site).linked.roots[0]? = some r)
    (hD1 : D.Ok textSize) (hD2 : (D.withSite site).Ok textSize)
    (h : ResArms result arity ((linked D site).callBig r ns k) ρ) :
    CallArms linked textSize arity result ns ρ := by
  have hmk : ∀ out, PlainCallMatchesBig result ((linked D site).callBig r ns k) out →
      objPlainCallBig linked textSize result ns out :=
    fun out hm => ⟨D, site, r, k, hroot, hD1, hD2, hm⟩
  rcases h with ⟨v, hv, hp⟩ | ⟨hv, hp⟩ | ⟨m, hv, hp⟩ | ⟨hv, hp⟩ | hv
  · exact .inl ⟨v, hmk _ hv, hp⟩
  · exact .inr (.inl ⟨hmk _ hv, hp⟩)
  · exact .inr (.inr (.inl ⟨m, hmk _ hv, hp⟩))
  · exact .inr (.inr (.inr (.inl ⟨hmk _ hv, hp⟩)))
  · exact .inr (.inr (.inr (.inr (hmk _ hv))))

/-- **The empty trace** satisfies the arms at every model result. -/
theorem resArms_nil (result : ResultKind) (arity : Nat) (res : Result (Option Obs)) :
    ResArms result arity res [] := by
  cases res with
  | timeout => exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  | stuck => exact .inr (.inr (.inr (.inr rfl)))
  | trap => exact .inr (.inr (.inl ⟨.trap, rfl, writeSeq_nil 2 _ _⟩))
  | resource f =>
    cases f with
    | heap => exact .inr (.inr (.inl ⟨.heap, rfl, writeSeq_nil 2 _ _⟩))
    | stack => exact .inr (.inr (.inl ⟨.stack, rfl, writeSeq_nil 2 _ _⟩))
    | natOverflow => exact .inr (.inr (.inl ⟨.natOverflow, rfl, writeSeq_nil 2 _ _⟩))
  | ok o =>
    cases o with
    | none =>
      refine .inr (.inl ⟨?_, writeSeq_nil 2 _ _⟩)
      cases result <;> exact .inl rfl
    | some obs =>
      cases result with
      | nat =>
        cases obs with
        | nat v => exact .inl ⟨v, rfl, .inl (writeSeq_nil 1 0 _)⟩
        | ctor c fs => exact .inr (.inl ⟨.inr ⟨.ctor c fs, rfl, fun _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | word w => exact .inr (.inl ⟨.inr ⟨.word w, rfl, fun _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | bytes bs => exact .inr (.inl ⟨.inr ⟨.bytes bs, rfl, fun _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | arr es => exact .inr (.inl ⟨.inr ⟨.arr es, rfl, fun _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
      | enum n =>
        cases obs with
        | ctor c fs =>
          by_cases hck : fs = [] ∧ c < n
          · obtain ⟨rfl, hclt⟩ := hck
            exact .inl ⟨c, ⟨rfl, hclt⟩, .inl (writeSeq_nil 1 0 _)⟩
          · exact .inr (.inl ⟨.inr ⟨.ctor c fs, rfl, fun c' hc' heq => by
              cases heq; exact hck ⟨rfl, hc'⟩⟩, writeSeq_nil 2 _ _⟩)
        | nat v => exact .inr (.inl ⟨.inr ⟨.nat v, rfl, fun _ _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | word w => exact .inr (.inl ⟨.inr ⟨.word w, rfl, fun _ _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | bytes bs => exact .inr (.inl ⟨.inr ⟨.bytes bs, rfl, fun _ _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)
        | arr es => exact .inr (.inl ⟨.inr ⟨.arr es, rfl, fun _ _ h => by cases h⟩, writeSeq_nil 2 _ _⟩)

/-- A resource failure reported with its status code's message. -/
theorem resArms_resource {result : ResultKind} {arity : Nat} {ρ : List Sys} (f : Resource)
    (h : ReportsMsg arity (failMessage (ObjectEval.Resource.code f)) ρ) :
    ResArms result arity (.resource f) ρ := by
  cases f with
  | heap => exact .inr (.inr (.inl ⟨.heap, rfl, h⟩))
  | stack => exact .inr (.inr (.inl ⟨.stack, rfl, h⟩))
  | natOverflow => exact .inr (.inr (.inl ⟨.natOverflow, rfl, h⟩))

theorem resArms_trap {result : ResultKind} {arity : Nat} {ρ : List Sys}
    (h : ReportsMsg arity (failMessage 4) ρ) : ResArms result arity .trap ρ :=
  .inr (.inr (.inl ⟨.trap, rfl, h⟩))

theorem resource_code_ne (f : Resource) : ObjectEval.Resource.code f ≠ 0 := by
  cases f <;> decide

theorem lirView_bytes (D : Driver) {m₁ m₂ : Memory} (h : m₁.bytes = m₂.bytes) :
    D.lirView m₁ = D.lirView m₂ := by
  simp only [Driver.lirView, h]

section
variable {input : X86.Exe.Input} (ce : Certified input)

/-! ## The result: readback and rendering of a cell -/

/-- From block `B.render0` with an even word at `Nat`: the arms at the model's observation of
that word. -/
theorem render_arms {r : Linked.Root} (hrm : PlainRootMatches input r) (hkind : input.result = .nat)
    (L : Linked) (s₀ : ByteEval.State) (hLD : L.driver = cellsInitDriver ce s₀)
    {mem : Memory} {c : Core} {fl : ByteEval.Flags} (hbytes : c.memory.bytes = mem.bytes)
    (hfile : FileIn (cellsAt ce) c.memory)
    (hrsp : c.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (heven : (c.readReg .rdx).toNat % 2 = 0)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨c, (cellsAt ce).addr B.render0 0, fl⟩ σ) :
    ResArms input.result input.arity (.ok (L.observeBig r (c.readReg .rdx) mem)) σ := by
  have hobs := obs_nat hrm L hkind (c.readReg .rdx) mem
  rw [hLD, ← lirView_bytes _ hbytes] at hobs
  rw [hobs, hkind]
  have hP := cells_renderAt_driver ce s₀
  have hE := cellsInitDriver_end ce s₀
  have hreg := cellsInitDriver_region ce s₀
  rcases readNat_run hP (by decide) (by decide) (by omega) (core := c) (fl := fl) heven with hRN | ⟨m, hf⟩
  · cases hrb : Rt.readbackNatWord ((cellsInitDriver ce s₀).lirView c.memory) (c.readReg .rdx) with
    | none =>
      rw [hrb] at hRN
      obtain ⟨k, c', fl', hrun, hmem, -⟩ := hRN
      rcases TraceN.through hrun ht with rfl | ⟨-, ht'⟩
      · exact resArms_nil _ _ _
      exact .inr (.inl ⟨.inl rfl, exe_report_path (cellsExeAt ce) .notValue (hmem ▸ hfile) ht'⟩)
    | some v =>
      rw [hrb] at hRN
      obtain ⟨ls, k, c', fl', hrun, hmem, hr8, hr9, hls, hcan, hv, hlo, hhi, hkeep⟩ := hRN
      rcases TraceN.through hrun ht with rfl | ⟨-, ht'⟩
      · exact resArms_nil _ _ _
      rw [← hmem] at hls
      obtain ⟨hroom, hnoroom⟩ := renderBig_run hP (by decide) (by decide) hE (core := c') (fl := fl')
        hr8 hr9 hls hcan hlo hhi
      by_cases hneed : 20 * ls.length + 64 ≤
          (cellsInitDriver ce s₀).region.toNat + (cellsInitDriver ce s₀).size.toNat -
            ((c.readReg .rdx).toNat + 24 + 8 * ls.length) ∨
          20 * ls.length + 64 ≤ (c.readReg .rdx).toNat - (cellsInitDriver ce s₀).region.toNat
      · rcases hroom hneed with ⟨k2, c2, fl2, hrun2, hrsi, hrbx, -, hslice, -, -, -, hkeep2⟩ | ⟨m, hf⟩
        · rcases TraceN.through hrun2 ht' with rfl | ⟨-, ht2⟩
          · exact resArms_nil _ _ _
          have hrsp2 : c2.readReg .rsp = UInt64.ofNat input.layout.shellTop := by
            rw [hkeep2 .rsp (by decide), hkeep .rsp (by decide), hrsp]
          have hlen : (c2.readReg .rbx).toNat - (c2.readReg .rsi).toNat =
              (Plain.natDecimal (Rt.limbsToNatList ls)).length + 1 := by omega
          have hprint := cells_output_big ce hrsp2 (hreg.1 ▸ hrsi) (by omega)
            (by rw [hlen]; exact hslice) ht2
          rw [hv] at hprint
          exact .inl ⟨v, rfl, .inl hprint⟩
        · rw [TraceN.nil_of_faults hf ht']
          exact resArms_nil _ _ _
      · obtain ⟨k2, c2, fl2, hrun2, hmem2, -⟩ := hnoroom hneed
        rcases TraceN.through hrun2 ht' with rfl | ⟨-, ht2⟩
        · exact resArms_nil _ _ _
        have hrep := exe_report_path (cellsExeAt ce) .heap (by rw [hmem2, hmem]; exact hfile) ht2
        exact .inl ⟨v, rfl, .inr ⟨hv ▸ canonical_ge hcan, hrep⟩⟩
  · rw [TraceN.nil_of_faults hf ht]
    exact resArms_nil _ _ _

/-! ## The root's call and return -/

/-- From the root's call: the arms at the model's call of the root on the machine's bytes at
clock `K`, for a trace bound `n ≤ K`. -/
theorem root_arms {r : Linked.Root} (hrm : PlainRootMatches input r) (L : Linked)
    (s₀ : ByteEval.State) (hLD : L.driver = cellsInitDriver ce s₀)
    {c : Core} {fl : ByteEval.Flags} {ws : List Word}
    (hrbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hfile : FileIn (cellsAt ce) c.memory) {s₂ : ByteEval.State}
    (hat : AtCall ce.bytes input.object input.root
      ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)) ws c.memory.bytes s₂)
    {K n : Nat} (hnK : n ≤ K) {σ : List Sys} (ht : TraceN ce.bytes n s₂ σ) :
    ResArms input.result input.arity
      ((ObjectEval.call input.object input.root
          ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).base
          (((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).core ws c.memory.bytes)
          ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).flags K).map
        (fun v => L.observeBig r v.1 v.2)) σ := by
  obtain ⟨text, htext, htw, hfit⟩ := cells_file_text ce
  have hlift := hat.lifts htext htw hfit (cellsRootDriver_ok ce s₀ c fl) rfl K
  cases hcall : ObjectEval.call input.object input.root
      ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).base
      (((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).core ws c.memory.bytes)
      ((cellsInitDriver ce s₀).withSite (cellsRootSite ce c fl)).flags K with
  | timeout =>
    rw [hcall] at hlift
    rcases hlift with ⟨s', hr'⟩ | hf
    · rcases TraceN.through hr' ht with rfl | ⟨hle, -⟩
      · exact resArms_nil _ _ _
      · omega
    · rw [TraceN.nil_of_faults hf ht]
      exact resArms_nil _ _ _
  | stuck => exact .inr (.inr (.inr (.inr rfl)))
  | resource f =>
    rw [hcall] at hlift
    rcases hlift with ⟨m, s', -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht with rfl | ⟨-, ht'⟩
      · exact resArms_nil _ _ _
      rcases cells_root_back ce s₀ hr13 hfile hret ht' with ⟨-, hrep⟩ | ⟨h0, -⟩
      · exact resArms_resource f hrep
      · exact absurd h0 (resource_code_ne f)
    · rw [TraceN.nil_of_faults hf ht]
      exact resArms_nil _ _ _
  | trap =>
    rw [hcall] at hlift
    rcases hlift with ⟨m, s', -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht with rfl | ⟨-, ht'⟩
      · exact resArms_nil _ _ _
      rcases cells_root_back ce s₀ hr13 hfile hret ht' with ⟨-, hrep⟩ | ⟨h0, -⟩
      · exact resArms_trap hrep
      · exact absurd h0 (by decide)
    · rw [TraceN.nil_of_faults hf ht]
      exact resArms_nil _ _ _
  | ok p =>
    obtain ⟨w, mem⟩ := p
    rw [hcall] at hlift
    show ResArms _ _ (.ok (L.observeBig r w mem)) σ
    rcases hlift with ⟨m, s', -, hr', hret, hrdx, hbytes, -⟩ | hf
    · rcases TraceN.through hr' ht with rfl | ⟨-, ht'⟩
      · exact resArms_nil _ _ _
      rcases cells_root_back ce s₀ hr13 hfile hret ht' with ⟨h0, -⟩ | ⟨-, hback⟩
      · exact absurd rfl h0
      rcases hback with rfl | ⟨c', fl', n', ht12, hmem', hrdx', hrsp', hsaved, hfile'⟩
      · exact resArms_nil _ _ _
      have hrbp' : c'.readReg .rbp = UInt64.ofNat input.layout.stackTop :=
        (hsaved .rbp (by simp [SysV.calleeSaved])).trans hrbp
      have hres := cells_result_path ce hrbp' hrsp' hfile' ht12
      have hw : c'.readReg .rdx = w := hrdx'.trans hrdx
      rw [hw] at hres
      rcases hres with ⟨hodd, hif⟩ | ⟨heven, hne, hrep⟩ | ⟨heven, hk, hrest⟩
      · cases hok : plainResultOk input.result w
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hif
          exact .inr (.inl ⟨obs_notValue_odd hrm L mem hodd hok, hif⟩)
        · simp only [hok, ↓reduceIte] at hif
          exact .inl ⟨_, obs_value hrm L mem hok, .inl hif⟩
      · exact .inr (.inl ⟨obs_notValue_enum hrm L mem heven hne, hrep⟩)
      · rcases hrest with rfl | ⟨c3, fl3, n3, ht3, hmem3, hkeep3⟩
        · exact resArms_nil _ _ _
        have hdx3 : c3.readReg .rdx = w := (hkeep3 .rdx (by decide) (by decide)).trans hw
        have hres3 := render_arms ce hrm hk L s₀ hLD (mem := mem)
          (by rw [hmem3, hmem', hbytes]) (hmem3 ▸ hfile')
          ((hkeep3 .rsp (by decide) (by decide)).trans hrsp') (by rw [hdx3]; exact heven) ht3
        rw [hdx3] at hres3
        exact hres3
    · rw [TraceN.nil_of_faults hf ht]
      exact resArms_nil _ _ _

/-! ## The placement and the root's call -/

theorem slotByte_unmapped (s₀ : ByteEval.State) (site : Driver.Site) {a : Word}
    (h : PlaceSlotByte input.layout a) : ((cellsInitDriver ce s₀).withSite site).mapped a = false := by
  obtain ⟨i, hi, j, hj, rfl⟩ := h
  have hL := cellsLayout_numbers ce
  simp only at hL
  have hd : dataBase = 268435456 := rfl
  rw [Driver.withSite_mapped]
  apply cellsInitDriver_unmapped ce s₀
  refine .inr ?_
  rw [← UInt64.ofNat_add, toNat_small (show input.layout.stackTop + 8 * i + j < 2 ^ 64 by omega)]
  omega

/-- From block `B.place0` after `cx_init` returned `v0` at clock `k`: the arms of the model's
call. -/
theorem place_arms (hplace : PlaceRunSpec) {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {args : List (List Nat)} (hargs : ArgsOk args) {ns : List Nat}
    (hp : parseArgsListBig args = .ok ns) (hlen : args.length = input.arity)
    (s₀ : ByteEval.State) {k : Nat} {v0 : Word × Memory}
    (hinit : ObjectEval.call input.object Rt.Procs.initSymbol (cellsInitDriver ce s₀).base
      ((cellsInitDriver ce s₀).core [(cellsInitDriver ce s₀).size, (cellsInitDriver ce s₀).budget]
        (cellsInitDriver ce s₀).initBytes) (cellsInitDriver ce s₀).flags k = .ok v0)
    {sp0 : Word} {c : Core} {fl : ByteEval.Flags}
    (hA : ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns c) (hbytes : c.memory.bytes = v0.2.bytes)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨c, (cellsAt ce).addr 50 0, fl⟩ σ) :
    CallArms (linkedOf input.object roots) ce.plan.placement.textSize input.arity input.result ns σ := by
  have hD1 := cellsInitDriver_ok ce s₀
  have hcb : ∀ site K, k ≤ K → (linkedOf input.object roots (cellsInitDriver ce s₀) site).callBig r ns K =
      match X86.placeArgs (cellsInitDriver ce s₀) c.memory.bytes ns with
      | none => .resource .heap
      | some (ws, m) =>
        ((linkedOf input.object roots (cellsInitDriver ce s₀) site).rootCallWords r ws m.bytes K).map
          fun v' => (linkedOf input.object roots (cellsInitDriver ce s₀) site).linked.observeBig r v'.1 v'.2 := by
    intro site K hK
    have hK' : (linkedOf input.object roots (cellsInitDriver ce s₀) site).linked.initCall K = .ok v0 :=
      (ObjectEval.call_mono _ _ _ _ _ hK (fun h => nomatch h.symm.trans hinit)).trans hinit
    unfold LinkedAt.callBig
    rw [hK', hbytes]
    rfl
  rcases hplace ce (D := cellsInitDriver ce s₀) rfl rfl hargs hp hlen (fl := fl) hA with hpl | ⟨m, hf⟩
  · cases hpa : X86.placeArgs (cellsInitDriver ce s₀) c.memory.bytes ns with
    | none =>
      rw [hpa] at hpl
      obtain ⟨n1, c1, fl1, hrun, hfile1, -⟩ := hpl
      refine ResArms.lift (site := cellsRootSite ce c fl) (k := k) hroot0 hD1 (cellsRootDriver_ok ce s₀ c fl) ?_
      rw [hcb _ _ (Nat.le_refl _), hpa]
      rcases TraceN.through hrun ht with rfl | ⟨-, ht1⟩
      · exact resArms_nil _ _ _
      exact .inr (.inr (.inl ⟨.heap, rfl, exe_report_path (cellsExeAt ce) .heap hfile1 ht1⟩))
    | some p =>
      obtain ⟨ws, m⟩ := p
      rw [hpa] at hpl
      obtain ⟨n1, c1, fl1, hrun, hrbp1, hr13, hr14, -, hslots, hfile1, hslotb, -⟩ := hpl
      rcases TraceN.through hrun ht with rfl | ⟨-, ht1⟩
      · exact callArms_nil (cellsInitDriver ce s₀) (cellsRootSite ce c fl) k hroot0 hD1
          (cellsRootDriver_ok ce s₀ c fl)
      rcases cells_callRoot_at ce s₀ (fl := fl1) hrbp1 hr13 hr14 hslots with ⟨s₂, hrun2, hat⟩ | hf
      · refine ResArms.lift (site := cellsRootSite ce c1 fl1) (k := k + (n - n1 - 9)) hroot0 hD1
          (cellsRootDriver_ok ce s₀ c1 fl1) ?_
        rw [hcb _ _ (Nat.le_add_right _ _), hpa]
        have hcong := rootCall_map_congr
          (linkedOf input.object roots (cellsInitDriver ce s₀) (cellsRootSite ce c1 fl1)).linked r
          input.object r.symbol (D := (cellsInitDriver ce s₀).withSite (cellsRootSite ce c1 fl1))
          (Driver.withSite_mapped _ _) ws (b₁ := m.bytes) (b₂ := c1.memory.bytes) (fun a ha => by
            by_cases hs : PlaceSlotByte input.layout a
            · rw [slotByte_unmapped ce s₀ _ hs] at ha; cases ha
            · exact (hslotb a hs).symm) (k + (n - n1 - 9))
        refine (congrArg (fun res => ResArms input.result input.arity res σ) hcong).mpr ?_
        rcases TraceN.through hrun2 ht1 with rfl | ⟨-, ht2⟩
        · exact resArms_nil _ _ _
        rw [hrm.1]
        exact root_arms ce hrm _ s₀ rfl hrbp1 hr13 hfile1 hat (by omega) ht2
      · rw [TraceN.nil_of_faults hf ht1]
        exact callArms_nil (cellsInitDriver ce s₀) (cellsRootSite ce c fl) k hroot0 hD1
          (cellsRootDriver_ok ce s₀ c fl)
  · rw [TraceN.nil_of_faults hf ht]
    exact callArms_nil (cellsInitDriver ce s₀) (cellsRootSite ce c fl) k hroot0 hD1
      (cellsRootDriver_ok ce s₀ c fl)

/-! ## `cx_init`'s call and return -/

/-- From block 8 with the arguments parsed: the arms of the model's call. -/
theorem init_arms (hplace : PlaceRunSpec) {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {args : List (List Nat)} (hargs : ArgsOk args) {ns : List Nat}
    (hp : parseArgsListBig args = .ok ns) (hlen : args.length = input.arity)
    {sp0 : Word} {c : Core} {fl : ByteEval.Flags}
    (hA : ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns c)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n ⟨c, (cellsAt ce).addr 8 0, fl⟩ σ) :
    CallArms (linkedOf input.object roots) ce.plan.placement.textSize input.arity input.result ns σ := by
  rcases cells_callInit_at ce hA.r13 hA.r14 ht with rfl | ⟨s₀, n0, ht0, hmem0, hsaved0, hinitB, hat⟩
  · exact callArms_nil (cellsInitDriver ce ⟨c, (cellsAt ce).addr 8 0, fl⟩) (cellsRootSite ce c fl) 0
      hroot0 (cellsInitDriver_ok ce _) (cellsRootDriver_ok ce _ c fl)
  have hD1 := cellsInitDriver_ok ce s₀
  have hD2 := cellsRootDriver_ok ce s₀ c fl
  have hnil := callArms_nil (linked := linkedOf input.object roots) (arity := input.arity)
    (result := input.result) (ns := ns) (cellsInitDriver ce s₀) (cellsRootSite ce c fl) n0 hroot0 hD1 hD2
  obtain ⟨text, htext, htw, hfit⟩ := cells_file_text ce
  have hlift := hat.lifts htext htw hfit hD1 rfl n0
  have hcb : (linkedOf input.object roots (cellsInitDriver ce s₀) (cellsRootSite ce c fl)).callBig r ns n0 =
      (ObjectEval.call input.object Rt.Procs.initSymbol (cellsInitDriver ce s₀).base
        ((cellsInitDriver ce s₀).core [(cellsInitDriver ce s₀).size, (cellsInitDriver ce s₀).budget]
          (cellsInitDriver ce s₀).initBytes) (cellsInitDriver ce s₀).flags n0).bind fun v =>
        match X86.placeArgs (cellsInitDriver ce s₀) v.2.bytes ns with
        | none => .resource .heap
        | some (ws, m) =>
          ((linkedOf input.object roots (cellsInitDriver ce s₀) (cellsRootSite ce c fl)).rootCallWords
            r ws m.bytes n0).map fun v' =>
              (linkedOf input.object roots (cellsInitDriver ce s₀) (cellsRootSite ce c fl)).linked.observeBig
                r v'.1 v'.2 := rfl
  cases hcall : ObjectEval.call input.object Rt.Procs.initSymbol (cellsInitDriver ce s₀).base
      ((cellsInitDriver ce s₀).core [(cellsInitDriver ce s₀).size, (cellsInitDriver ce s₀).budget]
        (cellsInitDriver ce s₀).initBytes) (cellsInitDriver ce s₀).flags n0 with
  | timeout =>
    rw [hcall] at hlift
    rcases hlift with ⟨s', hr'⟩ | hf
    · rcases TraceN.through hr' ht0 with rfl | ⟨hle, -⟩
      · exact hnil
      · omega
    · rw [TraceN.nil_of_faults hf ht0]
      exact hnil
  | stuck =>
    rw [hcall] at hcb
    exact ResArms.lift hroot0 hD1 hD2 (by rw [hcb]; exact .inr (.inr (.inr (.inr rfl))))
  | resource f =>
    rw [hcall] at hlift hcb
    rcases hlift with ⟨m, s₁, -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht0 with rfl | ⟨-, ht1⟩
      · exact hnil
      rcases cells_init_back ce hA hmem0 hsaved0 hinitB hret ht1 with ⟨-, hrep⟩ | ⟨h0, -⟩
      · exact ResArms.lift hroot0 hD1 hD2 (by rw [hcb]; exact resArms_resource f hrep)
      · exact absurd h0 (resource_code_ne f)
    · rw [TraceN.nil_of_faults hf ht0]
      exact hnil
  | trap =>
    rw [hcall] at hlift hcb
    rcases hlift with ⟨m, s₁, -, hr', hret⟩ | hf
    · rcases TraceN.through hr' ht0 with rfl | ⟨-, ht1⟩
      · exact hnil
      rcases cells_init_back ce hA hmem0 hsaved0 hinitB hret ht1 with ⟨-, hrep⟩ | ⟨h0, -⟩
      · exact ResArms.lift hroot0 hD1 hD2 (by rw [hcb]; exact resArms_trap hrep)
      · exact absurd h0 (by decide)
    · rw [TraceN.nil_of_faults hf ht0]
      exact hnil
  | ok v0 =>
    rw [hcall] at hlift
    rcases hlift with ⟨m, s₁, -, hr', hret, -, hbytes1, -⟩ | hf
    · rcases TraceN.through hr' ht0 with rfl | ⟨-, ht1⟩
      · exact hnil
      rcases cells_init_back ce hA hmem0 hsaved0 hinitB hret ht1 with ⟨h0, -⟩ | ⟨-, hback⟩
      · exact absurd rfl h0
      rcases hback with rfl | ⟨c50, fl50, n50, ht50, hmem50, -, hA50⟩
      · exact hnil
      exact place_arms ce hplace hroot0 hrm hargs hp hlen s₀ hcall hA50
        (by rw [hmem50]; exact hbytes1) ht50
    · rw [TraceN.nil_of_faults hf ht0]
      exact hnil

end

/-! ## The shell -/

section
variable (hplace : PlaceRunSpec)

include hplace in
/-- **The cells `--exe` shell theorem**: for every executable the cells shell's `writeChecked`
made, run from `Process.Loaded` with `ArgsOk args`, every finite trace of the process satisfies
`PlainShowsBig`. -/
theorem cells_shell_sound {input : X86.Exe.Input} (ce : Certified input)
    {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : Plain.PlainRootMatches input r)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    Plain.PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨n, ht0⟩ := Trace.toN hσ
  obtain ⟨hrip0, hfile0, hab0⟩ := hload
  have hrip : s₀.rip = (cellsAt ce).addr 0 0 := hrip0.trans (cells_entry_addr ce)
  have ht0' : TraceN ce.bytes n ⟨s₀.core, (cellsAt ce).addr 0 0, s₀.flags⟩ σ := by
    have : s₀ = ⟨s₀.core, (cellsAt ce).addr 0 0, s₀.flags⟩ := by
      cases s₀; cases hrip; rfl
    rwa [← this]
  rcases exe_confine_run (cellsExeAt ce) s₀.core s₀.flags hfile0 ht0' with
    href | hpre | ⟨core2, fl2, n2, σ2, rfl, ht2, hmem2, hrsp2⟩
  · exact .inl href
  · exact .inr (.inl hpre)
  have hfile2 : FileIn (cellsAt ce) core2.memory := by rw [hmem2]; exact hfile0
  have hab2 : ArgBlock core2.memory (core2.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a) := by
    rw [hmem2, hrsp2]; exact hab0
  have hpre : (started (fileBase + ce.checked.plan.placement.dataOffset) ++ []) <+:
      started (fileBase + ce.checked.plan.placement.dataOffset) := by
    rw [List.append_nil]; exact List.prefix_refl _
  rcases cells_args_run ce hargs hfile2 hab2 ht2 with rfl | ⟨hwrong, hrep⟩ | ⟨hlen, hpar⟩
  · exact .inr (.inl hpre)
  · exact .inr (.inr ⟨_, rfl, .inl ⟨hwrong, hrep⟩⟩)
  · cases hp : parseArgsListBig args with
    | bad =>
      rw [hp] at hpar
      exact .inr (.inr ⟨_, rfl, .inr ⟨hlen, by rw [hp]; exact hpar⟩⟩)
    | ok ns =>
      rw [hp] at hpar
      rcases hpar with rfl | ⟨c8, fl8, n8, ht8, hA⟩
      · exact .inr (.inl hpre)
      exact .inr (.inr ⟨_, rfl, .inr ⟨hlen, by
        rw [hp]; exact init_arms ce hplace hroot0 hrm hargs hp hlen hA ht8⟩⟩)

end

end IxCC.X86.Exe.Cells
