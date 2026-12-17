import IxCC.X86.Exe.Bytes.Proof.Shell
import IxCC.X86.Exe.Bytes.Proof.Build

/-! # The two object calls of the standard-input shell, and `byte_shell_sound`

From `callInit` (block 8) at the end of the input `bs`: `cx_init`'s call lifted from the
per-call model (`AtCall.lifts`), the builder (`byte_build`), the root's call lifted the
same way, and the shell's handling of each outcome, give `AfterInput` over the model
`callBytes` (`byte_from_callInit`). With the confinement, the argument count and the read
loop this is `byte_shell_sound`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Bytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.Sem (Result Obs)
open IxCC.X86.Exe.Plain (WriteSeq writeSeq_nil PrintsResult renderPlain PlainOutcome PlainCallMatches
  PlainRootMatches readback_nat_iff readback_enum_iff)
open BBk

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

private theorem shr1_toNat (w : Word) : (w >>> 1).toNat = w.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, show (1 : Word).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]

/-- A `Nat` result the model reads back is below `2 ^ 63`. -/
theorem callBytes_nat_lt {L : LinkedAt} {r : Linked.Root} {bs : List UInt8} {k v : Nat}
    {sig : Rt.Sig} (hty : r.ty = some (sig, .nat)) (h : callBytes L r bs k = .ok (some (.nat v))) :
    v < 2 ^ 63 := by
  unfold callBytes at h
  cases h1 : L.linked.initCall k <;> simp [h1, Sem.Result.bind] at h
  rename_i p1
  split at h
  · cases h
  · rename_i bytes' w _
    cases h2 : rootCallWords L r [w] bytes' k <;> simp [h2, Sem.Result.map, Sem.Result.bind] at h
    rename_i p2
    simp only [Linked.observe, hty, Rt.readback] at h
    split at h
    · cases h
      have := shr1_toNat p2.1
      have : p2.1.toNat < 2 ^ 64 := p2.1.toBitVec.isLt
      omega
    · cases h

section
variable {input : X86.Exe.Input} (ce : Certified input)

/-- An outcome of the calls with no system call, for any drivers keeping the contract. -/
theorem byte_nil {roots : List Linked.Root} {r : Linked.Root} (hroot0 : roots[0]? = some r)
    (hrm : PlainRootMatches input r) (bs : List UInt8) (D : Driver) (site : Driver.Site)
    (hD1 : D.Ok ce.plan.placement.textSize) (hD2 : (D.withSite site).Ok ce.plan.placement.textSize) :
    AfterInput (linkedOf input.object roots) ce.plan.placement.textSize input.result bs [] := by
  let L := linkedOf input.object roots D site
  have hmk : ∀ out, CallMatches input.result (callBytes L r bs 0) out →
      objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs out :=
    fun out hm => ⟨D, site, r, 0, hroot0, hD1, hD2, hm⟩
  cases hres : callBytes L r bs 0 with
  | timeout => exact .inr (.inr (.inr (.inl ⟨hmk .timeout hres, rfl⟩)))
  | stuck => exact .inr (.inr (.inr (.inr (hmk .stuck hres))))
  | trap => exact .inr (.inr (.inl ⟨.trap, hmk (.fail .trap) hres, writeSeq_nil 2 _ _⟩))
  | resource f =>
    cases f with
    | heap => exact .inr (.inr (.inl ⟨.heap, hmk (.fail .heap) hres, writeSeq_nil 2 _ _⟩))
    | stack => exact .inr (.inr (.inl ⟨.stack, hmk (.fail .stack) hres, writeSeq_nil 2 _ _⟩))
    | natOverflow => exact .inr (.inr (.inl ⟨.natOverflow, hmk (.fail .natOverflow) hres, writeSeq_nil 2 _ _⟩))
  | ok o =>
    cases o with
    | none =>
      refine .inr (.inl ⟨hmk .notValue ?_, writeSeq_nil 2 _ _⟩)
      show PlainCallMatches input.result _ _
      cases input.result <;> exact .inl hres
    | some obs =>
      cases hkind : input.result with
      | nat =>
        rw [hkind] at hmk
        cases obs with
        | nat v =>
          have htyM := hrm.2.2
          rw [hkind] at htyM
          obtain ⟨sig, hty⟩ := htyM
          exact .inl ⟨v, hmk (.value v) ⟨hres, callBytes_nat_lt hty hres⟩, writeSeq_nil 1 0 _⟩
        | ctor c fs =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.ctor c fs, hres, fun _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | word w =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.word w, hres, fun _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | bytes b =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.bytes b, hres, fun _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | arr es =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.arr es, hres, fun _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
      | enum k =>
        rw [hkind] at hmk
        cases obs with
        | ctor c fs =>
          by_cases hck : fs = [] ∧ c < k
          · rcases hck with ⟨rfl, hclt⟩
            exact .inl ⟨c, hmk (.value c) ⟨hres, hclt⟩, writeSeq_nil 1 0 _⟩
          · exact .inr (.inl ⟨hmk .notValue (.inr ⟨.ctor c fs, hres, fun c' hc' heq => by
              cases heq; exact hck ⟨rfl, hc'⟩⟩), writeSeq_nil 2 _ _⟩)
        | nat v =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.nat v, hres, fun _ _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | word w =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.word w, hres, fun _ _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | bytes b =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.bytes b, hres, fun _ _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)
        | arr es =>
          exact .inr (.inl ⟨hmk .notValue (.inr ⟨.arr es, hres, fun _ _ h => by cases h⟩), writeSeq_nil 2 _ _⟩)

/-- From a return at `ret` (`cx_init`'s at block 8 or the root's at block 10) with a nonzero
status: `cmp rsp, r13` (equal), `initBack`/`rootBack`, then the failure dispatch. -/
theorem byte_back_fail {b j next : Nat} (hb : b = 8 ∧ j = 10 ∧ next = 9 ∨ b = 10 ∧ j = 11 ∧ next = 11)
    {s : ByteEval.State} {status : Nat} (hst : status ≠ 0) (hstLt : status < 2 ^ 64)
    (hrip : s.rip = baddr ce b j)
    (hsp : s.core.readReg .rsp = UInt64.ofNat input.layout.stackTop)
    (hr13 : s.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hax : s.core.readReg .rax = UInt64.ofNat status)
    (hfile : FileAt ce s.core.memory)
    {n : Nat} {σ : List Sys} (ht : TraceN ce.bytes n s σ) :
    ReportsMsg (failMessage (UInt64.ofNat status)) σ := by
  have hcEq : Condition.holds .ne .w64 (s.core.readReg .rsp) (s.core.readReg .r13) = false := by
    rw [hsp, hr13]; simp [Condition.holds]
  have haxNe : (s.core.readReg .rax != 0) = true := by
    rw [hax]
    have : UInt64.ofNat status ≠ 0 := fun h => hst (by
      have := congrArg UInt64.toNat h; rwa [toNat_small hstLt] at this)
    simpa using this
  have hs : s = ⟨s.core, baddr ce b j, s.flags⟩ := by rw [← hrip]
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨f1, e1⟩ := brun_cmpR ce (b := 8) (j := 10) (by decide) (by rw [BBk.block_callInit]; rfl)
      (by rw [BBk.block_callInit]) s.core s.flags hcEq
    have e2 := bstep_movI ce (b := 9) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
      (by rw [BBk.block_initBack]; rfl) s.core f1
    obtain ⟨f3, e3⟩ := brun_ifNz ce (b := 9) (j := 1) (by decide) (by rw [BBk.block_initBack]; rfl)
      (by rw [BBk.block_initBack]) (s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)) f1
      (by change (s.core.readReg .rax != 0) = true; exact haxNe)
    rw [hs] at ht
    rcases TraceN.through (run_comp e1 (run_comp (run_one e2) e3)) ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 2 _ _
    have hp := byte_fail_path ce (core := s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)) hfile ht1
    rwa [show (s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)).readReg .rax = UInt64.ofNat status
      from hax] at hp
  · obtain ⟨f1, e1⟩ := brun_cmpR ce (b := 10) (j := 11) (by decide) (by rw [BBk.block_callRoot]; rfl)
      (by rw [BBk.block_callRoot]) s.core s.flags hcEq
    have e2 := bstep_movI ce (b := 11) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
      (by rw [BBk.block_rootBack]; rfl) s.core f1
    obtain ⟨f3, e3⟩ := brun_ifNz ce (b := 11) (j := 1) (by decide) (by rw [BBk.block_rootBack]; rfl)
      (by rw [BBk.block_rootBack]) (s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)) f1
      (by change (s.core.readReg .rax != 0) = true; exact haxNe)
    rw [hs] at ht
    rcases TraceN.through (run_comp e1 (run_comp (run_one e2) e3)) ht with rfl | ⟨-, ht1⟩
    · exact writeSeq_nil 2 _ _
    have hp := byte_fail_path ce (core := s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)) hfile ht1
    rwa [show (s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)).readReg .rax = UInt64.ofNat status
      from hax] at hp

end

end IxCC.X86.Exe.Bytes
