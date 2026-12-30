import IxCC.X86.Proof.SepMem
import IxCC.X86.Proof.SeparationTactics
import IxCC.X86.IxMP.StepLemmas
import IxCC.X86.Spec.Bisim
import Lean.Elab.Tactic

/-!
# Separation-Logic Weakest Precondition & `xstep`/`xsep` Tactics (`IxCC.X86.Proof.X86WP`)

Port of Doppio's `X86WP` layer (`wpS`, `MemRd`, `MemWr`, `xsep`, `xstep`, `xnorm`,
`reserve_split` framing; Apache-2.0, see `IxCC/IxCC/X86/Proof/NOTICE`) bridged directly
to `IxCC.X86.ByteEval`, `IxCC.X86.Spec.specRun` (via `Spec.Bisim`), and
`IxCC.X86.IxMP.Machine` (`execScalarSeq`, `execFlatSeq`, `mixedRun`).

Zero modification to `IxCC.X86` TCB definitions; 100% proof-only library.
-/

set_option autoImplicit false

namespace IxCC.X86.Proof.X86WP

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.IxMP
open IxCC.X86.Proof
open IxCC.X86.Proof.SepPred

/-! ## 1. Weakest Preconditions (`wpS` and `wpFlatS`) -/

/-- Weakest precondition for a straight-line scalar sequence over `IxCC.X86.ByteEval`
(and hence `IxCC.X86.Spec.specRun`). `s` supplies registers, `rip`, and `flags`;
`M : SepPred` specifies the separation-logic memory invariant. -/
def wpS (prog : List (Op × List Arg)) (Q : ByteEval.State → Prop)
    (s : ByteEval.State) (M : SepPred) : Prop :=
  ∀ m : Memory, m ⊨ M →
    ∃ s' : ByteEval.State,
      execScalarSeq prog { s with core := { s.core with memory := m } } = .ok s' ∧ Q s'

/-- Weakest precondition for a mixed scalar + AVX-512 + AVX-512-Ext sequence over
`IxCC.X86.IxMP.execFlatSeq` (and hence `IxMP.mixedRun`). -/
def wpFlatS (prog : List FlatInstr) (Q : Avx512State → Prop)
    (s : Avx512State) (M : SepPred) : Prop :=
  ∀ m : Memory, m ⊨ M →
    ∃ s' : Avx512State,
      execFlatSeq prog { s with core := { s.core with memory := m } } = .ok s' ∧ Q s'

/-! ### Bridges to `ByteEval.run`, `Spec.specRun`, and `IxMP.mixedRun` -/

/-- Lift a `wpS` proof directly to `ByteEval.run` over encoded bytes `pre ++ encode sub ++ suf`. -/
theorem wpS_to_byteRun {pre suf : List UInt8} {sub : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred} {textBase : Word}
    (hwp : wpS sub Q s M)
    (hmem : s.core.memory ⊨ M)
    (hvalid : ∀ p ∈ sub, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true)
    (hlinear : ∀ p ∈ sub, ∀ st st',
      ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ st = .ok st' →
      st'.rip = st.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length)
    (hrip : s.rip = textBase + UInt64.ofNat pre.length)
    (hbound : pre.length + (Encode.encodeRowsList sub).length < 2 ^ 64) :
    ∃ s' : ByteEval.State,
      ByteEval.run ⟨(pre ++ Encode.encodeRowsList sub ++ suf).toArray⟩ textBase sub.length s = .ok s' ∧
      Q s' := by
  obtain ⟨s', hseq, hQ⟩ := hwp s.core.memory hmem
  have hrun := byteRun_seq pre suf sub hvalid hlinear textBase s hrip hbound
  exact ⟨s', by rw [hrun]; exact hseq, hQ⟩

/-- Lift a `wpS` proof directly to the independent architectural specification `IxCC.X86.Spec.specRun`
via `IxCC.X86.Spec.Bisim`. -/
theorem wpS_to_specRun {pre suf : List UInt8} {sub : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred} {textBase : Word}
    (hwp : wpS sub Q s M)
    (hmem : s.core.memory ⊨ M)
    (hvalid : ∀ p ∈ sub, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true)
    (hlinear : ∀ p ∈ sub, ∀ st st',
      ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ st = .ok st' →
      st'.rip = st.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length)
    (hrip : s.rip = textBase + UInt64.ofNat pre.length)
    (hbound : pre.length + (Encode.encodeRowsList sub).length < 2 ^ 64) :
    ∃ s' : ByteEval.State,
      Spec.specRun ⟨(pre ++ Encode.encodeRowsList sub ++ suf).toArray⟩ textBase sub.length
        (Spec.SpecState.ofByte s) = .ok (Spec.SpecState.ofByte s') ∧
      Q s' := by
  obtain ⟨s', hrun, hQ⟩ := wpS_to_byteRun hwp hmem hvalid hlinear hrip hbound
  exact ⟨s', specRun_of_byteRun hrun, hQ⟩

/-- Lift a `wpFlatS` proof directly to `IxMP.mixedRun` over mixed scalar + AVX-512 bytes. -/
theorem wpFlatS_to_mixedRun {pre suf : List UInt8} {sub : List FlatInstr}
    {Q : Avx512State → Prop} {s : Avx512State} {M : SepPred} {textBase : Word}
    (hwp : wpFlatS sub Q s M)
    (hmem : s.core.memory ⊨ M)
    (hvalid : ∀ ins ∈ sub, ins.valid = true)
    (hlinear : ∀ ins ∈ sub, ∀ st st',
      execFlat ins ins.encode.length st = .ok st' →
      st'.rip = st.rip + UInt64.ofNat ins.encode.length)
    (hrip : s.rip = textBase + UInt64.ofNat pre.length)
    (hbound : pre.length + (encodeFlatList sub).length < 2 ^ 64) :
    ∃ s' : Avx512State,
      mixedRun ⟨(pre ++ encodeFlatList sub ++ suf).toArray⟩ textBase sub.length s = .ok s' ∧
      Q s' := by
  obtain ⟨s', hseq, hQ⟩ := hwp s.core.memory hmem
  have hrun := mixedRun_seq pre suf sub hvalid hlinear textBase s hrip hbound
  exact ⟨s', by rw [hrun]; exact hseq, hQ⟩

/-! ## 2. Structural Rules (`wpS` & `wpFlatS`) -/

theorem wpS_nil {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (h : ∀ m : Memory, m ⊨ M → Q { s with core := { s.core with memory := m } }) :
    wpS [] Q s M :=
  fun m hm => ⟨{ s with core := { s.core with memory := m } }, rfl, h m hm⟩

theorem wpS_conseq {prog : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M M' : SepPred}
    (hM : M ⊢ₛ M') (h : wpS prog Q s M') : wpS prog Q s M :=
  fun m hm => h m (satisfies_mono hM hm)

theorem wpS_exists {α : Sort _} {prog : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M : α → SepPred}
    (h : ∀ x, wpS prog Q s (M x)) : wpS prog Q s (fun f => ∃ x, M x f) :=
  fun m ⟨x, hx⟩ => h x m hx

theorem wpS_mono {prog : List (Op × List Arg)} {Q Q' : ByteEval.State → Prop}
    {s : ByteEval.State} {M : SepPred}
    (hQ : ∀ st, Q st → Q' st) (h : wpS prog Q s M) : wpS prog Q' s M :=
  fun m hm => let ⟨s', hseq, hq⟩ := h m hm; ⟨s', hseq, hQ s' hq⟩

theorem wpS_congr {prog : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s s' : ByteEval.State} {M : SepPred} (hs : s = s') (h : wpS prog Q s' M) :
    wpS prog Q s M := hs ▸ h

theorem wpS_congr2 {prog : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s s' : ByteEval.State} {M M' : SepPred} (hs : s = s') (hM : M = M')
    (h : wpS prog Q s' M') : wpS prog Q s M := hs ▸ hM ▸ h

theorem wpS_append {p₁ p₂ : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M : SepPred}
    (h : wpS p₁ (fun s₁ => ∃ M₁, s₁.core.memory ⊨ M₁ ∧ wpS p₂ Q s₁ M₁) s M) :
    wpS (p₁ ++ p₂) Q s M := by
  intro m hm
  obtain ⟨s₁, h1, M₁, hm₁, hwp₂⟩ := h m hm
  obtain ⟨s₂, h2, hQ⟩ := hwp₂ s₁.core.memory hm₁
  exact ⟨s₂, execScalarSeq_append p₁ p₂ h1 h2, hQ⟩

theorem wpFlatS_nil {Q : Avx512State → Prop} {s : Avx512State} {M : SepPred}
    (h : ∀ m : Memory, m ⊨ M → Q { s with core := { s.core with memory := m } }) :
    wpFlatS [] Q s M :=
  fun m hm => ⟨{ s with core := { s.core with memory := m } }, rfl, h m hm⟩

theorem wpFlatS_conseq {prog : List FlatInstr} {Q : Avx512State → Prop}
    {s : Avx512State} {M M' : SepPred}
    (hM : M ⊢ₛ M') (h : wpFlatS prog Q s M') : wpFlatS prog Q s M :=
  fun m hm => h m (satisfies_mono hM hm)

theorem wpFlatS_mono {prog : List FlatInstr} {Q Q' : Avx512State → Prop}
    {s : Avx512State} {M : SepPred}
    (hQ : ∀ st, Q st → Q' st) (h : wpFlatS prog Q s M) : wpFlatS prog Q' s M :=
  fun m hm => let ⟨s', hseq, hq⟩ := h m hm; ⟨s', hseq, hQ s' hq⟩

theorem wpFlatS_congr2 {prog : List FlatInstr} {Q : Avx512State → Prop}
    {s s' : Avx512State} {M M' : SepPred} (hs : s = s') (hM : M = M')
    (h : wpFlatS prog Q s' M') : wpFlatS prog Q s M := hs ▸ hM ▸ h

/-! ## 3. Doppio-Style Memory Access Predicates (`MemRd` / `MemWr`) -/

/-- Every `IxCC.X86.Memory` satisfying `M` holds `w.truncate v` at `addr` (readable). -/
def MemRd (M : SepPred) (addr : Word) (w : Width) (v : Word) : Prop :=
  ∀ m : Memory, m ⊨ M → m.read? w addr = .ok (w.truncate v)

/-- Every `IxCC.X86.Memory` satisfying `M` holds 64-bit word `v` at `addr` (readable). -/
def MemRd64 (M : SepPred) (addr : Word) (v : Word) : Prop :=
  ∀ m : Memory, m ⊨ M → m.read64? addr = .ok v

/-- Every `IxCC.X86.Memory` satisfying `M` is writable at `addr` (width `w`), and writing `v`
yields a memory satisfying `M'`. -/
def MemWr (M : SepPred) (addr : Word) (w : Width) (v : Word) (M' : SepPred) : Prop :=
  ∀ m : Memory, m ⊨ M →
    m.write? w addr v = .ok (m.write w addr v) ∧ (m.write w addr v) ⊨ M'

/-- 64-bit write obligation preserving arbitrary framing `M'`. -/
def MemWr64 (M : SepPred) (addr : Word) (v : Word) (M' : SepPred) : Prop :=
  ∀ m : Memory, m ⊨ M →
    m.write64? addr v = .ok (m.write64 addr v) ∧ (m.write64 addr v) ⊨ M'

/-- 512-bit AVX-512 read obligation over `M`. -/
def MemRd512 (M : SepPred) (addr : Word) (v : Vec512) : Prop :=
  ∀ m : Memory, m ⊨ M → Avx512.read512? m addr = .ok v

/-- 512-bit AVX-512 write obligation preserving arbitrary framing `M'`. -/
def MemWr512 (M : SepPred) (addr : Word) (v : Vec512) (M' : SepPred) : Prop :=
  ∀ m : Memory, m ⊨ M →
    Avx512.write512? m addr v = .ok (Avx512.writeBytes64 m addr v) ∧
    (Avx512.writeBytes64 m addr v) ⊨ M'

theorem MemRd.of_wordRO {M F : SepPred} {addr : Word} {w : Width} {v : Word}
    (h : M ⊢ₛ wordRO w addr v ⋆ F) : MemRd M addr w v :=
  fun _ hm => read?_sep_ro (satisfies_mono h hm)

theorem MemRd.of_wordAt {M F : SepPred} {addr : Word} {w : Width} {v : Word}
    (h : M ⊢ₛ wordAt w addr v ⋆ F) : MemRd M addr w v :=
  fun _ hm => read?_sep_rw (satisfies_mono h hm)

theorem MemRd64.of_word64RO {M F : SepPred} {addr v : Word}
    (h : M ⊢ₛ word64RO addr v ⋆ F) : MemRd64 M addr v :=
  fun _ hm => read64?_sep_ro (satisfies_mono h hm)

theorem MemRd64.of_word64RW {M F : SepPred} {addr v : Word}
    (h : M ⊢ₛ word64RW addr v ⋆ F) : MemRd64 M addr v :=
  fun _ hm => read64?_sep_rw (satisfies_mono h hm)

theorem MemWr.of_owned {M F : SepPred} {addr : Word} {w : Width} {v : Word}
    (h : M ⊢ₛ Owned w.bytes addr ⋆ F) : MemWr M addr w v (wordAt w addr v ⋆ F) :=
  fun _ hm => write?_sep_owned (satisfies_mono h hm)

theorem MemWr.of_wordAt {M F : SepPred} {addr : Word} {w : Width} {old v : Word}
    (h : M ⊢ₛ wordAt w addr old ⋆ F) : MemWr M addr w v (wordAt w addr v ⋆ F) :=
  fun _ hm => write?_sep_rw (satisfies_mono h hm)

theorem MemWr64.of_owned {M F : SepPred} {addr v : Word}
    (h : M ⊢ₛ Owned 8 addr ⋆ F) : MemWr64 M addr v (word64RW addr v ⋆ F) :=
  fun _ hm => write64?_sep_owned (satisfies_mono h hm)

theorem MemWr64.of_word64RW {M F : SepPred} {addr old v : Word}
    (h : M ⊢ₛ word64RW addr old ⋆ F) : MemWr64 M addr v (word64RW addr v ⋆ F) :=
  fun _ hm => write64?_sep_rw (satisfies_mono h hm)

theorem MemWr64.of_reserve {M F : SepPred} {d : Nat} {rsp v : Word}
    (h : M ⊢ₛ Reserve d rsp ⋆ F) (hd : 8 ≤ d) (hdBound : d < 2 ^ 64) :
    MemWr64 M (rsp - 8) v (word64RW (rsp - 8) v ⋆ (Reserve (d - 8) (rsp - 8) ⋆ F)) :=
  fun _ hm => write64?_sep_reserve hd hdBound (satisfies_mono h hm)

theorem MemRd512.of_vec512RO {M F : SepPred} {addr : Word} {v : Vec512}
    (h : M ⊢ₛ vec512RO addr v ⋆ F) : MemRd512 M addr v :=
  fun _ hm => read512?_sep_ro (satisfies_mono h hm)

theorem MemRd512.of_vec512RW {M F : SepPred} {addr : Word} {v : Vec512}
    (h : M ⊢ₛ vec512RW addr v ⋆ F) : MemRd512 M addr v :=
  fun _ hm => read512?_sep_rw (satisfies_mono h hm)

theorem MemWr512.of_owned {M F : SepPred} {addr : Word} {v : Vec512}
    (h : M ⊢ₛ Owned 64 addr ⋆ F) : MemWr512 M addr v (vec512RW addr v ⋆ F) :=
  fun _ hm => write512?_sep_owned (satisfies_mono h hm)

theorem MemWr512.of_vec512RW {M F : SepPred} {addr : Word} {old v : Vec512}
    (h : M ⊢ₛ vec512RW addr old ⋆ F) : MemWr512 M addr v (vec512RW addr v ⋆ F) :=
  fun _ hm => write512?_sep_rw (satisfies_mono h hm)

/-- Weakening pick rule: extract `Owned w.bytes a` out of `wordAt w a v`. -/
theorem pick_owned_wordAt {Q F : SepPred} {n : Nat} {w : Width} {a v : Word}
    (h : Q ⊢ₛ wordAt w a v ⋆ F) (hn : w.bytes = n) :
    Q ⊢ₛ Owned n a ⋆ F :=
  hn ▸ ent_trans h (sep_mono Owned.of_wordAt (ent_refl F))

/-- Weakening pick rule: extract `Owned 8 a` out of `word64RW a v`. -/
theorem pick_owned_word64RW {Q F : SepPred} {a v : Word}
    (h : Q ⊢ₛ word64RW a v ⋆ F) :
    Q ⊢ₛ Owned 8 a ⋆ F :=
  ent_trans h (sep_mono Owned.of_word64RW (ent_refl F))

/-- Weakening pick rule: extract `Owned 64 a` out of `vec512RW a v`. -/
theorem pick_owned_vec512RW {Q F : SepPred} {a : Word} {v : Vec512}
    (h : Q ⊢ₛ vec512RW a v ⋆ F) :
    Q ⊢ₛ Owned 64 a ⋆ F :=
  ent_trans h (sep_mono Owned.of_vec512RW (ent_refl F))

/-- Weakening pick rule: extract `wordRO w a v` out of `wordAt w a v`. -/
theorem pick_ro_wordAt {Q F : SepPred} {w : Width} {a v : Word}
    (h : Q ⊢ₛ wordAt w a v ⋆ F) :
    Q ⊢ₛ wordRO w a v ⋆ F :=
  ent_trans h (sep_mono (wordAt_to_wordRO w a v) (ent_refl F))

/-- Weakening pick rule: extract `word64RO a v` out of `word64RW a v`. -/
theorem pick_ro_word64RW {Q F : SepPred} {a v : Word}
    (h : Q ⊢ₛ word64RW a v ⋆ F) :
    Q ⊢ₛ word64RO a v ⋆ F :=
  ent_trans h (sep_mono (word64RW_to_word64RO a v) (ent_refl F))

/-- Weakening pick rule: extract `vec512RO a v` out of `vec512RW a v`. -/
theorem pick_ro_vec512RW {Q F : SepPred} {a : Word} {v : Vec512}
    (h : Q ⊢ₛ vec512RW a v ⋆ F) :
    Q ⊢ₛ vec512RO a v ⋆ F :=
  ent_trans h (sep_mono (vec512RW_to_vec512RO a v) (ent_refl F))

/-! ## 4. Instruction WP Step Rules (`wpS` Scalar, ADX, BMI2, Stack) -/

private theorem memAddr_eval_withMem (addr : MemAddr) (c : Core) (m : Memory) :
    addr.eval { c with memory := m } = addr.eval c := rfl

private theorem core_setReg_withMem (c : Core) (m : Memory) (r : GPR) (v : Word) :
    ({ c with memory := m } : Core).setReg r v = { c.setReg r v with memory := m } := rfl

private theorem core_readReg_withMem (c : Core) (m : Memory) (r : GPR) :
    ({ c with memory := m } : Core).readReg r = c.readReg r := rfl

theorem wpS_movRR {dst src : GPR} {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M : SepPred}
    (h : wpS rest Q
      { s with
        core := s.core.setReg dst (s.core.readReg src)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .mov, w := .w64, form := .MR } [.reg dst, .reg src]).length } M) :
    wpS (({ mn := .mov, w := .w64, form := .MR }, [.reg dst, .reg src]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_movRR dst src _ _) hseq, hQ⟩

theorem wpS_movImm32 {dst : GPR} {imm : Word} {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M : SepPred}
    (himm : imm.toNat < 2 ^ 32)
    (h : wpS rest Q
      { s with
        core := s.core.setReg dst imm
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .mov, w := .w32, form := .OI } [.reg dst, .imm imm]).length } M) :
    wpS (({ mn := .mov, w := .w32, form := .OI }, [.reg dst, .imm imm]) :: rest) Q s M := by
  intro m hm
  have hu : imm.toUInt32.toUInt64 = imm := by
    apply UInt64.toNat_inj.mp
    rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt himm]
  obtain ⟨s', hseq, hQ⟩ := h m hm
  refine ⟨s', execScalarSeq_step ?_ hseq, hQ⟩
  have hx := exec_movImm32 dst imm.toUInt32
    (Encode.encodeList { mn := .mov, w := .w32, form := .OI } [.reg dst, .imm imm]).length
    { s with core := { s.core with memory := m } }
  rwa [hu] at hx

theorem wpS_load64 {dst : GPR} {addr : MemAddr} {v : Word} {rest : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (hrd : MemRd64 M (addr.eval s.core) v)
    (h : wpS rest Q
      { s with
        core := s.core.setReg dst v
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .mov, w := .w64, form := .RM } [.reg dst, .mem addr]).length } M) :
    wpS (({ mn := .mov, w := .w64, form := .RM }, [.reg dst, .mem addr]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_load64 dst addr v _ _ (hrd m hm)) hseq, hQ⟩

theorem wpS_store64 {addr : MemAddr} {src : GPR} {rest : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M M' : SepPred}
    (hwr : MemWr64 M (addr.eval s.core) (s.core.readReg src) M')
    (h : wpS rest Q
      { s with
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .mov, w := .w64, form := .MR } [.mem addr, .reg src]).length } M') :
    wpS (({ mn := .mov, w := .w64, form := .MR }, [.mem addr, .reg src]) :: rest) Q s M := by
  intro m hm
  obtain ⟨hw, hm'⟩ := hwr m hm
  obtain ⟨s', hseq, hQ⟩ := h (m.write64 (addr.eval s.core) (s.core.readReg src)) hm'
  exact ⟨s', execScalarSeq_step (exec_store64 addr src _ _ _ hw) hseq, hQ⟩

theorem wpS_lea64 {dst : GPR} {addr : MemAddr} {rest : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (h : wpS rest Q
      { s with
        core := s.core.setReg dst (addr.eval s.core)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .lea, w := .w64, form := .RM } [.reg dst, .mem addr]).length } M) :
    wpS (({ mn := .lea, w := .w64, form := .RM }, [.reg dst, .mem addr]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_lea64 dst addr _ _) hseq, hQ⟩

theorem wpS_addRR {dst src : GPR} {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M : SepPred}
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst + s.core.readReg src)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .add, w := .w64, form := .MR } [.reg dst, .reg src]).length
        flags := ByteEval.aluFlags .add .w64 (s.core.readReg dst) (s.core.readReg src) } M) :
    wpS (({ mn := .add, w := .w64, form := .MR }, [.reg dst, .reg src]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_addRR dst src _ _) hseq, hQ⟩

theorem wpS_addRM {dst : GPR} {addr : MemAddr} {v : Word} {rest : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (hrd : MemRd64 M (addr.eval s.core) v)
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst + v)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .add, w := .w64, form := .RM } [.reg dst, .mem addr]).length
        flags := ByteEval.aluFlags .add .w64 (s.core.readReg dst) v } M) :
    wpS (({ mn := .add, w := .w64, form := .RM }, [.reg dst, .mem addr]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_addRM dst addr v _ _ (hrd m hm)) hseq, hQ⟩

theorem wpS_addImm8 {dst : GPR} {imm : Word} {rest : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst + imm)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .add, w := .w64, form := .MI8 } [.reg dst, .imm imm]).length
        flags := ByteEval.aluFlags .add .w64 (s.core.readReg dst) imm } M) :
    wpS (({ mn := .add, w := .w64, form := .MI8 }, [.reg dst, .imm imm]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_addImm8 dst imm _ _) hseq, hQ⟩

theorem wpS_subRR {dst src : GPR} {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M : SepPred}
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst - s.core.readReg src)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .sub, w := .w64, form := .MR } [.reg dst, .reg src]).length
        flags := ByteEval.aluFlags .sub .w64 (s.core.readReg dst) (s.core.readReg src) } M) :
    wpS (({ mn := .sub, w := .w64, form := .MR }, [.reg dst, .reg src]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_subRR dst src _ _) hseq, hQ⟩

theorem wpS_subImm8 {dst : GPR} {imm : Word} {rest : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst - imm)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .sub, w := .w64, form := .MI8 } [.reg dst, .imm imm]).length
        flags := ByteEval.aluFlags .sub .w64 (s.core.readReg dst) imm } M) :
    wpS (({ mn := .sub, w := .w64, form := .MI8 }, [.reg dst, .imm imm]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_subImm8 dst imm _ _) hseq, hQ⟩

theorem wpS_dec64 {dst : GPR} {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M : SepPred}
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst - 1)
        rip := s.rip + UInt64.ofNat (Encode.encodeList (Op.decM .w64) [.reg dst]).length
        flags := {
          carry := s.flags.carry
          zero := (ByteEval.aluFlags .sub .w64 (s.core.readReg dst) 1).zero
          sign := (ByteEval.aluFlags .sub .w64 (s.core.readReg dst) 1).sign
          overflow := (ByteEval.aluFlags .sub .w64 (s.core.readReg dst) 1).overflow } } M) :
    wpS ((Op.decM .w64, [.reg dst]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_dec64 dst _ _) hseq, hQ⟩

theorem wpS_xor32Self {dst : GPR} {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M : SepPred}
    (h : wpS rest Q
      { core := s.core.setReg dst 0
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .xor, w := .w32, form := .MR } [.reg dst, .reg dst]).length
        flags := { carry := some false, zero := some true, sign := some false, overflow := some false } } M) :
    wpS (({ mn := .xor, w := .w32, form := .MR }, [.reg dst, .reg dst]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_xor32Self dst _ _) hseq, hQ⟩

theorem wpS_adcRM {dst : GPR} {addr : MemAddr} {v : Word} {cf : Bool}
    {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (hcf : s.flags.carry = some cf)
    (hrd : MemRd64 M (addr.eval s.core) v)
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst + v + if cf then 1 else 0)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .adc, w := .w64, form := .RM } [.reg dst, .mem addr]).length
        flags := ByteEval.adcFlags .w64 (s.core.readReg dst) v cf } M) :
    wpS (({ mn := .adc, w := .w64, form := .RM }, [.reg dst, .mem addr]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_adcRM dst addr v cf _ _ hcf (hrd m hm)) hseq, hQ⟩

theorem wpS_adcImm8 {dst : GPR} {imm : Word} {cf : Bool}
    {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (hcf : s.flags.carry = some cf)
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst + imm + if cf then 1 else 0)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .adc, w := .w64, form := .MI8 } [.reg dst, .imm imm]).length
        flags := ByteEval.adcFlags .w64 (s.core.readReg dst) imm cf } M) :
    wpS (({ mn := .adc, w := .w64, form := .MI8 }, [.reg dst, .imm imm]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_adcImm8 dst imm cf _ _ hcf) hseq, hQ⟩

theorem wpS_sbbRM {dst : GPR} {addr : MemAddr} {v : Word} {cf : Bool}
    {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (hcf : s.flags.carry = some cf)
    (hrd : MemRd64 M (addr.eval s.core) v)
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst - v - if cf then 1 else 0)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .sbb, w := .w64, form := .RM } [.reg dst, .mem addr]).length
        flags := ByteEval.sbbFlags .w64 (s.core.readReg dst) v cf } M) :
    wpS (({ mn := .sbb, w := .w64, form := .RM }, [.reg dst, .mem addr]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_sbbRM dst addr v cf _ _ hcf (hrd m hm)) hseq, hQ⟩

theorem wpS_mulxRR {lo hi src : GPR} {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M : SepPred}
    (h : wpS rest Q
      { s with
        core := (s.core.setReg lo (IxMP.Word.mulWideLo (s.core.readReg src) (s.core.readReg .rdx)))
                  |>.setReg hi (IxMP.Word.mulWideHi (s.core.readReg src) (s.core.readReg .rdx))
        rip := s.rip + UInt64.ofNat (Encode.encodeList (Op.mulxVRM .w64) [.reg lo, .reg hi, .reg src]).length } M) :
    wpS ((Op.mulxVRM .w64, [.reg lo, .reg hi, .reg src]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_mulxRR lo hi src _ _) hseq, hQ⟩

theorem wpS_mulxRM {lo hi : GPR} {addr : MemAddr} {v : Word} {rest : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (hrd : MemRd64 M (addr.eval s.core) v)
    (h : wpS rest Q
      { s with
        core := (s.core.setReg lo (IxMP.Word.mulWideLo v (s.core.readReg .rdx)))
                  |>.setReg hi (IxMP.Word.mulWideHi v (s.core.readReg .rdx))
        rip := s.rip + UInt64.ofNat (Encode.encodeList (Op.mulxVRM .w64) [.reg lo, .reg hi, .mem addr]).length } M) :
    wpS ((Op.mulxVRM .w64, [.reg lo, .reg hi, .mem addr]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_mulxRM lo hi addr v _ _ (hrd m hm)) hseq, hQ⟩

theorem wpS_adcxRR {dst src : GPR} {cf : Bool} {rest : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (hcf : s.flags.carry = some cf)
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst + s.core.readReg src + if cf then 1 else 0)
        rip := s.rip + UInt64.ofNat (Encode.encodeList (Op.adcxRM .w64) [.reg dst, .reg src]).length
        flags := { s.flags with
          carry := some (decide (2 ^ 64 ≤ (s.core.readReg dst).toNat +
            (s.core.readReg src).toNat + (if cf then 1 else 0))) } } M) :
    wpS ((Op.adcxRM .w64, [.reg dst, .reg src]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_adcxRR dst src cf _ _ hcf) hseq, hQ⟩

theorem wpS_adcxRM {dst : GPR} {addr : MemAddr} {v : Word} {cf : Bool}
    {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (hcf : s.flags.carry = some cf)
    (hrd : MemRd64 M (addr.eval s.core) v)
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst + v + if cf then 1 else 0)
        rip := s.rip + UInt64.ofNat (Encode.encodeList (Op.adcxRM .w64) [.reg dst, .mem addr]).length
        flags := { s.flags with
          carry := some (decide (2 ^ 64 ≤ (s.core.readReg dst).toNat +
            v.toNat + (if cf then 1 else 0))) } } M) :
    wpS ((Op.adcxRM .w64, [.reg dst, .mem addr]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_adcxRM dst addr v cf _ _ hcf (hrd m hm)) hseq, hQ⟩

theorem wpS_adoxRR {dst src : GPR} {of_ : Bool} {rest : List (Op × List Arg)}
    {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (hof : s.flags.overflow = some of_)
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst + s.core.readReg src + if of_ then 1 else 0)
        rip := s.rip + UInt64.ofNat (Encode.encodeList (Op.adoxRM .w64) [.reg dst, .reg src]).length
        flags := { s.flags with
          overflow := some (decide (2 ^ 64 ≤ (s.core.readReg dst).toNat +
            (s.core.readReg src).toNat + (if of_ then 1 else 0))) } } M) :
    wpS ((Op.adoxRM .w64, [.reg dst, .reg src]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_adoxRR dst src of_ _ _ hof) hseq, hQ⟩

theorem wpS_adoxRM {dst : GPR} {addr : MemAddr} {v : Word} {of_ : Bool}
    {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop} {s : ByteEval.State} {M : SepPred}
    (hof : s.flags.overflow = some of_)
    (hrd : MemRd64 M (addr.eval s.core) v)
    (h : wpS rest Q
      { core := s.core.setReg dst (s.core.readReg dst + v + if of_ then 1 else 0)
        rip := s.rip + UInt64.ofNat (Encode.encodeList (Op.adoxRM .w64) [.reg dst, .mem addr]).length
        flags := { s.flags with
          overflow := some (decide (2 ^ 64 ≤ (s.core.readReg dst).toNat +
            v.toNat + (if of_ then 1 else 0))) } } M) :
    wpS ((Op.adoxRM .w64, [.reg dst, .mem addr]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_adoxRM dst addr v of_ _ _ hof (hrd m hm)) hseq, hQ⟩

theorem wpS_push64 {r : GPR} {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M M' : SepPred}
    (hwr : MemWr64 M (s.core.readReg .rsp - 8) (s.core.readReg r) M')
    (h : wpS rest Q
      { s with
        core := s.core.setReg .rsp (s.core.readReg .rsp - 8)
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .push, w := .w64, form := .O } [.reg r]).length } M') :
    wpS (({ mn := .push, w := .w64, form := .O }, [.reg r]) :: rest) Q s M := by
  intro m hm
  obtain ⟨hw, hm'⟩ := hwr m hm
  obtain ⟨s', hseq, hQ⟩ := h (m.write64 (s.core.readReg .rsp - 8) (s.core.readReg r)) hm'
  exact ⟨s', execScalarSeq_step (exec_push64 r _ _ _ hw) hseq, hQ⟩

theorem wpS_pop64 {r : GPR} {v : Word} {rest : List (Op × List Arg)} {Q : ByteEval.State → Prop}
    {s : ByteEval.State} {M : SepPred}
    (hrd : MemRd64 M (s.core.readReg .rsp) v)
    (h : wpS rest Q
      { s with
        core := (s.core.setReg .rsp (s.core.readReg .rsp + 8)).setReg r v
        rip := s.rip + UInt64.ofNat (Encode.encodeList { mn := .pop, w := .w64, form := .O } [.reg r]).length } M) :
    wpS (({ mn := .pop, w := .w64, form := .O }, [.reg r]) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  exact ⟨s', execScalarSeq_step (exec_pop64 r v _ _ (hrd m hm)) hseq, hQ⟩

/-! ## 5. Mixed Scalar + AVX-512 WP Rules (`wpFlatS`) -/

theorem wpFlatS_vmovdqu64Load {dst : Zmm} {addr : MemAddr} {v : Vec512}
    {rest : List FlatInstr} {Q : Avx512State → Prop} {s : Avx512State} {M : SepPred}
    (hrd : MemRd512 M (addr.eval s.core) v)
    (h : wpFlatS rest Q
      { s.setZmm dst v with
        rip := s.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load dst addr)).encode.length } M) :
    wpFlatS (.avx512 (.vmovdqu64Load dst addr) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  have hx : Avx512State.execInstr (.vmovdqu64Load dst addr) { s with core := { s.core with memory := m } } =
      .ok { (s.setZmm dst v) with core := { (s.setZmm dst v).core with memory := m } } := by
    simp only [Avx512State.execInstr, memAddr_eval_withMem, hrd m hm, Except.mapError, bind,
      Except.bind, Avx512State.setZmm]
    cases dst.toXmm? <;> rfl
  exact ⟨s', execFlatSeq_step (execFlat_avx512_ok hx) hseq, hQ⟩

theorem wpFlatS_vmovdqu64Store {addr : MemAddr} {src : Zmm}
    {rest : List FlatInstr} {Q : Avx512State → Prop} {s : Avx512State} {M M' : SepPred}
    (hwr : MemWr512 M (addr.eval s.core) (s.readZmm src) M')
    (h : wpFlatS rest Q
      { s with
        rip := s.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Store addr src)).encode.length } M') :
    wpFlatS (.avx512 (.vmovdqu64Store addr src) :: rest) Q s M := by
  intro m hm
  obtain ⟨hw, hm'⟩ := hwr m hm
  obtain ⟨s', hseq, hQ⟩ := h (Avx512.writeBytes64 m (addr.eval s.core) (s.readZmm src)) hm'
  have hx : Avx512State.execInstr (.vmovdqu64Store addr src) { s with core := { s.core with memory := m } } =
      .ok { s with core := { s.core with memory := Avx512.writeBytes64 m (addr.eval s.core) (s.readZmm src) } } := by
    have hrz : ({ s with core := { s.core with memory := m } } : Avx512State).readZmm src = s.readZmm src := rfl
    simp only [Avx512State.execInstr, memAddr_eval_withMem, hrz, hw, Except.mapError, bind, Except.bind]
    rfl
  exact ⟨s', execFlatSeq_step (execFlat_avx512_ok hx) hseq, hQ⟩

theorem wpFlatS_vpaddq {dst s1 s2 : Zmm} {rest : List FlatInstr} {Q : Avx512State → Prop}
    {s : Avx512State} {M : SepPred}
    (h : wpFlatS rest Q
      { s.setZmm dst (vec512Add64 (s.readZmm s1) (s.readZmm s2)) with
        rip := s.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq dst s1 s2)).encode.length } M) :
    wpFlatS (.avx512 (.vpaddq dst s1 s2) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  have hx : Avx512State.execInstr (.vpaddq dst s1 s2) { s with core := { s.core with memory := m } } =
      .ok { (s.setZmm dst (vec512Add64 (s.readZmm s1) (s.readZmm s2))) with
        core := { (s.setZmm dst (vec512Add64 (s.readZmm s1) (s.readZmm s2))).core with memory := m } } := by
    simp only [Avx512State.execInstr, Avx512State.setZmm, Avx512State.readZmm]
    cases dst.toXmm? <;> rfl
  exact ⟨s', execFlatSeq_step (execFlat_avx512_ok hx) hseq, hQ⟩

theorem wpFlatS_vpxorq {dst s1 s2 : Zmm} {rest : List FlatInstr} {Q : Avx512State → Prop}
    {s : Avx512State} {M : SepPred}
    (h : wpFlatS rest Q
      { s.setZmm dst (vec512Xor (s.readZmm s1) (s.readZmm s2)) with
        rip := s.rip + UInt64.ofNat (FlatInstr.avx512 (.vpxorq dst s1 s2)).encode.length } M) :
    wpFlatS (.avx512 (.vpxorq dst s1 s2) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  have hx : Avx512State.execInstr (.vpxorq dst s1 s2) { s with core := { s.core with memory := m } } =
      .ok { (s.setZmm dst (vec512Xor (s.readZmm s1) (s.readZmm s2))) with
        core := { (s.setZmm dst (vec512Xor (s.readZmm s1) (s.readZmm s2))).core with memory := m } } := by
    simp only [Avx512State.execInstr, Avx512State.setZmm, Avx512State.readZmm]
    cases dst.toXmm? <;> rfl
  exact ⟨s', execFlatSeq_step (execFlat_avx512_ok hx) hseq, hQ⟩

theorem wpFlatS_vpmullq {dst s1 s2 : Zmm} {rest : List FlatInstr} {Q : Avx512State → Prop}
    {s : Avx512State} {M : SepPred}
    (h : wpFlatS rest Q
      { s.setZmm dst (vec512Mul64 (s.readZmm s1) (s.readZmm s2)) with
        rip := s.rip + UInt64.ofNat (FlatInstr.avx512 (.vpmullq dst s1 s2)).encode.length } M) :
    wpFlatS (.avx512 (.vpmullq dst s1 s2) :: rest) Q s M := by
  intro m hm
  obtain ⟨s', hseq, hQ⟩ := h m hm
  have hx : Avx512State.execInstr (.vpmullq dst s1 s2) { s with core := { s.core with memory := m } } =
      .ok { (s.setZmm dst (vec512Mul64 (s.readZmm s1) (s.readZmm s2))) with
        core := { (s.setZmm dst (vec512Mul64 (s.readZmm s1) (s.readZmm s2))).core with memory := m } } := by
    simp only [Avx512State.execInstr, Avx512State.setZmm, Avx512State.readZmm]
    cases dst.toXmm? <;> rfl
  exact ⟨s', execFlatSeq_step (execFlat_avx512_ok hx) hseq, hQ⟩

/-! ## 6. Normalization & Folding Lemmas for `xnorm` / `xstep` -/

theorem u64_add_zero_fold (x : Word) : x + 0 = x := UInt64.add_zero x
theorem u64_sub_zero_fold (x : Word) : x - 0 = x := UInt64.sub_zero x
theorem u64_add_add_fold (x a b c : Word) (h : a + b = c) : (x + a) + b = x + c := by
  rw [UInt64.add_assoc, h]
theorem u64_sub_add_fold (x a b c : Word) (h : b - a = c) : (x - a) + b = x + c := by
  rw [← h]; apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]; grind
theorem u64_add_sub_fold (x a b c : Word) (h : a - b = c) : (x + a) - b = x + c := by
  rw [← h]; apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]; grind
theorem u64_sub_sub_fold (x a b c : Word) (h : a + b = c) : (x - a) - b = x - c := by
  rw [← h]; apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]; grind

theorem readReg_withMem_fold (c : Core) (m : Memory) (r : GPR) :
    ({ c with memory := m } : Core).readReg r = c.readReg r := rfl

theorem readReg_setReg_eq (c : Core) (r : GPR) (v : Word) :
    (c.setReg r v).readReg r = v := by simp [Core.readReg, Core.setReg, Registers.set]

theorem readReg_setReg_ne (c : Core) {r₁ r₂ : GPR} (hne : r₂ ≠ r₁) (v : Word) :
    (c.setReg r₁ v).readReg r₂ = c.readReg r₂ := by simp [Core.readReg, Core.setReg, Registers.set, hne]

theorem readZmm_mk_eq (c : Core) (z : ZmmRegisters) (rip : Word) (fl : ByteEval.Flags) (r : Zmm) :
    (Avx512State.mk c z rip fl).readZmm r = z.read r := rfl

theorem zmms_setZmm_eq (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).zmms = st.zmms.set r v := by
  unfold Avx512State.setZmm
  cases r.toXmm? <;> rfl

theorem zmmRegs_read_set_eq (z : ZmmRegisters) (r : Zmm) (v : Vec512) :
    (z.set r v).read r = v := by
  simp [ZmmRegisters.read, ZmmRegisters.set]

theorem zmmRegs_read_set_ne (z : ZmmRegisters) {r₁ r₂ : Zmm} (hne : r₂ ≠ r₁) (v : Vec512) :
    (z.set r₁ v).read r₂ = z.read r₂ :=
  ZmmRegisters.read_set_ne z hne v

theorem readZmm_setZmm_eq (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).readZmm r = v := by simp [Avx512State.readZmm, Avx512State.setZmm]

theorem readZmm_setZmm_ne (st : Avx512State) {r₁ r₂ : Zmm} (hne : r₂ ≠ r₁) (v : Vec512) :
    (st.setZmm r₁ v).readZmm r₂ = st.readZmm r₂ := by
  simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_ne _ hne]

theorem core_of_setZmm_readReg (st : Avx512State) (r : Zmm) (v : Vec512) (g : GPR) :
    (st.setZmm r v).core.readReg g = st.core.readReg g := by
  unfold Avx512State.setZmm Core.readReg
  cases r.toXmm? <;> rfl

theorem memAddr_eval_base (b : GPR) (disp : Imm32) (c : Core) :
    ({ base := some b, index := none, scale := .one, displacement := disp } : MemAddr).eval c =
      c.readReg b + signExtend32 disp := by
  simp [MemAddr.eval]

theorem mBase_eval_fold (b : GPR) (disp : Int32) (c : Core) :
    (Asm.mBase b disp).eval c = c.readReg b + signExtend32 disp.toUInt32 := by
  simp [Asm.mBase, MemAddr.eval]

theorem signExtend32_of_zero : signExtend32 0 = 0 := rfl
theorem signExtend32_of_8 : signExtend32 8 = 8 := rfl
theorem signExtend32_of_16 : signExtend32 16 = 16 := rfl
theorem signExtend32_of_24 : signExtend32 24 = 24 := rfl
theorem signExtend32_of_32 : signExtend32 32 = 32 := rfl
theorem signExtend32_of_64 : signExtend32 64 = 64 := rfl

theorem signExtend32_i32_0 : signExtend32 (0 : Int32).toUInt32 = 0 := rfl
theorem signExtend32_i32_8 : signExtend32 (8 : Int32).toUInt32 = 8 := rfl
theorem signExtend32_i32_16 : signExtend32 (16 : Int32).toUInt32 = 16 := rfl
theorem signExtend32_i32_24 : signExtend32 (24 : Int32).toUInt32 = 24 := rfl
theorem signExtend32_i32_32 : signExtend32 (32 : Int32).toUInt32 = 32 := rfl
theorem signExtend32_i32_64 : signExtend32 (64 : Int32).toUInt32 = 64 := rfl

theorem u64_sub_add_cancel_fold (x y : Word) : (x - y) + y = x := u64_sub_add_cancel x y
theorem u64_add_sub_cancel_fold (x y : Word) : (x + y) - y = x := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
  grind

/-! ## 7. Tactics: `xsep`, `xnorm`, and `xstep` -/

namespace Tac

open Lean Meta Elab Tactic

private def attempt (x : MetaM Bool) : MetaM Bool := do
  let s ← saveState
  tryCatchRuntimeEx (do
      if ← x then return true
      s.restore; return false)
    (fun e => do
      if e.isMaxHeartbeat then throw e
      s.restore; return false)

private def applyConst (g : MVarId) (n : Name) : MetaM (List MVarId) := do
  withReducible do
    let c ← mkConstWithFreshMVarLevels n
    g.apply c (cfg := { synthAssignedInstances := false, allowSynthFailures := true })

private def pickLemmas : List Name :=
  [``SepPred.pick_lhere, ``SepPred.pick_rhere, ``SepPred.pick_left,
   ``SepPred.pick_right, ``SepPred.pick_one]

private def pickSearchFuel : Nat → MVarId → MetaM Bool
  | 0, _ => return false
  | fuel + 1, g => do
    if ← IxCC.X86.Proof.Tactic.ecancelGoal g then return true
    for n in pickLemmas do
      if ← attempt (do
          let gs ← applyConst g n
          gs.allM fun g' => do
            if ← g'.isAssigned then return true
            if !(← isProp (← g'.getType)) then return true
            pickSearchFuel fuel g') then return true
    return false

private def pickOwned (g : MVarId) : MetaM Bool := do
  for lem in [``pick_owned_word64RW, ``pick_owned_vec512RW] do
    if ← attempt (do
        let gs ← applyConst g lem
        let props ← gs.filterM fun g' => do isProp (← g'.getType)
        match props with
        | [h] => pickSearchFuel 64 h
        | _ => return false) then return true
  let gs ← applyConst g ``pick_owned_wordAt
  let props ← gs.filterM fun g' => do isProp (← g'.getType)
  match props with
  | [h, hn] =>
      unless ← pickSearchFuel 64 h do return false
      attempt (do hn.refl; return true)
  | _ => return false

private def pickRO (g : MVarId) : MetaM Bool := do
  for lem in [``pick_ro_word64RW, ``pick_ro_vec512RW, ``pick_ro_wordAt] do
    if ← attempt (do
        let gs ← applyConst g lem
        let props ← gs.filterM fun g' => do isProp (← g'.getType)
        match props with
        | [h] => pickSearchFuel 64 h
        | _ => return false) then return true
  return false

/-- Entailment solver combining `ecancelGoal` (fast AC cancellation via `AC.rewriteUnnormalizedRefl`)
with Doppio-style structural picking (`wordAt → Owned`, `wordAt → wordRO`). -/
def solveEntailFuel : Nat → MVarId → MetaM Bool
  | 0, _ => return false
  | fuel + 1, g => do
    if ← IxCC.X86.Proof.Tactic.ecancelGoal g then
      return true
    withReducibleAndInstances do
      let t := (← instantiateMVars (← g.getType)).consumeMData
      if !t.isAppOfArity ``SepPred.entails 2 then return false
      let P := (t.getArg! 1).consumeMData
      if ← attempt (do let _ ← applyConst g ``SepPred.ent_refl; return true) then return true
      for n in [``SepPred.ent_emp_l, ``SepPred.ent_emp_r] do
        if ← attempt (do
            match ← applyConst g n with
            | [g'] => solveEntailFuel fuel g'
            | _ => return false) then return true
      if P.getAppFn.constName? == some ``SepPred.sep then
        let args := P.getAppArgs
        let A := args[args.size - 2]!
        if A.getAppFn.constName? == some ``SepPred.sep then
          return ← attempt (do
            match ← applyConst g ``SepPred.ent_assoc with
            | [g'] => solveEntailFuel fuel g'
            | _ => return false)
        let gs ← applyConst g ``SepPred.ent_step
        match gs with
        | [] => return false
        | g1 :: rest =>
            let picked ← attempt (pickSearchFuel 64 g1) <||> attempt (pickOwned g1) <||> attempt (pickRO g1)
            unless picked do return false
            for g' in rest do
              unless ← g'.isAssigned do
                if ← isProp (← instantiateMVars (← g'.getType)) then
                  unless ← solveEntailFuel fuel g' do return false
            return true
      attempt (do
        match ← applyConst g ``SepPred.ent_leaf with
        | [g'] => pickSearchFuel 64 g' <||> pickOwned g' <||> pickRO g'
        | _ => return false)

def solveEntail (g : MVarId) : MetaM Bool :=
  solveEntailFuel 128 g

private def memRd64Lemmas : List Name :=
  [``MemRd64.of_word64RW, ``MemRd64.of_word64RO]

private def memWr64Lemmas : List Name :=
  [``MemWr64.of_word64RW, ``MemWr64.of_owned, ``MemWr64.of_reserve]

private def memRd512Lemmas : List Name :=
  [``MemRd512.of_vec512RW, ``MemRd512.of_vec512RO]

private def memWr512Lemmas : List Name :=
  [``MemWr512.of_vec512RW, ``MemWr512.of_owned]

private def solveSideGoalFuel : Nat → MVarId → MetaM Bool
  | 0, _ => return false
  | fuel + 1, g => do
    if ← g.isAssigned then return true
    let t ← instantiateMVars (← g.getType)
    -- Try local assumption first (e.g., `hcf : s.flags.carry = some cf`).
    if ← attempt (g.assumptionCore) then return true
    -- Try rfl (e.g. `some cf = some cf`, `0 = 0`, `adcFlags ...`).
    if ← attempt (do g.refl; return true) then return true
    -- Try MemRd64 / MemWr64 / MemRd512 / MemWr512 via `ecancel` / `solveEntail`.
    let head := t.getAppFn.constName?
    let tryMemLemmas (lemmas : List Name) : MetaM Bool := do
      for lem in lemmas do
        if ← attempt (do
            let gs ← applyConst g lem
            gs.allM fun g' => do
              if ← g'.isAssigned then return true
              let ty ← instantiateMVars (← g'.getType)
              if !(← isProp ty) then return true
              if ty.isAppOfArity ``SepPred.entails 2 then
                solveEntail g'
              else
                solveSideGoalFuel fuel g') then return true
      return false
    if head == some ``MemRd64 then return ← tryMemLemmas memRd64Lemmas
    if head == some ``MemWr64 then return ← tryMemLemmas memWr64Lemmas
    if head == some ``MemRd512 then return ← tryMemLemmas memRd512Lemmas
    if head == some ``MemWr512 then return ← tryMemLemmas memWr512Lemmas
    if head == some ``SepPred.entails then return ← solveEntail g
    -- Simple arithmetic/flag side goals (`8 ≤ d`, `d < 2^64`, `imm.toNat < 2^32`, `(adcFlags ...).carry = some ...`).
    let thms : Array Name := #[
      ``adcFlags_w64_carry, ``sbbFlags_w64_carry, ``aluFlags_sub_w64_carry,
      ``aluFlags_sub_w64_zero, ``aluFlags_and_w64_zero
    ]
    let mut sthms : SimpTheorems := {}
    for n in thms do sthms ← sthms.addConst n
    let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[sthms])
    match (← simpTarget g ctx (mayCloseGoal := true)).1 with
    | none => return true
    | some g' =>
        if ← attempt (g'.assumptionCore) then return true
        if ← attempt (do g'.refl; return true) then return true
        return false

private def solveSideGoal (g : MVarId) : MetaM Bool :=
  solveSideGoalFuel 16 g

/-- Build the `Simp.Context` used by `xnorm` / `xstep` to simplify register updates,
effective addresses, and flag projections in linear time. -/
def mkNormSimpCtx : MetaM Simp.Context := do
  let mut sthms : SimpTheorems := {}
  let consts : Array Name := #[
    ``readReg_withMem_fold, ``readReg_setReg_eq, ``readReg_setReg_ne,
    ``readZmm_mk_eq, ``zmms_setZmm_eq, ``zmmRegs_read_set_eq, ``zmmRegs_read_set_ne,
    ``readZmm_setZmm_eq, ``readZmm_setZmm_ne, ``core_of_setZmm_readReg,
    ``memAddr_eval_base, ``mBase_eval_fold,
    ``signExtend32_of_zero, ``signExtend32_of_8, ``signExtend32_of_16,
    ``signExtend32_of_24, ``signExtend32_of_32, ``signExtend32_of_64,
    ``signExtend32_i32_0, ``signExtend32_i32_8, ``signExtend32_i32_16,
    ``signExtend32_i32_24, ``signExtend32_i32_32, ``signExtend32_i32_64,
    ``u64_add_zero_fold, ``u64_sub_zero_fold,
    ``u64_sub_add_cancel_fold, ``u64_add_sub_cancel_fold,
    ``ite_false, ``ite_true, ``Bool.false_eq_true, ``Nat.add_zero,
    ``adcFlags_w64_carry, ``sbbFlags_w64_carry, ``aluFlags_sub_w64_carry,
    ``aluFlags_sub_w64_zero, ``aluFlags_and_w64_zero,
    ``SepPred.emp_sep, ``SepPred.sep_emp
  ]
  for n in consts do
    sthms ← sthms.addConst n
  Simp.mkContext (config := { decide := true, zetaDelta := false }) (simpTheorems := #[sthms])

/-- Normalize the goal using `mkNormSimpCtx` (never unfolding `Encode.encodeList`). -/
def normGoal (ctx : Simp.Context) (g : MVarId) : MetaM (Option MVarId) := do
  let (g?, _) ← simpTarget g ctx (mayCloseGoal := true)
  return g?

private def wpSLemmas : List Name := [
  ``wpS_movRR, ``wpS_movImm32, ``wpS_load64, ``wpS_store64, ``wpS_lea64,
  ``wpS_addRR, ``wpS_addRM, ``wpS_addImm8, ``wpS_subRR, ``wpS_subImm8,
  ``wpS_dec64, ``wpS_xor32Self, ``wpS_adcRM, ``wpS_adcImm8, ``wpS_sbbRM,
  ``wpS_mulxRR, ``wpS_mulxRM, ``wpS_adcxRR, ``wpS_adcxRM, ``wpS_adoxRR, ``wpS_adoxRM,
  ``wpS_push64, ``wpS_pop64
]

private def wpFlatSLemmas : List Name := [
  ``wpFlatS_vmovdqu64Load, ``wpFlatS_vmovdqu64Store,
  ``wpFlatS_vpaddq, ``wpFlatS_vpxorq, ``wpFlatS_vpmullq
]

/-- Perform one `xstep` over a `wpS` or `wpFlatS` goal. Returns `some nextGoals` on progress. -/
def stepOne (ctx : Simp.Context) (g : MVarId) : MetaM (Option (List MVarId)) := do
  let t ← instantiateMVars (← g.getType)
  let head := t.getAppFn.constName?
  let lemmas :=
    if head == some ``wpS then wpSLemmas
    else if head == some ``wpFlatS then wpFlatSLemmas
    else []
  if lemmas.isEmpty then return none
  -- Unfold head `prog` expression one step if it is a named list definition (e.g. `addN_tail1Body`)
  let progArg := t.getArg! 0
  let g ← if !progArg.isAppOf ``List.cons && !progArg.isAppOf ``List.nil then do
      let progWhnf ← whnf progArg
      if progWhnf.isAppOf ``List.cons || progWhnf.isAppOf ``List.nil then
        let newArgs := t.getAppArgs.set! 0 progWhnf
        let newType := mkAppN t.getAppFn newArgs
        g.replaceTargetDefEq newType
      else
        pure g
    else
      pure g
  for lem in lemmas do
    let s ← saveState
    try
      let gs ← applyConst g lem
      let mut remaining : List MVarId := []
      let mut ok := true
      for g' in gs do
        if ← g'.isAssigned then continue
        let ty ← instantiateMVars (← g'.getType)
        let h := ty.getAppFn.constName?
        if h == some ``wpS || h == some ``wpFlatS then
          -- Normalize state expressions in the continuation goal
          let gNorm? ← normGoal ctx g'
          if let some gn := gNorm? then
            remaining := remaining ++ [gn]
        else if ← isProp ty then
          let gNorm? ← normGoal ctx g'
          match gNorm? with
          | none => pure ()
          | some gn =>
              if !(← solveSideGoal gn) then
                ok := false
                break
      if ok then
        return some remaining
      s.restore
    catch e =>
      if e.isMaxHeartbeat then throw e
      s.restore
  return none

/-- Loop `stepOne` up to `fuel` times. -/
def runSteps (ctx : Simp.Context) : Nat → List MVarId → MetaM (List MVarId)
  | 0, gs => return gs
  | _, [] => return []
  | fuel + 1, g :: rest => do
      match ← stepOne ctx g with
      | some next => runSteps ctx fuel (next ++ rest)
      | none =>
          let rest' ← runSteps ctx fuel rest
          return g :: rest'

end Tac

open Lean Meta Elab Tactic Tac in
/-- `xsep` closes a separation-logic entailment `P ⊢ₛ Q` or satisfaction goal `m ⊨ P`
using AC cancellation (`ecancel`) plus cell-to-`Owned` and RW-to-RO weakening. -/
elab "xsep" h:(term)? : tactic => withMainContext do
  let g ← getMainGoal
  match h with
  | none =>
      let ok ← solveEntail g
      unless ok do
        throwError "xsep: could not close goal {← instantiateMVars (← g.getType)}"
      replaceMainGoal []
  | some hStx =>
      let hE ← Term.elabTerm hStx none
      let hT ← instantiateMVars (← inferType hE)
      let tgt ← instantiateMVars (← g.getType)
      if hT.isAppOfArity ``SepPred.satisfies 2 && tgt.isAppOfArity ``SepPred.satisfies 2 then
        let entT ← mkAppM ``SepPred.entails #[hT.getArg! 1, tgt.getArg! 1]
        let eg ← mkFreshExprSyntheticOpaqueMVar entT
        unless ← solveEntail eg.mvarId! do
          throwError "xsep: could not prove entailment {entT}"
        g.assign (← mkAppM ``SepPred.satisfies_mono #[eg, hE])
        replaceMainGoal []
      else
        let ok ← IxCC.X86.Proof.Tactic.ecancelGoal g
        unless ok do
          throwError "xsep: could not close goal {tgt} from {hT}"
        replaceMainGoal []

open Lean Meta Elab Tactic Tac in
/-- `xnorm` normalizes register updates, effective addresses, and flag projections in `wpS`/`wpFlatS`. -/
elab "xnorm" : tactic => withMainContext do
  let ctx ← mkNormSimpCtx
  let g ← getMainGoal
  match ← normGoal ctx g with
  | none => replaceMainGoal []
  | some g' => replaceMainGoal [g']

open Lean Meta Elab Tactic Tac in
/-- `xstep` (or `xstep n`) symbolically steps `wpS` / `wpFlatS` goals, automatically discharging
`MemRd`/`MemWr` separation-logic framing obligations via `ecancel`/`xsep`. -/
elab "xstep" n:(num)? : tactic => do
  let fuel := match n with | some k => k.getNat | none => 1000
  let ctx ← mkNormSimpCtx
  let gs ← getGoals
  let gs' ← runSteps ctx fuel gs
  setGoals gs'

end IxCC.X86.Proof.X86WP
