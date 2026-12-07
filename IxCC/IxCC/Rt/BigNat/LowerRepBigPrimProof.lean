import IxCC.Rt.BigNat.LowerBigProof
import IxCC.Rt.Proof.LowerRep
import IxCC.Rt.Proof.OpsProj
import IxCC.Rt.Proof.OpsWord

/-! # Phase 4 Rep-Aware Lowering (`lowerRepBig`) Primitive & Instruction Refinement
(`IxCC.Rt.BigNat.LowerRepBigPrimProof`)

Proves the complete representation, memory, coercion, operand, primitive, allocation,
projection, fused limb-pair, and instruction refinement layer for `IxCC.Rt.BigNat.LowerBig`
(`lowerRepBig` in the pure/immortal `!cert.hasArrays` fragment) with **zero `sorry`**,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`, and **ZERO `.natOverflow`**
failure disjuncts (`FailsNoOvf`):

1. **Memory & Separation Invariants**: `BumpAt`, `SafeAddr`, `BigHeapExt`, `SafeBigNatCell`,
   `SafeNatVal`, `SafeBoxedAt`, `RepValBig`, `BigCellAt`, `BigHeapAt`, `BigHeapInv`, `RepEnvRel`,
   and `BigNatRuntimeEnv`.
2. **Full Coercion Simulations**: `promoteRaw64ToNatVal_full_sim` (both `< 2^63` fast path AND
   `≥ 2^63` 32-byte canonical 1-limb bump allocation), `box64_full_sim`, `finishRaw64Big_full_sim`,
   `unbox64OrBigNat_full_sim` (both `SafeNatVal` AND `SafeBoxedAt`), `objToNatVal_full_sim`
   (both `SafeNatVal` AND `SafeBoxedAt`).
3. **Full Operand & Primitive Simulations**: `operandBig_full_sim`, `operandRaw64Big_full_sim`,
   `operandNatValBig_full_sim`, `operandAtRepBig_full_sim`, `operandNarrowRepBig_full_sim`,
   `primitiveBig_safe_sim`, `natSuccPeelBig_safe_sim`, `wordBig_narrow_sim`, and
   `primitiveRepBig_sim` covering EVERY arm of `primitiveRepBig`.
4. **Full Allocation, Projection, Limb-Pair & Instruction Simulations**: `allocRepBig_sim`,
   `projRepBig_sim`, `emitLimbPairBig_sim`, and `instrRepBig_sim`. -/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC
open IxCC.Fir (FunId)
open IxCC.Lir (VReg Word)
open IxCC.Rt
open IxCC.Rt.Lower
open IxCC.Rt.LowerRep
open IxCC.Rt.Proof
open IxCC.Rt.Proof.LowerRep (BoxedAt ObjWordRep PrimCoreRaw wordRaw64_core)
open IxCC.Rt.Rc.Array
open IxCC.Src (NatMap)
open IxCC.X86 (Memory)
open IxCC.X86.ELFRodata

/-! ## Section 1: Bump Arena State, Safe Footprints & Monotonic Heap Extension -/

/-- Context-block bump allocator state (`[ctx - 40] = bump`, `[ctx - 32] = limit`,
free arena `[bump, limit)` readable & writable, `ctx + 576 ≤ bump ≤ limit < 2^63`). -/
structure BumpAt (ctx : Word) (m : Memory) (bump limit : Word) : Prop where
  ctxLo : 64 ≤ ctx.toNat
  bumpWord : WordAt m (ctx - 40) bump
  bumpWritable : ∀ i < 8, m.writable (ctx - 40 + UInt64.ofNat i) = true
  limitWord : WordAt m (ctx - 32) limit
  start : ctx.toNat + 576 ≤ bump.toNat
  bumpLe : bump.toNat ≤ limit.toNat
  limitLt : limit.toNat < 2 ^ 63
  bumpAligned : bump.toNat % 8 = 0
  free : ∀ k : Nat, bump.toNat ≤ k → k < limit.toNat →
    m.readable (UInt64.ofNat k) = true ∧ m.writable (UInt64.ofNat k) = true

theorem BumpAt.unique_bump {ctx : Word} {m : Memory} {b₁ b₂ l₁ l₂ : Word}
    (h₁ : BumpAt ctx m b₁ l₁) (h₂ : BumpAt ctx m b₂ l₂) : b₁ = b₂ := by
  have r1 := h₁.bumpWord.read64
  have r2 := h₂.bumpWord.read64
  rw [r1] at r2
  exact Except.ok.inj r2

theorem BumpAt.unique_limit {ctx : Word} {m : Memory} {b₁ b₂ l₁ l₂ : Word}
    (h₁ : BumpAt ctx m b₁ l₁) (h₂ : BumpAt ctx m b₂ l₂) : l₁ = l₂ := by
  have r1 := h₁.limitWord.read64
  have r2 := h₂.limitWord.read64
  rw [r1] at r2
  exact Except.ok.inj r2

/-- A memory byte footprint `[a, a + len)` is disjoint from both the bump-pointer slot
`[ctx - 40, ctx - 32)` and the unallocated arena `[bump, limit)`. -/
def SafeAddr (ctx bump limit : Word) (a len : Nat) : Prop :=
  a + len ≤ ctx.toNat - 40 ∨
  (ctx.toNat - 32 ≤ a ∧ a + len ≤ bump.toNat) ∨
  (limit.toNat ≤ a ∧ a + len ≤ 2 ^ 64)

theorem SafeAddr.mono {ctx b₁ b₂ lim : Word} {a len : Nat}
    (h : SafeAddr ctx b₁ lim a len) (hle : b₁.toNat ≤ b₂.toNat) :
    SafeAddr ctx b₂ lim a len := by
  rcases h with h1 | ⟨h2a, h2b⟩ | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h2a, Nat.le_trans h2b hle⟩)
  · exact Or.inr (Or.inr h3)

theorem SafeAddr.of_heap {ctx bump limit : Word} {a len : Nat}
    (hstart : ctx.toNat + 576 ≤ a) (hhi : a + len ≤ bump.toNat) :
    SafeAddr ctx bump limit a len :=
  Or.inr (Or.inl ⟨by omega, hhi⟩)

theorem SafeAddr.subrange {ctx bump limit : Word} {a len a' len' : Nat}
    (h : SafeAddr ctx bump limit a len) (hlo : a ≤ a') (hhi : a' + len' ≤ a + len) :
    SafeAddr ctx bump limit a' len' := by
  rcases h with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Monotonic heap extension preserving permissions everywhere and preserving all bytes
outside the bump-pointer slot `[ctx - 40, ctx - 32)` and the free arena `[b₁, lim)`. -/
def BigHeapExt (ctx : Word) (m₁ m₂ : Memory) : Prop :=
  m₁ = m₂ ∨
  ∃ b₁ b₂ lim,
    BumpAt ctx m₁ b₁ lim ∧
    BumpAt ctx m₂ b₂ lim ∧
    b₁.toNat ≤ b₂.toNat ∧
    m₂.readable = m₁.readable ∧
    m₂.writable = m₁.writable ∧
    ∀ a : Word,
      (a.toNat < ctx.toNat - 40 ∨
       (ctx.toNat - 32 ≤ a.toNat ∧ a.toNat < b₁.toNat) ∨
       lim.toNat ≤ a.toNat) →
      m₂.bytes a = m₁.bytes a

theorem BigHeapExt.refl (ctx : Word) (m : Memory) : BigHeapExt ctx m m :=
  Or.inl rfl

theorem BigHeapExt.trans {ctx : Word} {m₁ m₂ m₃ : Memory}
    (h₁₂ : BigHeapExt ctx m₁ m₂) (h₂₃ : BigHeapExt ctx m₂ m₃) : BigHeapExt ctx m₁ m₃ := by
  rcases h₁₂ with rfl | ⟨b₁, b₂, lim, hb₁, hb₂, hle₁, hr₁, hw₁, hby₁⟩
  · exact h₂₃
  rcases h₂₃ with rfl | ⟨b₂', b₃, lim', hb₂', hb₃, hle₂, hr₂, hw₂, hby₂⟩
  · exact Or.inr ⟨b₁, b₂, lim, hb₁, hb₂, hle₁, hr₁, hw₁, hby₁⟩
  have hbeq : b₂ = b₂' := hb₂.unique_bump hb₂'
  have hleq : lim = lim' := hb₂.unique_limit hb₂'
  subst hbeq; subst hleq
  refine Or.inr ⟨b₁, b₃, lim, hb₁, hb₃, Nat.le_trans hle₁ hle₂, hr₂.trans hr₁, hw₂.trans hw₁, ?_⟩
  intro a ha
  have ha2 : a.toNat < ctx.toNat - 40 ∨
      (ctx.toNat - 32 ≤ a.toNat ∧ a.toNat < b₂.toNat) ∨ lim.toNat ≤ a.toNat := by
    rcases ha with h | ⟨h1, h2⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, Nat.lt_of_lt_of_le h2 hle₁⟩)
    · exact Or.inr (Or.inr h)
  exact (hby₂ a ha2).trans (hby₁ a ha)

theorem BigHeapExt.bump {ctx : Word} {m₁ m₂ : Memory} {b₁ lim : Word}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hext : BigHeapExt ctx m₁ m₂) :
    ∃ b₂, BumpAt ctx m₂ b₂ lim ∧ b₁.toNat ≤ b₂.toNat := by
  rcases hext with rfl | ⟨b₁', b₂, lim', hb₁', hb₂, hle, -, -, -⟩
  · exact ⟨b₁, hb₁, Nat.le_refl _⟩
  have hbeq : b₁ = b₁' := hb₁.unique_bump hb₁'
  have hleq : lim = lim' := hb₁.unique_limit hb₁'
  subst hbeq; subst hleq
  exact ⟨b₂, hb₂, hle⟩

theorem BigHeapExt.preserves_byte {ctx : Word} {m₁ m₂ : Memory} {b₁ lim : Word}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hext : BigHeapExt ctx m₁ m₂)
    {a : Word} (ha : SafeAddr ctx b₁ lim a.toNat 1) :
    m₂.bytes a = m₁.bytes a ∧ m₂.readable a = m₁.readable a ∧ m₂.writable a = m₁.writable a := by
  rcases hext with rfl | ⟨b₁', b₂, lim', hb₁', _, _, hr, hw, hby⟩
  · exact ⟨rfl, rfl, rfl⟩
  have hbeq : b₁ = b₁' := hb₁.unique_bump hb₁'
  have hleq : lim = lim' := hb₁.unique_limit hb₁'
  subst hbeq; subst hleq
  refine ⟨hby a ?_, by rw [hr], by rw [hw]⟩
  rcases ha with h1 | ⟨h2a, h2b⟩ | ⟨h3a, _⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨h2a, by omega⟩)
  · exact Or.inr (Or.inr h3a)

theorem BigHeapExt.preserves_wordAt {ctx : Word} {m₁ m₂ : Memory} {b₁ lim a v : Word}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hext : BigHeapExt ctx m₁ m₂)
    (hw : WordAt m₁ a v) (hsafe : SafeAddr ctx b₁ lim a.toNat 8) :
    WordAt m₂ a v := by
  have hfit : a.toNat + 8 ≤ 2 ^ 64 := by
    rcases hsafe with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
    · have : ctx.toNat < 2 ^ 64 := ctx.toBitVec.isLt; omega
    · have := hb₁.limitLt; have := hb₁.bumpLe; omega
    · exact h3
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hai : (a + UInt64.ofNat i).toNat = a.toNat + i := addr_toNat (by omega)
    have hsi : SafeAddr ctx b₁ lim (a + UInt64.ofNat i).toNat 1 := by
      rw [hai]; exact hsafe.subrange (by omega) (by omega)
    rw [(hext.preserves_byte hb₁ hsi).1]
    exact hw.bytes i hi
  · have hai : (a + UInt64.ofNat i).toNat = a.toNat + i := addr_toNat (by omega)
    have hsi : SafeAddr ctx b₁ lim (a + UInt64.ofNat i).toNat 1 := by
      rw [hai]; exact hsafe.subrange (by omega) (by omega)
    rw [(hext.preserves_byte hb₁ hsi).2.1]
    exact hw.readable i hi

/-- A canonical `BigNatCell` whose entire memory footprint lies in `SafeAddr ctx bump limit`. -/
inductive SafeBigNatCell (ctx bump limit : Word) (m : Memory) (addr : Word) (limbs : List Word) : Prop where
  | live {refs cls cap : Nat}
      (h : LiveArrayCell m addr refs cls cap (.limbs limbs))
      (hwf : IxCC.BigNat.WF limbs.toArray)
      (hge : Rt.natLimit ≤ IxCC.BigNat.toNat limbs.toArray)
      (hsafe : SafeAddr ctx bump limit addr.toNat (Rt.Rc.classBytes cls)) :
      SafeBigNatCell ctx bump limit m addr limbs
  | static {cap : Nat}
      (h : StaticArrayCell m addr cap (.limbs limbs))
      (hwf : IxCC.BigNat.WF limbs.toArray)
      (hge : Rt.natLimit ≤ IxCC.BigNat.toNat limbs.toArray)
      (hsafe : SafeAddr ctx bump limit addr.toNat (arrayPayloadOffset + 8 * cap)) :
      SafeBigNatCell ctx bump limit m addr limbs

theorem SafeBigNatCell.toCell {ctx bump limit : Word} {m : Memory} {addr : Word} {limbs : List Word}
    (h : SafeBigNatCell ctx bump limit m addr limbs) : BigNatCell m addr limbs := by
  cases h with
  | live hl hwf hge _ => exact ⟨.live _ _ _ hl, hwf, hge⟩
  | static hs hwf hge _ => exact ⟨.static _ hs, hwf, hge⟩

theorem SafeBigNatCell.mono_ext {ctx b₁ b₂ lim : Word} {m₁ m₂ : Memory} {addr : Word} {limbs : List Word}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (_hb₂ : BumpAt ctx m₂ b₂ lim)
    (hext : BigHeapExt ctx m₁ m₂) (hle : b₁.toNat ≤ b₂.toNat)
    (hc : SafeBigNatCell ctx b₁ lim m₁ addr limbs) :
    SafeBigNatCell ctx b₂ lim m₂ addr limbs := by
  cases hc with
  | @live refs cls cap hl hwf hge hsafe =>
    have h24 := hl.classBytes_ge_24
    have hfit := hl.fit
    have h8 : (addr + 8).toNat = addr.toNat + 8 := by
      have := addr_toNat (a := addr) (i := 8) (by omega); simpa using this
    have h16 : (addr + 16).toNat = addr.toNat + 16 := by
      have := addr_toNat (a := addr) (i := 16) (by omega); simpa using this
    have hbytes := arrayBytes_eq_classBytes hl.cls_lo hl.cls_hi
    have hlive₂ : LiveArrayCell m₂ addr refs cls cap (.limbs limbs) := by
      refine ⟨hl.aligned, hl.nonzero, hl.cls_lo, hl.cls_hi, hl.refs_pos, hl.refs_le, hl.fit,
        hl.size_le, hl.cap_fit, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hja : (addr + UInt64.ofNat j).toNat = addr.toNat + j := addr_toNat (by omega)
        have hsj : SafeAddr ctx b₁ lim (addr + UInt64.ofNat j).toNat 1 := by
          rw [hja]; exact hsafe.subrange (by omega) (by omega)
        have hpr := hext.preserves_byte hb₁ hsj
        rw [hpr.2.1, hpr.2.2]
        exact hl.access j hj
      · exact hext.preserves_wordAt hb₁ hl.header_word (hsafe.subrange (by omega) (by omega))
      · exact hext.preserves_wordAt hb₁ hl.size_word (by rw [h8]; exact hsafe.subrange (by omega) (by omega))
      · exact hext.preserves_wordAt hb₁ hl.cap_word (by rw [h16]; exact hsafe.subrange (by omega) (by omega))
      · intro j hj
        have hcap : cap ≤ wordCapOfClass cls := hl.cap_fit
        have hsz : limbs.length ≤ cap := hl.size_le
        have hja : (addr + UInt64.ofNat (arrayPayloadOffset + 8 * j)).toNat =
            addr.toNat + (arrayPayloadOffset + 8 * j) := addr_toNat (by
              have : arrayPayloadOffset + 8 * cap ≤ Rt.Rc.classBytes cls := by
                unfold arrayPayloadOffset wordCapOfClass at *; omega
              omega)
        have hsj : SafeAddr ctx b₁ lim (addr + UInt64.ofNat (arrayPayloadOffset + 8 * j)).toNat 8 := by
          rw [hja]
          have : arrayPayloadOffset + 8 * cap ≤ Rt.Rc.classBytes cls := by
            unfold arrayPayloadOffset wordCapOfClass at *; omega
          exact hsafe.subrange (by omega) (by omega)
        exact hext.preserves_wordAt hb₁ (hl.payload j hj) hsj
    exact .live hlive₂ hwf hge (hsafe.mono hle)
  | @static cap hs hwf hge hsafe =>
    have hfit := hs.fit
    have h8 : (addr + 8).toNat = addr.toNat + 8 := by
      have := addr_toNat (a := addr) (i := 8) (by simp [arrayPayloadOffset] at hfit; omega); simpa using this
    have h16 : (addr + 16).toNat = addr.toNat + 16 := by
      have := addr_toNat (a := addr) (i := 16) (by simp [arrayPayloadOffset] at hfit; omega); simpa using this
    have hstat₂ : StaticArrayCell m₂ addr cap (.limbs limbs) := by
      refine ⟨hs.aligned, hs.nonzero, hs.size_le, hs.fit, ?_, ?_, ?_, ?_⟩
      · exact hext.preserves_wordAt hb₁ hs.header_word
          (hsafe.subrange (by omega) (by unfold arrayPayloadOffset; omega))
      · exact hext.preserves_wordAt hb₁ hs.size_word
          (by rw [h8]; exact hsafe.subrange (by omega) (by unfold arrayPayloadOffset; omega))
      · exact hext.preserves_wordAt hb₁ hs.cap_word
          (by rw [h16]; exact hsafe.subrange (by omega) (by unfold arrayPayloadOffset; omega))
      · intro j hj
        have hsz : limbs.length ≤ cap := hs.size_le
        have hja : (addr + UInt64.ofNat (arrayPayloadOffset + 8 * j)).toNat =
            addr.toNat + (arrayPayloadOffset + 8 * j) := addr_toNat (by
              simp only at hfit; omega)
        have hsj : SafeAddr ctx b₁ lim (addr + UInt64.ofNat (arrayPayloadOffset + 8 * j)).toNat 8 := by
          rw [hja]
          exact hsafe.subrange (by omega) (by omega)
        exact hext.preserves_wordAt hb₁ (hs.payload j hj) hsj
    exact .static hstat₂ hwf hge (hsafe.mono hle)

/-- A Phase 4 `NatVal` whose backing cell (if big) lies in `SafeAddr ctx bump limit`. -/
inductive SafeNatVal (ctx bump limit : Word) (m : Memory) : Nat → Word → Prop where
  | small {n : Nat} {w : Word} (h : Rt.natWord n = some w) : SafeNatVal ctx bump limit m n w
  | big {addr : Word} {limbs : List Word} (h : SafeBigNatCell ctx bump limit m addr limbs) :
      SafeNatVal ctx bump limit m (IxCC.BigNat.toNat limbs.toArray) addr

theorem SafeNatVal.toNatVal {ctx bump limit : Word} {m : Memory} {n : Nat} {w : Word}
    (h : SafeNatVal ctx bump limit m n w) : NatVal m n w := by
  cases h with
  | small hw => exact .small hw
  | big hc => exact .big hc.toCell

theorem SafeNatVal.ofSmall {ctx bump limit : Word} {m : Memory} {n : Nat} {w : Word}
    (hnv : NatVal m n w) (hlt : n < Rt.natLimit) : SafeNatVal ctx bump limit m n w := by
  cases hnv with
  | small hw => exact .small hw
  | big hc => have := hc.ge_limit; omega

theorem SafeNatVal.mono_ext {ctx b₁ b₂ lim : Word} {m₁ m₂ : Memory} {n : Nat} {w : Word}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hb₂ : BumpAt ctx m₂ b₂ lim)
    (hext : BigHeapExt ctx m₁ m₂) (hle : b₁.toNat ≤ b₂.toNat)
    (h : SafeNatVal ctx b₁ lim m₁ n w) : SafeNatVal ctx b₂ lim m₂ n w := by
  cases h with
  | small hw => exact .small hw
  | big hc => exact .big (hc.mono_ext hb₁ hb₂ hext hle)

/-- A 1-scalar-word boxed `UInt64` cell (`BoxedAt`) whose 16-byte footprint lies in
`SafeAddr ctx bump limit` and has `addr.toNat + 16 < 2^63`. -/
structure SafeBoxedAt (ctx bump limit : Word) (m : Memory) (addr : Word) (n : Nat) : Prop where
  boxed : BoxedAt m addr n
  fit : addr.toNat + 16 < 2 ^ 63
  safe : SafeAddr ctx bump limit addr.toNat 16

theorem SafeBoxedAt.mono_ext {ctx b₁ b₂ lim : Word} {m₁ m₂ : Memory} {addr : Word} {n : Nat}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hext : BigHeapExt ctx m₁ m₂) (hle : b₁.toNat ≤ b₂.toNat)
    (h : SafeBoxedAt ctx b₁ lim m₁ addr n) : SafeBoxedAt ctx b₂ lim m₂ addr n := by
  have h8 : (addr + 8).toNat = addr.toNat + 8 := by
    have := addr_toNat (a := addr) (i := 8) (by have := h.fit; omega); simpa using this
  refine ⟨⟨h.boxed.1, ?_, ?_, h.boxed.2.2.2⟩, h.fit, h.safe.mono hle⟩
  · exact hext.preserves_wordAt hb₁ h.boxed.2.1 (h.safe.subrange (by omega) (by omega))
  · exact hext.preserves_wordAt hb₁ h.boxed.2.2.1 (by rw [h8]; exact h.safe.subrange (by omega) (by omega))

theorem SafeBoxedAt.tag_load16 {ctx bump limit : Word} {m : Memory} {addr : Word} {n : Nat}
    (h : SafeBoxedAt ctx bump limit m addr n) :
    Lir.loadWord m .w16 .zero (addr + 2) = some 0 := by
  have hfit : addr.toNat + 8 ≤ 2 ^ 64 := by have := h.fit; omega
  have hr := h.boxed.2.1.read16_tag hfit
  have htag : (immortalHeader 0 0).toNat / 2 ^ 16 % 2 ^ 16 = 0 :=
    immortalHeader_tag_half (by decide) (by decide)
  rw [htag] at hr
  simp [Lir.loadWord, hr]

theorem SafeBoxedAt.val_load64 {ctx bump limit : Word} {m : Memory} {addr : Word} {n : Nat}
    (h : SafeBoxedAt ctx bump limit m addr n) :
    Lir.loadWord m .w64 .zero (addr + 8) = some (UInt64.ofNat n) :=
  wordAt_load64 h.boxed.2.2.1

/-! ## Section 2: `RepValBig`, `BigCellAt`, `BigHeapAt`, `RepEnvRel`, and Runtime Contracts -/

/-- Constructor field layout `(nobj, nscalar, fieldReps)` matching `allocRepBig` exactly. -/
def allocLayout (cert : Fir.Rep.Cert) (c : Fir.CtorInfo) : Nat × Nat × List Fir.Rep :=
  match cert.ctorRep? c.key with
  | some cr =>
    (cr.nobj, cr.nscalar, List.replicate cr.nobj cr.objRep ++ List.replicate cr.nscalar Fir.Rep.word)
  | none =>
    (c.nobj, c.nscalar, List.replicate c.nobj Fir.Rep.tobj ++ List.replicate c.nscalar Fir.Rep.word)

/-- Representation-indexed value relation for `lowerRepBig` (DR1 + DR2 + DR4 + Phase 4 BigNat). -/
def RepValBig (T : Tables) (Pw : List Word) (ctx bump limit : Word) (m : Memory) :
    Fir.Rep → Own.RVal → Word → Prop
  | .word, .lit (.nat n), w => n < 2 ^ 64 ∧ w = UInt64.ofNat n
  | .word, .erased, w => w = 0
  | .word, _, _ => False
  | .tobj, .lit (.nat n), w => SafeNatVal ctx bump limit m n w
  | .tobj, .lit (.str _), w => w.toNat % 8 = 0 ∧ w ≠ 0
  | .tobj, .ctor0 c, w => w = ctor0Word c.tag ∧ CtorOk T c ∧ c.fieldless = true
  | .tobj, .erased, w => w = erasedWord
  | .tobj, .loc ℓ, w => Pw[ℓ]? = some w
  | .obj, .lit (.nat n), w => SafeNatVal ctx bump limit m n w ∨ SafeBoxedAt ctx bump limit m w n
  | .obj, .lit (.str _), w => w.toNat % 8 = 0 ∧ w ≠ 0
  | .obj, .ctor0 c, w => w = ctor0Word c.tag ∧ CtorOk T c ∧ c.fieldless = true
  | .obj, .erased, w => w = erasedWord
  | .obj, .loc ℓ, w => Pw[ℓ]? = some w
  | .erased, _, _ => True

theorem RepValBig.tobj_to_obj {T : Tables} {Pw : List Word} {ctx bump limit : Word} {m : Memory}
    {v : Own.RVal} {w : Word} (h : RepValBig T Pw ctx bump limit m .tobj v w) :
    RepValBig T Pw ctx bump limit m .obj v w := by
  cases v with
  | lit l => cases l with
    | nat n => exact Or.inl h
    | str s => exact h
  | ctor0 c => exact h
  | erased => exact h
  | loc ℓ => exact h

theorem RepValBig.mono {T : Tables} {Pw Pw' : List Word} {ctx b₁ b₂ lim : Word} {m₁ m₂ : Memory}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hb₂ : BumpAt ctx m₂ b₂ lim)
    (hext : BigHeapExt ctx m₁ m₂) (hle : b₁.toNat ≤ b₂.toNat) (hP : Pw <+: Pw')
    {r : Fir.Rep} {v : Own.RVal} {w : Word}
    (hv : RepValBig T Pw ctx b₁ lim m₁ r v w) :
    RepValBig T Pw' ctx b₂ lim m₂ r v w := by
  cases r with
  | word =>
    cases v with
    | lit l => cases l <;> exact hv
    | _ => exact hv
  | tobj =>
    cases v with
    | lit l =>
      cases l with
      | nat n => exact hv.mono_ext hb₁ hb₂ hext hle
      | str s => exact hv
    | ctor0 c => exact hv
    | erased => exact hv
    | loc ℓ =>
      obtain ⟨t, rfl⟩ := hP
      simp only [RepValBig] at hv ⊢
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hv).1]
      exact hv
  | obj =>
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        rcases hv with hnv | hbx
        · exact Or.inl (hnv.mono_ext hb₁ hb₂ hext hle)
        · exact Or.inr (hbx.mono_ext hb₁ hext hle)
      | str s => exact hv
    | ctor0 c => exact hv
    | erased => exact hv
    | loc ℓ =>
      obtain ⟨t, rfl⟩ := hP
      simp only [RepValBig] at hv ⊢
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hv).1]
      exact hv
  | erased => trivial

/-- A constructor heap cell under `lowerRepBig` (supporting scalar tails via `cert.ctorRep?`). -/
structure BigCellAt (T : Tables) (cert : Fir.Rep.Cert) (Pw : List Word)
    (ctx bump limit : Word) (m : Memory) (a : Word) (b : Own.Body) : Prop where
  ctor : CtorOk T b.ctor
  fieldless : b.ctor.fieldless = false
  arity : b.fields.length = b.ctor.arity
  layout_arity : (allocLayout cert b.ctor).1 + (allocLayout cert b.ctor).2.1 = b.ctor.arity
  small : b.fields.length ≤ maxFields
  aligned : a.toNat % 8 = 0
  header : WordAt m a (immortalHeader (allocLayout cert b.ctor).1 b.ctor.tag)
  fields : ∀ (i : Nat) (v : Own.RVal), b.fields[i]? = some v →
    ∃ w, WordAt m (a + UInt64.ofNat (8 + 8 * i)) w ∧
      RepValBig T Pw ctx bump limit m (cert.fieldRep b.ctor.key i) v w

theorem BigCellAt.tag_mem {T : Tables} {cert : Fir.Rep.Cert} {Pw : List Word}
    {ctx bump limit : Word} {m : Memory} {a : Word} {b : Own.Body}
    (hc : BigCellAt T cert Pw ctx bump limit m a b) (ha : a.toNat + 8 ≤ 2 ^ 64) :
    m.read? .w16 (a + 2) = .ok (UInt64.ofNat b.ctor.tag) := by
  have hnobj : (allocLayout cert b.ctor).1 ≤ maxFields := by
    have := hc.layout_arity; have := hc.arity; have := hc.small; omega
  rw [hc.header.read16_tag ha, immortalHeader_tag_half hnobj hc.ctor.tag]

theorem BigCellAt.mono {T : Tables} {cert : Fir.Rep.Cert} {Pw Pw' : List Word}
    {ctx b₁ b₂ lim : Word} {m₁ m₂ : Memory} {a : Word} {b : Own.Body}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hb₂ : BumpAt ctx m₂ b₂ lim)
    (hext : BigHeapExt ctx m₁ m₂) (hle : b₁.toNat ≤ b₂.toNat) (hP : Pw <+: Pw')
    (hlo : ctx.toNat + 576 ≤ a.toNat) (hhi : a.toNat + cellSize b.fields.length ≤ b₁.toNat)
    (hc : BigCellAt T cert Pw ctx b₁ lim m₁ a b) :
    BigCellAt T cert Pw' ctx b₂ lim m₂ a b := by
  have hlim := hb₁.limitLt
  have hble := hb₁.bumpLe
  have hsafeCell : SafeAddr ctx b₁ lim a.toNat (cellSize b.fields.length) :=
    SafeAddr.of_heap hlo hhi
  refine ⟨hc.ctor, hc.fieldless, hc.arity, hc.layout_arity, hc.small, hc.aligned, ?_, ?_⟩
  · exact hext.preserves_wordAt hb₁ hc.header
      (hsafeCell.subrange (by omega) (by unfold cellSize; omega))
  · intro i v hi
    obtain ⟨w, hw, hv⟩ := hc.fields i v hi
    have hlt : i < b.fields.length := (List.getElem?_eq_some_iff.1 hi).1
    have hai : (a + UInt64.ofNat (8 + 8 * i)).toNat = a.toNat + (8 + 8 * i) :=
      addr_toNat (by unfold cellSize at hhi; omega)
    refine ⟨w, hext.preserves_wordAt hb₁ hw ?_, hv.mono hb₁ hb₂ hext hle hP⟩
    rw [hai]
    exact hsafeCell.subrange (by omega) (by unfold cellSize; omega)

/-- Complete `lowerRepBig` heap invariant with explicit `bump` and `limit`. -/
structure BigHeapAt (T : Tables) (cert : Fir.Rep.Cert) (Pw : List Word)
    (H : Own.Heap) (ctx : Word) (m : Memory) (bump limit : Word) : Prop where
  bumpAt : BumpAt ctx m bump limit
  len : Pw.length = H.cells.size
  cells : ∀ ℓ, ℓ < H.cells.size →
    ∃ (a : Word) (rc : Nat) (b : Own.Body),
      Pw[ℓ]? = some a ∧ H.cells[ℓ]? = some (.live rc .static b) ∧
      BigCellAt T cert Pw ctx bump limit m a b ∧
      ctx.toNat + 576 ≤ a.toNat ∧ a.toNat + cellSize b.fields.length ≤ bump.toNat
  ordered : ∀ (ℓ ℓ' : Nat) (a a' : Word) (rc : Nat) (b : Own.Body),
    ℓ < ℓ' → Pw[ℓ]? = some a → Pw[ℓ']? = some a' →
    H.cells[ℓ]? = some (.live rc .static b) →
    a.toNat + cellSize b.fields.length ≤ a'.toNat

def BigHeapInv (T : Tables) (cert : Fir.Rep.Cert) (Pw : List Word)
    (H : Own.Heap) (ctx : Word) (m : Memory) : Prop :=
  ∃ bump limit, BigHeapAt T cert Pw H ctx m bump limit

theorem BigHeapAt.cell {T : Tables} {cert : Fir.Rep.Cert} {Pw : List Word}
    {H : Own.Heap} {ctx : Word} {m : Memory} {bump limit : Word}
    (h : BigHeapAt T cert Pw H ctx m bump limit)
    {ℓ : Nat} {a : Word} {rc : Nat} {mode : Own.OMode} {b : Own.Body}
    (hP : Pw[ℓ]? = some a) (hH : H.cells[ℓ]? = some (.live rc mode b)) :
    mode = .static ∧ BigCellAt T cert Pw ctx bump limit m a b ∧
      ctx.toNat + 576 ≤ a.toNat ∧ a.toNat + cellSize b.fields.length ≤ bump.toNat := by
  have hℓ : ℓ < H.cells.size := (Array.getElem?_eq_some_iff.1 hH).1
  obtain ⟨a', rc', b', hP', hH', hc, hlo, hhi⟩ := h.cells ℓ hℓ
  rw [hP] at hP'; cases hP'
  rw [hH] at hH'; simp only [Option.some.injEq, Own.Cell.live.injEq] at hH'
  obtain ⟨rfl, rfl, rfl⟩ := hH'
  exact ⟨rfl, hc, hlo, hhi⟩

theorem BigHeapAt.of_ext {T : Tables} {cert : Fir.Rep.Cert} {Pw : List Word}
    {H : Own.Heap} {ctx : Word} {m₁ m₂ : Memory} {b₁ lim : Word}
    (h : BigHeapAt T cert Pw H ctx m₁ b₁ lim) (hext : BigHeapExt ctx m₁ m₂) :
    ∃ b₂, BigHeapAt T cert Pw H ctx m₂ b₂ lim ∧ b₁.toNat ≤ b₂.toNat := by
  obtain ⟨b₂, hb₂, hle⟩ := hext.bump h.bumpAt
  refine ⟨b₂, ⟨hb₂, h.len, ?_, h.ordered⟩, hle⟩
  intro ℓ hℓ
  obtain ⟨a, rc, b, hP, hH, hc, hlo, hhi⟩ := h.cells ℓ hℓ
  exact ⟨a, rc, b, hP, hH, hc.mono h.bumpAt hb₂ hext hle (List.prefix_refl _) hlo hhi,
    hlo, Nat.le_trans hhi hle⟩

/-- Environment relation for `lowerRepBig` respecting each variable's `fc.varRep y`. -/
structure RepEnvRel (T : Tables) (fc : Fir.Rep.FunCert) (Pw : List Word)
    (D : Nat → Prop) (sup : Nat) (ctx bump limit : Word) (m : Memory)
    (ρ : Own.Env) (ρl : Lir.Env) : Prop where
  dom : ∀ {y : Nat} {v : Own.RVal}, ρ.get? y = some v → y < sup
  val : ∀ {y : Nat} {v : Own.RVal}, ρ.get? y = some v → ¬ D y →
    ∃ w, ρl[y]? = some w ∧ RepValBig T Pw ctx bump limit m (fc.varRep y) v w

namespace RepEnvRel

theorem mono {T : Tables} {fc : Fir.Rep.FunCert} {Pw Pw' : List Word}
    {D : Nat → Prop} {sup : Nat} {ctx b₁ b₂ lim : Word} {m₁ m₂ : Memory}
    {ρ : Own.Env} {ρl : Lir.Env}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hb₂ : BumpAt ctx m₂ b₂ lim)
    (hext : BigHeapExt ctx m₁ m₂) (hle : b₁.toNat ≤ b₂.toNat) (hP : Pw <+: Pw')
    (h : RepEnvRel T fc Pw D sup ctx b₁ lim m₁ ρ ρl) :
    RepEnvRel T fc Pw' D sup ctx b₂ lim m₂ ρ ρl where
  dom := h.dom
  val hy hD := by
    obtain ⟨w, hw, hv⟩ := h.val hy hD
    exact ⟨w, hw, hv.mono hb₁ hb₂ hext hle hP⟩

theorem frame {T : Tables} {fc : Fir.Rep.FunCert} {Pw : List Word}
    {D : Nat → Prop} {sup : Nat} {ctx bump limit : Word} {m : Memory}
    {ρ : Own.Env} {ρl ρl' : Lir.Env}
    (h : RepEnvRel T fc Pw D sup ctx bump limit m ρ ρl)
    (hfr : ∀ z, z < sup → ρl'[z]? = ρl[z]?) :
    RepEnvRel T fc Pw D sup ctx bump limit m ρ ρl' where
  dom := h.dom
  val hy hD := by
    obtain ⟨w, hw, hv⟩ := h.val hy hD
    exact ⟨w, (hfr _ (h.dom hy)).trans hw, hv⟩

theorem insert_frame {T : Tables} {fc : Fir.Rep.FunCert} {Pw : List Word}
    {D : Nat → Prop} {sup : Nat} {ctx bump limit : Word} {m : Memory}
    {ρ : Own.Env} {ρl ρl' : Lir.Env} {x : Nat} {v : Own.RVal} {w : Word}
    (h : RepEnvRel T fc Pw D sup ctx bump limit m ρ ρl)
    (hx : x < sup) (hrx : ρl'[x]? = some w)
    (hv : RepValBig T Pw ctx bump limit m (fc.varRep x) v w)
    (hfr : ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) :
    RepEnvRel T fc Pw D sup ctx bump limit m (ρ.insert x v) ρl' where
  dom hy := by
    rw [NatMap.get?_insert] at hy
    split at hy
    · omega
    · exact h.dom hy
  val hy hD := by
    rw [NatMap.get?_insert] at hy
    split at hy
    · rename_i hyx; subst hyx; cases hy; exact ⟨w, hrx, hv⟩
    · rename_i hyx
      obtain ⟨w', hw', hv'⟩ := h.val hy hD
      exact ⟨w', (hfr _ (h.dom hy) hyx).trans hw', hv'⟩

theorem insert_dead {T : Tables} {fc : Fir.Rep.FunCert} {Pw : List Word}
    {D : Nat → Prop} {sup : Nat} {ctx bump limit : Word} {m : Memory}
    {ρ : Own.Env} {ρl : Lir.Env} {x : Nat} {v : Own.RVal}
    (hx : x < sup) (hD : D x)
    (h : RepEnvRel T fc Pw D sup ctx bump limit m ρ ρl) :
    RepEnvRel T fc Pw D sup ctx bump limit m (ρ.insert x v) ρl where
  dom hy := by
    rw [NatMap.get?_insert] at hy
    split at hy
    · omega
    · exact h.dom hy
  val hy hD' := by
    rw [NatMap.get?_insert] at hy
    split at hy
    · rename_i hyx; subst hyx; exact absurd hD hD'
    · exact h.val hy hD'

end RepEnvRel

/-- Safe slow-path binary `Nat` procedure contract (returning `SafeNatVal` under `BigHeapExt`). -/
def SafeSlowNatBinSpec (lp : Lir.Program) (ctx : Word) (g : Lir.FunId) (f : Nat → Nat → Nat) : Prop :=
  ∀ (mem : Memory) (b lim : Word) (p q : Nat) (wa wb : Word),
    BumpAt ctx mem b lim →
    SafeNatVal ctx b lim mem p wa →
    SafeNatVal ctx b lim mem q wb →
    ProcSpec lp g ctx [wa, wb] mem (fun mem' w =>
      BigHeapExt ctx mem mem' ∧
      ∀ b', BumpAt ctx mem' b' lim → SafeNatVal ctx b' lim mem' (f p q) w)

/-- Safe slow-path unary `Nat` procedure contract (returning `SafeNatVal` under `BigHeapExt`). -/
def SafeSlowNatUnSpec (lp : Lir.Program) (ctx : Word) (g : Lir.FunId) (f : Nat → Nat) : Prop :=
  ∀ (mem : Memory) (b lim : Word) (p : Nat) (wa : Word),
    BumpAt ctx mem b lim →
    SafeNatVal ctx b lim mem p wa →
    ProcSpec lp g ctx [wa] mem (fun mem' w =>
      BigHeapExt ctx mem mem' ∧
      ∀ b', BumpAt ctx mem' b' lim → SafeNatVal ctx b' lim mem' (f p) w)

/-- Safe slow-path binary `Nat` comparison contract. -/
def SafeSlowNatCmpSpec (lp : Lir.Program) (ctx : Word) (tWord fWord : Word)
    (g : Lir.FunId) (f : Nat → Nat → Bool) : Prop :=
  ∀ (mem : Memory) (b lim : Word) (p q : Nat) (wa wb : Word),
    BumpAt ctx mem b lim →
    SafeNatVal ctx b lim mem p wa →
    SafeNatVal ctx b lim mem q wb →
    ProcSpec lp g ctx [wa, wb] mem (fun mem' w =>
      BigHeapExt ctx mem mem' ∧ BoolVal tWord fWord (f p q) w)

/-- Full linked runtime contract for `lowerRepBig` (slow-path `BigNat` procs, `.rodata` /
`bigNatLitProc` ≥ 2^63 literals, and `.rodata` / `strLitProc` string literals). -/
structure BigNatRuntimeEnv (lp : Lir.Program) (ctx : Word)
    (procs : BigNatProcs) (sc : StrCtx) (bc : BigNatLitCtx) (tWord fWord : Word) : Prop where
  add : SafeSlowNatBinSpec lp ctx procs.add (· + ·)
  sub : SafeSlowNatBinSpec lp ctx procs.sub (· - ·)
  pred : SafeSlowNatUnSpec lp ctx procs.pred (· - 1)
  mul : SafeSlowNatBinSpec lp ctx procs.mul (· * ·)
  div : SafeSlowNatBinSpec lp ctx procs.div (fun a b => if b = 0 then 0 else a / b)
  mod : SafeSlowNatBinSpec lp ctx procs.mod (fun a b => if b = 0 then a else a % b)
  pow : SafeSlowNatBinSpec lp ctx procs.pow (· ^ ·)
  gcd : SafeSlowNatBinSpec lp ctx procs.gcd Nat.gcd
  beq : SafeSlowNatCmpSpec lp ctx tWord fWord procs.beq (fun a b => a == b)
  ble : SafeSlowNatCmpSpec lp ctx tWord fWord procs.ble (fun a b => decide (a ≤ b))
  blt : SafeSlowNatCmpSpec lp ctx tWord fWord procs.blt (fun a b => decide (a < b))
  land : SafeSlowNatBinSpec lp ctx procs.land (· &&& ·)
  lor : SafeSlowNatBinSpec lp ctx procs.lor (· ||| ·)
  xor : SafeSlowNatBinSpec lp ctx procs.xor (· ^^^ ·)
  shl : SafeSlowNatBinSpec lp ctx procs.shl (fun a b => a * 2 ^ b)
  shr : SafeSlowNatBinSpec lp ctx procs.shr (fun a b => a / 2 ^ b)
  rodataNat_ok : ∀ mem b lim n addr, BumpAt ctx mem b lim →
    bc.rodataAddrs.lookup n = some addr → Rt.natLimit ≤ n →
    SafeNatVal ctx b lim mem n addr
  litNatFn_ok : ∀ mem b lim n fnId, BumpAt ctx mem b lim →
    bc.litFns.lookup n = some fnId → Rt.natLimit ≤ n →
    ProcSpec lp fnId ctx [] mem (fun mem' w =>
      BigHeapExt ctx mem mem' ∧
      ∀ b', BumpAt ctx mem' b' lim → SafeNatVal ctx b' lim mem' n w)
  rodataStr_ok : ∀ s addr, sc.rodataAddrs.lookup s = some addr →
    addr.toNat % 8 = 0 ∧ addr ≠ 0
  litStrFn_ok : ∀ mem b lim s fnId, BumpAt ctx mem b lim →
    sc.strFns.lookup s = some fnId →
    ProcSpec lp fnId ctx [] mem (fun mem' w =>
      BigHeapExt ctx mem mem' ∧ w.toNat % 8 = 0 ∧ w ≠ 0)

/-! ## Section 3: Full Coercion Simulations (Small AND Big Paths, Zero `.natOverflow`) -/

private theorem small_retag_natWord {w : Word} (hlt : w.toNat < Rt.natLimit) :
    Rt.natWord w.toNat = some (w + w * 1 + 1) := by
  have h1 : w + w * 1 + 1 = UInt64.ofNat (2 * w.toNat + 1) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.mul_one, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat']
    unfold Rt.natLimit at hlt
    rw [show (1 : Word).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (show w.toNat + w.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show w.toNat + w.toNat + 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 * w.toNat + 1 < 2 ^ 64 by omega)]
    omega
  rw [h1]
  exact natWord_of_lt hlt

private theorem staticHeader_limbs_eq :
    X86.ELFRodata.staticHeader 0 X86.ELFRodata.tagLimbArray = staticArrayHeader .limbs := by
  rfl

private theorem bump_write64_ext {ctx b lim : Word} {m : Memory}
    (hb : BumpAt ctx m b lim) {n : Nat} (hn8 : n % 8 = 0) (hroom : b.toNat + n ≤ lim.toNat)
    {m' : Memory}
    (hr : m'.readable = m.readable) (hw : m'.writable = m.writable)
    (hbw : WordAt m' (ctx - 40) (b + UInt64.ofNat n))
    (hby : ∀ a : Word,
      (a.toNat < ctx.toNat - 40 ∨ (ctx.toNat - 32 ≤ a.toNat ∧ a.toNat < b.toNat) ∨ lim.toNat ≤ a.toNat) →
      m'.bytes a = m.bytes a) :
    BumpAt ctx m' (b + UInt64.ofNat n) lim ∧ BigHeapExt ctx m m' ∧ b.toNat ≤ (b + UInt64.ofNat n).toNat := by
  have hlim := hb.limitLt
  have hbn : (b + UInt64.ofNat n).toNat = b.toNat + n := addr_toNat (by omega)
  have hctx := hb.ctxLo
  have h32 : (ctx - 32).toNat = ctx.toNat - 32 := ctx32_toNat hctx
  have hstart := hb.start
  have hlimW : WordAt m' (ctx - 32) lim := ⟨fun i hi => by
    have hai : (ctx - 32 + UInt64.ofNat i).toNat = ctx.toNat - 32 + i := by
      rw [addr_toNat (by rw [h32]; omega), h32]
    rw [hby _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]
    exact hb.limitWord.bytes i hi,
    fun i hi => by rw [hr]; exact hb.limitWord.readable i hi⟩
  have hb' : BumpAt ctx m' (b + UInt64.ofNat n) lim := by
    refine ⟨hctx, hbw, fun i hi => by rw [hw]; exact hb.bumpWritable i hi, hlimW,
      by rw [hbn]; omega, by rw [hbn]; exact hroom, hlim,
      by rw [hbn]; have := hb.bumpAligned; omega, fun k hk1 hk2 => ?_⟩
    rw [hr, hw]
    exact hb.free k (by rw [hbn] at hk1; omega) hk2
  exact ⟨hb', Or.inr ⟨b, b + UInt64.ofNat n, lim, hb, hb', by rw [hbn]; omega, hr, hw, hby⟩,
    by rw [hbn]; omega⟩

private theorem write_bytes_outside_region {m : Memory} {a v : Word} {w : X86.Width}
    {lo hi : Nat} (ha : a.toNat + w.bytes ≤ 2 ^ 64) (hlo : lo ≤ a.toNat) (hhi : a.toNat + w.bytes ≤ hi)
    {b : Word} (hb : b.toNat < lo ∨ hi ≤ b.toNat) :
    (m.write w a v).bytes b = m.bytes b := by
  have hwb : w.bytes ≤ 8 := by cases w <;> simp [X86.Width.bytes]
  simp only [Memory.write]
  exact writeLittle_bytes_out hwb ha (by omega)

/-- **Full LIR simulation of `promoteRaw64ToNatVal x r` for ALL 64-bit words `w`**
(both `< 2^63` zero-alloc fast path AND `≥ 2^63` 32-byte canonical 1-limb bump-allocation
path, failing strictly with `.heap` (`FailsNoOvf`) when `bump + 32 > limit`). -/
theorem promoteRaw64ToNatVal_full_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {r : Lir.Arg}
    (hrun : (promoteRaw64ToNatVal x r).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) (hrReads : ArgReads sup r)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {b lim w : Word} (hb : BumpAt ctx mem b lim) (hr : r.eval ρl = some w) :
    (∃ c ρl' mem' b' w',
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        SafeNatVal ctx b' lim mem' w.toNat w' ∧
        ρl'[x]? = some w' ∧
        ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have hcur := hl.cur
  simp only [promoteRaw64ToNatVal, newLabel, close, openAt, temp, freshReg, assign, emit, check,
    coldBlock, put, loc, StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind,
    Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  let n0 := st.next
  let rSmall := st.fresh
  let ptr := st.fresh + 1
  let eReg := st.fresh + 2
  let limReg := st.fresh + 3
  let hdrReg := st.fresh + 4
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .ugt r (.imm 0x7fffffffffffffff) (loc (n0 + 1)) (loc n0) }
  let bSmall : PBlock :=
    { params := [], body := [.assign rSmall (retag r)],
      term := .jump ⟨.loc (n0 + 2), [.v rSmall]⟩ }
  let bBig0 : PBlock :=
    { params := [],
      body := [.assign limReg (.load .w64 .zero (ctxAt limitOff)),
               .assign eReg (.addr (Lower.mem ptr 32)),
               .assign ptr (.load .w64 .zero (ctxAt bumpOff))].reverse,
      term := .br .ugt (.v eReg) (.v limReg) (loc (n0 + 3)) (loc (n0 + 4)) }
  let bFail : PBlock := { term := .fail .heap, cold := true }
  let bBig1 : PBlock :=
    { params := [],
      body := [.store .w64 (Lower.mem ptr 24) r,
               .store .w64 (Lower.mem ptr 16) (.imm 1),
               .store .w64 (Lower.mem ptr 8) (.imm 1),
               .store .w64 (Lower.mem ptr 0) (.v hdrReg),
               .assign hdrReg (.arg (.imm (staticHeader 0 tagLimbArray))),
               .store .w64 (ctxAt bumpOff) (.v eReg)].reverse,
      term := .jump ⟨.loc (n0 + 2), [.v ptr]⟩ }
  let stFin : St :=
    { done := ((((st.done.insert st.cur bCur).insert n0 bSmall).insert (n0 + 3) bFail).insert (n0 + 1) bBig0).insert (n0 + 4) bBig1,
      cur := n0 + 2, params := [x], acc := [], next := n0 + 5, fresh := st.fresh + 5 }
  have hC' : Ext C stFin := hC
  obtain ⟨lb, hresCur, hlb⟩ := hH (hC'.done (j := st.cur) (b := bCur) (by
    simp only [stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]; simp))
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  have hopen : Open stFin := by
    simp only [Open, stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (n0 + 2) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC'.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := hjp.trans hjp0
  have hlpos : st.acc.length = lb.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  by_cases hlt : w.toNat < Rt.natLimit
  · -- Small path (< 2^63): zero allocation
    obtain ⟨sb, hresS, hsb⟩ := hH (hC'.done (j := n0) (b := bSmall) (by
      simp only [stFin, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp))
    obtain ⟨hsp, hsbody, hsterm⟩ := resolveBlock_ok hresS
    simp only [bSmall, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hsterm
    have hugt : Lir.Cond.holds .ugt .w64 w 0x7fffffffffffffff = false := by
      simp only [Lir.Cond.holds, truncate_w64, decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt]
      have hmax : (0x7fffffffffffffff : Word).toNat = 2 ^ 63 - 1 := by decide
      unfold Rt.natLimit at hlt; omega
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + n0, []⟩) (vals := []) (va := w) (vb := 0x7fffffffffffffff)
      hF hlb hlpos hlterm.symm hr rfl (by simp [hugt]) rfl hsb (by simp [hsp, bSmall, Lir.bindParams])
    let w' := w + w * 1 + 1
    have hretagEval : Lir.Rhs.eval ρl mem ctx (retag r) = some w' := by
      cases r with
      | imm v =>
        simp only [Lir.Arg.eval, Option.some.injEq] at hr; subst hr
        simp only [retag, Lir.Rhs.eval, Lir.Arg.eval, Option.some.injEq, w']
        rw [UInt64.mul_one]
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul,
          show (2 : Word).toNat = 2 from rfl, show (1 : Word).toNat = 1 from rfl]
        unfold Rt.natLimit at hlt
        rw [Nat.mod_eq_of_lt (show 2 * v.toNat < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show v.toNat + v.toNat < 2 ^ 64 by omega)]
        omega
      | v y =>
        simp only [Lir.Arg.eval] at hr
        simp [retag, Lir.Rhs.eval, Lir.Addr.eval, hr, X86.Scale.word,
          show Lir.dispWord 1 = (1 : Word) from rfl, w']
    have hxs : Lir.execList ρl mem ctx [.assign rSmall (retag r)] = some (ρl.insert rSmall w', mem) := by
      simp [Lir.execList, Lir.Stmt.exec, hretagEval]
    have hss := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hsb (by simpa [bSmall] using hsbody) (by simp [Lir.Stmt.isCall]) hxs
    simp only [List.length_nil, Nat.zero_add] at hss
    have hspos : 1 = sb.body.size := by rw [← Array.length_toList, hsbody]; simp [bSmall]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rSmall w') (e := ⟨off + (n0 + 2), [.v rSmall]⟩)
      (vals := [w']) (ρ' := (ρl.insert rSmall w').insert x w')
      hF hsb hspos hsterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    left
    refine ⟨_, (ρl.insert rSmall w').insert x w', mem, b, w',
      (Lir.star_of_step hbr).trans (hss.trans (Lir.star_of_step hjmp)),
      .refl ctx mem, hb, Nat.le_refl _, .small (small_retag_natWord hlt), by simp, ?_⟩
    intro z hz hzx
    rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]
  · -- Big path (≥ 2^63): bump-allocate 32-byte canonical 1-limb static LimbArray
    have hge : Rt.natLimit ≤ w.toNat := Nat.le_of_not_lt hlt
    obtain ⟨bb0, hresB0, hbb0⟩ := hH (hC'.done (j := n0 + 1) (b := bBig0) (by
      simp only [stFin, NatMap.get?_insert]
      rw [ite_eq_right (by omega)]; simp))
    obtain ⟨hb0p, hb0body, hb0term⟩ := resolveBlock_ok hresB0
    simp only [bBig0, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hb0term
    have hugt : Lir.Cond.holds .ugt .w64 w 0x7fffffffffffffff = true := by
      simp only [Lir.Cond.holds, truncate_w64, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
      have hmax : (0x7fffffffffffffff : Word).toNat = 2 ^ 63 - 1 := by decide
      unfold Rt.natLimit at hge; omega
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 0x7fffffffffffffff)
      hF hlb hlpos hlterm.symm hr rfl (by simp [hugt]) rfl hbb0 (by simp [hb0p, bBig0, Lir.bindParams])
    let eVal : Word := b + 32
    let ρ1 := ρl.insert ptr b
    let ρ2 := ρ1.insert eReg eVal
    let ρ3 := ρ2.insert limReg lim
    have hb0_s1 : Lir.Stmt.exec ρl mem ctx (.assign ptr (.load .w64 .zero (ctxAt bumpOff))) = some (ρ1, mem) := by
      simp [Lir.Stmt.exec, load_word (eval_bumpOff ρl ctx) hb.bumpWord, ρ1]
    have hb0_s2 : Lir.Stmt.exec ρ1 mem ctx (.assign eReg (.addr (Lower.mem ptr 32))) = some (ρ2, mem) := by
      have haddr : Lir.Addr.eval ρ1 ctx (Lower.mem ptr 32) = some eVal := by
        simpa [eVal] using eval_mem (ρ := ρ1) (ctx := ctx) (x := ptr) (a := b) (by simp [ρ1]) 32
      simp [Lir.Stmt.exec, Lir.Rhs.eval, haddr, ρ2]
    have hb0_s3 : Lir.Stmt.exec ρ2 mem ctx (.assign limReg (.load .w64 .zero (ctxAt limitOff))) = some (ρ3, mem) := by
      simp [Lir.Stmt.exec, load_word (eval_limitOff ρ2 ctx) hb.limitWord, ρ3]
    have hxb0 : Lir.execList ρl mem ctx bBig0.body = some (ρ3, mem) := by
      simp [bBig0, Lir.execList, hb0_s1, hb0_s2, hb0_s3]
    have hsb0 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hbb0 (by simpa [bBig0] using hb0body) (by simp [bBig0, Lir.Stmt.isCall]) hxb0
    simp only [List.length_nil, Nat.zero_add] at hsb0
    have hb0pos : 3 = bb0.body.size := by rw [← Array.length_toList, hb0body]; simp [bBig0]
    have heVal_toNat : eVal.toNat = b.toNat + 32 := by
      have := hb.bumpLe; have := hb.limitLt
      simpa [eVal] using addr_toNat (a := b) (i := 32) (by omega)
    have hre : (Lir.Arg.v eReg).eval ρ3 = some eVal := by
      simp only [Lir.Arg.eval, ρ3, ρ2]
      rw [Lir.env_insert_ne _ _ (by omega)]; simp
    have hrlim : (Lir.Arg.v limReg).eval ρ3 = some lim := by simp [Lir.Arg.eval, ρ3]
    by_cases hroom : b.toNat + 32 ≤ lim.toNat
    · -- Room available: store 32-byte 1-limb static LimbArray
      obtain ⟨bb1, hresB1, hbb1⟩ := hH (hC'.done (j := n0 + 4) (b := bBig1) (by
        simp only [stFin, NatMap.get?_insert, ↓reduceIte]))
      obtain ⟨hb1p, hb1body, hb1term⟩ := resolveBlock_ok hresB1
      simp only [bBig1, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hb1term
      have hnotgt : Lir.Cond.holds .ugt .w64 eVal lim = false := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_false_iff_not, gt_iff_lt,
          UInt64.lt_iff_toNat_lt, heVal_toNat]; omega
      have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 3)
        (ρ := ρ3) (ρ' := ρ3) (e := ⟨off + (n0 + 4), []⟩) (vals := []) (va := eVal) (vb := lim)
        hF hbb0 hb0pos hb0term.symm hre hrlim (by simp [hnotgt]) rfl hbb1
        (by simp [hb1p, bBig1, Lir.bindParams])
      let hdrW : Word := staticHeader 0 tagLimbArray
      let ρ4 := ρ3.insert hdrReg hdrW
      have hptr3 : ρ3[ptr]? = some b := by
        simp only [ρ3, ρ2, ρ1]
        rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]; simp
      have hptr4 : ρ4[ptr]? = some b := by
        simp only [ρ4]; rw [Lir.env_insert_ne _ _ (by omega)]; exact hptr3
      have hr4 : r.eval ρ4 = some w := by
        have h3 : r.eval ρ3 = some w := by
          simp only [ρ3, ρ2, ρ1]
          rw [arg_eval_temp hrReads (by omega), arg_eval_temp hrReads (by omega),
            arg_eval_temp hrReads (by omega)]; exact hr
        rw [show ρ4 = ρ3.insert hdrReg hdrW from rfl, arg_eval_temp hrReads (by omega)]; exact h3
      have hlimLt := hb.limitLt
      have hctxLo := hb.ctxLo
      have hstart := hb.start
      have h40 := ctx40_toNat hctxLo
      have hwrOff : ∀ (d : Nat), d + 8 ≤ 32 →
          ∀ i < 8, mem.writable (b + UInt64.ofNat d + UInt64.ofNat i) = true := by
        intro d hd i hi
        have heq : b + UInt64.ofNat d + UInt64.ofNat i = UInt64.ofNat (b.toNat + d + i) := by
          apply UInt64.toNat_inj.mp
          rw [addr_toNat (by rw [addr_toNat (by omega)]; omega), addr_toNat (by omega),
            UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [heq]; exact (hb.free (b.toNat + d + i) (by omega) (by omega)).2
      have hrdOff : ∀ (d : Nat), d + 8 ≤ 32 →
          ∀ i < 8, mem.readable (b + UInt64.ofNat d + UInt64.ofNat i) = true := by
        intro d hd i hi
        have heq : b + UInt64.ofNat d + UInt64.ofNat i = UInt64.ofNat (b.toNat + d + i) := by
          apply UInt64.toNat_inj.mp
          rw [addr_toNat (by rw [addr_toNat (by omega)]; omega), addr_toNat (by omega),
            UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [heq]; exact (hb.free (b.toNat + d + i) (by omega) (by omega)).1
      let m1 := mem.write .w64 (ctx - 40) eVal
      let m2 := m1.write .w64 b hdrW
      let m3 := m2.write .w64 (b + 8) 1
      let m4 := m3.write .w64 (b + 16) 1
      let m5 := m4.write .w64 (b + 24) w
      have hb1_1 : Lir.Stmt.exec ρ3 mem ctx (.store .w64 (ctxAt bumpOff) (.v eReg)) = some (ρ3, m1) := by
        simp [Lir.Stmt.exec, eval_bumpOff, hre,
          write?_ok (w := .w64) (fun i hi => hb.bumpWritable i (by simpa [X86.Width.bytes] using hi)), m1]
      have hb1_2 : Lir.Stmt.exec ρ3 m1 ctx (.assign hdrReg (.arg (.imm hdrW))) = some (ρ4, m1) := by
        simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, ρ4]
      have hb1_3 : Lir.Stmt.exec ρ4 m1 ctx (.store .w64 (Lower.mem ptr 0) (.v hdrReg)) = some (ρ4, m2) := by
        have ha : Lir.Addr.eval ρ4 ctx (Lower.mem ptr 0) = some b := by
          simpa using eval_mem (ctx := ctx) hptr4 0
        have hw0 : m1.write? .w64 b hdrW = .ok m2 := by
          apply write?_ok; intro i hi
          simpa [m1, Memory.write, X86.Width.bytes] using hwrOff 0 (by omega) i (by simpa [X86.Width.bytes] using hi)
        simp [Lir.Stmt.exec, ha, hw0, ρ4]
      have hb1_4 : Lir.Stmt.exec ρ4 m2 ctx (.store .w64 (Lower.mem ptr 8) (.imm 1)) = some (ρ4, m3) := by
        have ha : Lir.Addr.eval ρ4 ctx (Lower.mem ptr 8) = some (b + 8) := by
          simpa using eval_mem (ctx := ctx) hptr4 8
        have hw8 : m2.write? .w64 (b + 8) 1 = .ok m3 := by
          apply write?_ok; intro i hi
          simpa [m2, m1, Memory.write, X86.Width.bytes] using hwrOff 8 (by omega) i (by simpa [X86.Width.bytes] using hi)
        simp [Lir.Stmt.exec, ha, hw8]
      have hb1_5 : Lir.Stmt.exec ρ4 m3 ctx (.store .w64 (Lower.mem ptr 16) (.imm 1)) = some (ρ4, m4) := by
        have ha : Lir.Addr.eval ρ4 ctx (Lower.mem ptr 16) = some (b + 16) := by
          simpa using eval_mem (ctx := ctx) hptr4 16
        have hw16 : m3.write? .w64 (b + 16) 1 = .ok m4 := by
          apply write?_ok; intro i hi
          simpa [m3, m2, m1, Memory.write, X86.Width.bytes] using hwrOff 16 (by omega) i (by simpa [X86.Width.bytes] using hi)
        simp [Lir.Stmt.exec, ha, hw16]
      have hb1_6 : Lir.Stmt.exec ρ4 m4 ctx (.store .w64 (Lower.mem ptr 24) r) = some (ρ4, m5) := by
        have ha : Lir.Addr.eval ρ4 ctx (Lower.mem ptr 24) = some (b + 24) := by
          simpa using eval_mem (ctx := ctx) hptr4 24
        have hw24 : m4.write? .w64 (b + 24) w = .ok m5 := by
          apply write?_ok; intro i hi
          simpa [m4, m3, m2, m1, Memory.write, X86.Width.bytes] using hwrOff 24 (by omega) i (by simpa [X86.Width.bytes] using hi)
        simp [Lir.Stmt.exec, ha, hr4, hw24]
      have hxb1 : Lir.execList ρ3 mem ctx bBig1.body = some (ρ4, m5) := by
        simp [bBig1, Lir.execList, hb1_1, hb1_2, hb1_3, hb1_4, hb1_5, hb1_6, hdrW]
      have hsb1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hbb1 (by simpa [bBig1] using hb1body) (by simp [bBig1, Lir.Stmt.isCall]) hxb1
      simp only [List.length_nil, Nat.zero_add] at hsb1
      have hb1pos : 6 = bb1.body.size := by rw [← Array.length_toList, hb1body]; simp [bBig1]
      have hjmp := Lir.jump_at (p := lp) (mem := m5) (ctx := ctx) (rest := rest) (pos := 6)
        (ρ := ρ4) (e := ⟨off + (n0 + 2), [.v ptr]⟩) (vals := [b]) (ρ' := ρ4.insert x b)
        hF hbb1 hb1pos hb1term.symm (by simp [Lir.evalArgs, Lir.Arg.eval, hptr4]) hjb
        (by simp [hjparams, Lir.bindParams])
      have hb8 : (b + 8).toNat = b.toNat + 8 := by
        simpa using addr_toNat (a := b) (i := 8) (by omega)
      have hb16 : (b + 16).toNat = b.toNat + 16 := by
        simpa using addr_toNat (a := b) (i := 16) (by omega)
      have hb24 : (b + 24).toNat = b.toNat + 24 := by
        simpa using addr_toNat (a := b) (i := 24) (by omega)
      have hm5_r : m5.readable = mem.readable := by simp [m5, m4, m3, m2, m1, Memory.write]
      have hm5_w : m5.writable = mem.writable := by simp [m5, m4, m3, m2, m1, Memory.write]
      have hbw5 : WordAt m5 (ctx - 40) eVal := by
        have h1 : WordAt m1 (ctx - 40) eVal := wordAt_write64 hb.bumpWord.readable
        have h2 : WordAt m2 (ctx - 40) eVal :=
          h1.write_disjoint (by simp [X86.Width.bytes]; omega) (by rw [h40]; omega) (Or.inl (by rw [h40]; omega))
        have h3 : WordAt m3 (ctx - 40) eVal :=
          h2.write_disjoint (by rw [hb8]; simp [X86.Width.bytes]; omega) (by rw [h40]; omega) (Or.inl (by rw [h40, hb8]; omega))
        have h4 : WordAt m4 (ctx - 40) eVal :=
          h3.write_disjoint (by rw [hb16]; simp [X86.Width.bytes]; omega) (by rw [h40]; omega) (Or.inl (by rw [h40, hb16]; omega))
        exact h4.write_disjoint (by rw [hb24]; simp [X86.Width.bytes]; omega) (by rw [h40]; omega) (Or.inl (by rw [h40, hb24]; omega))
      have hby5 : ∀ a : Word,
          (a.toNat < ctx.toNat - 40 ∨ (ctx.toNat - 32 ≤ a.toNat ∧ a.toNat < b.toNat) ∨ lim.toNat ≤ a.toNat) →
          m5.bytes a = mem.bytes a := by
        intro a ha
        have hnotFree : a.toNat < b.toNat ∨ b.toNat + 32 ≤ a.toNat := by
          rcases ha with h1 | ⟨_, h2⟩ | h3
          · exact Or.inl (by omega)
          · exact Or.inl h2
          · exact Or.inr (by omega)
        have hnotCtx : a.toNat < ctx.toNat - 40 ∨ ctx.toNat - 32 ≤ a.toNat := by
          rcases ha with h1 | ⟨h2, _⟩ | h3
          · exact Or.inl h1
          · exact Or.inr h2
          · exact Or.inr (by omega)
        dsimp only [m5, m4, m3, m2, m1]
        rw [write_bytes_outside_region (lo := b.toNat) (hi := b.toNat + 32)
              (by rw [hb24]; simp [X86.Width.bytes]; omega) (by rw [hb24]; omega) (by rw [hb24]; simp [X86.Width.bytes]) hnotFree,
            write_bytes_outside_region (lo := b.toNat) (hi := b.toNat + 32)
              (by rw [hb16]; simp [X86.Width.bytes]; omega) (by rw [hb16]; omega) (by rw [hb16]; simp [X86.Width.bytes]) hnotFree,
            write_bytes_outside_region (lo := b.toNat) (hi := b.toNat + 32)
              (by rw [hb8]; simp [X86.Width.bytes]; omega) (by rw [hb8]; omega) (by rw [hb8]; simp [X86.Width.bytes]) hnotFree,
            write_bytes_outside_region (lo := b.toNat) (hi := b.toNat + 32)
              (by simp [X86.Width.bytes]; omega) (by omega) (by simp [X86.Width.bytes]) hnotFree,
            write_bytes_outside_region (lo := ctx.toNat - 40) (hi := ctx.toNat - 32)
              (by rw [h40]; simp [X86.Width.bytes]; omega) (by rw [h40]; omega) (by rw [h40]; simp [X86.Width.bytes]; omega) hnotCtx]
      obtain ⟨hb', hext, hble'⟩ := bump_write64_ext hb (n := 32) (by decide) hroom hm5_r hm5_w hbw5 hby5
      have hhdr5 : WordAt m5 b (staticArrayHeader .limbs) := by
        rw [← staticHeader_limbs_eq]
        have h2 : WordAt m2 b hdrW := wordAt_write64 (fun i hi => by
          simpa [m1, Memory.write] using hrdOff 0 (by omega) i hi)
        have h3 : WordAt m3 b hdrW :=
          h2.write_disjoint (by rw [hb8]; simp [X86.Width.bytes]; omega) (by omega) (Or.inl (by rw [hb8]; omega))
        have h4 : WordAt m4 b hdrW :=
          h3.write_disjoint (by rw [hb16]; simp [X86.Width.bytes]; omega) (by omega) (Or.inl (by rw [hb16]; omega))
        exact h4.write_disjoint (by rw [hb24]; simp [X86.Width.bytes]; omega) (by omega) (Or.inl (by rw [hb24]; omega))
      have hsz5 : WordAt m5 (b + 8) 1 := by
        have h3 : WordAt m3 (b + 8) 1 := wordAt_write64 (fun i hi => by
          simpa [m2, m1, Memory.write] using hrdOff 8 (by omega) i hi)
        have h4 : WordAt m4 (b + 8) 1 :=
          h3.write_disjoint (by rw [hb16]; simp [X86.Width.bytes]; omega) (by rw [hb8]; omega) (Or.inl (by rw [hb8, hb16]; omega))
        exact h4.write_disjoint (by rw [hb24]; simp [X86.Width.bytes]; omega) (by rw [hb8]; omega) (Or.inl (by rw [hb8, hb24]; omega))
      have hcap5 : WordAt m5 (b + 16) 1 := by
        have h4 : WordAt m4 (b + 16) 1 := wordAt_write64 (fun i hi => by
          simpa [m3, m2, m1, Memory.write] using hrdOff 16 (by omega) i hi)
        exact h4.write_disjoint (by rw [hb24]; simp [X86.Width.bytes]; omega) (by rw [hb16]; omega) (Or.inl (by rw [hb16, hb24]; omega))
      have hpay5 : WordAt m5 (b + 24) w := wordAt_write64 (fun i hi => by
        simpa [m4, m3, m2, m1, Memory.write] using hrdOff 24 (by omega) i hi)
      have hstatCell : StaticArrayCell m5 b 1 (.limbs [w]) := by
        refine ⟨hb.bumpAligned, ?_, by simp [ArrayVal.size], by simp [arrayPayloadOffset]; omega,
          hhdr5, hsz5, hcap5, ?_⟩
        · intro hz; rw [hz] at hstart; simp at hstart
        · intro j hj
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          simpa [arrayPayloadOffset] using hpay5
      have hwf : IxCC.BigNat.WF ([w] : List Word).toArray := by
        right
        simp only [List.size_toArray, List.length_singleton, Nat.sub_self, IxCC.BigNat.getLimb,
          List.getElem_toArray, List.getElem_cons_zero]
        intro hz
        have hw0 : w = 0 := by simpa using hz
        rw [hw0] at hge; simp [Rt.natLimit] at hge
      have htoNat : IxCC.BigNat.toNat ([w] : List Word).toArray = w.toNat := by
        rw [← limbsToNatList_eq_toNat [w]]
        simp [Rt.limbsToNatList]
      have hsafeNew : SafeAddr ctx (b + UInt64.ofNat 32) lim b.toNat (arrayPayloadOffset + 8 * 1) := by
        apply SafeAddr.of_heap hstart
        rw [show (b + UInt64.ofNat 32).toNat = b.toNat + 32 from heVal_toNat]
        unfold arrayPayloadOffset; omega
      have hnv : SafeNatVal ctx (b + UInt64.ofNat 32) lim m5 w.toNat b := by
        rw [← htoNat]
        exact .big (.static hstatCell hwf (by rw [htoNat]; exact hge) hsafeNew)
      left
      refine ⟨_, ρ4.insert x b, m5, b + UInt64.ofNat 32, b,
        (Lir.star_of_step hbr).trans (hsb0.trans ((Lir.star_of_step hbr2).trans (hsb1.trans (Lir.star_of_step hjmp)))),
        hext, hb', hble', hnv, by simp, ?_⟩
      intro z hz hzx
      simp only [ρ4, ρ3, ρ2, ρ1]
      rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega)]
    · -- Heap exhausted: fails strictly with `.heap` (`FailsNoOvf`)
      obtain ⟨bf, hresF, hbf⟩ := hH (hC'.done (j := n0 + 3) (b := bFail) (by
        simp only [stFin, NatMap.get?_insert]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp))
      obtain ⟨hfp, hfbody, hfterm⟩ := resolveBlock_ok hresF
      simp only [bFail, resolveTerm, pure, Except.pure, Except.ok.injEq] at hfterm
      have hgt : Lir.Cond.holds .ugt .w64 eVal lim = true := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_true_eq, gt_iff_lt,
          UInt64.lt_iff_toNat_lt, heVal_toNat]; omega
      have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 3)
        (ρ := ρ3) (ρ' := ρ3) (e := ⟨off + (n0 + 3), []⟩) (vals := []) (va := eVal) (vb := lim)
        hF hbb0 hb0pos hb0term.symm hre hrlim (by simp [hgt]) rfl hbf
        (by simp [hfp, bFail, Lir.bindParams])
      have hfpos : 0 = bf.body.size := by rw [← Array.length_toList, hfbody]; rfl
      have hfail := Lir.fail_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0) (ρ := ρ3)
        hF hbf hfpos hfterm.symm
      right
      exact ⟨_, _, .heap, (Lir.star_of_step hbr).trans (hsb0.trans (Lir.star_of_step hbr2)),
        Lir.semStep_fail.2 hfail, by decide⟩

/-- **Full LIR simulation of `box64 x r` for ANY 64-bit word `w`**:
allocates a 16-byte 1-scalar-word cell `SafeBoxedAt ctx b' lim mem' b w.toNat` (advancing `bump`
by 16 under `BigHeapExt`), or fails strictly with `.heap` (`FailsNoOvf`). -/
theorem box64_full_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {r : Lir.Arg}
    (hrun : (box64 x r).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    (hsup : sup ≤ st.fresh) (hx : x < sup) (hrReads : ArgReads sup r)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {b lim w : Word} (hb : BumpAt ctx mem b lim) (hr : r.eval ρl = some w) :
    (∃ c ρl' mem' b',
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        SafeBoxedAt ctx b' lim mem' b w.toNat ∧
        ρl'[x]? = some b ∧
        ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  -- Helper proving the body after `rv` is chosen (so `rv ≠ .v x` and `rv.eval ρ0 = some w`)
  have runCore : ∀ (st0 : St) (ρ0 : Lir.Env) (rv : Lir.Arg) (sup0 : Nat),
      sup ≤ sup0 → sup0 ≤ st0.fresh → Labels st0 → Open st0 →
      (∀ y, rv = .v y → y < sup0 ∧ y ≠ x) →
      rv.eval ρ0 = some w →
      (∀ z, z < sup → ρ0[z]? = ρl[z]?) →
      (do
        assign x (.load .w64 .zero (ctxAt bumpOff))
        let e ← freshReg
        assign e (.addr (Lower.mem x (cellBytes 1)))
        let l ← temp (.load .w64 .zero (ctxAt limitOff))
        check .heap fun ok bad => .br .ugt (.v e) l bad ok
        emit (.store .w64 (ctxAt bumpOff) (.v e))
        emit (.store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow 0 0 0))))
        emit (.store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc)))
        emit (.store .w64 (Lower.mem x (fieldOffset 0)) rv)).run st0 = .ok ((), st') →
      (∃ c ρl' mem' b',
          Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st0.cur) st0.acc.length ρ0 rest) c
            (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
          BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
          SafeBoxedAt ctx b' lim mem' b w.toNat ∧
          ρl'[x]? = some b ∧
          ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
      FailsNoOvf lp (Lir.atState mem ctx fn (off + st0.cur) st0.acc.length ρ0 rest) := by
    intro st0 ρ0 rv sup0 hss0 hsup0 hl0 ho0 hrvReads hrv hfr0 hcore
    let eReg := st0.fresh
    let lReg := st0.fresh + 1
    let n0 := st0.next
    let ss1 : List Lir.Stmt :=
      [.assign x (.load .w64 .zero (ctxAt bumpOff)),
       .assign eReg (.addr (Lower.mem x (cellBytes 1))),
       .assign lReg (.load .w64 .zero (ctxAt limitOff))]
    let ss2 : List Lir.Stmt :=
      [.store .w64 (ctxAt bumpOff) (.v eReg),
       .store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow 0 0 0))),
       .store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc)),
       .store .w64 (Lower.mem x (fieldOffset 0)) rv]
    let t : PTerm := .br .ugt (.v eReg) (.v lReg) (loc n0) (loc (n0 + 1))
    let bCur : PBlock :=
      { params := st0.params, body := (ss1.reverse ++ st0.acc).reverse, term := t }
    let bBad : PBlock := { term := .fail .heap, cold := true }
    let stFin : St :=
      { done := (st0.done.insert n0 bBad).insert st0.cur bCur,
        cur := n0 + 1, params := [], acc := ss2.reverse,
        next := n0 + 2, fresh := st0.fresh + 2 }
    have hstEq : st' = stFin := by
      simp only [assign, emit, freshReg, temp, check, coldBlock, newLabel, close, put, openAt, loc,
        StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq,
        Prod.mk.injEq, true_and] at hcore
      rw [← hcore]
      simp [stFin, bCur, bBad, ss1, ss2, t, eReg, lReg, n0, loc]
    subst hstEq
    have hcur0 := hl0.cur
    obtain ⟨lb, hresCur, hlb⟩ := hH (hC.done (j := st0.cur) (b := bCur) (by
      simp only [stFin, NatMap.get?_insert, ↓reduceIte]))
    obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
    simp only [bCur, t, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hlterm
    have hlbody' : lb.body.toList = st0.acc.reverse ++ ss1 := by
      rw [hlbody]; simp [bCur]
    let eVal : Word := b + 16
    let ρ1 := ρ0.insert x b
    let ρ2 := ρ1.insert eReg eVal
    let ρ3 := ρ2.insert lReg lim
    have hlimLt := hb.limitLt
    have hctxLo := hb.ctxLo
    have hstart := hb.start
    have h40 := ctx40_toNat hctxLo
    have heVal_toNat : eVal.toNat = b.toNat + 16 := by
      have := hb.bumpLe; simpa [eVal] using addr_toNat (a := b) (i := 16) (by omega)
    have h1 : Lir.Stmt.exec ρ0 mem ctx (.assign x (.load .w64 .zero (ctxAt bumpOff))) = some (ρ1, mem) := by
      simp [Lir.Stmt.exec, load_word (eval_bumpOff ρ0 ctx) hb.bumpWord, ρ1]
    have h2 : Lir.Stmt.exec ρ1 mem ctx (.assign eReg (.addr (Lower.mem x (cellBytes 1)))) = some (ρ2, mem) := by
      have ha : Lir.Addr.eval ρ1 ctx (Lower.mem x (cellBytes 1)) = some eVal := by
        simpa [cellBytes, eVal] using eval_mem (ρ := ρ1) (ctx := ctx) (x := x) (a := b) (by simp [ρ1]) 16
      simp [Lir.Stmt.exec, Lir.Rhs.eval, ha, ρ2]
    have h3 : Lir.Stmt.exec ρ2 mem ctx (.assign lReg (.load .w64 .zero (ctxAt limitOff))) = some (ρ3, mem) := by
      simp [Lir.Stmt.exec, load_word (eval_limitOff ρ2 ctx) hb.limitWord, ρ3]
    have hx1 : Lir.execList ρ0 mem ctx ss1 = some (ρ3, mem) := by
      simp [ss1, Lir.execList, h1, h2, h3]
    have hstar1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
      (pre := st0.acc.reverse) (post := []) hF hlb (by simpa using hlbody')
      (by simp [ss1, Lir.Stmt.isCall]) hx1
    simp only [List.length_reverse] at hstar1
    have hlpos : st0.acc.length + 3 = lb.body.size := by
      rw [← Array.length_toList, hlbody']; simp [ss1]
    have hre : (Lir.Arg.v eReg).eval ρ3 = some eVal := by
      simp only [Lir.Arg.eval, ρ3, ρ2]
      rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_self st0.fresh))]
      exact Std.HashMap.getElem?_insert_self
    have hrl : (Lir.Arg.v lReg).eval ρ3 = some lim := by simp [Lir.Arg.eval, ρ3]
    by_cases hroom : b.toNat + 16 ≤ lim.toNat
    · -- Room available: run ok block
      have hopenFin : Open stFin := by
        simp only [Open, stFin, NatMap.get?_insert]
        rw [ite_eq_right (by dsimp [n0]; omega), ite_eq_right (by dsimp [n0]; omega)]
        cases hq : st0.done.get? (n0 + 1) with
        | none => rfl
        | some _ => have := hl0.done hq; dsimp [n0] at *; omega
      obtain ⟨okb0, hokb0, hokp0, hokpre⟩ := hC.cur hopenFin
      obtain ⟨okb, hresOk, hokb⟩ := hH hokb0
      obtain ⟨hokp, hokbody, -⟩ := resolveBlock_ok hresOk
      have hokparams : okb.params = [] := hokp.trans hokp0
      obtain ⟨post, hpost⟩ := hokpre
      have hokbody' : okb.body.toList = [] ++ ss2 ++ post := by
        rw [hokbody, ← hpost]; simp [stFin]
      have hnotgt : Lir.Cond.holds .ugt .w64 eVal lim = false := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_false_iff_not, gt_iff_lt,
          UInt64.lt_iff_toNat_lt, heVal_toNat]; omega
      have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
        (pos := st0.acc.length + 3) (ρ := ρ3) (ρ' := ρ3)
        (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := eVal) (vb := lim)
        hF hlb hlpos hlterm.symm hre hrl (by simp [hnotgt]) rfl hokb
        (by simp [hokparams, Lir.bindParams])
      have hxLt : x < st0.fresh := Nat.lt_of_lt_of_le hx (Nat.le_trans hss0 hsup0)
      have hx3 : ρ3[x]? = some b := by
        simp only [ρ3, ρ2, ρ1]
        rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hxLt)),
          Lir.env_insert_ne _ _ (Nat.ne_of_gt hxLt)]; simp
      have hrv3 : rv.eval ρ3 = some w := by
        cases rv with
        | imm v => exact hrv
        | v y =>
          obtain ⟨hylt, hyx⟩ := hrvReads y rfl
          have hyLt' : y < st0.fresh := Nat.lt_of_lt_of_le hylt hsup0
          simp only [Lir.Arg.eval, ρ3, ρ2, ρ1] at hrv ⊢
          rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hyLt')),
            Lir.env_insert_ne _ _ (Nat.ne_of_gt hyLt'),
            Lir.env_insert_ne _ _ (Ne.symm hyx)]
          exact hrv
      have hwrFree : ∀ k, b.toNat ≤ k → k < b.toNat + 16 → mem.writable (UInt64.ofNat k) = true :=
        fun k hk1 hk2 => (hb.free k hk1 (by omega)).2
      have hrdFree : ∀ k, b.toNat ≤ k → k < b.toNat + 16 → mem.readable (UInt64.ofNat k) = true :=
        fun k hk1 hk2 => (hb.free k hk1 (by omega)).1
      let m1 := mem.write .w64 (ctx - 40) eVal
      let m2 := m1.write .w32 b (UInt64.ofNat (headerLow 0 0 0))
      let m3 := m2.write .w32 (b + 4) (UInt64.ofNat immortalRc)
      let m4 := m3.write .w64 (b + 8) w
      have hb4 : (b + 4).toNat = b.toNat + 4 := add4_toNat (by omega)
      have hb8 : (b + 8).toNat = b.toNat + 8 := by simpa using addr_toNat (a := b) (i := 8) (by omega)
      have hs1 : Lir.Stmt.exec ρ3 mem ctx (.store .w64 (ctxAt bumpOff) (.v eReg)) = some (ρ3, m1) := by
        simp [Lir.Stmt.exec, eval_bumpOff, hre,
          write?_ok (w := .w64) (fun i hi => hb.bumpWritable i (by simpa [X86.Width.bytes] using hi)), m1]
      have hs2 : Lir.Stmt.exec ρ3 m1 ctx
          (.store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow 0 0 0)))) = some (ρ3, m2) := by
        have ha : Lir.Addr.eval ρ3 ctx (Lower.mem x 0) = some b := by
          simpa using eval_mem (ctx := ctx) hx3 0
        have hw : m1.write? .w32 b (UInt64.ofNat (headerLow 0 0 0)) = .ok m2 := by
          apply write?_ok; intro i hi
          have hi4 : i < 4 := by simpa [X86.Width.bytes] using hi
          have heq : b + UInt64.ofNat i = UInt64.ofNat (b.toNat + i) := by
            apply UInt64.toNat_inj.mp; rw [addr_toNat (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          simp only [m1, Memory.write, writeLittle_writable, heq]
          exact hwrFree (b.toNat + i) (by omega) (by omega)
        simp [Lir.Stmt.exec, ha, hw]
      have hs3 : Lir.Stmt.exec ρ3 m2 ctx
          (.store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc))) = some (ρ3, m3) := by
        have ha : Lir.Addr.eval ρ3 ctx (Lower.mem x 4) = some (b + 4) := by
          simpa using eval_mem (ctx := ctx) hx3 4
        have hw : m2.write? .w32 (b + 4) (UInt64.ofNat immortalRc) = .ok m3 := by
          apply write?_ok; intro i hi
          have hi4 : i < 4 := by simpa [X86.Width.bytes] using hi
          have heq : b + 4 + UInt64.ofNat i = UInt64.ofNat (b.toNat + 4 + i) := by
            apply UInt64.toNat_inj.mp
            rw [addr_toNat (by rw [hb4]; omega), hb4, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          simp only [m2, m1, Memory.write, writeLittle_writable, heq]
          exact hwrFree (b.toNat + 4 + i) (by omega) (by omega)
        simp [Lir.Stmt.exec, ha, hw]
      have hs4 : Lir.Stmt.exec ρ3 m3 ctx (.store .w64 (Lower.mem x (fieldOffset 0)) rv) = some (ρ3, m4) := by
        have ha : Lir.Addr.eval ρ3 ctx (Lower.mem x (fieldOffset 0)) = some (b + 8) := by
          simpa [fieldOffset] using eval_mem (ctx := ctx) hx3 8
        have hw : m3.write? .w64 (b + 8) w = .ok m4 := by
          apply write?_ok; intro i hi
          have hi8 : i < 8 := by simpa [X86.Width.bytes] using hi
          have heq : b + 8 + UInt64.ofNat i = UInt64.ofNat (b.toNat + 8 + i) := by
            apply UInt64.toNat_inj.mp
            rw [addr_toNat (by rw [hb8]; omega), hb8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          simp only [m3, m2, m1, Memory.write, writeLittle_writable, heq]
          exact hwrFree (b.toNat + 8 + i) (by omega) (by omega)
        simp [Lir.Stmt.exec, ha, hrv3, hw]
      have hx2 : Lir.execList ρ3 mem ctx ss2 = some (ρ3, m4) := by
        simp [ss2, Lir.execList, hs1, hs2, hs3, hs4]
      have hstar2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
        (pre := []) (post := post) hF hokb hokbody' (by simp [ss2, Lir.Stmt.isCall]) hx2
      simp only [List.length_nil, Nat.zero_add] at hstar2
      have hm4_r : m4.readable = mem.readable := by simp [m4, m3, m2, m1, Memory.write]
      have hm4_w : m4.writable = mem.writable := by simp [m4, m3, m2, m1, Memory.write]
      have hbw4 : WordAt m4 (ctx - 40) eVal := by
        have h1w : WordAt m1 (ctx - 40) eVal := wordAt_write64 hb.bumpWord.readable
        have h2w : WordAt m2 (ctx - 40) eVal :=
          h1w.write_disjoint (by simp [X86.Width.bytes]; omega) (by rw [h40]; omega) (Or.inl (by rw [h40]; omega))
        have h3w : WordAt m3 (ctx - 40) eVal :=
          h2w.write_disjoint (by rw [hb4]; simp [X86.Width.bytes]; omega) (by rw [h40]; omega) (Or.inl (by rw [h40, hb4]; omega))
        exact h3w.write_disjoint (by rw [hb8]; simp [X86.Width.bytes]; omega) (by rw [h40]; omega) (Or.inl (by rw [h40, hb8]; omega))
      have hby4 : ∀ a : Word,
          (a.toNat < ctx.toNat - 40 ∨ (ctx.toNat - 32 ≤ a.toNat ∧ a.toNat < b.toNat) ∨ lim.toNat ≤ a.toNat) →
          m4.bytes a = mem.bytes a := by
        intro a ha
        have hnotFree : a.toNat < b.toNat ∨ b.toNat + 16 ≤ a.toNat := by
          rcases ha with h1 | ⟨_, h2⟩ | h3
          · exact Or.inl (by omega)
          · exact Or.inl h2
          · exact Or.inr (by omega)
        have hnotCtx : a.toNat < ctx.toNat - 40 ∨ ctx.toNat - 32 ≤ a.toNat := by
          rcases ha with h1 | ⟨h2, _⟩ | h3
          · exact Or.inl h1
          · exact Or.inr h2
          · exact Or.inr (by omega)
        dsimp only [m4, m3, m2, m1]
        rw [write_bytes_outside_region (lo := b.toNat) (hi := b.toNat + 16)
              (by rw [hb8]; simp [X86.Width.bytes]; omega) (by rw [hb8]; omega) (by rw [hb8]; simp [X86.Width.bytes]) hnotFree,
            write_bytes_outside_region (lo := b.toNat) (hi := b.toNat + 16)
              (by rw [hb4]; simp [X86.Width.bytes]; omega) (by rw [hb4]; omega) (by rw [hb4]; simp [X86.Width.bytes]) hnotFree,
            write_bytes_outside_region (lo := b.toNat) (hi := b.toNat + 16)
              (by simp [X86.Width.bytes]; omega) (by omega) (by simp [X86.Width.bytes]) hnotFree,
            write_bytes_outside_region (lo := ctx.toNat - 40) (hi := ctx.toNat - 32)
              (by rw [h40]; simp [X86.Width.bytes]; omega) (by rw [h40]; omega) (by rw [h40]; simp [X86.Width.bytes]; omega) hnotCtx]
      obtain ⟨hb', hext, hble'⟩ := bump_write64_ext hb (n := 16) (by decide) hroom hm4_r hm4_w hbw4 hby4
      have hhdr4 : WordAt m4 b (immortalHeader 0 0) := by
        have hpair : WordAt m3 b (immortalHeader 0 0) := by
          rw [← immortalHeader_halves (n := 0) (tag := 0) (by decide) (by decide)]
          apply wordAt_write32_pair (by decide) (by decide) (by omega)
          intro i hi
          have heq : b + UInt64.ofNat i = UInt64.ofNat (b.toNat + i) := by
            apply UInt64.toNat_inj.mp; rw [addr_toNat (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          simp only [m1, Memory.write, writeLittle_readable, heq]
          exact hrdFree (b.toNat + i) (by omega) (by omega)
        exact hpair.write_disjoint (by rw [hb8]; simp [X86.Width.bytes]; omega) (by omega) (Or.inl (by rw [hb8]; omega))
      have hpay4 : WordAt m4 (b + 8) (UInt64.ofNat w.toNat) := by
        rw [UInt64.ofNat_toNat]
        apply wordAt_write64; intro i hi
        have heq : b + 8 + UInt64.ofNat i = UInt64.ofNat (b.toNat + 8 + i) := by
          apply UInt64.toNat_inj.mp
          rw [addr_toNat (by rw [hb8]; omega), hb8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        simp only [m3, m2, m1, Memory.write, writeLittle_readable, heq]
        exact hrdFree (b.toNat + 8 + i) (by omega) (by omega)
      have heven : b &&& 1 = 0 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, show (0 : Word).toNat = 0 from rfl]
        have := hb.bumpAligned; omega
      have hboxed : SafeBoxedAt ctx (b + UInt64.ofNat 16) lim m4 b w.toNat :=
        ⟨⟨heven, hhdr4, hpay4, w.toBitVec.isLt⟩, by omega,
          SafeAddr.of_heap hstart (by rw [show (b + UInt64.ofNat 16).toNat = b.toNat + 16 from heVal_toNat]; omega)⟩
      have htot : Sem.Star (Lir.semStep lp)
          (Lir.atState mem ctx fn (off + st0.cur) st0.acc.length ρ0 rest)
          (0 + ((decide (off + (n0 + 1) ≤ off + st0.cur)).toNat + 0))
          (Lir.atState m4 ctx fn (off + stFin.cur) stFin.acc.length ρ3 rest) := by
        simpa [stFin, ss2, n0] using hstar1.trans ((Lir.star_of_step hbr).trans hstar2)
      left
      refine ⟨_, ρ3, m4, b + UInt64.ofNat 16, htot, hext, hb', hble', hboxed, hx3, ?_⟩
      intro z hz hzx
      have hzLt : z < st0.fresh := Nat.lt_of_lt_of_le hz (Nat.le_trans hss0 hsup0)
      simp only [ρ3, ρ2, ρ1]
      rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hzLt)),
        Lir.env_insert_ne _ _ (Nat.ne_of_gt hzLt),
        Lir.env_insert_ne _ _ (Ne.symm hzx)]
      exact hfr0 z hz
    · -- Heap exhausted: fails strictly with `.heap` (`FailsNoOvf`)
      obtain ⟨bf, hresF, hbf⟩ := hH (hC.done (j := n0) (b := bBad) (by
        simp only [stFin, NatMap.get?_insert]
        rw [ite_eq_right (by dsimp [n0]; omega)]; simp))
      obtain ⟨hfp, hfbody, hfterm⟩ := resolveBlock_ok hresF
      simp only [bBad, resolveTerm, pure, Except.pure, Except.ok.injEq] at hfterm
      have hgt : Lir.Cond.holds .ugt .w64 eVal lim = true := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_true_eq, gt_iff_lt,
          UInt64.lt_iff_toNat_lt, heVal_toNat]; omega
      have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
        (pos := st0.acc.length + 3) (ρ := ρ3) (ρ' := ρ3)
        (e := ⟨off + n0, []⟩) (vals := []) (va := eVal) (vb := lim)
        hF hlb hlpos hlterm.symm hre hrl (by simp [hgt]) rfl hbf
        (by simp [hfp, bBad, Lir.bindParams])
      have hfpos : 0 = bf.body.size := by rw [← Array.length_toList, hfbody]; rfl
      have hfail := Lir.fail_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0) (ρ := ρ3)
        hF hbf hfpos hfterm.symm
      right
      exact ⟨_, _, .heap, hstar1.trans (Lir.star_of_step hbr), Lir.semStep_fail.2 hfail, by decide⟩
  -- Dispatch on `r == .v x`
  unfold box64 at hrun
  by_cases hrx : r = .v x
  · subst hrx
    simp only [beq_self_eq_true, ↓reduceIte, temp, freshReg, assign, emit, StateT.run,
      bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, Except.bind, Except.pure] at hrun
    let st1 : St := { st with acc := .assign st.fresh (.arg (.v x)) :: st.acc, fresh := st.fresh + 1 }
    have hcore : (do
        assign x (.load .w64 .zero (ctxAt bumpOff))
        let e ← freshReg
        assign e (.addr (Lower.mem x (cellBytes 1)))
        let l ← temp (.load .w64 .zero (ctxAt limitOff))
        check .heap fun ok bad => .br .ugt (.v e) l bad ok
        emit (.store .w64 (ctxAt bumpOff) (.v e))
        emit (.store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow 0 0 0))))
        emit (.store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc)))
        emit (.store .w64 (Lower.mem x (fieldOffset 0)) (.v st.fresh))).run st1 = .ok ((), st') := by
      simpa [st1, StateT.run, bind, StateT.bind, assign, emit, freshReg, temp, check, coldBlock,
        newLabel, close, put, openAt, loc, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure, pure, StateT.pure] using hrun
    have hg1 : Grows st1 st' := by
      let bC1 : PBlock :=
        { params := st1.params,
          body := (([Lir.Stmt.assign x (.load .w64 .zero (ctxAt bumpOff)),
                     Lir.Stmt.assign st1.fresh (.addr (Lower.mem x (cellBytes 1))),
                     Lir.Stmt.assign (st1.fresh + 1) (.load .w64 .zero (ctxAt limitOff))] : List Lir.Stmt).reverse ++ st1.acc).reverse,
          term := .br .ugt (.v st1.fresh) (.v (st1.fresh + 1)) (loc st1.next) (loc (st1.next + 1)) }
      have hC1 : st' = {
          done := (st1.done.insert st1.next { term := .fail .heap, cold := true }).insert st1.cur bC1,
          cur := st1.next + 1, params := [],
          acc := [Lir.Stmt.store .w64 (ctxAt bumpOff) (.v st1.fresh),
                  Lir.Stmt.store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow 0 0 0))),
                  Lir.Stmt.store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc)),
                  Lir.Stmt.store .w64 (Lower.mem x (fieldOffset 0)) (.v st.fresh)].reverse,
          next := st1.next + 2, fresh := st1.fresh + 2 } := by
        simp only [assign, emit, freshReg, temp, check, coldBlock, newLabel, close, put, openAt, loc,
          StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq,
          Prod.mk.injEq, true_and] at hcore
        rw [← hcore]; simp [bC1, loc]
      rw [hC1]
      have hl1 : Labels st1 := ⟨hl.cur, hl.done⟩
      refine ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, ?_, ?_⟩
      · intro j b' hj
        simp only [NatMap.get?_insert]
        have hjlt := hl1.done hj
        have hclt := hl1.cur
        have hjne : j ≠ st1.cur := fun e => by subst e; rw [ho] at hj; cases hj
        rw [ite_eq_right hjne, ite_eq_right (by omega)]
        exact hj
      · intro _
        right
        refine ⟨bC1, ?_, rfl, ?_⟩
        · simp only [NatMap.get?_insert, ↓reduceIte]
        · exact ⟨[Lir.Stmt.assign x (.load .w64 .zero (ctxAt bumpOff)),
                  Lir.Stmt.assign st1.fresh (.addr (Lower.mem x (cellBytes 1))),
                  Lir.Stmt.assign (st1.fresh + 1) (.load .w64 .zero (ctxAt limitOff))], by simp [bC1]⟩
    have hC1 : Ext C st1 := hg1.ext hC
    obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign st.fresh (.arg (.v x))] (st.fresh + 1) hC1 ho
    have hxCopy : Lir.execList ρl mem ctx [.assign st.fresh (.arg (.v x))] = some (ρl.insert st.fresh w, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, hr]
    have hstar0 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
      (pre := st.acc.reverse) (post := post) hF hB
      (by simpa [List.reverse_cons, List.append_assoc] using hbody)
      (by simp [Lir.Stmt.isCall]) hxCopy
    simp only [List.length_reverse] at hstar0
    have hstar0' : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st1.cur) st1.acc.length (ρl.insert st.fresh w) rest) := by
      simpa [st1, Nat.add_assoc] using hstar0
    have hxNeFresh : st.fresh ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hx hsup)
    rcases runCore st1 (ρl.insert st.fresh w) (.v st.fresh) (st.fresh + 1)
        (by omega) (by simp [st1]) ⟨hl.cur, hl.done⟩ ho
        (fun y hy => by cases hy; exact ⟨Nat.lt_succ_self _, hxNeFresh⟩) (by simp [Lir.Arg.eval])
        (fun z hz => Lir.env_insert_ne _ _ (by omega)) hcore with
      ⟨c, ρl', mem', b', hstar, hext, hb', hble', hbx, hrx', hfr⟩ | hfail
    · exact Or.inl ⟨0 + c, ρl', mem', b', hstar0'.trans hstar, hext, hb', hble', hbx, hrx', hfr⟩
    · exact Or.inr (hfail.prepend hstar0')
  · have hbeq : (r == .v x) = false := beq_false_of_ne hrx
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, pure, StateT.pure,
      StateT.run, Except.bind, Except.pure] at hrun
    exact runCore st ρl r sup (Nat.le_refl _) hsup hl ho
      (fun y hy => ⟨hrReads y hy, fun e => hrx (by rw [hy, e])⟩) hr (fun _ _ => rfl) hrun

/-- **Full LIR simulation of `finishRaw64Big x rx r`** across ALL 4 target representations
(`.word`, `.obj`, `.tobj`, `.erased`) for any raw 64-bit word `w`. -/
theorem finishRaw64Big_full_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {T : Tables} {Pw : List Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {rx : Fir.Rep} {r : Lir.Arg}
    (hrun : (finishRaw64Big x rx r).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    (hsup : sup ≤ st.fresh) (hx : x < sup) (hrReads : ArgReads sup r)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {b lim w : Word} (hb : BumpAt ctx mem b lim) (hr : r.eval ρl = some w) :
    (∃ c ρl' mem' b' w',
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        RepValBig T Pw ctx b' lim mem' rx (.lit (.nat w.toNat)) w' ∧
        ρl'[x]? = some w' ∧
        ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  cases rx with
  | word =>
    simp only [finishRaw64Big, assign, emit, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, MonadState.modifyGet, StateT.run, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
    subst hrun
    obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign x (.arg r)] st.fresh hC ho
    have hexec : Lir.execList ρl mem ctx [.assign x (.arg r)] = some (ρl.insert x w, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, hr]
    have hstar := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
      (pre := st.acc.reverse) (post := post) hF hB
      (by simpa [List.reverse_cons, List.append_assoc] using hbody)
      (by simp [Lir.Stmt.isCall]) hexec
    simp only [List.length_reverse] at hstar
    left
    exact ⟨_, ρl.insert x w, mem, b, w, by simpa [Nat.add_assoc] using hstar,
      .refl ctx mem, hb, Nat.le_refl _, ⟨w.toBitVec.isLt, UInt64.ofNat_toNat.symm⟩,
      by simp, fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩
  | obj =>
    rcases box64_full_sim hF hH hrun hC hl ho hsup hx hrReads ρl mem rest hb hr with
      ⟨c, ρl', mem', b', hstar, hext, hb', hble', hbx, hrx', hfr⟩ | hfail
    · exact Or.inl ⟨c, ρl', mem', b', b, hstar, hext, hb', hble', Or.inr hbx, hrx', hfr⟩
    · exact Or.inr hfail
  | tobj =>
    rcases promoteRaw64ToNatVal_full_sim hF hH hrun hC hl hsup hrReads ρl mem rest hb hr with
      ⟨c, ρl', mem', b', w', hstar, hext, hb', hble', hnv, hrx', hfr⟩ | hfail
    · exact Or.inl ⟨c, ρl', mem', b', w', hstar, hext, hb', hble', hnv, hrx', hfr⟩
    · exact Or.inr hfail
  | erased =>
    simp only [finishRaw64Big, assign, emit, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, MonadState.modifyGet, StateT.run, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
    subst hrun
    obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign x (.arg r)] st.fresh hC ho
    have hexec : Lir.execList ρl mem ctx [.assign x (.arg r)] = some (ρl.insert x w, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, hr]
    have hstar := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
      (pre := st.acc.reverse) (post := post) hF hB
      (by simpa [List.reverse_cons, List.append_assoc] using hbody)
      (by simp [Lir.Stmt.isCall]) hexec
    simp only [List.length_reverse] at hstar
    left
    exact ⟨_, ρl.insert x w, mem, b, w, by simpa [Nat.add_assoc] using hstar,
      .refl ctx mem, hb, Nat.le_refl _, trivial, by simp,
      fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩

private theorem bigNatCell_limb0_load64 {mem : Memory} {addr : Word} {limbs : List Word}
    (hc : BigNatCell mem addr limbs) :
    Lir.loadWord mem .w64 .zero (addr + 24) =
      some (UInt64.ofNat (IxCC.BigNat.toNat limbs.toArray % 2 ^ 64)) := by
  cases limbs with
  | nil =>
    have hge := hc.ge_limit
    have h0 : IxCC.BigNat.toNat ([] : List Word).toArray = 0 := by
      rw [← limbsToNatList_eq_toNat []]; rfl
    rw [h0] at hge; unfold Rt.natLimit at hge; omega
  | cons l0 ls =>
    have hl0 : l0 = UInt64.ofNat (IxCC.BigNat.toNat (l0 :: ls).toArray % 2 ^ 64) := by
      rw [← limbsToNatList_eq_toNat (l0 :: ls)]
      simp only [Rt.limbsToNatList]
      have hlt : l0.toNat < 2 ^ 64 := l0.toBitVec.isLt
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact UInt64.ofNat_toNat.symm
    have hpay : ArrayPayload mem addr (.limbs (l0 :: ls)) := by
      cases hc.storage with
      | live _ _ _ hl => exact hl.payload
      | static _ hs => exact hs.payload
    have hw0 : WordAt mem (addr + UInt64.ofNat (arrayPayloadOffset + 8 * 0)) l0 := hpay 0 (by simp)
    have hoff : addr + UInt64.ofNat (arrayPayloadOffset + 8 * 0) = addr + 24 := rfl
    rw [hoff, hl0] at hw0
    exact wordAt_load64 hw0

private theorem bigNatCell_tag_load16 {mem : Memory} {addr : Word} {limbs : List Word}
    (hc : BigNatCell mem addr limbs) :
    Lir.loadWord mem .w16 .zero (addr + 2) = some (UInt64.ofNat X86.ELFRodata.tagLimbArray) := by
  have headerTag : ∀ (cls rc : Nat), cls < 256 → rc < 2 ^ 32 →
      UInt64.ofNat ((Rt.header 0 cls X86.ELFRodata.tagLimbArray rc).toNat / 2 ^ 16 % 2 ^ 16) =
        UInt64.ofNat X86.ELFRodata.tagLimbArray := by
    intro cls rc hcls hrc
    congr 1
    rw [Rt.Rc.header_toNat (by decide) hcls (by decide : X86.ELFRodata.tagLimbArray < 65536) hrc]
    have htag : X86.ELFRodata.tagLimbArray = 0x7F03 := rfl
    omega
  cases hc.storage with
  | live refs cls cap hl =>
    have hcb := hl.classBytes_ge_24
    have hfit : addr.toNat + 8 ≤ 2 ^ 64 := by have := hl.fit; omega
    have hrd := hl.header_word.read16_tag hfit
    have hcls : cls < 256 := by have := hl.cls_hi; unfold Rt.Rc.maxClass at this; omega
    have hrc : refs - 1 < 2 ^ 32 := by have := hl.refs_le; unfold Rt.Rc.maxCount at this; omega
    simp only [Lir.loadWord, hrd, Option.some.injEq]
    simpa [arrayHeader, ArrayVal.kind, ArrayKind.scan, ArrayKind.tag, Rt.Rc.dynamicHeader] using
      headerTag cls (refs - 1) hcls hrc
  | static cap hs =>
    have hfit : addr.toNat + 8 ≤ 2 ^ 64 := by
      have := hs.fit; simp only [arrayPayloadOffset] at this; omega
    have hrd := hs.header_word.read16_tag hfit
    have hrc : Rt.immortalRc < 2 ^ 32 := by decide
    simp only [Lir.loadWord, hrd, Option.some.injEq]
    simpa [staticArrayHeader, ArrayVal.kind, ArrayKind.scan, ArrayKind.tag] using
      headerTag 0 Rt.immortalRc (by decide) hrc

private theorem natWord_shr1_mod64 {n : Nat} {w : Word} (hw : Rt.natWord n = some w) :
    w >>> (1 : Word) = UInt64.ofNat (n % 2 ^ 64) := by
  have hlt := natWord_lt hw
  have hto := Rt.natWord_toNat hw
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, show (1 : Word).toNat % 64 = 1 from rfl, hto,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

private theorem eval_mem2 (ρ : Lir.Env) (ctx : Word) (y : VReg) (wy : Word) (hy : ρ[y]? = some wy) :
    Lir.Addr.eval ρ ctx (Lower.mem y tagOffset) = some (wy + 2) := by
  simpa [tagOffset] using eval_mem (ctx := ctx) hy 2

private theorem eval_mem8 (ρ : Lir.Env) (ctx : Word) (y : VReg) (wy : Word) (hy : ρ[y]? = some wy) :
    Lir.Addr.eval ρ ctx (Lower.mem y (fieldOffset 0)) = some (wy + 8) := by
  simpa [fieldOffset] using eval_mem (ctx := ctx) hy 8

private theorem eval_mem24 (ρ : Lir.Env) (ctx : Word) (y : VReg) (wy : Word) (hy : ρ[y]? = some wy) :
    Lir.Addr.eval ρ ctx (Lower.mem y 24) = some (wy + 24) := by
  simpa using eval_mem (ctx := ctx) hy 24

private theorem lir_shr1 (w : Word) : Lir.BinOp.shr.eval .w64 w 1 = some (w >>> 1) := by
  simp only [Lir.BinOp.eval, truncate_w64]; rfl

/-- **Full LIR simulation of `natValLow64 x (.v y)`** for any `NatVal mem n w`. -/
theorem natValLow64_full_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x y : VReg}
    (hrun : (natValLow64 x (.v y)).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {n : Nat} {w : Word} (hy : ρl[y]? = some w) (hnv : NatVal mem n w) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (UInt64.ofNat (n % 2 ^ 64)) ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  have hcur := hl.cur
  simp only [natValLow64, newLabel, close, freshReg, put, openAt, loc,
    StateT.run, bind, StateT.bind, pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind,
    Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  let n0 := st.next
  let rSmall := st.fresh
  let rBig := st.fresh + 1
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) }
  let bSmall : PBlock :=
    { body := [.assign rSmall (.bin .shr .w64 (.v y) (.imm 1))],
      term := .jump ⟨.loc (n0 + 2), [.v rSmall]⟩ }
  let bBig : PBlock :=
    { body := [.assign rBig (.load .w64 .zero (Lower.mem y 24))],
      term := .jump ⟨.loc (n0 + 2), [.v rBig]⟩, cold := true }
  let stFin : St :=
    { done := ((st.done.insert st.cur bCur).insert n0 bSmall).insert (n0 + 1) bBig,
      cur := n0 + 2, params := [x], acc := [], next := n0 + 3, fresh := st.fresh + 2 }
  have hC' : Ext C stFin := hC
  obtain ⟨lb, hresCur, hlb⟩ := hH (hC'.done (j := st.cur) (b := bCur) (by
    simp only [stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp))
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  have hopen : Open stFin := by
    simp only [Open, stFin, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (n0 + 2) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC'.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := hjp.trans hjp0
  have hlpos : st.acc.length = lb.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  cases hnv with
  | small hw =>
    obtain ⟨sb, hresS, hsb⟩ := hH (hC'.done (j := n0) (b := bSmall) (by
      simp only [stFin, NatMap.get?_insert]; rw [ite_eq_right (by omega)]; simp))
    obtain ⟨hsp, hsbody, hsterm⟩ := resolveBlock_ok hresS
    simp only [bSmall, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hsterm
    have htz : Lir.Cond.holds .tz .w64 w 1 = false := (NatVal.tz_one_false_iff (mem := mem) (.small hw)).mpr hw
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + n0, []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hsb (by simp [hsp, bSmall, Lir.bindParams])
    have hxs : Lir.execList ρl mem ctx [.assign rSmall (.bin .shr .w64 (.v y) (.imm 1))] =
        some (ρl.insert rSmall (w >>> 1), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hy, lir_shr1]
    have hss := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hsb (by simpa [bSmall] using hsbody) (by simp [Lir.Stmt.isCall]) hxs
    simp only [List.length_nil, Nat.zero_add] at hss
    have hspos : 1 = sb.body.size := by rw [← Array.length_toList, hsbody]; simp [bSmall]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rSmall (w >>> 1)) (e := ⟨off + (n0 + 2), [.v rSmall]⟩)
      (vals := [w >>> 1]) (ρ' := (ρl.insert rSmall (w >>> 1)).insert x (w >>> 1))
      hF hsb hspos hsterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, (ρl.insert rSmall (w >>> 1)).insert x (w >>> 1),
      (Lir.star_of_step hbr).trans (hss.trans (Lir.star_of_step hjmp)),
      by simp [natWord_shr1_mod64 hw], ?_⟩
    intro z hz hzx
    rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]
  | @big _ limbs hc =>
    obtain ⟨bb, hresB, hbb⟩ := hH (hC'.done (j := n0 + 1) (b := bBig) (by
      simp only [stFin, NatMap.get?_insert, ↓reduceIte]))
    obtain ⟨hbp, hbbody, hbterm⟩ := resolveBlock_ok hresB
    simp only [bBig, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hbterm
    have htz : Lir.Cond.holds .tz .w64 w 1 = true := by
      simp [Lir.Cond.holds, hc.even_word]
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hbb (by simp [hbp, bBig, Lir.bindParams])
    let low := UInt64.ofNat (IxCC.BigNat.toNat limbs.toArray % 2 ^ 64)
    have hxb : Lir.execList ρl mem ctx [.assign rBig (.load .w64 .zero (Lower.mem y 24))] =
        some (ρl.insert rBig low, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, eval_mem24 ρl ctx y w hy,
        bigNatCell_limb0_load64 hc, low]
    have hsb' := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hbb (by simpa [bBig] using hbbody) (by simp [Lir.Stmt.isCall]) hxb
    simp only [List.length_nil, Nat.zero_add] at hsb'
    have hbpos : 1 = bb.body.size := by rw [← Array.length_toList, hbbody]; simp [bBig]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rBig low) (e := ⟨off + (n0 + 2), [.v rBig]⟩)
      (vals := [low]) (ρ' := (ρl.insert rBig low).insert x low)
      hF hbb hbpos hbterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, (ρl.insert rBig low).insert x low,
      (Lir.star_of_step hbr).trans (hsb'.trans (Lir.star_of_step hjmp)),
      by simp [low], ?_⟩
    intro z hz hzx
    rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]

/-- **Full LIR simulation of `unbox64OrBigNat x (.v y)`** for BOTH `SafeNatVal` (small OR big)
AND `SafeBoxedAt` (1-scalar-word boxed `UInt64`, tag `0 ≠ 0x7F03`)! Zero memory writes,
zero failure, exact `UInt64.ofNat (n % 2^64)`. -/
theorem unbox64OrBigNat_full_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x y : VReg}
    (hrun : (unbox64OrBigNat x (.v y)).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) (hySup : y < sup)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {b lim : Word} {n : Nat} {w : Word}
    (hy : ρl[y]? = some w)
    (hval : SafeNatVal ctx b lim mem n w ∨ SafeBoxedAt ctx b lim mem w n) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (UInt64.ofNat (n % 2 ^ 64)) ∧
      ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]? := by
  have hcur := hl.cur
  simp only [unbox64OrBigNat, newLabel, close, freshReg, put, openAt, loc,
    StateT.run, bind, StateT.bind, pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind,
    Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  let n0 := st.next
  let rImm := st.fresh
  let rTag := st.fresh + 1
  let rBox := st.fresh + 2
  let rLimb := st.fresh + 3
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) }
  let bImm : PBlock :=
    { body := [.assign rImm (.bin .shr .w64 (.v y) (.imm 1))],
      term := .jump ⟨.loc (n0 + 4), [.v rImm]⟩ }
  let bPtr : PBlock :=
    { body := [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))],
      term := .br .eq (.v rTag) (.imm (UInt64.ofNat X86.ELFRodata.tagLimbArray))
        (loc (n0 + 3)) (loc (n0 + 2)) }
  let bBox : PBlock :=
    { body := [.assign rBox (.load .w64 .zero (Lower.mem y (fieldOffset 0)))],
      term := .jump ⟨.loc (n0 + 4), [.v rBox]⟩ }
  let bLimb : PBlock :=
    { body := [.assign rLimb (.load .w64 .zero (Lower.mem y 24))],
      term := .jump ⟨.loc (n0 + 4), [.v rLimb]⟩, cold := true }
  have hcur' : st'.cur = n0 + 4 := by rw [← hrun]
  have hacc' : st'.acc = [] := by rw [← hrun]
  have hLookupCur : st'.done.get? st.cur = some bCur := by
    simp only [← hrun, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [bCur, n0, loc]
  have hLookupImm : st'.done.get? n0 = some bImm := by
    simp only [← hrun, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [bImm, n0, rImm]
  have hLookupPtr : st'.done.get? (n0 + 1) = some bPtr := by
    simp only [← hrun, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [bPtr, n0, rTag, loc]
  have hLookupBox : st'.done.get? (n0 + 2) = some bBox := by
    simp only [← hrun, NatMap.get?_insert]
    rw [ite_eq_right (by omega)]
    simp [bBox, n0, rBox]
  have hLookupLimb : st'.done.get? (n0 + 3) = some bLimb := by
    simp only [← hrun, NatMap.get?_insert]
    simp [bLimb, n0, rLimb]
  obtain ⟨lb, hresCur, hlb⟩ := hH (hC.done hLookupCur)
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  have hopen : Open st' := by
    simp only [Open, ← hrun, NatMap.get?_insert]
    repeat (rw [ite_eq_right (by omega)])
    cases hq : st.done.get? (n0 + 4) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := by rw [hjp, hjp0, ← hrun]
  rw [hcur'] at hjb
  rw [hcur', hacc']
  have hlpos : st.acc.length = lb.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  rcases hval with hnv | hbx
  · cases hnv with
    | small hw =>
      obtain ⟨ib, hresI, hib⟩ := hH (hC.done hLookupImm)
      obtain ⟨hip, hibody, hiterm⟩ := resolveBlock_ok hresI
      simp only [bImm, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hiterm
      have htz : Lir.Cond.holds .tz .w64 w 1 = false := (NatVal.tz_one_false_iff (mem := mem) (.small hw)).mpr hw
      have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
        (e := ⟨off + n0, []⟩) (vals := []) (va := w) (vb := 1)
        hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
        (by simp [htz]) rfl hib (by simp [hip, bImm, Lir.bindParams])
      have hxi : Lir.execList ρl mem ctx [.assign rImm (.bin .shr .w64 (.v y) (.imm 1))] =
          some (ρl.insert rImm (w >>> 1), mem) := by
        simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hy, lir_shr1]
      have hsi := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hib (by simpa [bImm] using hibody) (by simp [Lir.Stmt.isCall]) hxi
      simp only [List.length_nil, Nat.zero_add] at hsi
      have hipos : 1 = ib.body.size := by rw [← Array.length_toList, hibody]; simp [bImm]
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
        (ρ := ρl.insert rImm (w >>> 1)) (e := ⟨off + (n0 + 4), [.v rImm]⟩)
        (vals := [w >>> 1]) (ρ' := (ρl.insert rImm (w >>> 1)).insert x (w >>> 1))
        hF hib hipos hiterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
        (by simp [hjparams, Lir.bindParams])
      refine ⟨_, (ρl.insert rImm (w >>> 1)).insert x (w >>> 1),
        (Lir.star_of_step hbr).trans (hsi.trans (Lir.star_of_step hjmp)),
        by simp [natWord_shr1_mod64 hw], ?_⟩
      intro z hz hzx
      rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega)]
    | @big _ limbs hsc =>
      have hc := hsc.toCell
      obtain ⟨pb, hresP, hpb⟩ := hH (hC.done hLookupPtr)
      obtain ⟨hpp, hpbody, hpterm⟩ := resolveBlock_ok hresP
      simp only [bPtr, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hpterm
      obtain ⟨mb, hresM, hmb⟩ := hH (hC.done hLookupLimb)
      obtain ⟨hmp, hmbody, hmterm⟩ := resolveBlock_ok hresM
      simp only [bLimb, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hmterm
      have htz : Lir.Cond.holds .tz .w64 w 1 = true := by simp [Lir.Cond.holds, hc.even_word]
      have hbr1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
        (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 1)
        hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
        (by simp [htz]) rfl hpb (by simp [hpp, bPtr, Lir.bindParams])
      let tagW := UInt64.ofNat X86.ELFRodata.tagLimbArray
      have hxp : Lir.execList ρl mem ctx [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))] =
          some (ρl.insert rTag tagW, mem) := by
        simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, eval_mem2 ρl ctx y w hy,
          bigNatCell_tag_load16 hc, tagW]
      have hsp := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hpb (by simpa [bPtr] using hpbody) (by simp [Lir.Stmt.isCall]) hxp
      simp only [List.length_nil, Nat.zero_add] at hsp
      have hppos : 1 = pb.body.size := by rw [← Array.length_toList, hpbody]; simp [bPtr]
      have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
        (ρ := ρl.insert rTag tagW) (ρ' := ρl.insert rTag tagW)
        (e := ⟨off + (n0 + 3), []⟩) (vals := []) (va := tagW) (vb := tagW)
        hF hpb hppos hpterm.symm (by simp [Lir.Arg.eval]) rfl
        (by simp [Lir.Cond.holds]) rfl hmb (by simp [hmp, bLimb, Lir.bindParams])
      let low := UInt64.ofNat (IxCC.BigNat.toNat limbs.toArray % 2 ^ 64)
      have hyLtF : y < st.fresh := Nat.lt_of_lt_of_le hySup hsup
      have hy' : (ρl.insert rTag tagW)[y]? = some w := by
        rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hyLtF))]; exact hy
      have hxm : Lir.execList (ρl.insert rTag tagW) mem ctx
          [.assign rLimb (.load .w64 .zero (Lower.mem y 24))] =
          some ((ρl.insert rTag tagW).insert rLimb low, mem) := by
        simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, eval_mem24 _ ctx y w hy',
          bigNatCell_limb0_load64 hc, low]
      have hsm := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hmb (by simpa [bLimb] using hmbody) (by simp [Lir.Stmt.isCall]) hxm
      simp only [List.length_nil, Nat.zero_add] at hsm
      have hmpos : 1 = mb.body.size := by rw [← Array.length_toList, hmbody]; simp [bLimb]
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
        (ρ := (ρl.insert rTag tagW).insert rLimb low) (e := ⟨off + (n0 + 4), [.v rLimb]⟩)
        (vals := [low]) (ρ' := ((ρl.insert rTag tagW).insert rLimb low).insert x low)
        hF hmb hmpos hmterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
        (by simp [hjparams, Lir.bindParams])
      refine ⟨_, ((ρl.insert rTag tagW).insert rLimb low).insert x low,
        (Lir.star_of_step hbr1).trans (hsp.trans ((Lir.star_of_step hbr2).trans (hsm.trans (Lir.star_of_step hjmp)))),
        by simp [low], ?_⟩
      intro z hz hzx
      rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega)]
  · -- `SafeBoxedAt`: even ptr, tag = 0 ≠ tagLimbArray, loads raw `[y + 8] = UInt64.ofNat n`
    obtain ⟨pb, hresP, hpb⟩ := hH (hC.done hLookupPtr)
    obtain ⟨hpp, hpbody, hpterm⟩ := resolveBlock_ok hresP
    simp only [bPtr, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hpterm
    obtain ⟨bb, hresB, hbb⟩ := hH (hC.done hLookupBox)
    obtain ⟨hbp, hbbody, hbterm⟩ := resolveBlock_ok hresB
    simp only [bBox, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hbterm
    have htz : Lir.Cond.holds .tz .w64 w 1 = true := by simp [Lir.Cond.holds, hbx.boxed.1]
    have hbr1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hpb (by simp [hpp, bPtr, Lir.bindParams])
    have hxp : Lir.execList ρl mem ctx [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))] =
        some (ρl.insert rTag 0, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, eval_mem2 ρl ctx y w hy, hbx.tag_load16]
    have hsp := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hpb (by simpa [bPtr] using hpbody) (by simp [Lir.Stmt.isCall]) hxp
    simp only [List.length_nil, Nat.zero_add] at hsp
    have hppos : 1 = pb.body.size := by rw [← Array.length_toList, hpbody]; simp [bPtr]
    have hneTag : Lir.Cond.holds .eq .w64 0 (UInt64.ofNat X86.ELFRodata.tagLimbArray) = false := by
      decide
    have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rTag 0) (ρ' := ρl.insert rTag 0)
      (e := ⟨off + (n0 + 2), []⟩) (vals := []) (va := 0) (vb := UInt64.ofNat X86.ELFRodata.tagLimbArray)
      hF hpb hppos hpterm.symm (by simp [Lir.Arg.eval]) rfl
      (by simp [hneTag]) rfl hbb (by simp [hbp, bBox, Lir.bindParams])
    have hyLtF : y < st.fresh := Nat.lt_of_lt_of_le hySup hsup
    have hy' : (ρl.insert rTag 0)[y]? = some w := by
      rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hyLtF))]; exact hy
    have hxb : Lir.execList (ρl.insert rTag 0) mem ctx
        [.assign rBox (.load .w64 .zero (Lower.mem y (fieldOffset 0)))] =
        some ((ρl.insert rTag 0).insert rBox (UInt64.ofNat n), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, eval_mem8 _ ctx y w hy', hbx.val_load64]
    have hsb := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hbb (by simpa [bBox] using hbbody) (by simp [Lir.Stmt.isCall]) hxb
    simp only [List.length_nil, Nat.zero_add] at hsb
    have hbpos : 1 = bb.body.size := by rw [← Array.length_toList, hbbody]; simp [bBox]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := (ρl.insert rTag 0).insert rBox (UInt64.ofNat n)) (e := ⟨off + (n0 + 4), [.v rBox]⟩)
      (vals := [UInt64.ofNat n]) (ρ' := ((ρl.insert rTag 0).insert rBox (UInt64.ofNat n)).insert x (UInt64.ofNat n))
      hF hbb hbpos hbterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
      (by simp [hjparams, Lir.bindParams])
    refine ⟨_, ((ρl.insert rTag 0).insert rBox (UInt64.ofNat n)).insert x (UInt64.ofNat n),
      (Lir.star_of_step hbr1).trans (hsp.trans ((Lir.star_of_step hbr2).trans (hsb.trans (Lir.star_of_step hjmp)))),
      by simp [Nat.mod_eq_of_lt hbx.boxed.2.2.2], ?_⟩
    intro z hz hzx
    rw [Lir.env_insert_ne _ _ (Ne.symm hzx), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega)]

/-- Exact final state of `promoteRaw64ToNatVal x r` from `st`. -/
def promoteRaw64St (x : VReg) (r : Lir.Arg) (st : St) : St :=
  let n0 := st.next
  let rSmall := st.fresh
  let ptr := st.fresh + 1
  let eReg := st.fresh + 2
  let limReg := st.fresh + 3
  let hdrReg := st.fresh + 4
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .ugt r (.imm 0x7fffffffffffffff) (loc (n0 + 1)) (loc n0) }
  let bSmall : PBlock :=
    { params := [], body := [.assign rSmall (retag r)],
      term := .jump ⟨.loc (n0 + 2), [.v rSmall]⟩ }
  let bBig0 : PBlock :=
    { params := [],
      body := [.assign limReg (.load .w64 .zero (ctxAt limitOff)),
               .assign eReg (.addr (Lower.mem ptr 32)),
               .assign ptr (.load .w64 .zero (ctxAt bumpOff))].reverse,
      term := .br .ugt (.v eReg) (.v limReg) (loc (n0 + 3)) (loc (n0 + 4)) }
  let bFail : PBlock := { term := .fail .heap, cold := true }
  let bBig1 : PBlock :=
    { params := [],
      body := [.store .w64 (Lower.mem ptr 24) r,
               .store .w64 (Lower.mem ptr 16) (.imm 1),
               .store .w64 (Lower.mem ptr 8) (.imm 1),
               .store .w64 (Lower.mem ptr 0) (.v hdrReg),
               .assign hdrReg (.arg (.imm (staticHeader 0 tagLimbArray))),
               .store .w64 (ctxAt bumpOff) (.v eReg)].reverse,
      term := .jump ⟨.loc (n0 + 2), [.v ptr]⟩ }
  { done := ((((st.done.insert st.cur bCur).insert n0 bSmall).insert (n0 + 3) bFail).insert (n0 + 1) bBig0).insert (n0 + 4) bBig1,
    cur := n0 + 2, params := [x], acc := [], next := n0 + 5, fresh := st.fresh + 5 }

theorem promoteRaw64ToNatVal_run_raw (x : VReg) (r : Lir.Arg) (st : St) :
    promoteRaw64ToNatVal x r st = .ok ((), promoteRaw64St x r st) := by
  simp only [promoteRaw64ToNatVal, promoteRaw64St, newLabel, close, openAt, temp, freshReg,
    assign, emit, check, coldBlock, put, loc, bind, StateT.bind, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet,
    Except.bind, Except.pure]
  rfl

theorem promoteRaw64ToNatVal_run (x : VReg) (r : Lir.Arg) (st : St) :
    (promoteRaw64ToNatVal x r).run st = .ok ((), promoteRaw64St x r st) :=
  promoteRaw64ToNatVal_run_raw x r st

/-- **Full LIR simulation of `objToNatVal x (.v y)`** for BOTH `SafeNatVal` (small OR big)
AND `SafeBoxedAt` (1-scalar-word boxed `UInt64`, promoting `≥ 2^63` via `promoteRaw64ToNatVal`),
returning `SafeNatVal` under `BigHeapExt` or failing strictly with `.heap` (`FailsNoOvf`). -/
theorem objToNatVal_full_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x y : VReg}
    (hrun : (objToNatVal x (.v y)).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) (hySup : y < sup)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame)
    {b lim : Word} {n : Nat} {w : Word}
    (hb : BumpAt ctx mem b lim) (hy : ρl[y]? = some w)
    (hval : SafeNatVal ctx b lim mem n w ∨ SafeBoxedAt ctx b lim mem w n) :
    (∃ c ρl' mem' b' w',
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        SafeNatVal ctx b' lim mem' n w' ∧
        ρl'[x]? = some w' ∧
        ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have hcur := hl.cur
  let n0 := st.next
  let rTag := st.fresh
  let rRaw := st.fresh + 1
  let rNv := st.fresh + 2
  let bCur : PBlock :=
    { params := st.params, body := st.acc.reverse,
      term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) }
  let bImm : PBlock := { term := .jump ⟨.loc (n0 + 4), [.v y]⟩ }
  let bPtr : PBlock :=
    { body := [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))],
      term := .br .eq (.v rTag) (.imm (UInt64.ofNat X86.ELFRodata.tagLimbArray))
        (loc (n0 + 2)) (loc (n0 + 3)) }
  let bLimb : PBlock := { term := .jump ⟨.loc (n0 + 4), [.v y]⟩, cold := true }
  let stPre : St :=
    { done := (((st.done.insert st.cur bCur).insert n0 bImm).insert (n0 + 1) bPtr).insert (n0 + 2) bLimb,
      cur := n0 + 3, params := [],
      acc := [.assign rRaw (.load .w64 .zero (Lower.mem y (fieldOffset 0)))],
      next := n0 + 5, fresh := st.fresh + 3 }
  let stMid : St := promoteRaw64St rNv (.v rRaw) stPre
  let mkFinal (s : St) : St :=
    { done := s.done.insert s.cur
        { params := s.params, body := s.acc.reverse,
          term := .jump ⟨.loc (n0 + 4), [.v rNv]⟩ },
      cur := n0 + 4, params := [x], acc := [],
      next := s.next, fresh := s.fresh }
  have hprom : (promoteRaw64ToNatVal rNv (.v rRaw)).run stPre = .ok ((), stMid) :=
    promoteRaw64ToNatVal_run rNv (.v rRaw) stPre
  have hst' : st' = mkFinal stMid := by
    simp only [objToNatVal, newLabel, close, openAt, freshReg, assign, emit, put, loc,
      StateT.run, bind, StateT.bind, pure, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind,
      Except.pure] at hrun
    rw [promoteRaw64ToNatVal_run_raw] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
    exact hrun.symm
  have hmidCur : stMid.cur = n0 + 7 := rfl
  have hmidAcc : stMid.acc = [] := rfl
  have hmidParams : stMid.params = [rNv] := rfl
  have hmidNext : stMid.next = n0 + 10 := rfl
  have hmidDone : ∀ l, l < n0 + 5 → l ≠ n0 + 3 → stMid.done.get? l = stPre.done.get? l := by
    intro l hl1 hl2
    simp only [stMid, promoteRaw64St, stPre, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  have hMidInSt' : Ext C stMid := by
    refine ⟨fun {j bj} hj => hC.done ?_, fun _ => ?_⟩
    · rw [hst']; simp only [mkFinal, NatMap.get?_insert]
      have hne : j ≠ stMid.cur := by
        intro heq; subst heq
        simp only [stMid, promoteRaw64St, stPre, NatMap.get?_insert] at hj
        repeat (rw [ite_eq_right (by omega)] at hj)
        have := hl.done hj; omega
      rw [ite_eq_right hne]; exact hj
    · refine ⟨{ params := stMid.params, body := stMid.acc.reverse,
                term := .jump ⟨.loc (n0 + 4), [.v rNv]⟩ }, hC.done ?_, rfl, ⟨[], by simp⟩⟩
      rw [hst']; simp [mkFinal, NatMap.get?_insert]
  have hLookupCur : st'.done.get? st.cur = some bCur := by
    rw [hst']; simp only [mkFinal, NatMap.get?_insert, hmidCur]
    rw [ite_eq_right (by omega), hmidDone st.cur (by omega) (by omega)]
    simp only [stPre, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have hLookupImm : st'.done.get? n0 = some bImm := by
    rw [hst']; simp only [mkFinal, NatMap.get?_insert, hmidCur]
    rw [ite_eq_right (by omega), hmidDone n0 (by omega) (by omega)]
    simp only [stPre, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have hLookupPtr : st'.done.get? (n0 + 1) = some bPtr := by
    rw [hst']; simp only [mkFinal, NatMap.get?_insert, hmidCur]
    rw [ite_eq_right (by omega), hmidDone (n0 + 1) (by omega) (by omega)]
    simp only [stPre, NatMap.get?_insert]
    rw [ite_eq_right (by omega)]; simp
  have hLookupLimb : st'.done.get? (n0 + 2) = some bLimb := by
    rw [hst']; simp only [mkFinal, NatMap.get?_insert, hmidCur]
    rw [ite_eq_right (by omega), hmidDone (n0 + 2) (by omega) (by omega)]
    simp only [stPre, NatMap.get?_insert, ↓reduceIte]
  obtain ⟨lb, hresCur, hlb⟩ := hH (hC.done hLookupCur)
  obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
  simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm
  have hopen : Open st' := by
    rw [hst']; simp only [Open, mkFinal, NatMap.get?_insert, hmidCur]
    rw [ite_eq_right (by omega), hmidDone (n0 + 4) (by omega) (by omega)]
    simp only [stPre, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (n0 + 4) with
    | none => rfl
    | some _ => have := hl.done hq; omega
  obtain ⟨jb0, hjb0, hjp0, -⟩ := hC.cur hopen
  obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
  obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
  have hjparams : jb.params = [x] := by rw [hjp, hjp0, hst']
  rw [hst'] at hjb
  dsimp only [mkFinal] at hjb
  have hst'Cur : st'.cur = n0 + 4 := by rw [hst']
  have hst'Acc : st'.acc = [] := by rw [hst']
  have hyLtF : (y : Nat) < (st.fresh : Nat) := Nat.lt_of_lt_of_le hySup hsup
  rw [hst'Cur, hst'Acc]
  have hlpos : st.acc.length = lb.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
  rcases hval with hnv | hbx
  · cases hnv with
    | small hw =>
      obtain ⟨ib, hresI, hib⟩ := hH (hC.done hLookupImm)
      obtain ⟨hip, hibody, hiterm⟩ := resolveBlock_ok hresI
      simp only [bImm, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hiterm
      have htz : Lir.Cond.holds .tz .w64 w 1 = false := (NatVal.tz_one_false_iff (mem := mem) (.small hw)).mpr hw
      have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
        (e := ⟨off + n0, []⟩) (vals := []) (va := w) (vb := 1)
        hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
        (by simp [htz]) rfl hib (by simp [hip, bImm, Lir.bindParams])
      have hipos : 0 = ib.body.size := by rw [← Array.length_toList, hibody]; rfl
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
        (ρ := ρl) (e := ⟨off + (n0 + 4), [.v y]⟩) (vals := [w]) (ρ' := ρl.insert x w)
        hF hib hipos hiterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval, hy]) hjb
        (by simp [hjparams, Lir.bindParams])
      left
      exact ⟨_, ρl.insert x w, mem, b, w, (Lir.star_of_step hbr).trans (Lir.star_of_step hjmp),
        .refl ctx mem, hb, Nat.le_refl _, .small hw, by simp,
        fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)⟩
    | @big _ limbs hsc =>
      have hc := hsc.toCell
      obtain ⟨pb, hresP, hpb⟩ := hH (hC.done hLookupPtr)
      obtain ⟨hpp, hpbody, hpterm⟩ := resolveBlock_ok hresP
      simp only [bPtr, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hpterm
      obtain ⟨mb, hresM, hmb⟩ := hH (hC.done hLookupLimb)
      obtain ⟨hmp, hmbody, hmterm⟩ := resolveBlock_ok hresM
      simp only [bLimb, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hmterm
      have htz : Lir.Cond.holds .tz .w64 w 1 = true := by simp [Lir.Cond.holds, hc.even_word]
      have hbr1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
        (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 1)
        hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
        (by simp [htz]) rfl hpb (by simp [hpp, bPtr, Lir.bindParams])
      let tagW := UInt64.ofNat X86.ELFRodata.tagLimbArray
      have hxp : Lir.execList ρl mem ctx [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))] =
          some (ρl.insert rTag tagW, mem) := by
        simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, eval_mem2 ρl ctx y w hy,
          bigNatCell_tag_load16 hc, tagW]
      have hsp := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hpb (by simpa [bPtr] using hpbody) (by simp [Lir.Stmt.isCall]) hxp
      simp only [List.length_nil, Nat.zero_add] at hsp
      have hppos : 1 = pb.body.size := by rw [← Array.length_toList, hpbody]; simp [bPtr]
      have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
        (ρ := ρl.insert rTag tagW) (ρ' := ρl.insert rTag tagW)
        (e := ⟨off + (n0 + 2), []⟩) (vals := []) (va := tagW) (vb := tagW)
        hF hpb hppos hpterm.symm (by simp [Lir.Arg.eval]) rfl
        (by simp [Lir.Cond.holds]) rfl hmb (by simp [hmp, bLimb, Lir.bindParams])
      have hmpos : 0 = mb.body.size := by rw [← Array.length_toList, hmbody]; rfl
      have hy' : (ρl.insert rTag tagW)[y]? = some w := by
        rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt hyLtF)]; exact hy
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
        (ρ := ρl.insert rTag tagW) (e := ⟨off + (n0 + 4), [.v y]⟩) (vals := [w])
        (ρ' := (ρl.insert rTag tagW).insert x w)
        hF hmb hmpos hmterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval, hy']) hjb
        (by simp [hjparams, Lir.bindParams])
      left
      refine ⟨_, (ρl.insert rTag tagW).insert x w, mem, b, w,
        (Lir.star_of_step hbr1).trans (hsp.trans ((Lir.star_of_step hbr2).trans (Lir.star_of_step hjmp))),
        .refl ctx mem, hb, Nat.le_refl _, .big hsc, by simp, ?_⟩
      intro z hz hzx
      rw [Lir.env_insert_ne _ _ (Ne.symm hzx),
        Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hz hsup))]
  · -- `SafeBoxedAt`: enter `boxBlk` (`n0 + 3`), load `rRaw`, run `promoteRaw64ToNatVal`, jump to join
    obtain ⟨pb, hresP, hpb⟩ := hH (hC.done hLookupPtr)
    obtain ⟨hpp, hpbody, hpterm⟩ := resolveBlock_ok hresP
    simp only [bPtr, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hpterm
    have htz : Lir.Cond.holds .tz .w64 w 1 = true := by simp [Lir.Cond.holds, hbx.boxed.1]
    have hbr1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (n0 + 1), []⟩) (vals := []) (va := w) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, hy]) rfl
      (by simp [htz]) rfl hpb (by simp [hpp, bPtr, Lir.bindParams])
    have hxp : Lir.execList ρl mem ctx [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))] =
        some (ρl.insert rTag 0, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, eval_mem2 ρl ctx y w hy, hbx.tag_load16]
    have hsp := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hpb (by simpa [bPtr] using hpbody) (by simp [Lir.Stmt.isCall]) hxp
    simp only [List.length_nil, Nat.zero_add] at hsp
    have hppos : 1 = pb.body.size := by rw [← Array.length_toList, hpbody]; simp [bPtr]
    have hboxDone : ∃ boxBlk, stMid.done.get? (n0 + 3) = some boxBlk ∧
        boxBlk.params = [] ∧
        boxBlk.body = [.assign rRaw (.load .w64 .zero (Lower.mem y (fieldOffset 0)))] := by
      refine ⟨{ params := [], body := [.assign rRaw (.load .w64 .zero (Lower.mem y (fieldOffset 0)))],
                term := .br .ugt (.v rRaw) (.imm 0x7fffffffffffffff) (loc (n0 + 6)) (loc (n0 + 5)) },
              ?_, rfl, rfl⟩
      simp only [stMid, promoteRaw64St, stPre, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    obtain ⟨boxBlk, hboxLookup, hboxP, hboxBody⟩ := hboxDone
    obtain ⟨bb, hresB, hbb⟩ := hH (hMidInSt'.done hboxLookup)
    obtain ⟨hbp, hbbody, -⟩ := resolveBlock_ok hresB
    have hneTag : Lir.Cond.holds .eq .w64 0 (UInt64.ofNat X86.ELFRodata.tagLimbArray) = false := by decide
    have hbr2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρl.insert rTag 0) (ρ' := ρl.insert rTag 0)
      (e := ⟨off + (n0 + 3), []⟩) (vals := []) (va := 0) (vb := UInt64.ofNat X86.ELFRodata.tagLimbArray)
      hF hpb hppos hpterm.symm (by simp [Lir.Arg.eval]) rfl
      (by simp [hneTag]) rfl hbb (by simp [hbp, hboxP, Lir.bindParams])
    have hy' : (ρl.insert rTag 0)[y]? = some w := by
      rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt hyLtF)]; exact hy
    let ρRaw := (ρl.insert rTag 0).insert rRaw (UInt64.ofNat n)
    have hxb : Lir.execList (ρl.insert rTag 0) mem ctx
        [.assign rRaw (.load .w64 .zero (Lower.mem y (fieldOffset 0)))] = some (ρRaw, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, eval_mem8 _ ctx y w hy', hbx.val_load64, ρRaw]
    have hsb := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hbb (by simpa [hboxBody] using hbbody) (by simp [Lir.Stmt.isCall]) hxb
    simp only [List.length_nil, Nat.zero_add] at hsb
    have hpreStar : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) _
        (Lir.atState mem ctx fn (off + stPre.cur) stPre.acc.length ρRaw rest) :=
      (Lir.star_of_step hbr1).trans (hsp.trans ((Lir.star_of_step hbr2).trans hsb))
    have hlPre : Labels stPre := by
      refine ⟨by simp [stPre], fun {j bj} hj => ?_⟩
      simp only [stPre, NatMap.get?_insert] at hj
      split at hj
      · dsimp [stPre, n0] at *; omega
      · split at hj
        · dsimp [stPre, n0] at *; omega
        · split at hj
          · dsimp [stPre, n0] at *; omega
          · split at hj
            · dsimp [stPre, n0] at *; omega
            · have := hl.done hj; dsimp [stPre, n0] at *; omega
    rcases promoteRaw64ToNatVal_full_sim (sup := st.fresh + 2) (w := UInt64.ofNat n) hF hH hprom hMidInSt' hlPre
        (by simp [stPre]) (fun z hz => by cases hz; dsimp [rRaw]; omega) ρRaw mem rest hb
        (by simp [Lir.Arg.eval, ρRaw]) with
      ⟨c, ρl', mem', b', w', hpromStar, hext, hb', hble', hnv, hrv', hfrProm⟩ | hfail
    · -- Jump from `stMid.cur` to `n0 + 4` (`joinBlk [x]`)
      obtain ⟨mb, hresM, hmb⟩ := hH (hC.done (j := stMid.cur)
        (b := { params := stMid.params, body := stMid.acc.reverse,
                term := .jump ⟨.loc (n0 + 4), [.v rNv]⟩ }) (by rw [hst']; simp [mkFinal, NatMap.get?_insert]))
      obtain ⟨-, hmbody, hmterm⟩ := resolveBlock_ok hresM
      simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hmterm
      have hmpos : stMid.acc.length = mb.body.size := by
        rw [← Array.length_toList, hmbody]; simp
      have hjmp := Lir.jump_at (p := lp) (mem := mem') (ctx := ctx) (rest := rest)
        (pos := stMid.acc.length) (ρ := ρl') (e := ⟨off + (n0 + 4), [.v rNv]⟩)
        (vals := [w']) (ρ' := ρl'.insert x w')
        hF hmb hmpos hmterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval, hrv']) hjb
        (by simp [hjparams, Lir.bindParams])
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hbx.boxed.2.2.2] at hnv
      left
      refine ⟨_, ρl'.insert x w', mem', b', w',
        hpreStar.trans (hpromStar.trans (Lir.star_of_step hjmp)),
        hext, hb', hble', hnv, by simp, ?_⟩
      intro z hz hzx
      rw [Lir.env_insert_ne _ _ (Ne.symm hzx), hfrProm z (by omega) (by dsimp [rNv]; omega)]
      simp only [ρRaw]
      rw [Lir.env_insert_ne _ _ (by dsimp [rRaw]; omega), Lir.env_insert_ne _ _ (by dsimp [rTag]; omega)]
    · exact Or.inr (hfail.prepend hpreStar)

end IxCC.Rt.BigNat
