import IxCCAiur.BigNatChainBridgeCore
import Aiur.Memory.Cells

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatChainBridge

variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var Arg Rhs Code Alt CtorInfo Env evalCall)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes Checked ValOk ValsOk EnvOk)
open IxCC.AiurBackend.Lower
  (natLimit objQName bytesQName funName entryName entryParamName ctorNameOf
   qualified qualifyExpr qualifyExprF isPlainExpr isPlainExpr_qualifyExprF
   callE vE seqE qualifyName_funName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets (FieldCompatible U64Contracts WorldHasFn)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower (TCx TState TLowerM LoweredProgram coerceE)
open IxCC.AiurBackend.TypedWorld (U32LibraryContracts)
open IxCC.AiurBackend.TypedGadgets
  (FieldCompatible64 fieldCompatible64_goldilocks ByteCheckSpec eval_check_u56)
open IxCC.AiurBackend.Backward
  (EvalFnN EvalArgsN evalFnN_plain_inv evalExprN_call_inv evalExprN_let_wildcard_inv
   evalExprN_var_inv)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRs DemandLe TStateLe TypedLoweredWorld ClockBound PtrEqClockBudget
   ptrEqClockBudget_of_wraps_nil
   isNatCoreRep exportParamsOk coreProgram natCoreProgram natCoreProgram_coreProgram
   natCoreProgram_checked natCoreProgram_datasNatCoreReps natCoreProgram_funInfo
   natCoreProgram_exportParam_le tier_ne_none_of_usesRangeCheck
   isCleanNoU32 isCleanNoU32List isPlainExpr_of_isCleanNoU32 isPeepholeU32Name
   CoerceTargetOk coerceE_spec evalExprN_call1_inv
   dummyEnc typedLowerProgram_inv tEntryE_spec
   typed_backward_sound typed_backward_sound_bounded
   typed_entry_backward_sound typed_entry_backward_sound_bounded)
open IxCC.AiurBackend.KernelPrimSpec (KernelPrimContracts checkKernelPrimWorld)
open IxCC.AiurBackend.BigNatLower
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.FirPassCompose
  (FirChain evalCall_firChain firChain_of_run_exists firChain_of_run_bounded)
open IxCC.AiurBackend.InlineFuseProof (isProgQName)
open IxCC.AiurBackend.InlineFuseDriverBridge (u64Contracts_transfer)
open IxCC.AiurBackend.BoundLink
  (funParamReps funRetRep ChipSpec BoundSound BoundLoweredWorld
   isBoundFunQName isUserFunSymbol maskBoundWorld maskBoundWorld_prepare_of_false
   eval_coerceE_bound typed_backward_sound_bound
   DigestWordsLayout firDigestWords blake3HashWordsBody
   isPlainExpr_blake3HashWordsBody blake3_hash_pack_digest_eval
   blake3_pack_word_chipSpec)
open IxCC.AiurBackend.Blake3Spec (Blake3Contracts checkBlake3World Stream)

/-! ## Section 4b: ROM Pigeonhole Depth Bound & Bounded Heap-Cells Soundness (`H5`/`R1-3`) -/

section ROMPigeonholeAndCells

variable {F : Type}

mutual

/-- Inline constructor nesting depth of an Aiur `Value F` (counting `.construct` layers only,
not following `.ptr` hops). -/
def aiurValInlineDepth : Aiur.Value F → Nat
  | .field _ => 0
  | .ptr _ _ => 0
  | .tuple vs => aiurValListInlineDepth vs
  | .construct _ _ vs => 1 + aiurValListInlineDepth vs

/-- Maximum inline constructor depth across a list of Aiur `Value F`s. -/
def aiurValListInlineDepth : List (Aiur.Value F) → Nat
  | [] => 0
  | v :: vs => Nat.max (aiurValInlineDepth v) (aiurValListInlineDepth vs)

end

/-- Maximum inline constructor depth across all cells stored in a decoded `Aiur.ROM F`. -/
def romMaxInlineDepth (rom : Aiur.ROM F) : Nat :=
  rom.entries.foldl (fun acc p => Nat.max acc (aiurValInlineDepth p.2)) 0

/-- Pigeonhole upper bound on the `firValCtorDepth` of any heap-allocated value represented in a
valid decoded `Aiur.ROM F`: at most `rom.entries.length` distinct ROM pointer hops, each
contributing at most `romMaxInlineDepth rom` inline constructor layers. -/
def romValDepthBound (rom : Aiur.ROM F) : Nat :=
  rom.entries.length * romMaxInlineDepth rom

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init
  | [], _ => Nat.le_refl _
  | _ :: xs, _ => Nat.le_trans (Nat.le_max_left _ _) (foldl_max_ge_init f xs _)

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) :
    ∀ {xs : List α} (init : Nat) {x : α}, x ∈ xs →
      f x ≤ xs.foldl (fun acc y => Nat.max acc (f y)) init
  | [], _, _, h => nomatch h
  | _ :: ys, init, x, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f ys _)
    · exact foldl_max_ge_mem f _ hmem

theorem aiurValInlineDepth_le_romMaxInlineDepth {rom : Aiur.ROM F}
    {addr : F} {enc : Aiur.Value F} (hcell : (addr, enc) ∈ rom.entries) :
    aiurValInlineDepth enc ≤ romMaxInlineDepth rom :=
  foldl_max_ge_mem (fun p : F × Aiur.Value F => aiurValInlineDepth p.2) 0 hcell

private theorem nodup_subset_length_le {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  classical
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro l₂ hnd hsub
    obtain ⟨haNot, hasNd⟩ := List.nodup_cons.mp hnd
    have haMem : a ∈ l₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => haNot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hih := ih hasNd hsub'
    have hlenErase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem haMem]
      have hpos : 0 < l₂.length := List.length_pos_of_mem haMem
      omega
    simp only [List.length_cons]
    omega

mutual

/-- Simultaneous pointer-dereference depth `p` and constructor-nesting depth `c` along a
`Represents rom heap s v` derivation. -/
private inductive RepDepths (rom : Aiur.ROM F) (heap : Heap F) :
    SourceValue F → Aiur.Value F → Nat → Nat → Prop where
  | field {x : F} : RepDepths rom heap (.field x) (.field x) 0 0
  | tuple {ss : List (SourceValue F)} {vs : List (Aiur.Value F)} {p c : Nat}
      (items : RepDepthsList rom heap ss vs p c) :
      RepDepths rom heap (.tuple ss) (.tuple vs) p c
  | construct {e ctor : String} {ss : List (SourceValue F)} {vs : List (Aiur.Value F)} {p c : Nat}
      (items : RepDepthsList rom heap ss vs p c) :
      RepDepths rom heap (.construct e ctor ss) (.construct e ctor vs) p (c + 1)
  | ptr {loc : Nat} {stored : SourceValue F} {addr : F} {enc : Aiur.Value F} {p c : Nat}
      (source : heap[loc]? = some stored)
      (cell : (addr, enc) ∈ rom.entries)
      (contents : RepDepths rom heap stored enc p c) :
      RepDepths rom heap (.ptr stored.type loc) (.ptr enc.type addr) (p + 1) c

private inductive RepDepthsList (rom : Aiur.ROM F) (heap : Heap F) :
    List (SourceValue F) → List (Aiur.Value F) → Nat → Nat → Prop where
  | nil : RepDepthsList rom heap [] [] 0 0
  | cons {s : SourceValue F} {v : Aiur.Value F} {ss : List (SourceValue F)}
      {vs : List (Aiur.Value F)} {p₁ c₁ p₂ c₂ : Nat}
      (head : RepDepths rom heap s v p₁ c₁)
      (tail : RepDepthsList rom heap ss vs p₂ c₂) :
      RepDepthsList rom heap (s :: ss) (v :: vs) (Nat.max p₁ p₂) (Nat.max c₁ c₂)

end

private theorem RepDepths.of_represents {rom : Aiur.ROM F} {heap : Heap F}
    {s : SourceValue F} {v : Aiur.Value F} (hrep : Aiur.Represents rom heap s v) :
    ∃ p c, RepDepths rom heap s v p c := by
  induction hrep using Aiur.Represents.rec
    (motive_2 := fun ss vs _ => ∃ p c, RepDepthsList rom heap ss vs p c) with
  | field => exact ⟨0, 0, .field⟩
  | tuple _ ih => obtain ⟨p, c, h⟩ := ih; exact ⟨p, c, .tuple h⟩
  | construct _ ih => obtain ⟨p, c, h⟩ := ih; exact ⟨p, c + 1, .construct h⟩
  | ptr source cell _ ih => obtain ⟨p, c, h⟩ := ih; exact ⟨p + 1, c, .ptr source cell h⟩
  | nil => exact ⟨0, 0, .nil⟩
  | cons _ _ ih1 ih2 =>
    obtain ⟨p₁, c₁, h₁⟩ := ih1
    obtain ⟨p₂, c₂, h₂⟩ := ih2
    exact ⟨Nat.max p₁ p₂, Nat.max c₁ c₂, .cons h₁ h₂⟩

private theorem RepDepths.ptr_unique {rom : Aiur.ROM F} (valid : rom.Valid) {h₁ : Heap F} :
    ∀ {s₁ : SourceValue F} {v : Aiur.Value F} {p₁ c₁ : Nat},
      RepDepths rom h₁ s₁ v p₁ c₁ →
      ∀ {h₂ : Heap F} {s₂ : SourceValue F} {p₂ c₂ : Nat},
        RepDepths rom h₂ s₂ v p₂ c₂ → p₁ = p₂ := by
  intro _ _ _ _ hd₁
  induction hd₁ using RepDepths.rec
    (motive_2 := fun _ vs p₁ _ _ =>
      ∀ {h₂ : Heap F} {ss₂ : List (SourceValue F)} {p₂ c₂ : Nat},
        RepDepthsList rom h₂ ss₂ vs p₂ c₂ → p₁ = p₂) with
  | field =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.field _ = v0 at hd₂
    cases hd₂ <;> cases hv; rfl
  | tuple _ ih =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.tuple _ = v0 at hd₂
    cases hd₂ with
    | tuple h2 => cases hv; exact ih h2
    | field | construct | ptr => cases hv
  | construct _ ih =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.construct _ _ _ = v0 at hd₂
    cases hd₂ with
    | construct h2 => cases hv; exact ih h2
    | field | tuple | ptr => cases hv
  | @ptr _ _ addr enc₁ _ _ _ cell₁ _ ih =>
    intro _ _ _ _ hd₂
    generalize hv : Aiur.Value.ptr enc₁.type addr = v0 at hd₂
    cases hd₂ with
    | @ptr _ _ _ enc₂ _ _ _ cell₂ contents₂ =>
      obtain ⟨hty, rfl⟩ := Aiur.Value.ptr.inj hv
      have henc : enc₁ = enc₂ := Aiur.ROM.functional valid cell₁ cell₂ hty
      subst henc
      exact congrArg (· + 1) (ih contents₂)
    | field | tuple | construct => cases hv
  | nil =>
    rename_i hd₂
    cases hd₂; rfl
  | cons _ _ ih1 ih2 =>
    rename_i hd₂
    cases hd₂ with
    | cons h1 h2 => rw [ih1 h1, ih2 h2]

private theorem RepDepths.ptr_add_seen_le {rom : Aiur.ROM F} (valid : rom.Valid) {heap : Heap F} :
    ∀ {s : SourceValue F} {v : Aiur.Value F} {p c : Nat},
      RepDepths rom heap s v p c →
      ∀ (seen : List (F × Aiur.Value F)),
        seen.Nodup →
        (∀ e ∈ seen, e ∈ rom.entries) →
        (∀ e ∈ seen, ∀ (h' : Heap F) (s' : SourceValue F) (p' c' : Nat),
          RepDepths rom h' s' e.2 p' c' → p ≤ p') →
        p + seen.length ≤ rom.entries.length := by
  intro _ _ _ _ hd
  induction hd using RepDepths.rec
    (motive_2 := fun _ _ p _ _ =>
      ∀ (seen : List (F × Aiur.Value F)),
        seen.Nodup →
        (∀ e ∈ seen, e ∈ rom.entries) →
        (∀ e ∈ seen, ∀ (h' : Heap F) (s' : SourceValue F) (p' c' : Nat),
          RepDepths rom h' s' e.2 p' c' → p ≤ p') →
        p + seen.length ≤ rom.entries.length) with
  | field =>
    intro seen hnd hsub _
    have hlen := nodup_subset_length_le hnd hsub
    omega
  | tuple _ ih => exact ih
  | construct _ ih => exact ih
  | @ptr _ stored addr enc pSub cSub _ cell contents ih =>
    intro seen hnd hsub hge
    have hNotMem : (addr, enc) ∉ seen := by
      intro hmem
      have hcontra := hge (addr, enc) hmem heap stored pSub cSub contents
      omega
    have hnd' : ((addr, enc) :: seen).Nodup := List.nodup_cons.mpr ⟨hNotMem, hnd⟩
    have hsub' : ∀ e ∈ (addr, enc) :: seen, e ∈ rom.entries := by
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact cell
      · exact hsub e htl
    have hge' : ∀ e ∈ (addr, enc) :: seen, ∀ (h' : Heap F) (s' : SourceValue F) (p' c' : Nat),
        RepDepths rom h' s' e.2 p' c' → pSub ≤ p' := by
      intro e he h' s' p' c' hd'
      rcases List.mem_cons.mp he with rfl | htl
      · have heq := RepDepths.ptr_unique valid contents hd'
        omega
      · have hle := hge e htl h' s' p' c' hd'
        omega
    have hih := ih ((addr, enc) :: seen) hnd' hsub' hge'
    simp only [List.length_cons] at hih
    omega
  | nil =>
    rename_i seen hnd hsub _
    have hlen := nodup_subset_length_le hnd hsub
    omega
  | @cons _ _ _ _ p₁ _ p₂ _ _ _ ih1 ih2 =>
    rename_i seen hnd hsub hge
    have h1 := ih1 seen hnd hsub (fun e he h' s' p' c' hd' =>
      Nat.le_trans (Nat.le_max_left _ _) (hge e he h' s' p' c' hd'))
    have h2 := ih2 seen hnd hsub (fun e he h' s' p' c' hd' =>
      Nat.le_trans (Nat.le_max_right _ _) (hge e he h' s' p' c' hd'))
    have hmax : Nat.max p₁ p₂ ≤ rom.entries.length - seen.length :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    have hseen : seen.length ≤ rom.entries.length := by omega
    omega

private theorem RepDepths.ctor_le_inline_add_ptr {rom : Aiur.ROM F} {heap : Heap F} :
    ∀ {s : SourceValue F} {v : Aiur.Value F} {p c : Nat},
      RepDepths rom heap s v p c →
      c ≤ aiurValInlineDepth v + p * romMaxInlineDepth rom := by
  intro _ _ _ _ hd
  induction hd using RepDepths.rec
    (motive_2 := fun _ vs p c _ =>
      c ≤ aiurValListInlineDepth vs + p * romMaxInlineDepth rom) with
  | field => exact Nat.zero_le _
  | tuple _ ih => simpa [aiurValInlineDepth] using ih
  | construct _ ih => simp only [aiurValInlineDepth]; omega
  | ptr _ cell _ ih =>
    have hcellLe := aiurValInlineDepth_le_romMaxInlineDepth cell
    simp only [aiurValInlineDepth, Nat.zero_add, Nat.add_mul, Nat.one_mul]
    omega
  | nil => exact Nat.zero_le _
  | @cons _ v _ vs p₁ _ p₂ _ _ _ ih1 ih2 =>
    simp only [aiurValListInlineDepth]
    have hl1 : aiurValInlineDepth v ≤ Nat.max (aiurValInlineDepth v) (aiurValListInlineDepth vs) :=
      Nat.le_max_left _ _
    have hl2 : aiurValListInlineDepth vs ≤ Nat.max (aiurValInlineDepth v) (aiurValListInlineDepth vs) :=
      Nat.le_max_right _ _
    have hm1 : p₁ * romMaxInlineDepth rom ≤ Nat.max p₁ p₂ * romMaxInlineDepth rom :=
      Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    have hm2 : p₂ * romMaxInlineDepth rom ≤ Nat.max p₁ p₂ * romMaxInlineDepth rom :=
      Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
    exact Nat.max_le.mpr ⟨by omega, by omega⟩

variable [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem BVR_firValCtorDepth_le_repCtor {P : Program} {e be : String}
    {rom : Aiur.ROM F} {H h' : Heap F} (hpref : h' <+: H) :
    ∀ {v : Fir.Val} {w : SourceValue F}, BVR P e be H v w →
      ∀ {enc : Aiur.Value F} {p c : Nat}, RepDepths rom h' w enc p c →
        firValCtorDepth v ≤ c := by
  intro _ _ hbvr
  induction hbvr using BVR.rec
    (motive_2 := fun vs ps _ =>
      ∀ {encs : List (Aiur.Value F)} {p c : Nat}, RepDepthsList rom h' ps encs p c →
        firValCtorDepthList vs ≤ c) with
  | erased | nat _ | natBig _ | str _ =>
    intro _ _ _ _; exact Nat.zero_le _
  | ctor _ _ _ _ ih =>
    intro _ _ _ hrep
    generalize hw : (Aiur.Value.construct _ _ _ : SourceValue F) = w0 at hrep
    cases hrep with
    | construct items =>
      obtain ⟨_, _, rfl⟩ := Aiur.Value.construct.inj hw
      have hle := ih items
      simp only [firValCtorDepth]
      omega
    | field | tuple | ptr => cases hw
  | nil =>
    exact Nat.zero_le _
  | cons atAddr _ _ ihHead ihTail =>
    rename_i hrep
    cases hrep with
    | cons hHead hTail =>
      generalize hw : (Aiur.Value.ptr _ _ : SourceValue F) = w0 at hHead
      cases hHead with
      | ptr source _ contents =>
        obtain ⟨_, rfl⟩ := Aiur.Value.ptr.inj hw
        have hH := Aiur.heap_get_of_prefix hpref source
        rw [atAddr, Option.some.injEq] at hH
        subst hH
        have h1 := ihHead contents
        have h2 := ihTail hTail
        simp only [firValCtorDepthList]
        exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
          Nat.le_trans h2 (Nat.le_max_right _ _)⟩
      | field | tuple | construct => cases hw

omit [DecidableEq F] in
private theorem BTVR_firValCtorDepth_le_repCtor {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv}
    {rom : Aiur.ROM F} {H h' : Heap F} (hpref : h' <+: H) :
    ∀ {br : BigRep} {v : Fir.Val} {w : SourceValue F}, BTVR P cert plan fast H br v w →
      ∀ {enc : Aiur.Value F} {p c : Nat}, RepDepths rom h' w enc p c →
        firValCtorDepth v ≤ c := by
  intro _ _ _ hbtvr
  induction hbtvr using BTVR.rec
    (motive_2 := fun _ _ _ _ vs ws _ =>
      ∀ {encs : List (Aiur.Value F)} {p c : Nat}, RepDepthsList rom h' ws encs p c →
        firValCtorDepthList vs ≤ c) with
  | bigNat _ | irr | nat _ | w8 _ | w16 _ | w32 _ | w64 _ =>
    intro _ _ _ _; exact Nat.zero_le _
  | enumVal _ _ _ _ _ =>
    intro _ _ _ hrep
    generalize hw : (Aiur.Value.construct _ _ [] : SourceValue F) = w0 at hrep
    cases hrep with
    | construct _ => simp only [firValCtorDepth, firValCtorDepthList]; omega
    | field | tuple | ptr => cases hw
  | dataVal _ _ _ _ _ _ _ _ ih =>
    intro _ _ _ hrep
    generalize hw : (Aiur.Value.construct _ _ _ : SourceValue F) = w0 at hrep
    cases hrep with
    | construct items =>
      obtain ⟨_, _, rfl⟩ := Aiur.Value.construct.inj hw
      have hle := ih items
      simp only [firValCtorDepth]
      omega
    | field | tuple | ptr => cases hw
  | dataPtrVal _ atAddr _ _ _ _ _ _ _ ih =>
    intro _ _ _ hrep
    generalize hw : (Aiur.Value.ptr _ _ : SourceValue F) = w0 at hrep
    cases hrep with
    | ptr source _ contents =>
      obtain ⟨_, rfl⟩ := Aiur.Value.ptr.inj hw
      have hH := Aiur.heap_get_of_prefix hpref source
      rw [atAddr, Option.some.injEq] at hH
      subst hH
      generalize hw2 : (Aiur.Value.construct _ _ _ : SourceValue F) = w1 at contents
      cases contents with
      | construct items =>
        obtain ⟨_, _, rfl⟩ := Aiur.Value.construct.inj hw2
        have hle := ih items
        simp only [firValCtorDepth]
        omega
      | field | tuple | ptr => cases hw2
    | field | tuple | construct => cases hw
  | obj hbvr =>
    intro _ _ _ hrep
    exact BVR_firValCtorDepth_le_repCtor hpref hbvr hrep
  | nil =>
    exact Nat.zero_le _
  | consInline _ _ _ ihHead ihTail =>
    rename_i hrep
    cases hrep with
    | cons hHead hTail =>
      have h1 := ihHead hHead
      have h2 := ihTail hTail
      simp only [firValCtorDepthList]
      exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
        Nat.le_trans h2 (Nat.le_max_right _ _)⟩
  | consPtr _ atAddr _ _ ihHead ihTail =>
    rename_i hrep
    cases hrep with
    | cons hHead hTail =>
      generalize hw : (Aiur.Value.ptr _ _ : SourceValue F) = w0 at hHead
      cases hHead with
      | ptr source _ contents =>
        obtain ⟨_, rfl⟩ := Aiur.Value.ptr.inj hw
        have hH := Aiur.heap_get_of_prefix hpref source
        rw [atAddr, Option.some.injEq] at hH
        subst hH
        have h1 := ihHead contents
        have h2 := ihTail hTail
        simp only [firValCtorDepthList]
        exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
          Nat.le_trans h2 (Nat.le_max_right _ _)⟩
      | field | tuple | construct => cases hw

omit [DecidableEq F] in
/-- **ROM Pigeonhole Bound on Constructor Depth (`btvr_firValCtorDepth_le_romValDepthBound`):**
For any pointer-boxed data type `d` (`fast.isPtrData d = true`) and any `BTVR`-related value `v`
on a ROM-realized heap (`Aiur.HeapInROM rom H`, `rom.Valid`), the Fir constructor depth of `v` is
bounded unconditionally by `romValDepthBound rom = rom.entries.length * romMaxInlineDepth rom`.
No acyclicity assumption is required: `rom.Valid` ensures pointer-dereference depth is unique per
ROM cell, so no ROM entry can repeat along any `Represents` path. -/
theorem btvr_firValCtorDepth_le_romValDepthBound {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {fast : FastRepEnv} {rom : Aiur.ROM F} {H : Heap F}
    (valid : rom.Valid) (hheap : Aiur.HeapInROM rom H)
    {d : Nat} {v : Fir.Val} {w : SourceValue F}
    (hptr : fast.isPtrData d = true)
    (hbtvr : BTVR P cert plan fast H (.base (.data d)) v w) :
    firValCtorDepth v ≤ romValDepthBound rom := by
  generalize hbr : BigRep.base (.data d) = br at hbtvr
  cases hbtvr with
  | dataVal hnoPtr =>
    cases hbr; rw [hptr] at hnoPtr; cases hnoPtr
  | @dataPtrVal _ _ _ c _ idx _ fs ws addr _ atAddr hdata hctor atIdx keyEq arityEq flLen fields =>
    cases hbr
    obtain ⟨address, encoded, hcell, hrep⟩ := hheap addr _ (Nat.zero_le addr) atAddr
    obtain ⟨p, depC, hrd⟩ := RepDepths.of_represents hrep
    have hatTake : (H.take (addr + 1))[addr]? =
        some (.construct (dataQName d) (ctorNameOf idx c.key) ws) := by
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self addr)]
      exact atAddr
    have hrdPtr : RepDepths rom (H.take (addr + 1))
        (.ptr (Aiur.Value.construct (dataQName d) (ctorNameOf idx c.key) ws : SourceValue F).type addr)
        (.ptr encoded.type address) (p + 1) depC :=
      .ptr hatTake hcell hrd
    have hptrBound : p + 1 ≤ rom.entries.length := by
      simpa using RepDepths.ptr_add_seen_le valid hrdPtr [] List.nodup_nil
        (fun _ h => nomatch h) (fun _ h => nomatch h)
    have hctorBound : depC ≤ (p + 1) * romMaxInlineDepth rom := by
      simpa [aiurValInlineDepth] using RepDepths.ctor_le_inline_add_ptr hrdPtr
    have hbtvr' : BTVR P cert plan fast H (.base (.data d)) (.ctor c fs)
        (.ptr (.enum (dataQName d)) addr) :=
      .dataPtrVal hptr atAddr hdata hctor atIdx keyEq arityEq flLen fields
    have hpref : H.take (addr + 1) <+: H := ⟨H.drop (addr + 1), List.take_append_drop (addr + 1) H⟩
    have htyEq : (Aiur.Value.construct (dataQName d) (ctorNameOf idx c.key) ws : SourceValue F).type =
        .enum (dataQName d) := by rw [Aiur.Value.type]
    have hrdPtr' : RepDepths rom (H.take (addr + 1))
        (.ptr (.enum (dataQName d)) addr)
        (.ptr encoded.type address) (p + 1) depC :=
      htyEq ▸ hrdPtr
    have hfirLe : firValCtorDepth (.ctor c fs) ≤ depC :=
      BTVR_firValCtorDepth_le_repCtor hpref hbtvr' hrdPtr'
    have hmul : (p + 1) * romMaxInlineDepth rom ≤ rom.entries.length * romMaxInlineDepth rom :=
      Nat.mul_le_mul_right _ hptrBound
    exact Nat.le_trans hfirLe (Nat.le_trans hctorBound hmul)
  | bigNat | irr | nat | w8 | w16 | w32 | w64 | enumVal | obj => cases hbr

private theorem option_rel_some_b {α β : Type} {R : α → β → Prop} {source : Option α} {target : β}
    (related : Option.Rel R source (some target)) : ∃ value, source = some value ∧ R value target := by
  cases related with
  | some relation => exact ⟨_, rfl, relation⟩

private theorem romEvalExprWith_realizeCells {rom : Aiur.ROM F} (valid : rom.Valid)
    {program : Aiur.Program F} {calls : Aiur.CallRelation F} {sourceCalls : Aiur.Generic.CallRelation F}
    (realizeCall : ∀ name targets result, calls name targets result →
      ∀ heap sources, Aiur.RepresentsArgs rom heap sources targets →
        ∃ source after, sourceCalls name sources heap source after ∧ heap <+: after ∧
          Aiur.Represents rom after source result ∧ Aiur.CellsInROM rom heap.length after)
    {locals : Aiur.Environment F} {expr : Aiur.Expr F} {target : Aiur.Value F}
    (evaluated : Aiur.ROMEvalExprWith program.enums rom calls locals expr target) :
    ∀ heap sourceLocals, Aiur.RepresentsEnv rom heap sourceLocals locals →
      ∃ source after,
        Aiur.Generic.OpenCore.EvalExpr (.ofProgram program) sourceCalls sourceLocals expr heap source after ∧
        heap <+: after ∧ Aiur.Represents rom after source target ∧ Aiur.CellsInROM rom heap.length after := by
  induction evaluated using Aiur.ROMEvalExprWith.rec
    (motive_2 := fun locals exprs targets _ => ∀ heap sourceLocals,
      Aiur.RepresentsEnv rom heap sourceLocals locals →
      ∃ sources after,
        Aiur.Generic.OpenCore.EvalArgs (.ofProgram program) sourceCalls sourceLocals exprs heap sources after ∧
        heap <+: after ∧ Aiur.RepresentsArgs rom after sources targets ∧
        Aiur.CellsInROM rom heap.length after) with
  | literal =>
    intro heap _ _
    exact ⟨_, heap, .literal, List.prefix_refl _, .field, Aiur.CellsInROM.empty heap⟩
  | var found =>
    intro heap locals related
    obtain ⟨source, lookup, related⟩ := related.lookup found
    exact ⟨source, heap, .var lookup, List.prefix_refl _, related, Aiur.CellsInROM.empty heap⟩
  | tuple _ ih =>
    intro heap locals related
    obtain ⟨sources, after, evaluated, grows, results, cells⟩ := ih heap locals related
    exact ⟨.tuple sources, after, .tuple evaluated, grows, .tuple results, cells⟩
  | construct _ ih =>
    intro heap locals related
    obtain ⟨sources, after, evaluated, grows, results, cells⟩ := ih heap locals related
    exact ⟨_, after, .construct evaluated, grows, .construct results, cells⟩
  | project _ projected ih =>
    intro heap locals related
    obtain ⟨source, after, evaluated, grows, result, cells⟩ := ih heap locals related
    obtain ⟨value, projected, result⟩ := result.project projected
    exact ⟨value, after, .project evaluated projected, grows, result, cells⟩
  | letValue _ matched _ valueIH bodyIH =>
    intro heap locals related
    obtain ⟨source, middle, valueEval, first, input, cells₁⟩ := valueIH heap locals related
    obtain ⟨bindings, matchSource, bindingRep⟩ := option_rel_some_b
      (by rw [← matched]; exact Aiur.Pattern.represents _ input)
    obtain ⟨result, after, bodyEval, second, output, cells₂⟩ :=
      bodyIH middle (bindings ++ locals) (List.rel_append bindingRep (related.mono first))
    exact ⟨result, after, .letValue valueEval matchSource bodyEval, first.trans second, output,
      cells₁.trans cells₂ second⟩
  | store _ cell ih =>
    intro heap locals related
    obtain ⟨source, middle, evaluated, grows, result, cells⟩ := ih heap locals related
    have appends : middle <+: middle ++ [source] := ⟨[source], rfl⟩
    exact ⟨.ptr source.type middle.length, middle ++ [source], .store evaluated,
      grows.trans appends, .ptr (by simp) cell (result.mono appends),
      cells.snoc cell (result.mono appends)⟩
  | load _ cell shape ih =>
    intro heap locals related
    obtain ⟨pointer, after, evaluated, grows, pointerRep, cells⟩ := ih heap locals related
    cases pointerRep with
    | ptr source stored content =>
      have same := Aiur.ROM.functional valid stored cell shape.symm
      subst_vars
      exact ⟨_, after, .load evaluated
        (by simp [Aiur.loadValue, source, pure, Except.pure, bind, Except.bind]),
        grows, content, cells⟩
  | neg _ operation ih =>
    intro heap locals related
    obtain ⟨source, after, evaluated, grows, result, cells⟩ := ih heap locals related
    obtain ⟨value, operation, result⟩ := result.neg operation
    exact ⟨value, after, .neg evaluated operation, grows, result, cells⟩
  | @hint _ _ _ _ _ _ constant typed ih =>
    intro heap sourceLocals related
    obtain ⟨_, after, keyEval, grows, _, cells⟩ := ih heap sourceLocals related
    refine ⟨constant.toValue, after, .hint keyEval typed, grows, ?_, cells⟩
    simpa only [Aiur.Constant.toValue_mapAddress] using
      (Aiur.Represents.of_pointerFree (rom := rom) (heap := after) constant.toValue
        (Aiur.Constant.toValue_pointerFree constant) (fun _ => (0 : F)))
  | assertEq _ _ operation leftIH rightIH =>
    intro heap locals related
    obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
    obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
      rightIH middle locals (related.mono first)
    obtain ⟨value, operation, result⟩ := (leftRep.mono second).assertEq rightRep operation
    exact ⟨value, after, .assertEq leftEval rightEval operation, first.trans second, result,
      cells₁.trans cells₂ second⟩
  | @ptrEq _ _ target a₁ _ a₂ _ _ leftIH rightIH =>
    intro heap locals related
    obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
    obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
      rightIH middle locals (related.mono first)
    have leftRepAfter := leftRep.mono second
    generalize hw₁ : Aiur.Value.ptr target a₁ = w₁ at leftRepAfter
    cases leftRepAfter with
    | field => cases hw₁
    | tuple => cases hw₁
    | construct => cases hw₁
    | @ptr l₁ s₁ _ _ h₁ cell₁ c₁ =>
      obtain ⟨hty₁, rfl⟩ := Aiur.Value.ptr.inj hw₁
      generalize hw₂ : Aiur.Value.ptr target a₂ = w₂ at rightRep
      cases rightRep with
      | field => cases hw₂
      | tuple => cases hw₂
      | construct => cases hw₂
      | @ptr l₂ s₂ _ _ h₂ cell₂ c₂ =>
        obtain ⟨hty₂, rfl⟩ := Aiur.Value.ptr.inj hw₂
        have hts₁ : s₁.type = target := c₁.type.trans hty₁.symm
        have hts₂ : s₂.type = target := c₂.type.trans hty₂.symm
        have h1 : l₁ < after.length := (List.getElem?_eq_some_iff.mp h₁).1
        have h2 : l₂ < after.length := (List.getElem?_eq_some_iff.mp h₂).1
        have hsound : decide (a₁ = a₂) = true → Aiur.HeapValueEq after (.ptr target l₁) (.ptr target l₂) := by
          intro hdec
          have haeq : a₁ = a₂ := of_decide_eq_true hdec
          subst haeq
          have hsame := Aiur.ROM.functional valid cell₁ cell₂ (hty₁.symm.trans hty₂)
          subst hsame
          exact .ptr h₁ h₂ hts₁ hts₂ (Aiur.Represents.heapValueEq valid c₁ c₂)
        have hres : (if decide (a₁ = a₂) then (1 : F) else 0) = (if a₁ = a₂ then 1 else 0) := by
          by_cases h : a₁ = a₂ <;> simp [h]
        refine ⟨.field (if decide (a₁ = a₂) then 1 else 0), after,
          .ptrEq (hts₁ ▸ leftEval) (hts₂ ▸ rightEval) h1 h2 hsound,
          first.trans second, ?_, cells₁.trans cells₂ second⟩
        rw [hres]
        exact .field
  | binary _ _ operation leftIH rightIH =>
    intro heap locals related
    obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
    obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
      rightIH middle locals (related.mono first)
    obtain ⟨value, operation, result⟩ := (leftRep.mono second).binary rightRep operation
    exact ⟨value, after, .binary leftEval rightEval operation, first.trans second, result,
      cells₁.trans cells₂ second⟩
  | call _ callee argsIH =>
    intro heap locals related
    obtain ⟨args, middle, argsEval, first, argsRep, cells₁⟩ := argsIH heap locals related
    obtain ⟨value, after, callEval, second, result, cells₂⟩ :=
      realizeCall _ _ _ callee middle args argsRep
    exact ⟨value, after, .call argsEval callEval, first.trans second, result,
      cells₁.trans cells₂ second⟩
  | matchValue _ selected _ valueIH bodyIH =>
    intro heap locals related
    obtain ⟨source, middle, valueEval, first, input, cells₁⟩ := valueIH heap locals related
    obtain ⟨⟨bindings, body⟩, selectedSource, bindingRep, same⟩ := option_rel_some_b
      (by rw [← selected]; exact Aiur.selectArm_represents input _)
    dsimp at same
    subst body
    obtain ⟨result, after, bodyEval, second, output, cells₂⟩ :=
      bodyIH middle (bindings ++ locals) (List.rel_append bindingRep (related.mono first))
    exact ⟨result, after, .matchValue valueEval selectedSource bodyEval, first.trans second, output,
      cells₁.trans cells₂ second⟩
  | nil =>
    rename_i heap _ _
    exact ⟨[], heap, .nil, List.prefix_refl _, .nil, Aiur.CellsInROM.empty heap⟩
  | cons _ _ headIH tailIH =>
    rename_i heap locals related
    obtain ⟨head, middle, headEval, first, headRep, cells₁⟩ := headIH heap locals related
    obtain ⟨tail, after, tailEval, second, tailRep, cells₂⟩ :=
      tailIH middle locals (related.mono first)
    exact ⟨head :: tail, after, .cons headEval tailEval, first.trans second,
      .cons (headRep.mono second) tailRep, cells₁.trans cells₂ second⟩

private theorem romEvalCallN_realizeCells {rom : Aiur.ROM F} (valid : rom.Valid)
    {program : Aiur.Program F} :
    ∀ {d name args result}, Aiur.ROMEvalCallN rom program d name args result →
      ∀ {heap sources}, Aiur.RepresentsArgs rom heap sources args →
        ∃ source after, Aiur.Generic.OpenCore.CoreEvalFnN program d name sources heap source after ∧
          heap <+: after ∧ Aiur.Represents rom after source result ∧ Aiur.CellsInROM rom heap.length after
  | 0, _, _, _, ⟨_, _, prepared, body⟩, heap, _, related => by
    obtain ⟨locals, prepareSource, environment⟩ := Aiur.prepareCall_represents related prepared
    obtain ⟨source, after, evaluated, grows, output, cells⟩ :=
      romEvalExprWith_realizeCells valid (fun _ _ _ h => False.elim h) body heap locals environment
    exact ⟨source, after, ⟨locals, _, prepareSource, evaluated⟩, grows, output, cells⟩
  | d + 1, _, _, _, ⟨_, _, prepared, body⟩, heap, _, related => by
    obtain ⟨locals, prepareSource, environment⟩ := Aiur.prepareCall_represents related prepared
    obtain ⟨source, after, evaluated, grows, output, cells⟩ :=
      romEvalExprWith_realizeCells (calls := Aiur.ROMEvalCallN rom program d)
        (sourceCalls := Aiur.Generic.OpenCore.CoreEvalFnN program d) valid
        (fun _ _ _ h _ _ hr => romEvalCallN_realizeCells valid h hr)
        body heap locals environment
    exact ⟨source, after, ⟨locals, _, prepareSource, evaluated⟩, grows, output, cells⟩

private theorem genericArtifact_heap_sound_of_romEvalCallN_cells
    {source : Generic.Source F} {entries : List String}
    {prepared : Generic.Specialized source entries}
    (compiled : Aiur.Optimized.GenericArtifact prepared) {name : String} (selected : name ∈ entries)
    {rom : Aiur.WireROM F} (valid : rom.Valid) {bound : Nat}
    {args : List (SourceValue F)} {result : Aiur.Value F}
    (evaluated : Aiur.ROMEvalCallN (rom.decode prepared.program.enums) compiled.inlined.program
      bound name (Aiur.entryValues args) result) :
    ∃ value heap,
      Aiur.Generic.OpenSource.EvalFnBounded source.world
        (bound * (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth)
        name args [] value heap ∧
      Aiur.Represents (rom.decode prepared.program.enums) heap value result ∧
      Aiur.HeapInROM (rom.decode prepared.program.enums) heap := by
  have entry := (compiled.inlined.valid.2.2 name selected).2
  have free : ∀ value ∈ args, value.pointerFree = true := by
    intro value member
    have formed := evaluated.toROMEvalCall.publicArguments entry (value.mapAddress (fun _ => 0))
      (List.mem_map.mpr ⟨value, member, rfl⟩)
    exact Aiur.Value.pointerFree_of_type (by simpa using formed.1) (by simpa using formed.2)
  have relatedArgs : Aiur.RepresentsArgs (rom.decode prepared.program.enums) [] args (Aiur.entryValues args) := by
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr (fun value member => Aiur.Represents.of_pointerFree value (free value member) _)
  obtain ⟨value, heap, coreEval, _, related, cells⟩ :=
    romEvalCallN_realizeCells (Aiur.WireROM.decode_valid valid) evaluated relatedArgs
  exact ⟨value, heap,
    prepared.native_entry_sound_bounded selected (compiled.inlined.entry_sound_bounded selected coreEval),
    related, cells⟩

/-- Decoded trace ROM associated with a compiled `ModulesArtifact` and raw `WidthROM`. -/
def decodedTraceROM {moduleProg : Aiur.Modules.Program F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared) (rom : Aiur.WidthROM F) : Aiur.ROM F :=
  (Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode compiled.specialized.program.enums

/-- Call-depth bound delivered by `Depth.Certified` (no exempt SCCs) on a trace with `numRows` rows. -/
def certifiedCircuitDepth {moduleProg : Aiur.Modules.Program F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared) (numRows : Nat) : Nat :=
  numRows * (compiled.circuit.inlined.maxExpandDepth + 1) + compiled.circuit.inlined.maxExpandDepth

/-- Call-depth bound delivered by `Physical.Prepared.DepthCertified` (with exempt SCCs) on a trace
with `numRows` rows. -/
def groupedCircuitDepth {moduleProg : Aiur.Modules.Program F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared) (numRows : Nat) : Nat :=
  (numRows * compiled.circuit.inlined.program.functions.length) *
      (compiled.circuit.inlined.maxExpandDepth + 1) +
    compiled.circuit.inlined.maxExpandDepth

/-- Call-depth-bounded module-level heap soundness for `Depth.Certified` ALSO returning
`Aiur.HeapInROM (decodedTraceROM compiled rom) heap` and `(decodedTraceROM compiled rom).Valid`. -/
theorem prepared_depth_grouped_activated_heap_sound_certified_bounded_cells
    {moduleProg : Aiur.Modules.Program F} {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg) (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config} (certified : Aiur.Optimized.Depth.Certified cfg physical.system)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      Aiur.Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        (certifiedCircuitDepth compiled rows.length) entry.resolved.name args [] value heap ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      Aiur.HeapInROM (decodedTraceROM compiled rom) heap ∧
      (decodedTraceROM compiled rom).Valid := by
  have hmem := Aiur.Modules.Prepared.entry_mem selected
  have hwireValid : (Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).Valid :=
    rom.toWireROM_valid valid _ _
  have hderPhys : Aiur.Circuit.DerivesBounded physical.system (Aiur.Circuit.Erasure.rawROM rom)
      rows.length (Aiur.Circuit.Erasure.message compiled.circuit.system
        ⟨entry.resolved.name, wires, output⟩) :=
    rooted ▸ Aiur.Optimized.Depth.plan_checkMemo_sound_bounded certified groupPlan activated
      bound characteristic checked outside
  have hderArt := physical.derives_bounded_backward
    (by simpa only [compiled.circuit.valid.entries_eq] using hmem) signed hderPhys
  have hderOrig := compiled.circuit.artifact.dedup_derives_bounded_backward
    (by simpa only [compiled.circuit.valid.entries_eq] using hmem) hderArt
  have hentry : Aiur.checkEntry compiled.circuit.inlined.program entry.resolved.name = .ok () :=
    (compiled.circuit.inlined.valid.2.2 entry.resolved.name hmem).2
  have hmodel := compiled.circuit.valid.semanticModel
  have publicArgs := hmodel.publicArguments
    (message := ⟨entry.resolved.name, wires, output⟩) hentry hderOrig.toDerives
  have encodedFree : ∀ value ∈ Aiur.entryValues args, value.pointerFree = true := by
    intro value member
    have typeMember : value.type ∈ wires.map Aiur.WireValue.type := by
      rw [← arguments.types]
      exact List.mem_map.mpr ⟨value, member, rfl⟩
    obtain ⟨wire, wireMember, same⟩ := List.mem_map.mp typeMember
    exact Aiur.Value.pointerFree_of_type (same ▸ publicArgs wire wireMember)
      (arguments.wellFormed value member)
  have trusted : ∀ value ∈ Aiur.entryValues args,
      ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.circuit.inlined.program.enums).Provenance value :=
    fun value member => .of_pointerFree value (encodedFree value member)
  have hromEval := hmodel.sound_encoded_bounded hwireValid hderOrig arguments decoded trusted
  obtain ⟨value, heap, heval, hrep, hcells⟩ :=
    genericArtifact_heap_sound_of_romEvalCallN_cells compiled.circuit hmem hwireValid hromEval
  exact ⟨value, heap, heval, hrep, hcells, Aiur.WireROM.decode_valid hwireValid⟩

/-- Call-depth-bounded module-level heap soundness for `Physical.Prepared.DepthCertified` (with
exempt SCCs) ALSO returning `Aiur.HeapInROM (decodedTraceROM compiled rom) heap` and
`(decodedTraceROM compiled rom).Valid`. -/
theorem prepared_depth_grouped_activated_heap_sound_bounded_cells
    {moduleProg : Aiur.Modules.Program F} {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg) (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N : Nat} (bound : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ value heap,
      Aiur.Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        (groupedCircuitDepth compiled rows.length) entry.resolved.name args [] value heap ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      Aiur.HeapInROM (decodedTraceROM compiled rom) heap ∧
      (decodedTraceROM compiled rom).Valid := by
  have hmem := Aiur.Modules.Prepared.entry_mem selected
  have hwireValid : (Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).Valid :=
    rom.toWireROM_valid valid _ _
  have hromEval := physical.depth_checkMemo_sound_bounded compiled.circuit certified bits
    groupPlan activated hmem valid signed rooted outside bound characteristic checked
    arguments decoded
  obtain ⟨value, heap, heval, hrep, hcells⟩ :=
    genericArtifact_heap_sound_of_romEvalCallN_cells compiled.circuit hmem hwireValid hromEval
  exact ⟨value, heap, heval, hrep, hcells, Aiur.WireROM.decode_valid hwireValid⟩

end ROMPigeonholeAndCells

end IxCC.AiurBackend.BigNatChainBridge
