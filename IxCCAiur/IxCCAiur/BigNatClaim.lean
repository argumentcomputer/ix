import IxCCAiur.BigNatChainBridge
import IxCCAiur.TypedClaim
import IxCCAiur.TypedClaimExt
import IxCCAiur.GroundComposeCore

/-! # Certified End-to-End Claims for Arbitrary-Precision `BigNat` Lowering (`IxCCAiur.BigNatClaim`)

Closes `S4-06` by extending `IxCCAiur.TypedClaim`, `IxCCAiur.TypedClaimExt`, and
`IxCCAiur.GroundCompose` to arbitrary-precision `BigNat` (`Lists::List<UInt64::U64>`) returns
and non-`BigNat` returns produced by `IxCC.AiurBackend.BigNatLower.lowerProgramWithBigNat`:

1. **Public heap- and ROM-decoded `BigNat` representation (`BigNatResult`, `LimbsRomRel`)**:
   - `BigNatResult`: little-endian list of 64-bit limbs `limbs : List Nat` (`∀ l ∈ limbs, l < 2^64`)
     evaluating to `BigNatResult.toNat = KernelPrimSpec.limbsVal toUInt64Limbs = limbsValNat limbs`.
   - `LimbsRomRel`: public circuit-ROM linked-list decoding relation for `Lists::List<UInt64::U64>`
     mirroring `KernelPrimSpec.LRep` on the heap, with unconditional forward soundness
     (`limbsRomRel_of_lrep_represents`) and exact uniqueness on any valid ROM (`limbsRomRel_inj`).
   - `BigNatResult.Decodes`: combined heap + ROM witness linking `LRep`, `LimbsRomRel`,
     `Aiur.Represents`, and `KernelPrimSpec.RepLimbs`.
2. **Exact public-result extractors (`result_bigNat`, `result_big_word_*`, `result_big_enum`,
   `result_big_obj_*`)**:
   - `result_bigNat`, `result_bigNat_of_repLimbs`, `result_bigNat_exists`, `result_bigNat_rom`:
     decode `BTVR ... .bigNat v aiurVal` to `v = .lit (.nat n)` and `IxCC.Fir.obsV v = some (.nat n)`
     with zero 56-bit overflow cap.
   - Non-`BigNat` extractors decoding `.base (.nat _)`, `.base .w8`, `.base .w16`, `.base .w32`,
     `.base .w64`, `.base (.enum ind)`, and `.base .obj` (including `Obj::BN`).
3. **End-to-end accepted Goldilocks `BigNat` claims (`big_accepted_nat_backward`,
   `big_accepted_nat_sound`, `big_accepted_nat`, `big_accepted_nat_exists`)**:
   - Composes `BigNatWholeProof.typed_circuit_sound_big_goldilocks`, `bigLoweredWorld_of_check`,
     `Recheck.runFir`, and `Progress.checkShape` (`Progress.NeverStuck`) for arbitrary-precision
     `Nat` outputs (no 56-bit cap!).
4. **`FirChain` + `BigNatChainBridge` end-to-end claims (`big_accepted_nat_firChain_backward`,
   `big_accepted_nat_firChain_sound`, `big_accepted_nat_firChain`, `big_accepted_nat_firChain_exists`,
   `big_accepted_nat_firChain_inlineFuse`)**:
   - Composes `Recheck.runFir` + `FirPassCompose.FirChain` + `BigNatChainBridge` (with automatic
     `checkReflEqProgramCtorBounded` clock discharge and optional `InlineFuse`) for ANY
     `Nat`/`BigNat`-returning Ix function.
5. **Grounded end-to-end claims (`big_accepted_grounded_nat_sameDenotation`,
   `big_accepted_grounded_nat`, `big_accepted_grounded_nat_model`, `big_accepted_grounded_nat_VSet`,
   `big_accepted_grounded_nat_defEq_eq`, `big_accepted_grounded_nat_firChain` + `_VSet`)**:
   - Composes all the way through `IxCCAiur.GroundCompose` to `IxCC.Correct.SameDenotation`,
     `Ix.Kernel.Cached.StrongModel`, and `Ix.Kernel.VSet.OmegaUniverses` for arbitrary-precision
     `Nat` outputs!
6. **Non-`BigNat` returns under `BigNatLower` (`big_accepted_word`, `big_accepted_word_u32`,
   `big_accepted_word_u64`, `big_accepted_enum`, plus `lp.exportIsBigNat.getD i false = false`
   variants covering both empty and non-empty plans)**.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
Every headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatClaim

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets (FieldCompatible isU64Val isU64Val_lt)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets
  (FieldCompatible64 fieldCompatible64_goldilocks isU32Val isU32Val_lt)
open IxCC.AiurBackend.TypedBackward
  (exportParamsOk typedLowerProgram_inv)
open IxCC.AiurBackend.Compose
open IxCC.AiurBackend.Claim
open IxCC.AiurBackend.Progress
open IxCC.AiurBackend.KernelPrimSpec
  (limbListEnum limbsVal LRep RepLimbs checkKernelPrimWorld)
open IxCC.AiurBackend.BigNatLower
  (BigRep BigNatPlan FastRepEnv lowerProgramWithBigNat exportIsBigNat_getElem?_iff)
open IxCC.AiurBackend.BigNatWholeProof
  (BVR BTVR BigLoweredWorld bigFast bigCoreProgram activePtrEqCands
   bigLoweredWorld_of_check bigLowerProgram_inv
   BVR_nat_inv BVR_natBig_inv BVR_ctor_inv
   BTVR_bigNat_inv BTVR_w8_inv BTVR_w16_inv BTVR_w32_inv BTVR_w64_inv
   BTVR_enum_inv BTVR_obj_inv
   typed_circuit_sound_big_goldilocks)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSoundRelative decodedTraceROM romValDepthBound groupedCircuitDepth
   big_circuit_source_backward_firChain_goldilocks
   big_circuit_source_sound_firChain_inlineFuse_goldilocks)
open IxCC.AiurBackend.FirPassCompose (FirChain firChain_exports_getElem?)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (unfusedWorld checkInlineFuseDriver U32WorldSpecBounded inlineFuseDepthBound)
open IxCC.AiurBackend.GroundCompose
  (GroundedFrontWitness StrongModelDenotesEqVSet groundedFrontWitness_of_checks
   groundCheck_spec natBasis_of_grounded exactDeclared_of_arity
   closedExpr_mkAppN_const_lits acceptedEnv_strongModel)

universe u w

/-! ## 1. Public Heap- and ROM-Decoded `BigNat` Representation (`BigNatResult`, `LimbsRomRel`) -/

/-- Value of a little-endian list of 64-bit limbs given as `List Nat`.
Coincides with `KernelPrimSpec.limbsVal` on `List UInt64` via `UInt64.toNat`. -/
def limbsValNat : List Nat → Nat
  | [] => 0
  | l :: ls => l + U64.base * limbsValNat ls

theorem limbsValNat_map_toNat : ∀ ls : List UInt64,
    limbsValNat (ls.map UInt64.toNat) = limbsVal ls
  | [] => rfl
  | l :: ls => by
    simp only [List.map_cons, limbsValNat, KernelPrimSpec.limbsVal_cons, limbsValNat_map_toNat ls]

/-- Convert a list of 64-bit natural limbs into `List UInt64`. -/
def natLimbsToU64 (limbs : List Nat) : List UInt64 :=
  limbs.map UInt64.ofNat

theorem natLimbsToU64_map_toNat : ∀ {limbs : List Nat},
    (∀ l ∈ limbs, l < 2 ^ 64) → (natLimbsToU64 limbs).map UInt64.toNat = limbs
  | [], _ => rfl
  | l :: ls, h => by
    have hl : l < 2 ^ 64 := h l List.mem_cons_self
    have htl := natLimbsToU64_map_toNat (fun m hm => h m (List.mem_cons_of_mem _ hm))
    unfold natLimbsToU64 at htl ⊢
    simp only [List.map_cons, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl, htl]

theorem limbsVal_natLimbsToU64 {limbs : List Nat} (h : ∀ l ∈ limbs, l < 2 ^ 64) :
    limbsVal (natLimbsToU64 limbs) = limbsValNat limbs := by
  rw [← limbsValNat_map_toNat, natLimbsToU64_map_toNat h]

/-- Public heap-decoded arbitrary-precision `BigNat` result: a little-endian list of 64-bit limbs
`limbs : List Nat` (each `< 2^64`), evaluating to `toNat = KernelPrimSpec.limbsVal toUInt64Limbs`. -/
structure BigNatResult where
  limbs : List Nat
  limbs_lt : ∀ l ∈ limbs, l < 2 ^ 64

/-- Convert a `BigNatResult` to `List UInt64`. -/
def BigNatResult.toUInt64Limbs (r : BigNatResult) : List UInt64 :=
  natLimbsToU64 r.limbs

/-- Mathematical `Nat` value denoted by a `BigNatResult` (`KernelPrimSpec.limbsVal r.toUInt64Limbs`). -/
def BigNatResult.toNat (r : BigNatResult) : Nat :=
  limbsVal r.toUInt64Limbs

/-- Construct a `BigNatResult` from a `List UInt64`. -/
def BigNatResult.ofUInt64Limbs (ls : List UInt64) : BigNatResult where
  limbs := ls.map UInt64.toNat
  limbs_lt := fun l hl => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl
    exact x.toNat_lt

theorem BigNatResult.toNat_eq_limbsValNat (r : BigNatResult) :
    r.toNat = limbsValNat r.limbs :=
  limbsVal_natLimbsToU64 r.limbs_lt

theorem BigNatResult.toUInt64Limbs_ofUInt64Limbs (ls : List UInt64) :
    (BigNatResult.ofUInt64Limbs ls).toUInt64Limbs = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [BigNatResult.ofUInt64Limbs, BigNatResult.toUInt64Limbs, natLimbsToU64,
      List.map_cons] at ih ⊢
    exact congrArg₂ List.cons UInt64.ofNat_toNat ih

theorem BigNatResult.toNat_ofUInt64Limbs (ls : List UInt64) :
    (BigNatResult.ofUInt64Limbs ls).toNat = limbsVal ls := by
  simp [BigNatResult.toNat, BigNatResult.toUInt64Limbs_ofUInt64Limbs]

/-- Canonical `Aiur.Value F` encoding of an 8-byte little-endian `UInt64` limb in a circuit ROM. -/
def u64RomVal {F : Type} [NatCast F] (x : UInt64) : Aiur.Value F :=
  .tuple ((List.range 8).map fun i => .field (((x.toNat / 256 ^ i) % 256 : Nat) : F))

/-- ROM-level representation of a `Lists::List<UInt64::U64>` multi-limb `BigNat`
stored in the public circuit `rom : Aiur.ROM F`, mirroring `KernelPrimSpec.LRep` on the heap. -/
inductive LimbsRomRel {F : Type} [Field F] (rom : Aiur.ROM F) :
    List UInt64 → Aiur.Value F → Prop where
  | nil {addr : F}
      (inRom : (addr, .construct limbListEnum "Nil" []) ∈ rom.entries) :
      LimbsRomRel rom [] (.ptr (.enum limbListEnum) addr)
  | cons {x : UInt64} {xs : List UInt64} {addr : F} {tailEnc : Aiur.Value F}
      (inRom : (addr, .construct limbListEnum "Cons" [u64RomVal x, tailEnc]) ∈ rom.entries)
      (tail : LimbsRomRel rom xs tailEnc) :
      LimbsRomRel rom (x :: xs) (.ptr (.enum limbListEnum) addr)

/-- Heap-chain decoding predicate for `BigNatResult`: `aiurVal` is a `Lists::List<UInt64::U64>`
linked list on `heap` holding `r.toUInt64Limbs`. -/
def BigNatResult.RepresentsHeap {F : Type} [Field F] (heap : Heap F)
    (aiurVal : SourceValue F) (r : BigNatResult) : Prop :=
  LRep heap r.toUInt64Limbs aiurVal

/-- Public ROM-chain decoding predicate for `BigNatResult`: `result` is a ROM pointer into `rom`
representing the linked list `r.toUInt64Limbs`. -/
def BigNatResult.RepresentsRom {F : Type} [Field F] (rom : Aiur.ROM F)
    (result : Aiur.Value F) (r : BigNatResult) : Prop :=
  LimbsRomRel rom r.toUInt64Limbs result

/-- Combined heap-and-ROM witness that `aiurVal` on `heap` represents both the public circuit
output `result` (via `Aiur.Represents rom heap aiurVal result`) and the decoded multi-limb
natural `r : BigNatResult` (via `LRep`, `LimbsRomRel`, and `RepLimbs`). -/
def BigNatResult.Decodes {F : Type} [Field F] (rom : Aiur.ROM F) (heap : Heap F)
    (aiurVal : SourceValue F) (result : Aiur.Value F) (r : BigNatResult) : Prop :=
  r.RepresentsHeap heap aiurVal ∧
  r.RepresentsRom rom result ∧
  Aiur.Represents rom heap aiurVal result ∧
  RepLimbs heap r.toNat aiurVal

theorem BigNatResult.RepresentsHeap.toRepLimbs {F : Type} [Field F] {heap : Heap F}
    {aiurVal : SourceValue F} {r : BigNatResult} (h : r.RepresentsHeap heap aiurVal) :
    RepLimbs heap r.toNat aiurVal :=
  ⟨r.toUInt64Limbs, h, rfl⟩

section RomLemmas

variable {F : Type} [Field F]

omit [Field F] in
private theorem represents_ptr_inv {rom : Aiur.ROM F} {h : Heap F}
    {ty : Aiur.Ty} {addr : Nat} {target : Value F}
    (hr : Aiur.Represents rom h (.ptr ty addr) target) :
    ∃ (stored : SourceValue F) (romAddr : F) (encoded : Value F),
      ty = stored.type ∧
      h[addr]? = some stored ∧
      (romAddr, encoded) ∈ rom.entries ∧
      Aiur.Represents rom h stored encoded ∧
      target = .ptr encoded.type romAddr := by
  generalize hs : (Value.ptr ty addr : SourceValue F) = s at hr
  cases hr with
  | field | tuple _ | construct _ => cases hs
  | ptr h1 h2 h3 =>
    obtain ⟨rfl, rfl⟩ := Value.ptr.inj hs
    exact ⟨_, _, _, rfl, h1, h2, h3, rfl⟩

omit [Field F] in
private theorem represents_field_list_inv {rom : Aiur.ROM F} {h : Heap F} :
    ∀ {xs : List F} {ys : List (Aiur.Value F)},
      List.Forall₂ (Aiur.Represents rom h) (xs.map (Value.field : F → SourceValue F)) ys →
      ys = xs.map Aiur.Value.field
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hd tl => by
    cases hd
    simp only [List.map_cons, represents_field_list_inv tl]

private theorem represents_repU64_inv {rom : Aiur.ROM F} {h : Heap F}
    {x : UInt64} {hv : SourceValue F} {enc : Aiur.Value F}
    (hU : RepU64 h x hv) (hRep : Aiur.Represents rom h hv enc) :
    enc = u64RomVal x := by
  rw [RepU64] at hU
  subst hU
  cases hRep with
  | tuple items =>
    have hmap :
        ((List.range 8).map fun i => (Value.field (((x.toNat / 256 ^ i) % 256 : Nat) : F) : SourceValue F)) =
        ((List.range 8).map fun i => (((x.toNat / 256 ^ i) % 256 : Nat) : F)).map
          (Value.field : F → SourceValue F) := by
      rw [List.map_map]; rfl
    rw [hmap] at items
    have hys := represents_field_list_inv items
    rw [hys, List.map_map]
    rfl

/-- Every heap-backed `Lists::List<UInt64::U64>` (`LRep`) represented in a circuit ROM
satisfies the ROM-level linked-list relation `LimbsRomRel`. -/
theorem limbsRomRel_of_lrep_represents {rom : Aiur.ROM F} {h : Heap F} :
    ∀ {ls : List UInt64} {aiurVal : SourceValue F} {result : Aiur.Value F},
      LRep h ls aiurVal →
      Aiur.Represents rom h aiurVal result →
      LimbsRomRel rom ls result
  | _, _, _, .nil cell, hRep => by
    obtain ⟨stored, romAddr, encoded, _, hAt, hInRom, hRepStored, rfl⟩ := represents_ptr_inv hRep
    rw [cell, Option.some.injEq] at hAt
    subst hAt
    cases hRepStored with
    | construct items =>
      cases items
      simpa [Value.type] using LimbsRomRel.nil hInRom
  | _, _, _, .cons cell headRep tailRep, hRep => by
    obtain ⟨stored, romAddr, encoded, _, hAt, hInRom, hRepStored, rfl⟩ := represents_ptr_inv hRep
    rw [cell, Option.some.injEq] at hAt
    subst hAt
    cases hRepStored with
    | construct items =>
      cases items with
      | cons hHead hRest =>
        cases hRest with
        | cons hTail hNil =>
          cases hNil
          have hHeadEq := represents_repU64_inv headRep hHead
          subst hHeadEq
          simpa [Value.type] using LimbsRomRel.cons hInRom (limbsRomRel_of_lrep_represents tailRep hTail)

private theorem eq_of_base256_digits : ∀ (k a b : Nat),
    a < 256 ^ k → b < 256 ^ k →
    (∀ i < k, (a / 256 ^ i) % 256 = (b / 256 ^ i) % 256) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, hd => by
    have h0 : a % 256 = b % 256 := by simpa using hd 0 (Nat.zero_lt_succ k)
    have hdiv : a / 256 = b / 256 :=
      eq_of_base256_digits k (a / 256) (b / 256)
        (Nat.div_lt_of_lt_mul (by rw [pow_succ'] at ha; exact ha))
        (Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hb; exact hb))
        (fun i hi => by
          have h := hd (i + 1) (Nat.succ_lt_succ hi)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h)
    omega

/-- Two `UInt64` limbs with equal 8-byte ROM encodings are equal over any `FieldCompatible F`. -/
theorem u64RomVal_inj (fc : FieldCompatible F) {a b : UInt64}
    (h : u64RomVal (F := F) a = u64RomVal (F := F) b) : a = b := by
  have hlist := Value.tuple.inj h
  have hbyte : ∀ i : Nat, i < 8 → (a.toNat / 256 ^ i) % 256 = (b.toNat / 256 ^ i) % 256 := by
    intro i hi
    have hget := congrArg (fun l => l[i]?) hlist
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq,
      Value.field.injEq] at hget
    exact fc.natCast_inj56
      (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) hget
  have ha : a.toNat < 256 ^ 8 := by
    have := a.toNat_lt
    have hpow : 2 ^ 64 = 256 ^ 8 := by decide
    omega
  have hb : b.toNat < 256 ^ 8 := by
    have := b.toNat_lt
    have hpow : 2 ^ 64 = 256 ^ 8 := by decide
    omega
  exact UInt64.toNat_inj.mp (eq_of_base256_digits 8 a.toNat b.toNat ha hb hbyte)

/-- On any valid (functional) ROM over a `FieldCompatible F`, `LimbsRomRel` is injective:
a public ROM pointer uniquely determines the decoded 64-bit limb list. -/
theorem limbsRomRel_inj (fc : FieldCompatible F) {rom : Aiur.ROM F} (hvalid : rom.Valid) :
    ∀ {ls₁ ls₂ : List UInt64} {result : Aiur.Value F},
      LimbsRomRel rom ls₁ result →
      LimbsRomRel rom ls₂ result →
      ls₁ = ls₂
  | _, _, _, .nil _, .nil _ => rfl
  | _, _, _, .nil inRom1, .cons inRom2 _ => by
    have hEq := Aiur.ROM.functional hvalid inRom1 inRom2 (by simp [Value.type])
    exact absurd (Value.construct.inj hEq).2.1 (by decide)
  | _, _, _, .cons inRom1 _, .nil inRom2 => by
    have hEq := Aiur.ROM.functional hvalid inRom1 inRom2 (by simp [Value.type])
    exact absurd (Value.construct.inj hEq).2.1 (by decide)
  | _, _, _, .cons inRom1 tl1, .cons inRom2 tl2 => by
    have hEq := Aiur.ROM.functional hvalid inRom1 inRom2 (by simp [Value.type])
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hEq
    obtain ⟨hwEq, htlEq⟩ := hEq
    subst htlEq
    rw [u64RomVal_inj fc hwEq, limbsRomRel_inj fc hvalid tl1 tl2]

/-- Every valid `WidthROM` decodes to a valid typed `Aiur.ROM` (`decodedTraceROM`). -/
theorem decodedTraceROM_valid [DecidableEq F]
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    {rom : Aiur.WidthROM F} (valid : rom.Valid) :
    (decodedTraceROM compiled rom).Valid :=
  Aiur.WireROM.decode_valid
    (rom.toWireROM_valid valid compiled.circuit.system.enums
      (Aiur.Circuit.Erasure.memoryTypes compiled.circuit.system))

end RomLemmas

/-! ## 2. Export Metadata & `lowerProgramWithBigNat` Helpers -/

/-- `lowerProgramWithBigNat` guarantees distinct constructor keys and distinct `Obj` constructor
names on both the empty-plan fast path and the non-empty `BigNat` path. -/
theorem bigLowerProgram_nodup {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram} {plan : BigNatPlan}
    (hlow : lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan)) :
    (P.ctors.map (·.key)).Nodup ∧ (objCtorNames P).Nodup := by
  cases hemp : plan.isEmpty with
  | true =>
    have htl := BigNatProof.lowerProgramWithBigNat_lowered_of_planEmpty hlow hemp
    exact ⟨(typedLowerProgram_inv htl).1, (typedLowerProgram_inv htl).2.1⟩
  | false =>
    have hinv := bigLowerProgram_inv hlow hemp
    exact ⟨hinv.2.2.1, hinv.2.2.2.1⟩

/-- If `lp.exportIsBigNat[i]? = some true`, then export `i`'s exact return representation is `.bigNat`. -/
theorem retBigRep_eq_bigNat_of_exportIsBigNat
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (hlow : lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    {i : Nat} {f : Fir.FunId} (hexp : P.exports[i]? = some f)
    (hbig : lp.exportIsBigNat[i]? = some true) :
    BigNatWholeProof.retBigRep cert plan (bigFast P cert) f = .bigNat :=
  (exportIsBigNat_getElem?_iff hlow hexp).mp hbig

/-- Helper converting `lp.exportIsBigNat[i]? = some false` to `lp.exportIsBigNat.getD i false = false`. -/
theorem exportIsBigNat_getD_false_of_some_false {bs : List Bool} {i : Nat}
    (h : bs[i]? = some false) : bs.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, h]

/-- If `lp.exportIsBigNat.getD i false = false` (covering BOTH `lp.exportIsBigNat[i]? = some false`
on non-empty plans and `lp.exportIsBigNat = []` on empty plans) and `lp.exportReps[i]? = some retR`,
then export `i`'s exact `BigRep` is `.base retR`. -/
theorem retBigRep_eq_base_of_getD_false
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan}
    (hlow : lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    {i : Nat} {f : Fir.FunId} (hexp : P.exports[i]? = some f)
    {retR : Rep}
    (hnotBig : lp.exportIsBigNat.getD i false = false)
    (hrepGet : lp.exportReps[i]? =
      some (BigNatWholeProof.retBigRep cert plan (bigFast P cert) f).toBaseRep)
    (hret : lp.exportReps[i]? = some retR) :
    BigNatWholeProof.retBigRep cert plan (bigFast P cert) f = .base retR := by
  have hneTrue : lp.exportIsBigNat[i]? ≠ some true := by
    intro htrue
    simp [List.getD_eq_getElem?_getD, htrue] at hnotBig
  have hne : BigNatWholeProof.retBigRep cert plan (bigFast P cert) f ≠ .bigNat :=
    fun h => hneTrue ((exportIsBigNat_getElem?_iff hlow hexp).mpr h)
  cases hr : BigNatWholeProof.retBigRep cert plan (bigFast P cert) f with
  | bigNat => exact absurd hr hne
  | base r =>
    rw [hr, BigRep.toBaseRep] at hrepGet
    rw [hrepGet, Option.some.injEq] at hret
    rw [hret]

/-! ## 3. Public Result Extractors (`result_bigNat`, `Word`, `Enum`, `Obj`) -/

section PublicResults

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- **Core `BigNat` heap-chain result decoder (`result_bigNat`, `S4-06`):**
given `BTVR P cert plan fast heap .bigNat v aiurVal` and `LRep heap limbs aiurVal`,
recovers `v = .lit (.nat (limbsVal limbs))` and `IxCC.Fir.obsV v = some (.nat (limbsVal limbs))`
with zero 56-bit cap. -/
theorem result_bigNat (fc : FieldCompatible F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {heap : Heap F} {v : Fir.Val} {aiurVal : SourceValue F} {limbs : List UInt64}
    (hbtvr : BTVR P cert plan fast heap .bigNat v aiurVal)
    (hlimbs : LRep heap limbs aiurVal) :
    v = .lit (.nat (limbsVal limbs)) ∧
    IxCC.Fir.obsV v = some (.nat (limbsVal limbs)) := by
  obtain ⟨n, rfl, hrep⟩ := BTVR_bigNat_inv hbtvr
  have hEq : n = limbsVal limbs :=
    BigNatProof.RepLimbs_heapValueEq_inj fc hrep ⟨limbs, hlimbs, rfl⟩ (.refl aiurVal)
  subst hEq
  exact ⟨rfl, obs_nat _⟩

omit [DecidableEq F] in
/-- **`BigNat` result decoder directly from `KernelPrimSpec.RepLimbs`.** -/
theorem result_bigNat_of_repLimbs (fc : FieldCompatible F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {heap : Heap F} {v : Fir.Val} {aiurVal : SourceValue F} {n : Nat}
    (hbtvr : BTVR P cert plan fast heap .bigNat v aiurVal)
    (hlimbs : RepLimbs heap n aiurVal) :
    v = .lit (.nat n) ∧ IxCC.Fir.obsV v = some (.nat n) := by
  obtain ⟨ls, hls, rfl⟩ := hlimbs
  exact result_bigNat fc hbtvr hls

omit [DecidableEq F] in
/-- **`BigNat` result decoder for a `BigNatResult` witness on the heap.** -/
theorem result_bigNat_heap (fc : FieldCompatible F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {heap : Heap F} {v : Fir.Val} {aiurVal : SourceValue F} {r : BigNatResult}
    (hbtvr : BTVR P cert plan fast heap .bigNat v aiurVal)
    (hr : r.RepresentsHeap heap aiurVal) :
    v = .lit (.nat r.toNat) ∧ IxCC.Fir.obsV v = some (.nat r.toNat) :=
  result_bigNat fc hbtvr hr

omit [DecidableEq F] in
/-- **Existential public-ROM `BigNat` result extraction:**
from `BTVR ... .bigNat v aiurVal` and `Aiur.Represents rom heap aiurVal result`, extracts a
`BigNatResult` satisfying `r.Decodes rom heap aiurVal result`, `v = .lit (.nat r.toNat)`,
and `IxCC.Fir.obsV v = some (.nat r.toNat)`. -/
theorem result_bigNat_exists
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {rom : Aiur.ROM F} {heap : Heap F} {v : Fir.Val} {aiurVal : SourceValue F}
    {result : Aiur.Value F}
    (hbtvr : BTVR P cert plan fast heap .bigNat v aiurVal)
    (hrep : Aiur.Represents rom heap aiurVal result) :
    ∃ r : BigNatResult,
      r.Decodes rom heap aiurVal result ∧
      v = .lit (.nat r.toNat) ∧
      IxCC.Fir.obsV v = some (.nat r.toNat) := by
  obtain ⟨n, rfl, ls, hls, rfl⟩ := BTVR_bigNat_inv hbtvr
  let r : BigNatResult := BigNatResult.ofUInt64Limbs ls
  have hromRel : LimbsRomRel rom ls result := limbsRomRel_of_lrep_represents hls hrep
  have hDec : r.Decodes rom heap aiurVal result := by
    refine ⟨?_, ?_, hrep, ?_⟩
    · simp only [BigNatResult.RepresentsHeap, r, BigNatResult.toUInt64Limbs_ofUInt64Limbs]
      exact hls
    · simp only [BigNatResult.RepresentsRom, r, BigNatResult.toUInt64Limbs_ofUInt64Limbs]
      exact hromRel
    · simp only [r, BigNatResult.toNat_ofUInt64Limbs]
      exact ⟨ls, hls, rfl⟩
  refine ⟨r, hDec, ?_, ?_⟩
  · simp [r, BigNatResult.toNat_ofUInt64Limbs]
  · simp [r, BigNatResult.toNat_ofUInt64Limbs, obs_nat]

omit [DecidableEq F] in
/-- **Deterministic public-ROM `BigNat` result decoder (`result_bigNat_rom`):**
on any valid ROM over `FieldCompatible F`, if `r : BigNatResult` decodes the public circuit
output (`r.RepresentsRom rom result`), then `v = .lit (.nat r.toNat)`,
`IxCC.Fir.obsV v = some (.nat r.toNat)`, and `r.Decodes rom heap aiurVal result`. -/
theorem result_bigNat_rom (fc : FieldCompatible F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {rom : Aiur.ROM F} (hvalid : rom.Valid)
    {heap : Heap F} {v : Fir.Val} {aiurVal : SourceValue F} {result : Aiur.Value F}
    {r : BigNatResult}
    (hbtvr : BTVR P cert plan fast heap .bigNat v aiurVal)
    (hrep : Aiur.Represents rom heap aiurVal result)
    (hrom : r.RepresentsRom rom result) :
    v = .lit (.nat r.toNat) ∧
    IxCC.Fir.obsV v = some (.nat r.toNat) ∧
    r.Decodes rom heap aiurVal result := by
  obtain ⟨n, rfl, ls, hls, rfl⟩ := BTVR_bigNat_inv hbtvr
  have hromLs : LimbsRomRel rom ls result := limbsRomRel_of_lrep_represents hls hrep
  have hEq : ls = r.toUInt64Limbs := limbsRomRel_inj fc hvalid hromLs hrom
  subst hEq
  exact ⟨rfl, obs_nat _, ⟨hls, hrom, hrep, ⟨_, hls, rfl⟩⟩⟩

omit [DecidableEq F] in
/-- **Unboxed single-field `Nat` result under `BTVR`** (`retR.isFieldNat = true`). -/
theorem result_big_fieldNat {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {heap : Heap F} {retR : Rep} {w : Fir.Val} {value : SourceValue F}
    {rom : Aiur.ROM F} {y : F}
    (hfn : retR.isFieldNat = true)
    (hbtvr : BTVR P cert plan fast heap (.base retR) w value)
    (hrep : Aiur.Represents rom heap value (.field y)) :
    ∃ n : Nat, n < natLimit ∧ w = .lit (.nat n) ∧ (n : F) = y := by
  obtain ⟨n, _, hn, rfl, rfl⟩ := hbtvr.fieldNat_inv (by simp [BigRep.isFieldNat, hfn])
  cases hrep
  exact ⟨n, hn, rfl, rfl⟩

omit [DecidableEq F] in
/-- **Field-represented fixed-width word result under `BTVR`** (`retR.isFieldNat = true`,
`retR.fieldBound ≤ width.size`). -/
theorem result_big_word_field {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {heap : Heap F} {retR : Rep} {width : Src.Width}
    {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F} {y : F}
    (hfn : retR.isFieldNat = true) (hbd : retR.fieldBound ≤ width.size)
    (hbtvr : BTVR P cert plan fast heap (.base retR) w value)
    (hrep : Aiur.Represents rom heap value (.field y)) :
    ∃ n : Nat, n < width.size ∧ n < natLimit ∧ w = .lit (.nat n) ∧ (n : F) = y := by
  obtain ⟨n, hsm, hlt, rfl, rfl⟩ := hbtvr.fieldNat_inv (by simp [BigRep.isFieldNat, hfn])
  cases hrep
  exact ⟨n, lt_of_lt_of_le hsm hbd, hlt, rfl, rfl⟩

omit [DecidableEq F] in
/-- **`UInt8` public result under `BTVR` (`.base .w8` → `.field y`).** -/
theorem result_big_word_u8 {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {heap : Heap F} {w : Fir.Val} {value : SourceValue F}
    {rom : Aiur.ROM F} {y : F}
    (hbtvr : BTVR P cert plan fast heap (.base .w8) w value)
    (hrep : Aiur.Represents rom heap value (.field y)) :
    ∃ u : UInt8, w = .lit (.nat u.toNat) ∧ (u.toNat : F) = y := by
  obtain ⟨n, hlt, rfl, rfl⟩ := BTVR_w8_inv hbtvr
  cases hrep
  let u : UInt8 := UInt8.ofNat n
  have hu : u.toNat = n := Nat.mod_eq_of_lt hlt
  exact ⟨u, by rw [hu], by rw [hu]⟩

omit [DecidableEq F] in
/-- **`UInt16` public result under `BTVR` (`.base .w16` → `.field y`).** -/
theorem result_big_word_u16 {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {heap : Heap F} {w : Fir.Val} {value : SourceValue F}
    {rom : Aiur.ROM F} {y : F}
    (hbtvr : BTVR P cert plan fast heap (.base .w16) w value)
    (hrep : Aiur.Represents rom heap value (.field y)) :
    ∃ u : UInt16, w = .lit (.nat u.toNat) ∧ (u.toNat : F) = y := by
  obtain ⟨n, hlt, rfl, rfl⟩ := BTVR_w16_inv hbtvr
  cases hrep
  let u : UInt16 := UInt16.ofNat n
  have hu : u.toNat = n := Nat.mod_eq_of_lt hlt
  exact ⟨u, by rw [hu], by rw [hu]⟩

omit [DecidableEq F] in
/-- **`UInt32` public result under `BTVR` (`.base .w32` → 4-byte tuple).** -/
theorem result_big_word_u32 {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {heap : Heap F} {w : Fir.Val} {value : SourceValue F}
    {rom : Aiur.ROM F} {b0 b1 b2 b3 : F}
    (hbtvr : BTVR P cert plan fast heap (.base .w32) w value)
    (hrep : Aiur.Represents rom heap value (.tuple [.field b0, .field b1, .field b2, .field b3])) :
    ∃ u : UInt32,
      w = .lit (.nat u.toNat) ∧
      isU32Val u.toNat value ∧
      value = .tuple [.field b0, .field b1, .field b2, .field b3] := by
  obtain ⟨n, hw, rfl⟩ := BTVR_w32_inv hbtvr
  have hlt : n < 2 ^ 32 := isU32Val_lt hw
  obtain ⟨n0, n1, n2, n3, h0, h1, h2, h3, hpack, hvEq⟩ := hw
  subst hvEq
  cases hrep with
  | tuple items =>
    cases items with | cons r0 t1 =>
    cases t1 with | cons r1 t2 =>
    cases t2 with | cons r2 t3 =>
    cases t3 with | cons r3 t4 =>
    cases t4
    cases r0; cases r1; cases r2; cases r3
    let u : UInt32 := UInt32.ofNat n
    have hu : u.toNat = n := Nat.mod_eq_of_lt hlt
    refine ⟨u, by rw [hu], ?_, rfl⟩
    rw [hu]
    exact ⟨n0, n1, n2, n3, h0, h1, h2, h3, hpack, rfl⟩

omit [DecidableEq F] in
/-- **`UInt64` public result under `BTVR` (`.base .w64` → 8-byte tuple).** -/
theorem result_big_word_u64 {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {heap : Heap F} {w : Fir.Val} {value : SourceValue F}
    {rom : Aiur.ROM F} {b0 b1 b2 b3 b4 b5 b6 b7 : F}
    (hbtvr : BTVR P cert plan fast heap (.base .w64) w value)
    (hrep : Aiur.Represents rom heap value
      (.tuple [.field b0, .field b1, .field b2, .field b3,
               .field b4, .field b5, .field b6, .field b7])) :
    ∃ u : UInt64,
      w = .lit (.nat u.toNat) ∧
      isU64Val u.toNat value ∧
      value = .tuple [.field b0, .field b1, .field b2, .field b3,
                      .field b4, .field b5, .field b6, .field b7] := by
  obtain ⟨n, hw, rfl⟩ := BTVR_w64_inv hbtvr
  have hlt : n < 2 ^ 64 := isU64Val_lt hw
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, h0, h1, h2, h3, h4, h5, h6, h7, hpack, hvEq⟩ := hw
  subst hvEq
  cases hrep with
  | tuple items =>
    cases items with | cons r0 t1 =>
    cases t1 with | cons r1 t2 =>
    cases t2 with | cons r2 t3 =>
    cases t3 with | cons r3 t4 =>
    cases t4 with | cons r4 t5 =>
    cases t5 with | cons r5 t6 =>
    cases t6 with | cons r6 t7 =>
    cases t7 with | cons r7 t8 =>
    cases t8
    cases r0; cases r1; cases r2; cases r3; cases r4; cases r5; cases r6; cases r7
    let u : UInt64 := UInt64.ofNat n
    have hu : u.toNat = n := Nat.mod_eq_of_lt hlt
    refine ⟨u, by rw [hu], ?_, rfl⟩
    rw [hu]
    exact ⟨n0, n1, n2, n3, n4, n5, n6, n7, h0, h1, h2, h3, h4, h5, h6, h7, hpack, rfl⟩

omit [DecidableEq F] in
/-- **Dedicated `E<ind>` enumeration result under `BTVR`.** -/
theorem result_big_enum {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} (hnd : (objCtorNames P).Nodup)
    {idx : Nat} {entry : Lam.CtorInfo} (hget : P.ctors[idx]? = some entry)
    {ind : Src.CId} {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F}
    (hbtvr : BTVR P cert plan fast heap (.base (.enum ind)) w value)
    (hrep : Aiur.Represents rom heap value
      (.construct (enumQName ind) (ctorNameOf idx entry.key) [])) :
    ∃ c, w = Fir.Val.ctor c [] ∧ c.key = entry.key := by
  cases hrep with
  | construct items =>
    cases items
    obtain ⟨_, c, idx', entry', _, _, hget', hkey', _, rfl, heq⟩ := BTVR_enum_inv hbtvr
    have hname : ctorNameOf idx' entry'.key = ctorNameOf idx entry.key := by
      rw [hkey']
      exact (Value.construct.inj heq).2.1.symm
    obtain ⟨_, hEntryEq⟩ := ctorNameOf_inj_of_nodup hnd hget' hget hname
    exact ⟨c, rfl, hkey'.symm.trans (congrArg Lam.CtorInfo.key hEntryEq)⟩

omit [DecidableEq F] in
/-- **Boxed `Obj::N(y)` result under `BTVR` (`.base .obj`).** -/
theorem result_big_obj_nat {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {heap : Heap F} {w : Fir.Val} {value : SourceValue F}
    {rom : Aiur.ROM F} {y : F}
    (hbtvr : BTVR P cert plan fast heap (.base .obj) w value)
    (hrep : Aiur.Represents rom heap value (.construct objQName "N" [.field y])) :
    ∃ n : Nat, n < natLimit ∧ w = .lit (.nat n) ∧ (n : F) = y := by
  cases hrep with
  | construct items =>
    cases items with
    | cons hd tl =>
      cases tl
      obtain ⟨n, hn, rfl, hx⟩ := BVR_nat_inv (BTVR_obj_inv hbtvr)
      subst hx
      cases hd
      exact ⟨n, hn, rfl, rfl⟩

omit [DecidableEq F] in
/-- **Boxed `Obj::BN(p)` arbitrary-precision `BigNat` result under `BTVR` (`.base .obj`).** -/
theorem result_big_obj_bigNat (fc : FieldCompatible F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan} {fast : FastRepEnv}
    {rom : Aiur.ROM F} (hvalid : rom.Valid)
    {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {pRes : Aiur.Value F}
    {r : BigNatResult}
    (hbtvr : BTVR P cert plan fast heap (.base .obj) w value)
    (hrep : Aiur.Represents rom heap value (.construct objQName "BN" [pRes]))
    (hrom : r.RepresentsRom rom pRes) :
    w = .lit (.nat r.toNat) ∧ IxCC.Fir.obsV w = some (.nat r.toNat) := by
  cases hrep with
  | construct items =>
    cases items with
    | cons hd tl =>
      cases tl
      obtain ⟨n, rfl, ls, hls, rfl⟩ := BVR_natBig_inv (BTVR_obj_inv hbtvr)
      have hromLs : LimbsRomRel rom ls pRes := limbsRomRel_of_lrep_represents hls hd
      have hEq : ls = r.toUInt64Limbs := limbsRomRel_inj fc hvalid hromLs hrom
      subst hEq
      exact ⟨rfl, obs_nat _⟩

omit [DecidableEq F] in
/-- **Boxed `Obj::<ctor>` nullary enumeration result under `BTVR` (`.base .obj`).** -/
theorem result_big_obj_enum {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} (hnd : (objCtorNames P).Nodup)
    {idx : Nat} {entry : Lam.CtorInfo} (hget : P.ctors[idx]? = some entry)
    {heap : Heap F} {w : Fir.Val} {value : SourceValue F} {rom : Aiur.ROM F}
    (hbtvr : BTVR P cert plan fast heap (.base .obj) w value)
    (hrep : Aiur.Represents rom heap value
      (.construct objQName (ctorNameOf idx entry.key) [])) :
    ∃ c, w = Fir.Val.ctor c [] ∧ c.key = entry.key := by
  cases hrep with
  | construct items =>
    cases items
    obtain ⟨c, fs, rfl, hkey, _, hfs⟩ := BVR_ctor_inv hnd hget (BTVR_obj_inv hbtvr)
    cases hfs
    exact ⟨c, rfl, hkey⟩

end PublicResults

/-! ## 4. Accepted Goldilocks Claims Exposing the Decoded Trace ROM (`AcceptedInRom`) -/

/-- **An accepted Goldilocks circuit claim exposing its decoded trace ROM `rom`:**
identical to `Claim.Accepted prepared i args result`, additionally exposing `rom = decodedTraceROM
compiled wrom` so pointer-linked public results such as `BigNat` (`Lists::List<UInt64::U64>`)
decode deterministically via `BigNatResult.RepresentsRom rom result`. -/
def AcceptedInRom {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (i : Nat) (rom : Aiur.ROM G) (args : List (SourceValue G)) (result : Aiur.Value G) : Prop :=
  ∃ (id : String → Except String Nat)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    (dcfg : Aiur.Optimized.Depth.Config)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (external : String)
    (entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances)
    (wrom : Aiur.WidthROM G)
    (wires : List (Aiur.WireValue G)) (output : Aiur.WireValue G)
    (root : Aiur.Circuit.Message G)
    (rows : List (Aiur.Circuit.WeightedRow G)),
    rom = decodedTraceROM compiled wrom ∧
    Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg ∧
    dcfg.bits ≤ 24 ∧
    plan.WellFormedActivation ∧
    prepared.find? external = some entry ∧
    entry.resolved.name = qualified (entryName i) ∧
    wrom.Valid ∧
    Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
    Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system
        ⟨entry.resolved.name, wires, output⟩ ∧
    root.channel ∉ dcfg.names ∧
    rows.length ≤ 2 ^ 39 ∧
    plan.checkMemo (Aiur.Circuit.Erasure.rawROM wrom) root rows = .ok () ∧
    Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args) ∧
    output.decode compiled.specialized.program.enums = some result

theorem AcceptedInRom.toAccepted {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {rom : Aiur.ROM G} {args : List (SourceValue G)} {result : Aiur.Value G}
    (acc : AcceptedInRom prepared i rom args result) :
    Accepted prepared i args result := by
  obtain ⟨id, compiled, physical, dcfg, plan, external, entry, wrom, wires, output, root, rows,
    _, certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound,
    checked, arguments, decoded⟩ := acc
  exact ⟨id, compiled, physical, dcfg, plan, external, entry, wrom, wires, output, root, rows,
    certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound,
    checked, arguments, decoded⟩

theorem accepted_exists_rom {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {args : List (SourceValue G)} {result : Aiur.Value G}
    (acc : Accepted prepared i args result) :
    ∃ rom : Aiur.ROM G, AcceptedInRom prepared i rom args result := by
  obtain ⟨id, compiled, physical, dcfg, plan, external, entry, wrom, wires, output, root, rows,
    certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound,
    checked, arguments, decoded⟩ := acc
  exact ⟨decodedTraceROM compiled wrom, id, compiled, physical, dcfg, plan, external, entry, wrom,
    wires, output, root, rows, rfl, certified, bits, activated, selected, hname, valid, signed,
    rooted, outside, bound, checked, arguments, decoded⟩

/-- **An accepted `BigNat`-lowered Goldilocks claim, read at the source (with stuck-source
disjunct),** discharging `BigLoweredWorld` purely from `checkTypedWorld` and
`checkKernelPrimWorld`. -/
theorem big_accepted_source_backward {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {rom : Aiur.ROM G} {args : List (SourceValue G)} {result : Aiur.Value G}
    (acc : AcceptedInRom prepared i rom args result) :
    ∃ (value : SourceValue G) (heap : Heap G) (ns : List Nat) (w : Fir.Val),
      rom.Valid ∧
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : G)) ∧
      lp.exportReps[i]? =
        some (BigNatWholeProof.retBigRep cert bigPlan (bigFast f.fir cert) g).toBaseRep ∧
      BTVR f.fir cert bigPlan (bigFast f.fir cert) heap
        (BigNatWholeProof.retBigRep cert bigPlan (bigFast f.fir cert) g) w value ∧
      Aiur.Represents rom heap value result ∧
      (f.Covered c (i, ns) →
        (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k = .ok v ∧
            Sem.Lang.ObsEq (S := CheckedProgram) (T := Fir.Program) v w) ∨
          ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, ns) k = .stuck) := by
  obtain ⟨id, compiled, physical, dcfg, planGrp, external, entry, wrom, wires, output, root, rows,
    rfl, certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound,
    checked, arguments, decoded⟩ := acc
  obtain ⟨value, heap, ns, k, w, hns, hargs, hrun, hrepGet, hbtvr, hrep⟩ :=
    typed_circuit_sound_big_goldilocks prepared
      (bigLoweredWorld_of_check fieldCompatible64_goldilocks hlow _ hTyped hKp)
      hbc hexpOk compiled physical certified bits planGrp activated selected hname hexp valid
      signed rooted outside bound checked arguments decoded
  exact ⟨value, heap, ns, w, decodedTraceROM_valid compiled valid, hns, hargs, hrepGet, hbtvr,
    hrep, fun hcov => source_of_fir_run hf hexp hrun hcov⟩

/-! ## 5. Arbitrary-Precision `BigNat` Claims (`big_accepted_nat*`) -/

/-- **Accepted arbitrary-precision `BigNat` claim, read at the source (with stuck-source disjunct,
`S4-06`):** when export `i` is lowered as `.bigNat` (`lp.exportIsBigNat[i]? = some true`) and the
public ROM output decodes to `r : BigNatResult` (`r.RepresentsRom rom result`), the source
evaluator on `as.map ZMod.val` returns `some (.nat r.toNat)` (with zero 56-bit cap) or is stuck. -/
theorem big_accepted_nat_backward {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    (hbig : lp.exportIsBigNat[i]? = some true)
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (acc : AcceptedInRom prepared i rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result)
    (hcov : f.Covered c (i, as.map ZMod.val)) :
    (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat r.toNat)) ∨
      ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .stuck := by
  obtain ⟨value, heap, ns, w, hvalid, hns, hargs, _, hbtvr, hrep, hsrc⟩ :=
    big_accepted_source_backward hf hbc hexpOk hlow prepared hTyped hKp hexp acc
  rw [retBigRep_eq_bigNat_of_exportIsBigNat hlow hexp hbig] at hbtvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨rfl, hobsNat, _⟩ :=
    result_bigNat_rom fieldCompatible64_goldilocks.toFieldCompatible hvalid hbtvr hrep hrom
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact Or.inl ⟨k, v, hrun, Eq.trans hobs hobsNat⟩
  · exact Or.inr ⟨k, hstuck⟩

/-- **Accepted arbitrary-precision `BigNat` claim, read at the source, under `Progress.NeverStuck`.** -/
theorem big_accepted_nat_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    (hbig : lp.exportIsBigNat[i]? = some true)
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (acc : AcceptedInRom prepared i rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result)
    (hcov : f.Covered c (i, as.map ZMod.val))
    (hp : NeverStuck ⟨f.src, f.checked⟩ (i, as.map ZMod.val)) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat r.toNat) := by
  rcases big_accepted_nat_backward hf hbc hexpOk hlow prepared hTyped hKp hexp hbig acc hrom
      hcov with h | ⟨k, hk⟩
  · exact h
  · exact absurd hk (hp k)

/-- **Accepted arbitrary-precision `BigNat` claim (`big_accepted_nat`), with NO escape disjunct**
(discharging `Progress.NeverStuck` from `Progress.checkShape`). -/
theorem big_accepted_nat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    (hbig : lp.exportIsBigNat[i]? = some true)
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (acc : AcceptedInRom prepared i rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result)
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat r.toNat) :=
  big_accepted_nat_sound hf hbc hexpOk hlow prepared hTyped hKp hexp hbig acc hrom hcov
    (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape))

/-- **Existential `Claim.Accepted` variant of `big_accepted_nat`:**
given a standard `Claim.Accepted`, extracts the decoded `r : BigNatResult` together with its
valid ROM witness `r.Decodes` and escape-free `SrcEval` observation `some (.nat r.toNat)`. -/
theorem big_accepted_nat_exists {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    (hbig : lp.exportIsBigNat[i]? = some true)
    {as : List G} {result : Aiur.Value G}
    (acc : Accepted prepared i (as.map Value.field) result)
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ (r : BigNatResult) (rom : Aiur.ROM G) (heap : Heap G) (value : SourceValue G),
      rom.Valid ∧
      r.Decodes rom heap value result ∧
      ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat r.toNat) := by
  obtain ⟨rom, accRom⟩ := accepted_exists_rom acc
  obtain ⟨value, heap, ns, w, hvalid, hns, hargs, _, hbtvr, hrep, hsrc⟩ :=
    big_accepted_source_backward hf hbc hexpOk hlow prepared hTyped hKp hexp accRom
  rw [retBigRep_eq_bigNat_of_exportIsBigNat hlow hexp hbig] at hbtvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨r, hDec, rfl, hobsNat⟩ := result_bigNat_exists hbtvr hrep
  have hp : NeverStuck ⟨f.src, f.checked⟩ (i, ns) :=
    neverStuck_of_checkShape (ns := ns) (by rw [← hvals, List.length_map]; exact hshape)
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact ⟨r, rom, heap, value, hvalid, hDec, k, v, hrun, Eq.trans hobs hobsNat⟩
  · exact absurd hstuck (hp k)

/-! ## 6. `FirChain` + `BigNatChainBridge` End-to-End `BigNat` Claims (`big_accepted_nat_firChain`) -/

/-- **General `FirChain` + `BigNatChainBridge` backward `BigNat` claim (with stuck-source disjunct):**
composes `Recheck.runFir` + `FirPassCompose.FirChain` + `BigNatChainBridge` (with automatic
`checkReflEqProgramCtorBounded` clock discharge) for ANY `BigNat`-returning Ix function. -/
theorem big_accepted_nat_firChain_backward
    {rcfg : Recheck.Config} {srcP : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[i]? = some f)
    (hbig : lp.exportIsBigNat[i]? = some true)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result)
    (hcov : front.Covered rc (i, as.map ZMod.val)) :
    (∃ k vSrc,
        Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok vSrc ∧
        Sem.Lang.obs (S := CheckedProgram) vSrc = some (.nat r.toNat)) ∨
      ∃ k, Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k =
        .stuck := by
  have hexp4 : P4.exports[i]? = some f := (firChain_exports_getElem? hc i).trans hexp0
  obtain ⟨value, heap, ns, _, v4, v0, hns, hargs, _, _, hbtvr, hrep, _, hrel, hsrc⟩ :=
    big_circuit_source_backward_firChain_goldilocks hf hc prepared lw hbc hexpOk hrefl compiled
      physical certified bits groupPlan activated selected hname hexp4 hplan hexp0 valid signed
      rooted outside hrows checked arguments decoded hBound hEmpty hfuel
  rw [lw.lowered.elim fun _ hlowE => retBigRep_eq_bigNat_of_exportIsBigNat hlowE hexp4 hbig]
    at hbtvr
  have hvalid : (decodedTraceROM compiled rom).Valid := decodedTraceROM_valid compiled valid
  obtain ⟨rfl, hobsNat, _⟩ :=
    result_bigNat_rom fieldCompatible64_goldilocks.toFieldCompatible hvalid hbtvr hrep hrom
  have hv0 : v0 = .lit (.nat r.toNat) := hrel.eq_of_lit
  subst hv0
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  rcases hsrc hcov with ⟨k, vSrc, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact Or.inl ⟨k, vSrc, hrun, Eq.trans hobs hobsNat⟩
  · exact Or.inr ⟨k, hstuck⟩

/-- **General `FirChain` + `BigNatChainBridge` escape-free `BigNat` claim under `NeverStuck`.** -/
theorem big_accepted_nat_firChain_sound
    {rcfg : Recheck.Config} {srcP : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[i]? = some f)
    (hbig : lp.exportIsBigNat[i]? = some true)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result)
    (hcov : front.Covered rc (i, as.map ZMod.val))
    (hp : NeverStuck ⟨front.src, front.checked⟩ (i, as.map ZMod.val)) :
    ∃ k vSrc,
      Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok vSrc ∧
      Sem.Lang.obs (S := CheckedProgram) vSrc = some (.nat r.toNat) := by
  rcases big_accepted_nat_firChain_backward hf hc prepared lw hbc hexpOk hrefl compiled physical
      certified bits groupPlan activated selected hname hplan hexp0 hbig valid signed rooted
      outside hrows checked arguments decoded hBound hEmpty hfuel hrom hcov with h | ⟨k, hk⟩
  · exact h
  · exact absurd hk (hp k)

/-- **General `FirChain` + `BigNatChainBridge` escape-free `BigNat` claim (`big_accepted_nat_firChain`,
`S4-06`):** composes `Recheck.runFir` + `FirPassCompose.FirChain` + `BigNatChainBridge` +
`Progress.checkShape` for ANY `Nat`/`BigNat`-returning Ix function with zero escape disjunct. -/
theorem big_accepted_nat_firChain
    {rcfg : Recheck.Config} {srcP : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[i]? = some f)
    (hbig : lp.exportIsBigNat[i]? = some true)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result)
    (hcov : front.Covered rc (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape front.src shapes i as.length = true) :
    ∃ k vSrc,
      Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok vSrc ∧
      Sem.Lang.obs (S := CheckedProgram) vSrc = some (.nat r.toNat) :=
  big_accepted_nat_firChain_sound hf hc prepared lw hbc hexpOk hrefl compiled physical certified
    bits groupPlan activated selected hname hplan hexp0 hbig valid signed rooted outside hrows
    checked arguments decoded hBound hEmpty hfuel hrom hcov
    (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape))

/-- **Full `FirChain` + `InlineFuse` + `BigNatChainBridge` escape-free `BigNat` claim:**
composes `Recheck.runFir` + `FirChain` + `InlineFuse` + `BigNat` + `Progress.checkShape`
for ANY `BigNat`-returning Ix function. -/
theorem big_accepted_nat_firChain_inlineFuse
    {rcfg : Recheck.Config} {srcP : Src.Program} {rc : Recheck.Cert}
    {front : Recheck.FrontFir} (hf : Recheck.runFir rcfg srcP rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (Fir.FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ f0 ∈ lpOrig.program.functions,
      BigNatWholeProof.isUnboundFnName (bindings.map Prod.fst) f0.name →
      f0 ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[i]? = some f)
    (hbig : lpOrig.exportIsBigNat[i]? = some true)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result)
    (hcov : front.Covered rc (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape front.src shapes i as.length = true) :
    ∃ k vSrc,
      Sem.Lang.run (⟨front.src, front.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok vSrc ∧
      Sem.Lang.obs (S := CheckedProgram) vSrc = some (.nat r.toNat) := by
  have hexp4 : P4.exports[i]? = some f := (firChain_exports_getElem? hc i).trans hexp0
  obtain ⟨value, heap, ns, _, v4, v0, hns, hargs, _, _, hbtvr, hrep, _, hrel, hsrc⟩ :=
    big_circuit_source_sound_firChain_inlineFuse_goldilocks hf hc prepared hlow hbc hexpOk hrefl
      hRunTier hRunSub hKp hdrv spec0 hBound hEmpty compiled physical certified bits groupPlan
      activated selected hname hexp4 hplan hexp0 valid signed rooted outside bound checked
      arguments decoded hfuel (fun ns hargs =>
        neverStuck_of_checkShape (ns := ns) (by
          have hlen : ns.length = as.length := by
            have := congrArg List.length hargs
            simp only [List.length_map] at this
            exact this.symm
          rw [hlen]; exact hshape))
  rw [retBigRep_eq_bigNat_of_exportIsBigNat hlow hexp4 hbig] at hbtvr
  have hvalid : (decodedTraceROM compiled rom).Valid := decodedTraceROM_valid compiled valid
  obtain ⟨rfl, hobsNat, _⟩ :=
    result_bigNat_rom fieldCompatible64_goldilocks.toFieldCompatible hvalid hbtvr hrep hrom
  have hv0 : v0 = .lit (.nat r.toNat) := hrel.eq_of_lit
  subst hv0
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨k, vSrc, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, vSrc, hrun, Eq.trans hobs hobsNat⟩

/-! ## 7. End-to-End Grounded `BigNat` Claims (`GroundCompose` → `SameDenotation` / `VSet`) -/

/-- **Core grounded `big_accepted_nat` → `IxCC.Correct.SameDenotation` (`S4-06`):**
composes `Recheck.runFir`, `IxCC.Correct.groundCheck`, `Progress.checkShapeCanonNat`, and
`big_accepted_nat` to prove that an accepted arbitrary-precision `BigNat` output `r : BigNatResult`
denotes the exact same set as the kernel root constant applied to the input literals in every
`Ix.Kernel.Model V k.acc.env` (with ZERO 56-bit cap on `r.toNat`!). -/
theorem big_accepted_grounded_nat_sameDenotation {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    (hbig : lp.exportIsBigNat[0]? = some true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hlen : as.length = abi.arity)
    (acc : AcceptedInRom prepared 0 rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
      (Grounding.litE r.toNat) := by
  obtain ⟨root', res, hroot', hres, -, hparams, hG, -⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hroot0 : f.src.roots[0]? = some (target, root') := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have hnat := natRootOk_of_checkShapeCanonNat hshape
  unfold SrcShape.natRootOk at hnat
  rw [hroot0] at hnat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
  have hresNat : Correct.resTy f.src root' = some .nat := GroundCompose.resTy_nat_of_resultTy hnat.2
  rw [hresNat] at hres
  cases hres
  have harity : (as.map ZMod.val).length = Correct.arityOf f.src root' := by
    rw [List.length_map, hlen]
    simp [Correct.Abi.arity, hparams]
  have hcov : f.Covered c (0, as.map ZMod.val) :=
    .inl (exactDeclared_of_arity hroot harity)
  obtain ⟨kSrc, val, hrun, hobs⟩ :=
    big_accepted_nat hf hbc hexpOk hlow prepared hTyped hKp hexp hbig acc hrom hcov
      (checkShape_of_checkShapeCanonNat hshape)
  obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
  obtain ⟨n, rfl⟩ := canonNat_of_checkShapeCanonNat hroot0
    (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) hsrc
  have hlitObs : Sem.Lang.obs (S := CheckedProgram)
      ((Lam.Erase.Input.ofProgram f.src f.checked, Src.Value.lit n) :
        Sem.Lang.Val CheckedProgram) = some (.nat n) := rfl
  rw [hlitObs] at hobs
  have hnr : n = r.toNat := by cases hobs; rfl
  subst hnr
  rw [← harity] at hG
  intro V _ M φ ρ
  exact hG.same M hsrc ⟨r.toNat, rfl⟩ φ ρ

/-- **End-to-end grounded `BigNat` theorem (`big_accepted_grounded_nat`, `S4-06`):**
composes `KernelFront.accept` + `Reading.build` + `Recheck.checkCanonicalRelevance` +
`Recheck.runFir` + `IxCC.Correct.groundCheck` + `Progress.checkShapeCanonNat` + `big_accepted_nat`
to conclude `GroundedFrontWitness`, target key agreement, and `IxCC.Correct.SameDenotation` at
arbitrary-precision `Grounding.litE r.toNat`. -/
theorem big_accepted_grounded_nat {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    (hbig : lp.exportIsBigNat[0]? = some true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hlen : as.length = abi.arity)
    (acc : AcceptedInRom prepared 0 rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE r.toNat) := by
  obtain ⟨root', -, hroot', -, hkey, -, -, -⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  exact ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey,
    big_accepted_grounded_nat_sameDenotation hf hbc hexpOk hlow prepared hTyped hKp hexp hbig
      hg hroot hlen acc hrom hshape⟩

/-- **Non-vacuous `(V : Type w) [Ix.Kernel.SetTheory V]` variant of `big_accepted_grounded_nat`.** -/
theorem big_accepted_grounded_nat_model (V : Type w) [Ix.Kernel.SetTheory V]
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    (hbig : lp.exportIsBigNat[0]? = some true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hlen : as.length = abi.arity)
    (acc : AcceptedInRom prepared 0 rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      ∃ sm : Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env,
        ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
          ∃ X,
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
                ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Grounding.litE r.toNat) X := by
  obtain ⟨hwit, -, hsame⟩ :=
    big_accepted_grounded_nat.{w} hacc hrd hcanonRel hf hbc hexpOk hlow prepared hTyped hKp hexp
      hbig hg hroot hlen acc hrom hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel V inp.kernel.acc
  exact ⟨hwit, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- **Concrete `Ix.Kernel.VSet.{u}` variant of `big_accepted_grounded_nat` (`S4-06`):**
eliminates the abstract `Ix.Kernel.SetTheory V` parameter completely under the explicit ω-chain
hypothesis `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem big_accepted_grounded_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    (hbig : lp.exportIsBigNat[0]? = some true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hlen : as.length = abi.arity)
    (acc : AcceptedInRom prepared 0 rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE r.toNat) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact big_accepted_grounded_nat_model Ix.Kernel.VSet.{u} hacc hrd hcanonRel hf hbc hexpOk hlow
    prepared hTyped hKp hexp hbig hg hroot hlen acc hrom hshape

/-- **Exact arbitrary-precision `Nat` equality against kernel `DefEq`:**
if an accepted `BigNat` circuit outputs `r : BigNatResult` and the kernel's `DefEq` reduces
the root application to `Grounding.litE n`, then literally `r.toNat = n`. -/
theorem big_accepted_grounded_nat_defEq_eq (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    (hbig : lp.exportIsBigNat[0]? = some true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hlen : as.length = abi.arity)
    (acc : AcceptedInRom prepared 0 rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true)
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n)) :
    r.toNat = n := by
  have hSame := big_accepted_grounded_nat_sameDenotation.{w} hf hbc hexpOk hlow prepared hTyped
    hKp hexp hbig hg hroot hlen acc hrom hshape
  obtain ⟨_, _, _, _, _, _, hG, _⟩ := groundCheck_spec hg
  have hN := natBasis_of_grounded hG
  have hR := Grounding.natRecStoredG_of_check hrec
  obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
  obtain ⟨X₁, hApp₁, hLit₁⟩ :=
    Grounding.defEq_denotes_exists sm
      (closedExpr_mkAppN_const_lits (Correct.keyMap k.rd root) (as.map ZMod.val))
      ⟨rfl, rfl⟩ hi₁ hi₂ hde (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
  obtain ⟨X₂, hApp₂, hLit₂⟩ := hSame V sm.model (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
  have hX : X₂ = X₁ := Ix.Kernel.Denotes_functional hApp₂ hApp₁
  subst hX
  exact Grounding.nat_denotes_inj sm.model hN hR hLit₂ hLit₁

/-- **End-to-end grounded `FirChain` + `BigNatChainBridge` `Nat` theorem:**
composes `KernelFront.accept` + `Reading.build` + `checkCanonicalRelevance` + `Recheck.runFir` +
`FirPassCompose.FirChain` + `BigNatChainBridge` + `groundCheck` + `checkShapeCanonNat` all the way
to `IxCC.Correct.SameDenotation` at arbitrary-precision `Grounding.litE r.toNat`. -/
theorem big_accepted_grounded_nat_firChain {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {rcfg : Recheck.Config} {inp : Recheck.Input} {rc : Recheck.Cert} {front : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance rcfg inp rc.table rc.relevance = true)
    (hf : Recheck.runFir rcfg inp.program rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {f : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName 0))
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[0]? = some f)
    (hbig : lp.exportIsBigNat[0]? = some true)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel front.src front.checked rc.relevance view target = .ok abi)
    (hroot : front.src.roots.head? = some (target, rootC))
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hlen : as.length = abi.arity)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat front.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits rcfg inp rc front ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd rootC) ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE r.toNat) := by
  obtain ⟨root', res, hroot', hres, hkey, hparams, hG, -⟩ := groundCheck_spec hg
  have hrr : root' = rootC := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hroot0 : front.src.roots[0]? = some (target, root') := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have hnat := natRootOk_of_checkShapeCanonNat hshape
  unfold SrcShape.natRootOk at hnat
  rw [hroot0] at hnat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
  have hresNat : Correct.resTy front.src root' = some .nat := GroundCompose.resTy_nat_of_resultTy hnat.2
  rw [hresNat] at hres
  cases hres
  have harity : (as.map ZMod.val).length = Correct.arityOf front.src root' := by
    rw [List.length_map, hlen]
    simp [Correct.Abi.arity, hparams]
  have hcov : front.Covered rc (0, as.map ZMod.val) :=
    .inl (exactDeclared_of_arity hroot harity)
  obtain ⟨kSrc, val, hrun, hobs⟩ :=
    big_accepted_nat_firChain hf hc prepared lw hbc hexpOk hrefl compiled physical certified bits
      groupPlan activated selected hname hplan hexp0 hbig valid signed rooted outside hrows checked
      arguments decoded hBound hEmpty hfuel hrom hcov (checkShape_of_checkShapeCanonNat hshape)
  obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
  obtain ⟨n, rfl⟩ := canonNat_of_checkShapeCanonNat hroot0
    (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) hsrc
  have hlitObs : Sem.Lang.obs (S := CheckedProgram)
      ((Lam.Erase.Input.ofProgram front.src front.checked, Src.Value.lit n) :
        Sem.Lang.Val CheckedProgram) = some (.nat n) := rfl
  rw [hlitObs] at hobs
  have hnr : n = r.toNat := by cases hobs; rfl
  subst hnr
  rw [← harity] at hG
  refine ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey, ?_⟩
  intro V _ M φ ρ
  exact hG.same M hsrc ⟨r.toNat, rfl⟩ φ ρ

/-- **Concrete `Ix.Kernel.VSet.{u}` variant of `big_accepted_grounded_nat_firChain`.** -/
theorem big_accepted_grounded_nat_firChain_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {rcfg : Recheck.Config} {inp : Recheck.Input} {rc : Recheck.Cert} {front : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance rcfg inp rc.table rc.relevance = true)
    (hf : Recheck.runFir rcfg inp.program rc = .ok front)
    {P1 P2 P3 P4 : Fir.Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : Key.CtorKey → Nat → Bool}
    {origOf : Array Fir.FunId}
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan} {bindings : List (Fir.FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {f : Fir.FunId}
    (hname : entry.resolved.name = qualified (entryName 0))
    (hplan : fuelPlan.get? f = none)
    (hexp0 : front.fir.exports[0]? = some f)
    (hbig : lp.exportIsBigNat[0]? = some true)
    {view : Correct.View} {target : Ixon.Address} {rootC : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel front.src front.checked rc.relevance view target = .ok abi)
    (hroot : front.src.roots.head? = some (target, rootC))
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hlen : as.length = abi.arity)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat front.src shapes 0 as.length = true) :
    GroundedFrontWitness.{u + 1} env limits rcfg inp rc front ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE r.toNat) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hwit, -, hsame⟩ :=
    big_accepted_grounded_nat_firChain.{u + 1} hacc hrd hcanonRel hf hc prepared lw hbc hexpOk
      hrefl compiled physical certified bits groupPlan activated selected hname hplan hexp0 hbig
      hg hroot valid hlen signed rooted outside hrows checked arguments decoded hBound hEmpty
      hfuel hrom hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} inp.kernel.acc
  exact ⟨hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-! ## 8. Non-`BigNat` Returns under `BigNatLower` (`Word` and `Enum` Claims) -/

/-- **Accepted fixed-width `Word` claim under `BigNatLower` (with stuck-source disjunct,
general empty-or-nonempty `lp.exportIsBigNat.getD i false = false` form).** -/
theorem big_accepted_word_backward_general {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} {width : Src.Width}
    (hnotBig : lp.exportIsBigNat.getD i false = false)
    (hret : lp.exportReps[i]? = some retR)
    (hfn : retR.isFieldNat = true) (hbd : retR.fieldBound ≤ width.size)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val)) :
    y.val < width.size ∧
      ((∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
          Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val)) ∨
        ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .stuck) := by
  obtain ⟨rom, accRom⟩ := accepted_exists_rom acc
  obtain ⟨value, heap, ns, w, _, hns, hargs, hrepGet, hbtvr, hrep, hsrc⟩ :=
    big_accepted_source_backward hf hbc hexpOk hlow prepared hTyped hKp hexp accRom
  rw [retBigRep_eq_base_of_getD_false hlow hexp hnotBig hrepGet hret] at hbtvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, hltW, hltN, rfl, hy⟩ := result_big_word_field hfn hbd hbtvr hrep
  have hval : y.val = n := by rw [← hy]; exact val_natCast_lt hltN
  refine ⟨by rw [hval]; exact hltW, ?_⟩
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact Or.inl ⟨k, v, hrun, by rw [hval]; exact Eq.trans hobs (obs_nat n)⟩
  · exact Or.inr ⟨k, hstuck⟩

/-- **Accepted fixed-width `Word` claim under `BigNatLower` (`big_accepted_word`, `S4-06`):**
decodes a non-`BigNat` field-represented word return (`lp.exportIsBigNat[i]? = some false` and
`lp.exportReps[i]? = some retR` with `retR.isFieldNat = true`, `retR.fieldBound ≤ width.size`),
proving `y.val < width.size` and escape-free `SrcEval` observation `some (.nat y.val)`. -/
theorem big_accepted_word {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} {width : Src.Width}
    (hnotBig : lp.exportIsBigNat[i]? = some false)
    (hret : lp.exportReps[i]? = some retR)
    (hfn : retR.isFieldNat = true) (hbd : retR.fieldBound ≤ width.size)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    y.val < width.size ∧
      ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) := by
  obtain ⟨hlt, hdisj⟩ := big_accepted_word_backward_general hf hbc hexpOk hlow prepared hTyped hKp
    hexp (exportIsBigNat_getD_false_of_some_false hnotBig) hret hfn hbd acc hcov
  refine ⟨hlt, ?_⟩
  rcases hdisj with h | ⟨k, hk⟩
  · exact h
  · exact absurd hk
      (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) k)

/-- **Accepted `UInt32` (4-byte tuple) claim under `BigNatLower`**, with NO escape disjunct. -/
theorem big_accepted_word_u32 {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    (hnotBig : lp.exportIsBigNat[i]? = some false)
    (hret : lp.exportReps[i]? = some .w32)
    {as : List G} {b0 b1 b2 b3 : G}
    (acc : Accepted prepared i (as.map Value.field)
      (.tuple [.field b0, .field b1, .field b2, .field b3]))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ u : UInt32,
      isU32Val u.toNat (.tuple [.field b0, .field b1, .field b2, .field b3] : SourceValue G) ∧
      ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat u.toNat) := by
  obtain ⟨rom, accRom⟩ := accepted_exists_rom acc
  obtain ⟨value, heap, ns, w, _, hns, hargs, hrepGet, hbtvr, hrep, hsrc⟩ :=
    big_accepted_source_backward hf hbc hexpOk hlow prepared hTyped hKp hexp accRom
  rw [retBigRep_eq_base_of_getD_false hlow hexp
    (exportIsBigNat_getD_false_of_some_false hnotBig) hrepGet hret] at hbtvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨u, rfl, hu32, hvEq⟩ := result_big_word_u32 hbtvr hrep
  rw [hvEq] at hu32
  have hp : NeverStuck ⟨f.src, f.checked⟩ (i, ns) :=
    neverStuck_of_checkShape (ns := ns) (by rw [← hvals, List.length_map]; exact hshape)
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact ⟨u, hu32, k, v, hrun, Eq.trans hobs (obs_nat u.toNat)⟩
  · exact absurd hstuck (hp k)

/-- **Accepted `UInt64` (8-byte tuple) claim under `BigNatLower`**, with NO escape disjunct. -/
theorem big_accepted_word_u64 {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    (hnotBig : lp.exportIsBigNat[i]? = some false)
    (hret : lp.exportReps[i]? = some .w64)
    {as : List G} {b0 b1 b2 b3 b4 b5 b6 b7 : G}
    (acc : Accepted prepared i (as.map Value.field)
      (.tuple [.field b0, .field b1, .field b2, .field b3,
               .field b4, .field b5, .field b6, .field b7]))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ u : UInt64,
      isU64Val u.toNat (.tuple [.field b0, .field b1, .field b2, .field b3,
                                .field b4, .field b5, .field b6, .field b7] : SourceValue G) ∧
      ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat u.toNat) := by
  obtain ⟨rom, accRom⟩ := accepted_exists_rom acc
  obtain ⟨value, heap, ns, w, _, hns, hargs, hrepGet, hbtvr, hrep, hsrc⟩ :=
    big_accepted_source_backward hf hbc hexpOk hlow prepared hTyped hKp hexp accRom
  rw [retBigRep_eq_base_of_getD_false hlow hexp
    (exportIsBigNat_getD_false_of_some_false hnotBig) hrepGet hret] at hbtvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨u, rfl, hu64, hvEq⟩ := result_big_word_u64 hbtvr hrep
  rw [hvEq] at hu64
  have hp : NeverStuck ⟨f.src, f.checked⟩ (i, ns) :=
    neverStuck_of_checkShape (ns := ns) (by rw [← hvals, List.length_map]; exact hshape)
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact ⟨u, hu64, k, v, hrun, Eq.trans hobs (obs_nat u.toNat)⟩
  · exact absurd hstuck (hp k)

/-- **Accepted dedicated-enum claim under `BigNatLower` (with stuck-source disjunct,
general empty-or-nonempty `lp.exportIsBigNat.getD i false = false` form).** -/
theorem big_accepted_enum_backward_general {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {ind : Src.CId}
    (hnotBig : lp.exportIsBigNat.getD i false = false)
    (hret : lp.exportReps[i]? = some (.enum ind))
    {as : List G} {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    (acc : Accepted prepared i (as.map Value.field)
      (.construct (enumQName ind) (ctorNameOf idx entry.key) []))
    (hcov : f.Covered c (i, as.map ZMod.val)) :
    (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.ctor cid [])) ∨
      ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .stuck := by
  obtain ⟨rom, accRom⟩ := accepted_exists_rom acc
  obtain ⟨value, heap, ns, w, _, hns, hargs, hrepGet, hbtvr, hrep, hsrc⟩ :=
    big_accepted_source_backward hf hbc hexpOk hlow prepared hTyped hKp hexp accRom
  rw [retBigRep_eq_base_of_getD_false hlow hexp hnotBig hrepGet hret] at hbtvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨ci, rfl, hci⟩ := result_big_enum (bigLowerProgram_nodup hlow).2 hget hbtvr hrep
  rcases hsrc hcov with ⟨k, v, hrun, hobs⟩ | ⟨k, hstuck⟩
  · exact Or.inl ⟨k, v, hrun, Eq.trans hobs (obs_ctor_nil (hci.trans hkey))⟩
  · exact Or.inr ⟨k, hstuck⟩

/-- **Accepted dedicated-enum claim under `BigNatLower` (`big_accepted_enum`, `S4-06`):**
decodes a non-`BigNat` dedicated `E<ind>` enumeration return (`lp.exportIsBigNat[i]? = some false`
and `lp.exportReps[i]? = some (.enum ind)`), with NO escape disjunct under `Progress.checkShape`. -/
theorem big_accepted_enum {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    (hbc : bigCoreProgram f.fir cert bigPlan = true)
    (hexpOk : exportParamsOk f.fir cert = true)
    (hlow : lowerProgramWithBigNat f.fir cert sched true profileRows = .ok (lp, bigPlan))
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hTyped : checkTypedWorld prepared.environment.source lp = true)
    (hKp : bigPlan.isEmpty = false → checkKernelPrimWorld prepared.environment.source = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {ind : Src.CId}
    (hnotBig : lp.exportIsBigNat[i]? = some false)
    (hret : lp.exportReps[i]? = some (.enum ind))
    {as : List G} {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    (acc : Accepted prepared i (as.map Value.field)
      (.construct (enumQName ind) (ctorNameOf idx entry.key) []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.ctor cid []) := by
  rcases big_accepted_enum_backward_general hf hbc hexpOk hlow prepared hTyped hKp hexp
      (exportIsBigNat_getD_false_of_some_false hnotBig) hret hget hkey acc hcov with h | ⟨k, hk⟩
  · exact h
  · exact absurd hk
      (neverStuck_of_checkShape (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) k)

/-! ## 9. Axiom Fences -/

/-- info: 'IxCC.AiurBackend.BigNatClaim.result_bigNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result_bigNat

/-- info: 'IxCC.AiurBackend.BigNatClaim.result_bigNat_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result_bigNat_exists

/-- info: 'IxCC.AiurBackend.BigNatClaim.result_bigNat_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result_bigNat_rom

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_nat_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_nat_backward

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_nat

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_nat_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_nat_exists

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_nat_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_nat_firChain

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_nat_firChain_inlineFuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_nat_firChain_inlineFuse

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_grounded_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_grounded_nat

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_grounded_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_grounded_nat_VSet

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_grounded_nat_defEq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_grounded_nat_defEq_eq

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_grounded_nat_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_grounded_nat_firChain

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_grounded_nat_firChain_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_grounded_nat_firChain_VSet

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_word

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_word_u32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_word_u32

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_word_u64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_word_u64

/-- info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_accepted_enum

end IxCC.AiurBackend.BigNatClaim
