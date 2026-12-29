import IxCCAiur.StreamElimStageBMirrors
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.StreamElimStageB

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo Val)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower
  (Expr Pat Fn funName qualified qualifyName qualifyExpr qualifyExprF qualifyTy
   vE litE addE subE callE letE matchE seqE natLimit isPlainExpr isPlainList
   hasDoubleColon moduleName)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets (WorldHasFn FieldCompatible)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN)
open IxCC.AiurBackend.TypedRep (Rep dataName dataQName dataIsPtr scanFeatures)
open IxCC.AiurBackend.TypedBackward (TVR)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (BigLoweredWorld BTVR BTVRs bigFast paramBigReps retBigRep RelClockBound)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.Blake3Spec (byteStreamEnum)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListDesc DataByteListRel)
open IxCC.AiurBackend.CompressionIntrinsics
  (canElimByteList rewriteByteListFn ByteListAbsTy absTyOfLower absTyOfLowerList isProgQualified)
open IxCC.AiurBackend.CompressionIntrinsicsProof (StreamValRel)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.StreamElimBridge
  (ValNoStreamOrD ValHasAbsTy2 ShadowValRel ShadowHeap
   U8FromFieldSpec u8FromFieldSpec_of_check checkU8FromFieldMap
   enumClosureNoD computeNoDEnums absTyNoDClosed absTyNoDClosedList)
open IxCC.AiurBackend.BoundLink (DigestWordsLayout)
open IxCC.AiurBackend.CodecBytesBoundSound
  (BigBoundHookBelow BigBoundSoundRelativeBelow BigSlotBridge
   DigestWordsInLayout ParseTagNLayout ParseAddrWordsLayout
   ParseBytesLayout SkipResLayout DataByteListLayout
   StreamInBridge StreamOutBridge firDigestWordsNat unpackDigestWordsBody
   wrapWords8Body mkTagResultBody)

private def mulE (a b : Expr) : Expr := .binary .mul a b

open private evalExprN_var_inv_sb evalExprN_tuple2_inv_sb evalExprN_tuple3_inv_sb evalExprN_tuple4_inv_sb evalExprN_tuple5_inv_sb isCodecPure_map popSOneE_build_cons popVarsOk_cons from IxCCAiur.StreamElimStageBComb
open private vCodecWorld_hasFn_read_u64_le vCodecWorld_hasFn_read_tag_u64_add vCodecWorld_hasFn_read_tag_wide vCodecWorld_hasFn_read_tag_tail vCodecWorld_hasFn_read_tag0 vCodecWorld_hasFn_read_tag2 vCodecWorld_hasFn_read_tag4 vCodecWorld_hasFn_read_addr32 vCodecWorld_hasFn_skip_bytes_n vCodecWorld_hasFn_read_bytes_slice from IxCCAiur.StreamElimStageBMirrors

section VCodecMirrors

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 2.3 Backward `TVR` Soundness of All 10 Virtual `DataByteList` `IxCodec` Mirrors
(Works on arbitrary `DataByteListLayout` `List Nat` tails without traversing untouched tails!) -/

/-- Exact `List Nat` view of a `Fir.Val` byte list up to `CtorKey` (matches `Wire.ByteList`). -/
inductive FirNatListVal (kNil kCons : IxCC.Key.CtorKey) : List Nat → Val → Prop where
  | nil {c : CtorInfo} (hk : c.key = kNil) : FirNatListVal kNil kCons [] (.ctor c [])
  | cons {c : CtorInfo} (hk : c.key = kCons) {n : Nat} {ns : List Nat} {tl : Val}
      (htl : FirNatListVal kNil kCons ns tl) :
      FirNatListVal kNil kCons (n :: ns) (.ctor c [.lit (.nat n), tl])

/-- Canonical `Fir.Val` list built from `List Nat` using `(cNil, cCons)`. -/
def firNatByteList (cNil cCons : CtorInfo) : List Nat → Val
  | [] => .ctor cNil []
  | n :: rest => .ctor cCons [.lit (.nat n), firNatByteList cNil cCons rest]

theorem firNatByteList_firNatListVal (cNil cCons : CtorInfo) :
    ∀ ns : List Nat, FirNatListVal cNil.key cCons.key ns (firNatByteList cNil cCons ns)
  | [] => .nil rfl
  | _ :: rest => .cons rfl (firNatByteList_firNatListVal cNil cCons rest)

theorem firNatListVal_det {kNil kCons : IxCC.Key.CtorKey} :
    ∀ {ns1 ns2 : List Nat} {v : Val},
      FirNatListVal kNil kCons ns1 v → FirNatListVal kNil kCons ns2 v → ns1 = ns2
  | [], [], _, .nil _, .nil _ => rfl
  | [], _ :: _, _, .nil _, h => nomatch h
  | _ :: _, [], _, h, .nil _ => nomatch h
  | _ :: _, _ :: _, _, .cons _ ht1, .cons _ ht2 =>
    congrArg (_ :: ·) (firNatListVal_det ht1 ht2)

/-- Pure `List Nat` reference decoders matching `CodecPrimSpec.decode*` on `bs.map UInt8.toNat`
and matching `Wire.parse*` on arbitrary `ByteList` (`List Nat`) tails. -/
def decodeU64LENat : Nat → List Nat → Option (Nat × List Nat)
  | 2, b0 :: b1 :: rest => some (b0 + 256 * b1, rest)
  | 3, b0 :: b1 :: b2 :: rest => some (b0 + 256 * b1 + 65536 * b2, rest)
  | 4, b0 :: b1 :: b2 :: b3 :: rest =>
    some (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3, rest)
  | 8, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    some (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
          4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 +
          natLimit * b7, rest)
  | _, _ => none

def decodeTagNWideNat (c h : Nat) (ns : List Nat) : Option (Nat × List Nat) :=
  match c with
  | 0 => (decodeU64LENat 2 ns).map fun (x, r) => (CodecPrimSpec.tagR2 h + x, r)
  | 1 => (decodeU64LENat 3 ns).map fun (x, r) => (CodecPrimSpec.tagR3 h + x, r)
  | 2 => (decodeU64LENat 4 ns).map fun (x, r) => (CodecPrimSpec.tagR4 h + x, r)
  | 3 =>
    match decodeU64LENat 8 ns with
    | some (x, r) =>
      if CodecPrimSpec.tagR5 h + x < CodecPrimSpec.u64Limit then
        some (CodecPrimSpec.tagR5 h + x, r)
      else none
    | none => none
  | _ => none

def decodeTagNTailNat (q h : Nat) (ns : List Nat) : Option (Nat × List Nat) :=
  if q < h then
    match ns with
    | [] => none
    | lo :: rest => some (CodecPrimSpec.tagR1 h + 256 * q + lo, rest)
  else
    decodeTagNWideNat (q - h) h ns

/-- Bounds for complete reads only. The eight-byte case needs both the low
word and the total, even when adding the rung overflows. -/
def TagWordBounds (k : Nat) (ns : List Nat) : Prop :=
  ∀ x r, decodeU64LENat k ns = some (x,r) → x < 4294967296

def TagWideBounds (c : Nat) (ns : List Nat) : Prop :=
  match c with
  | 0 => TagWordBounds 2 ns
  | 1 => TagWordBounds 3 ns
  | 2 => TagWordBounds 4 ns
  | 3 => ∀ x r, decodeU64LENat 8 ns = some (x,r) →
    x < 18446744073709551616 ∧ TagWordBounds 4 ns
  | _ => True

def TagTailBounds (q h : Nat) (ns : List Nat) : Prop :=
  if q < h then ∀ b t, ns = b :: t → b < 256 else TagWideBounds (q - h) ns

def TagN0Bounds : List Nat → Prop
  | [] => True
  | b :: rest => b < 256 ∧ (¬ b < 128 → TagTailBounds (b - 128) 64 rest)

def TagN2Bounds : List Nat → Prop
  | [] => True
  | b :: rest => b < 256 ∧ (¬ b % 64 < 32 → TagTailBounds (b % 64 - 32) 16 rest)

def TagN4Bounds : List Nat → Prop
  | [] => True
  | b :: rest => b < 256 ∧ (¬ b % 16 < 8 → TagTailBounds (b % 16 - 8) 4 rest)

def decodeTagN0Nat : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest =>
    if b < 128 then some (b, rest)
    else decodeTagNTailNat (b - 128) 64 rest

def decodeTagN2Nat : List Nat → Option (Nat × Nat × List Nat)
  | [] => none
  | b :: rest =>
    let flag := b / 64
    let payload := b % 64
    if payload < 32 then some (flag, payload, rest)
    else (decodeTagNTailNat (payload - 32) 16 rest).map fun (v, r) => (flag, v, r)

def decodeTagN4Nat : List Nat → Option (Nat × Nat × List Nat)
  | [] => none
  | b :: rest =>
    let flag := b / 16
    let payload := b % 16
    if payload < 8 then some (flag, payload, rest)
    else (decodeTagNTailNat (payload - 8) 4 rest).map fun (v, r) => (flag, v, r)

def decodeAddr32Nat : List Nat → Option (List Nat × List Nat)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 ::
    b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 ::
    b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: rest =>
    some ([ b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
          , b4 + 256 * b5 + 65536 * b6 + 16777216 * b7
          , b8 + 256 * b9 + 65536 * b10 + 16777216 * b11
          , b12 + 256 * b13 + 65536 * b14 + 16777216 * b15
          , b16 + 256 * b17 + 65536 * b18 + 16777216 * b19
          , b20 + 256 * b21 + 65536 * b22 + 16777216 * b23
          , b24 + 256 * b25 + 65536 * b26 + 16777216 * b27
          , b28 + 256 * b29 + 65536 * b30 + 16777216 * b31 ], rest)
  | _ => none

omit [DecidableEq F] in
/-- Structural decomposition of any `TVR P cert (scanFeatures P) h (.data dByte) fv w` into
`FirNatListVal`. -/
theorem TVR_dataByteList_exists_natList {P : Program} {cert : ShapeCert}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons) :
    ∀ {h : Heap F} {fv : Val} {w : SourceValue F},
      TypedBackward.TVR P cert (scanFeatures P) h (.data dByte) fv w →
      ∃ ns : List Nat, FirNatListVal cNil.key cCons.key ns fv := by
  intro h fv w htvr
  obtain ⟨D', c', fl', _, _, fs, ws, hd', hc', _, _, _, _, hfs, hfv, _⟩ :=
    TypedBackward.TVR_data_noPtr_inv L.hnoPtr htvr
  rw [L.hdata, Option.some.injEq] at hd'; subst hd'
  rcases L.hTwoCtors c'.key fl' hc' with ⟨hkNil, rfl⟩ | ⟨hkCons, rfl⟩
  · cases hfs; rw [hfv]; exact ⟨[], .nil hkNil⟩
  · cases hfs with
    | @consInline _ _ _ vHd _ wHd _ _ hHd hTl =>
      cases hTl with
      | @consPtr _ _ _ vTl _ addr wTl _ _ _ hTailTVR hNil =>
        cases hNil
        have hHdNat : ∃ n : Nat, vHd = .lit (.nat n) := by
          rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
          · rw [h8] at hHd; obtain ⟨n, _, rfl, _⟩ := TypedBackward.TVR_w8_inv hHd; exact ⟨n, rfl⟩
          · rw [hNat] at hHd; obtain ⟨n, _, _, rfl, _⟩ := TypedBackward.TVR_nat_inv hHd; exact ⟨n, rfl⟩
        obtain ⟨n, rfl⟩ := hHdNat
        rw [L.hTailRep] at hTailTVR
        have hsz : sizeOf vTl < sizeOf fv := by rw [hfv]; simp; omega
        obtain ⟨ns, hns⟩ := TVR_dataByteList_exists_natList L hTailTVR
        rw [hfv]; exact ⟨n :: ns, .cons hkCons hns⟩
      | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
    | consPtr hp _ _ _ =>
      rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
      · rw [h8] at hp; cases hp
      · rw [hNat] at hp; cases hp
termination_by _ fv _ _ => sizeOf fv
decreasing_by exact hsz

/-- Direct `TVR` inversion of `popDOneF` on any `DataByteListLayout` (zero assumptions on
`P.ctors` key uniqueness!). -/
theorem popDOneF_inv_tvr {P : Program} {cert : ShapeCert} {wD : World F}
    {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    {locD : Environment F Nat} {curVar bVar rVar : String}
    {failD contD : Aiur.Generic.Expr F} {hD hD' : Heap F}
    {fv : Val} {wD0 rD : SourceValue F}
    (hbNotV : (!strHasPrefix "_v_" bVar) = true)
    (hcur : locD.find? (·.1 == curVar) = some (curVar, wD0))
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wD0)
    (ev : EvalExprN wD depth [] locD (popDOneF d (.var curVar) bVar rVar failD contD) hD rD hD') :
    (∃ c, fv = .ctor c [] ∧ c.key = cNil.key ∧
      EvalExprN wD depth [] locD failD hD rD hD') ∨
    (∃ c n addr vTl wTl,
      fv = .ctor c [.lit (.nat n), vTl] ∧ c.key = cCons.key ∧ n < natLimit ∧
      TypedBackward.TVR P cert (scanFeatures P) hD
        (TypedRep.repOf P cert (scanFeatures P) L.shHead) (.lit (.nat n)) (.field (n : F)) ∧
      hD[addr]? = some wTl ∧
      TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vTl wTl ∧
      EvalExprN wD depth []
        ((rVar, wTl) :: (bVar, .field (n : F)) ::
         ("_v_p", .ptr (.enum (dataQName dByte)) addr) :: locD)
        contD hD rD hD') := by
  unfold popDOneF at ev
  rw [hqD, hnilD, hconsD] at ev
  obtain ⟨vx, _, _, _, evX, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv ev
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hcur evX
  have hctor : constructorName [] (.named (dataQName dByte) []) = dataQName dByte := by
    simp [constructorName, Generic.Ty.toCore, Instance.symbol]
  obtain ⟨D', c', fl', idx', e', fs, ws, hd', hc', _, _, _, _, hfs, rfl, rfl⟩ :=
    TypedBackward.TVR_data_noPtr_inv L.hnoPtr htvr
  rw [L.hdata, Option.some.injEq] at hd'; subst hd'
  rcases L.hTwoCtors c'.key fl' hc' with ⟨hkNil, rfl⟩ | ⟨hkCons, rfl⟩
  · cases hfs
    rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨_, hsel2⟩
    · simp only [World.matchPattern, matchPatternWith, hctor, bne_self_eq_false, Bool.false_or,
        List.length_nil, Bool.or_false] at hm
      split at hm
      · simp at hm
      · simp [matchListWith] at hm; subst hm
        exact Or.inl ⟨c', rfl, hkNil, by simpa using evArm⟩
    · exfalso
      rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, _⟩ | ⟨_, hsel3⟩
      · simp [World.matchPattern, matchPatternWith, hctor] at hm2
      · exact Blake3Spec.selectArm_nil_inv hsel3
  · cases hfs with
    | @consInline _ _ _ vHd _ wHd _ _ hHd hTl =>
      cases hTl with
      | @consPtr _ _ _ _ _ addr wTl _ _ hat hTailTVR hNil =>
        cases hNil
        have hHdNat : ∃ n : Nat, n < natLimit ∧ vHd = .lit (.nat n) ∧ wHd = .field (n : F) := by
          rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
          · rw [h8] at hHd
            obtain ⟨n, hlt, rfl, rfl⟩ := TypedBackward.TVR_w8_inv hHd
            exact ⟨n, by unfold natLimit; omega, rfl, rfl⟩
          · rw [hNat] at hHd
            obtain ⟨n, _, hlt, rfl, rfl⟩ := TypedBackward.TVR_nat_inv hHd
            exact ⟨n, hlt, rfl, rfl⟩
        obtain ⟨n, hnLt, rfl, rfl⟩ := hHdNat
        rw [L.hTailRep] at hTailTVR
        rcases Blake3Spec.selectArm_cons_inv hsel with ⟨hm1, _⟩ | ⟨_, hsel2⟩
        · exfalso; simp [World.matchPattern, matchPatternWith, hctor] at hm1
        · rcases Blake3Spec.selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨_, hsel3⟩
          · simp only [World.matchPattern, matchPatternWith, hctor, bne_self_eq_false,
              Bool.false_or, List.length_cons, List.length_nil, Bool.or_false] at hm2
            split at hm2
            · simp at hm2
            · simp [matchListWith, matchPatternWith] at hm2; subst hm2
              have hTy : wTl.type = .enum (dataQName dByte) := by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
                  TypedBackward.TVR_data_noPtr_inv L.hnoPtr hTailTVR
                simp
              rw [hTy] at evArm
              obtain ⟨vLoad, _, evLoad, evCont⟩ := Backward.evalExprN_let_bind_inv (by simpa using evArm)
              obtain ⟨vP, evVP, hld⟩ := Backward.evalExprN_load_inv evLoad
              have hbNeVP : (bVar == "_v_p") = false := by
                rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hbNotV
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evVP (by simp [hbNeVP]; rfl)
              simp [loadValue, hat, hTy, bind, Except.bind, pure, Except.pure] at hld
              subst hld
              exact Or.inr ⟨c', n, addr, _, wTl, rfl, hkCons, hnLt, hHd, hat, hTailTVR, evCont⟩
          · exfalso; exact Blake3Spec.selectArm_nil_inv hsel3
      | consInline hnp _ _ => rw [L.hTailRep, L.hTailPtr] at hnp; cases hnp
    | consPtr hp _ _ _ =>
      rcases L.hHeadRep with h8 | ⟨_, _, hNat⟩
      · rw [h8] at hp; cases hp
      · rw [hNat] at hp; cases hp

/-- Direct `TVR` inversion of `popDBytesF` on any `DataByteListLayout`, returning either EOF
(`ns.length < bVars.length`) or the exact `bVars.length` popped `Nat`s + untouched `TVR` tail! -/
theorem popDBytesF_inv_tvr {P : Program} {cert : ShapeCert} {wD : World F}
    {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    {failD contD : Aiur.Generic.Expr F} :
    ∀ {bVars : List String} {curVar restVar : String}
      {locD : Environment F Nat} {hD hD' : Heap F} {ns : List Nat}
      {fv : Val} {wD0 rD : SourceValue F},
      (!strHasPrefix "_v_" curVar) = true →
      popVarsOk bVars restVar = true →
      locD.find? (·.1 == curVar) = some (curVar, wD0) →
      FirNatListVal cNil.key cCons.key ns fv →
      TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wD0 →
      EvalExprN wD depth [] locD (popDBytesF d failD bVars (.var curVar) restVar contD) hD rD hD' →
      (ns.length < bVars.length ∧
        ∃ locD',
          (∀ x, (!strHasPrefix "_v_" x) = true → x ∉ bVars →
            (∀ b ∈ bVars.dropLast, x ≠ b ++ "_r") → x ≠ restVar →
            locD'.find? (·.1 == x) = locD.find? (·.1 == x)) ∧
          EvalExprN wD depth [] locD' failD hD rD hD') ∨
      (∃ (popped restNs : List Nat) (vRest : Val) (wRest : SourceValue F) (locD' : Environment F Nat),
        ns = popped ++ restNs ∧
        FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        List.Forall₂ (fun nm x =>
          x < natLimit ∧
          TypedBackward.TVR P cert (scanFeatures P) hD
            (TypedRep.repOf P cert (scanFeatures P) L.shHead) (.lit (.nat x)) (.field (x : F)) ∧
          locD'.find? (·.1 == nm) = some (nm, .field (x : F))) bVars popped ∧
        (∀ x, (!strHasPrefix "_v_" x) = true → x ∉ bVars →
          (∀ b ∈ bVars.dropLast, x ≠ b ++ "_r") → x ≠ restVar →
          locD'.find? (·.1 == x) = locD.find? (·.1 == x)) ∧
        locD'.find? (·.1 == restVar) = some (restVar, wRest) ∧
        EvalExprN wD depth [] locD' contD hD rD hD')
  | [], curVar, restVar, locD, hD, hD', ns, fv, wD0, rD, _, _, hcur, hNL, htvr, ev => by
    simp only [popDBytesF] at ev
    obtain ⟨vC, _, evC, evBody⟩ := Backward.evalExprN_let_bind_inv ev
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hcur evC
    exact Or.inr ⟨[], ns, fv, wD0, (restVar, wD0) :: locD, rfl, hNL, htvr, .nil,
      fun x _ _ _ hxR => by simp [beq_eq_false_iff_ne.mpr hxR.symm], by simp, evBody⟩
  | [bVar], curVar, restVar, locD, hD, hD', ns, fv, wD0, rD, _, hvars, hcur, hNL, htvr, ev => by
    obtain ⟨hbNV, _, hbNeR, _, _, _, _, _, _⟩ := popVarsOk_cons hvars
    simp only [popDBytesF] at ev
    rcases popDOneF_inv_tvr L hqD hnilD hconsD hbNV hcur htvr ev with
      ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, hHead, _, htlTVR, evC⟩
    · cases hNL with
      | nil _ => exact Or.inl ⟨by simp, locD, fun _ _ _ _ _ => rfl, evF⟩
    · cases hNL with
      | cons _ htlNL =>
        refine Or.inr ⟨[n], _, vTl, wTl, _, rfl, htlNL, htlTVR,
          .cons ⟨hnLt, hHead, by simp [beq_eq_false_iff_ne.mpr hbNeR.symm]⟩ .nil, ?_, by simp, evC⟩
        intro x hxNV hxB _ hxR
        have h1 : bVar ≠ x := fun h => hxB (by simp [h])
        have hvp : ("_v_p" == x) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hxNV
        simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr hxR.symm, hvp]
  | bVar :: b2 :: more, curVar, restVar, locD, hD, hD', ns, fv, wD0, rD,
    _, hvars, hcur, hNL, htvr, ev => by
    obtain ⟨hbNV, hbrNV, hbNeRest, hbrNeRest, hbNeTmp, hbNotMore, _, hMoreRNeB, hvarsRest⟩ :=
      popVarsOk_cons hvars
    simp only [popDBytesF] at ev
    rcases popDOneF_inv_tvr L hqD hnilD hconsD hbNV hcur htvr ev with
      ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, hHead, _, htlTVR, evC⟩
    · cases hNL with
      | nil _ => exact Or.inl ⟨by simp, locD, fun _ _ _ _ _ => rfl, evF⟩
    · cases hNL with
      | cons _ htlNL =>
        rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := b2 :: more)
            (curVar := bVar ++ "_r") (restVar := restVar) hbrNV hvarsRest (by simp)
            htlNL htlTVR evC with
          ⟨hltRest, locD', hpres', evF'⟩ |
          ⟨popRest, restNs, vRest, wRest, locD', htlEq, hRestNL, hRestTVR, hBinds', hpres', hRF, evC'⟩
        · refine Or.inl ⟨by simp only [List.length_cons] at hltRest ⊢; omega, locD', ?_, evF'⟩
          intro x hxNV hxB hxR hxRest
          have hxNotB : bVar ≠ x := fun h => hxB (by simp [h])
          have hxNotMore : x ∉ (b2 :: more) := fun h => hxB (List.mem_cons_of_mem _ h)
          have hxNotBR : bVar ++ "_r" ≠ x := (hxR bVar (by simp)).symm
          have hxNotMoreR : ∀ bm ∈ (b2 :: more).dropLast, x ≠ bm ++ "_r" :=
            fun bm hbm => hxR bm (by simp [List.dropLast_cons_of_ne_nil, hbm])
          have hvp : ("_v_p" == x) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hxNV
          rw [hpres' x hxNV hxNotMore hxNotMoreR hxRest]
          simp [beq_eq_false_iff_ne.mpr hxNotB, beq_eq_false_iff_ne.mpr hxNotBR, hvp]
        · have hbPres : locD'.find? (·.1 == bVar) = some (bVar, .field (n : F)) := by
            rw [hpres' bVar hbNV hbNotMore (fun bm hbm => (hMoreRNeB bm (List.dropLast_subset _ hbm)).symm) hbNeRest]
            simp [beq_eq_false_iff_ne.mpr hbNeTmp.symm]
          refine Or.inr ⟨n :: popRest, restNs, vRest, wRest, locD', by simp [htlEq],
            hRestNL, hRestTVR, .cons ⟨hnLt, hHead, hbPres⟩ hBinds', ?_, hRF, evC'⟩
          intro x hxNV hxB hxR hxRest
          have hxNotB : bVar ≠ x := fun h => hxB (by simp [h])
          have hxNotMore : x ∉ (b2 :: more) := fun h => hxB (List.mem_cons_of_mem _ h)
          have hxNotBR : bVar ++ "_r" ≠ x := (hxR bVar (by simp)).symm
          have hxNotMoreR : ∀ bm ∈ (b2 :: more).dropLast, x ≠ bm ++ "_r" :=
            fun bm hbm => hxR bm (by simp [List.dropLast_cons_of_ne_nil, hbm])
          have hvp : ("_v_p" == x) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp [strHasPrefix] at hxNV
          rw [hpres' x hxNV hxNotMore hxNotMoreR hxRest]
          simp [beq_eq_false_iff_ne.mpr hxNotB, beq_eq_false_iff_ne.mpr hxNotBR, hvp]

/-- Invert `u8FromFF (.var nm)` on a `< natLimit` binding to prove `n < 256`! -/
private theorem evalExprN_u8FromFF_inv_nat (fc : FieldCompatible F) {wD : World F}
    {depth : Nat} {locD : Environment F Nat} {nm : String} {n : Nat}
    {hD hD' : Heap F} {r : SourceValue F}
    (hu8 : U8FromFieldSpec wD) (hnLt : n < natLimit)
    (hf : locD.find? (·.1 == nm) = some (nm, .field (n : F)))
    (ev : EvalExprN wD depth [] locD (u8FromFF (.var nm)) hD r hD') :
    hD' = hD ∧ n < 256 ∧ r = .field (n : F) := by
  obtain ⟨_, v, _, _, evV, cal⟩ := KernelPrimSpec.evalExprN_call1_inv ev
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf evV
  obtain ⟨rfl, rfl, x, hx, heq⟩ := hu8.backward cal.toEvalFn
  have hnx : n = x := fc.natCast_inj56 hnLt (by unfold natLimit; omega) (Value.field.inj heq)
  subst hnx
  exact ⟨rfl, hx, rfl⟩

private theorem evalExprN_pack2_bwd_nat (fc : FieldCompatible F) {wD : World F} {depth : Nat}
    {locD : Environment F Nat} {s0 s1 : String} {n0 n1 : Nat} {hD hD' : Heap F} {r : SourceValue F}
    (hu8 : U8FromFieldSpec wD) (h0 : n0 < natLimit) (h1 : n1 < natLimit)
    (hf0 : locD.find? (·.1 == s0) = some (s0, .field (n0 : F)))
    (hf1 : locD.find? (·.1 == s1) = some (s1, .field (n1 : F)))
    (ev : EvalExprN wD depth [] locD (pack2FF (u8FromFF (.var s0)) (u8FromFF (.var s1))) hD r hD') :
    hD' = hD ∧ n0 < 256 ∧ n1 < 256 ∧ r = .field (((n0 + 256 * n1 : Nat) : F)) := by
  obtain ⟨v0, v1, _, e0, e1, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, hb0, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h0 hf0 e0
  obtain ⟨vc, vb, _, ec, eb, hm⟩ := Backward.evalExprN_binary_inv e1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, hb1, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h1 hf1 eb
  simp only [evalBinOp, Except.ok.injEq] at hm; subst hm
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  exact ⟨rfl, hb0, hb1, by congr 1; push_cast; rfl⟩

private theorem evalExprN_pack3_bwd_nat (fc : FieldCompatible F) {wD : World F} {depth : Nat}
    {locD : Environment F Nat} {s0 s1 s2 : String} {n0 n1 n2 : Nat} {hD hD' : Heap F} {r : SourceValue F}
    (hu8 : U8FromFieldSpec wD) (h0 : n0 < natLimit) (h1 : n1 < natLimit) (h2 : n2 < natLimit)
    (hf0 : locD.find? (·.1 == s0) = some (s0, .field (n0 : F)))
    (hf1 : locD.find? (·.1 == s1) = some (s1, .field (n1 : F)))
    (hf2 : locD.find? (·.1 == s2) = some (s2, .field (n2 : F)))
    (ev : EvalExprN wD depth [] locD
      (pack3FF (u8FromFF (.var s0)) (u8FromFF (.var s1)) (u8FromFF (.var s2))) hD r hD') :
    hD' = hD ∧ n0 < 256 ∧ n1 < 256 ∧ n2 < 256 ∧
      r = .field (((n0 + 256 * n1 + 65536 * n2 : Nat) : F)) := by
  obtain ⟨v01, v2, _, e01, e2, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, hb0, hb1, rfl⟩ := evalExprN_pack2_bwd_nat fc hu8 h0 h1 hf0 hf1 e01
  obtain ⟨vc, vb, _, ec, eb, hm⟩ := Backward.evalExprN_binary_inv e2
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, hb2, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h2 hf2 eb
  simp only [evalBinOp, Except.ok.injEq] at hm; subst hm
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  exact ⟨rfl, hb0, hb1, hb2, by congr 1; push_cast; rfl⟩

private theorem evalExprN_pack4_bwd_nat (fc : FieldCompatible F) {wD : World F} {depth : Nat}
    {locD : Environment F Nat} {s0 s1 s2 s3 : String} {n0 n1 n2 n3 : Nat}
    {hD hD' : Heap F} {r : SourceValue F}
    (hu8 : U8FromFieldSpec wD) (h0 : n0 < natLimit) (h1 : n1 < natLimit)
    (h2 : n2 < natLimit) (h3 : n3 < natLimit)
    (hf0 : locD.find? (·.1 == s0) = some (s0, .field (n0 : F)))
    (hf1 : locD.find? (·.1 == s1) = some (s1, .field (n1 : F)))
    (hf2 : locD.find? (·.1 == s2) = some (s2, .field (n2 : F)))
    (hf3 : locD.find? (·.1 == s3) = some (s3, .field (n3 : F)))
    (ev : EvalExprN wD depth [] locD
      (pack4FF (u8FromFF (.var s0)) (u8FromFF (.var s1)) (u8FromFF (.var s2)) (u8FromFF (.var s3)))
      hD r hD') :
    hD' = hD ∧ n0 < 256 ∧ n1 < 256 ∧ n2 < 256 ∧ n3 < 256 ∧
      r = .field (((n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 : Nat) : F)) := by
  obtain ⟨v012, v3, _, e012, e3, hop⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, hb0, hb1, hb2, rfl⟩ := evalExprN_pack3_bwd_nat fc hu8 h0 h1 h2 hf0 hf1 hf2 e012
  obtain ⟨vc, vb, _, ec, eb, hm⟩ := Backward.evalExprN_binary_inv e3
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec
  obtain ⟨rfl, hb3, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h3 hf3 eb
  simp only [evalBinOp, Except.ok.injEq] at hm; subst hm
  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
  exact ⟨rfl, hb0, hb1, hb2, hb3, by congr 1; push_cast; rfl⟩

private theorem evalExprN_pack7_bwd_nat (fc : FieldCompatible F) {wD : World F} {depth : Nat}
    {locD : Environment F Nat} {s0 s1 s2 s3 s4 s5 s6 : String} {n0 n1 n2 n3 n4 n5 n6 : Nat}
    {hD hD' : Heap F} {r : SourceValue F}
    (hu8 : U8FromFieldSpec wD) (h0 : n0 < natLimit) (h1 : n1 < natLimit) (h2 : n2 < natLimit)
    (h3 : n3 < natLimit) (h4 : n4 < natLimit) (h5 : n5 < natLimit) (h6 : n6 < natLimit)
    (hf0 : locD.find? (·.1 == s0) = some (s0, .field (n0 : F)))
    (hf1 : locD.find? (·.1 == s1) = some (s1, .field (n1 : F)))
    (hf2 : locD.find? (·.1 == s2) = some (s2, .field (n2 : F)))
    (hf3 : locD.find? (·.1 == s3) = some (s3, .field (n3 : F)))
    (hf4 : locD.find? (·.1 == s4) = some (s4, .field (n4 : F)))
    (hf5 : locD.find? (·.1 == s5) = some (s5, .field (n5 : F)))
    (hf6 : locD.find? (·.1 == s6) = some (s6, .field (n6 : F)))
    (ev : EvalExprN wD depth [] locD
      (pack7FF (u8FromFF (.var s0)) (u8FromFF (.var s1)) (u8FromFF (.var s2)) (u8FromFF (.var s3))
        (u8FromFF (.var s4)) (u8FromFF (.var s5)) (u8FromFF (.var s6))) hD r hD') :
    hD' = hD ∧ n0 < 256 ∧ n1 < 256 ∧ n2 < 256 ∧ n3 < 256 ∧ n4 < 256 ∧ n5 < 256 ∧ n6 < 256 ∧
      r = .field (((n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 +
        4294967296 * n4 + 1099511627776 * n5 + 281474976710656 * n6 : Nat) : F)) := by
  obtain ⟨v05, v6, _, e05, e6, hop6⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨v04, v5, _, e04, e5, hop5⟩ := Backward.evalExprN_binary_inv e05
  obtain ⟨v03, v4, _, e03, e4, hop4⟩ := Backward.evalExprN_binary_inv e04
  obtain ⟨rfl, hb0, hb1, hb2, hb3, rfl⟩ := evalExprN_pack4_bwd_nat fc hu8 h0 h1 h2 h3 hf0 hf1 hf2 hf3 e03
  obtain ⟨vc4, vb4, _, ec4, eb4, hm4⟩ := Backward.evalExprN_binary_inv e4
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec4
  obtain ⟨rfl, hb4, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h4 hf4 eb4
  obtain ⟨vc5, vb5, _, ec5, eb5, hm5⟩ := Backward.evalExprN_binary_inv e5
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec5
  obtain ⟨rfl, hb5, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h5 hf5 eb5
  obtain ⟨vc6, vb6, _, ec6, eb6, hm6⟩ := Backward.evalExprN_binary_inv e6
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec6
  obtain ⟨rfl, hb6, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h6 hf6 eb6
  simp only [evalBinOp, Except.ok.injEq] at hm4; subst hm4
  simp only [evalBinOp, Except.ok.injEq] at hop4; subst hop4
  simp only [evalBinOp, Except.ok.injEq] at hm5; subst hm5
  simp only [evalBinOp, Except.ok.injEq] at hop5; subst hop5
  simp only [evalBinOp, Except.ok.injEq] at hm6; subst hm6
  simp only [evalBinOp, Except.ok.injEq] at hop6; subst hop6
  exact ⟨rfl, hb0, hb1, hb2, hb3, hb4, hb5, hb6, by congr 1; push_cast; rfl⟩

private theorem fail4_bwd_sb {wD : World F} {depth : Nat} {locD : Environment F Nat}
    {hD hD' : Heap F} {w0 r : SourceValue F}
    (hfS : locD.find? (·.1 == "s") = some ("s", w0))
    (ev : EvalExprN wD depth [] locD
      (.tuple [.literal 0, .literal 0, .literal 0, .var "s"]) hD r hD') :
    hD' = hD ∧ r = .tuple [.field 0, .field 0, .field 0, w0] := by
  obtain ⟨_, _, _, _, _, _, _, rfl, e0, e1, e2, eS⟩ := evalExprN_tuple4_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS eS
  exact ⟨rfl, rfl⟩

private theorem fail5_bwd_sb {wD : World F} {depth : Nat} {locD : Environment F Nat}
    {hD hD' : Heap F} {w0 r : SourceValue F}
    (hfS : locD.find? (·.1 == "s") = some ("s", w0))
    (ev : EvalExprN wD depth [] locD
      (.tuple [.literal 0, .literal 0, .literal 0, .literal 0, .var "s"]) hD r hD') :
    hD' = hD ∧ r = .tuple [.field 0, .field 0, .field 0, .field 0, w0] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e0, e1, e2, e3, eS⟩ := evalExprN_tuple5_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e3
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS eS
  exact ⟨rfl, rfl⟩

omit [DecidableEq F] in
private theorem zero_ne_one_sb (fc : FieldCompatible F) : (0 : F) ≠ 1 := by
  intro h
  have h01 : (0 : Nat) = 1 := fc.natCast_inj (by omega) (by omega) (by simp [h])
  cases h01

omit [Field F] in
private theorem selectArm_lit_step_sb {w : World F} {h : Heap F} {x c : F}
    {a : Aiur.Generic.Expr F} {rest : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bsM : Environment F Nat} {arm : Aiur.Generic.Expr F}
    (hs : SourceSemantics.selectArm w [] h (.field x) ((.literal c, a) :: rest) =
      .ok (some (bsM, arm))) :
    (x = c ∧ bsM = [] ∧ arm = a) ∨
    (x ≠ c ∧ SourceSemantics.selectArm w [] h (.field x) rest = .ok (some (bsM, arm))) := by
  rcases Blake3Spec.selectArm_cons_inv hs with ⟨hm, rfl⟩ | ⟨hno, hr⟩
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hm
    split at hm; swap; · cases hm
    next heq => simp only [Except.ok.injEq, Option.some.injEq] at hm; exact Or.inl ⟨heq.symm, hm.symm, rfl⟩
  · simp only [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure] at hno
    have hne : x ≠ c := by split at hno <;> [simp_all; exact Ne.symm ‹_›]
    exact Or.inr ⟨hne, hr⟩

omit [Field F] in
private theorem selectArm_wild_only_sb {w : World F} {h : Heap F} {v : SourceValue F}
    {a : Aiur.Generic.Expr F} {bsM : Environment F Nat} {arm : Aiur.Generic.Expr F}
    (hs : SourceSemantics.selectArm w [] h v [(.wildcard, a)] = .ok (some (bsM, arm))) :
    bsM = [] ∧ arm = a := by
  rcases Blake3Spec.selectArm_cons_inv hs with ⟨hm, rfl⟩ | ⟨_, hs2⟩
  · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at hm
    exact ⟨hm.symm, rfl⟩
  · exact False.elim (Blake3Spec.selectArm_nil_inv hs2)

/-- 1. Backward `TVR` soundness of `vCodecQual d "read_u64_le"`. -/
theorem vCodec_read_u64_le_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub n : Nat} (hnLt : n < natLimit)
    {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_u64_le") [.field (n : F), wIn] hD r hD') :
    hD' = hD ∧
    match decodeU64LENat n ns with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧ (n ≤ 4 → v < 4294967296) ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_u64_le hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evN (by simp; rfl)
  rcases selectArm_lit_step_sb hsel with ⟨hn2, rfl, rfl⟩ | ⟨hne2, hsel1⟩
  · have hEq2 : n = 2 := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn2; subst hEq2
    rw [List.nil_append] at evArm
    rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := ["b0", "b1"]) (curVar := "s")
        (restVar := "rest") (by decide) (by decide) (by simp) hNL htvr evArm with
      ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
    · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
        rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
      obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
      rcases ns with _ | ⟨_, _ | _⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · simp at hlt
    · rcases pop with _ | ⟨n0, _ | ⟨n1, _ | _⟩⟩
      all_goals try (cases hBinds; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2; done)
      rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _⟩⟩
      obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, hb0, hb1, rfl⟩ := evalExprN_pack2_bwd_nat fc hu8 h0 h1 hf0 hf1 eP
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
      have hvLt : n0 + 256 * n1 < natLimit := by unfold natLimit; omega
      have hvU64 : n0 + 256 * n1 < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
      refine ⟨rfl, ?_⟩
      simp only [decodeU64LENat, List.cons_append, List.nil_append, CodecPrimSpec.split56_of_lt hvLt]
      exact ⟨hvU64, fun _ => by omega, vRest, wRest, hRNL, hRTVR, by simp⟩
  rcases selectArm_lit_step_sb hsel1 with ⟨hn3, rfl, rfl⟩ | ⟨hne3, hsel2⟩
  · have hEq3 : n = 3 := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn3; subst hEq3
    rw [List.nil_append] at evArm
    rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2"]) (curVar := "s")
        (restVar := "rest") (by decide) (by decide) (by simp) hNL htvr evArm with
      ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
    · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
        rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
      obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
      rcases ns with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact ⟨rfl, rfl⟩
      simp at hlt; omega
    · rcases pop with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | _⟩⟩⟩
      all_goals try (cases hBinds; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3; done)
      rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _ | ⟨⟨h2, _, hf2⟩, _⟩⟩⟩
      obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, hb0, hb1, hb2, rfl⟩ := evalExprN_pack3_bwd_nat fc hu8 h0 h1 h2 hf0 hf1 hf2 eP
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
      have hvLt : n0 + 256 * n1 + 65536 * n2 < natLimit := by unfold natLimit; omega
      have hvU64 : n0 + 256 * n1 + 65536 * n2 < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
      refine ⟨rfl, ?_⟩
      simp only [decodeU64LENat, List.cons_append, List.nil_append, CodecPrimSpec.split56_of_lt hvLt]
      exact ⟨hvU64, fun _ => by omega, vRest, wRest, hRNL, hRTVR, by simp⟩
  rcases selectArm_lit_step_sb hsel2 with ⟨hn4, rfl, rfl⟩ | ⟨hne4, hsel3⟩
  · have hEq4 : n = 4 := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn4; subst hEq4
    rw [List.nil_append] at evArm
    rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3"]) (curVar := "s")
        (restVar := "rest") (by decide) (by decide) (by simp) hNL htvr evArm with
      ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
    · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
        rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
      obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
      rcases ns with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact ⟨rfl, rfl⟩
      simp at hlt; omega
    · rcases pop with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | _⟩⟩⟩⟩
      all_goals try (cases hBinds; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3; done)
      all_goals try (cases hBinds with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3 with | cons _ h4 => cases h4; done)
      rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _ | ⟨⟨h2, _, hf2⟩, _ | ⟨⟨h3, _, hf3⟩, _⟩⟩⟩⟩
      obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, hb0, hb1, hb2, hb3, rfl⟩ := evalExprN_pack4_bwd_nat fc hu8 h0 h1 h2 h3 hf0 hf1 hf2 hf3 eP
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
      have hvLt : n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 < natLimit := by unfold natLimit; omega
      have hvU64 : n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
      refine ⟨rfl, ?_⟩
      simp only [decodeU64LENat, List.cons_append, List.nil_append, CodecPrimSpec.split56_of_lt hvLt]
      exact ⟨hvU64, fun _ => by omega, vRest, wRest, hRNL, hRTVR, by simp⟩
  rcases selectArm_lit_step_sb hsel3 with ⟨hn8, rfl, rfl⟩ | ⟨hne8, hselW⟩
  · have hEq8 : n = 8 := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn8; subst hEq8
    rw [List.nil_append] at evArm
    rcases popDBytesF_inv_tvr L hqD hnilD hconsD
        (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]) (curVar := "s")
        (restVar := "rest") (by decide) (by decide) (by simp) hNL htvr evArm with
      ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
    · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
        rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
      obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
      rcases ns with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try exact ⟨rfl, rfl⟩
      simp at hlt; omega
    · rcases pop with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (have hlen := hBinds.length_eq; simp at hlen)
      rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _ | ⟨⟨h2, _, hf2⟩, _ | ⟨⟨h3, _, hf3⟩,
        _ | ⟨⟨h4, _, hf4⟩, _ | ⟨⟨h5, _, hf5⟩, _ | ⟨⟨h6, _, hf6⟩, _ | ⟨⟨h7, _, hf7⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
      obtain ⟨_, _, _, _, _, _, _, rfl, e1, eP, e7, eR⟩ := evalExprN_tuple4_inv_sb evC
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, hb0, hb1, hb2, hb3, hb4, hb5, hb6, rfl⟩ :=
        evalExprN_pack7_bwd_nat fc hu8 h0 h1 h2 h3 h4 h5 h6 hf0 hf1 hf2 hf3 hf4 hf5 hf6 eP
      obtain ⟨rfl, hb7, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 h7 hf7 e7
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
      let lo7 := n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 +
          4294967296 * n4 + 1099511627776 * n5 + 281474976710656 * n6
      have hloLt : lo7 < natLimit := CodecPrimSpec.packLE_7_lt n0 n1 n2 n3 n4 n5 n6 hb0 hb1 hb2 hb3 hb4 hb5 hb6
      have hvU64 : lo7 + natLimit * n7 < CodecPrimSpec.u64Limit := by unfold natLimit CodecPrimSpec.u64Limit at *; omega
      have hsp1 : (CodecPrimSpec.split56 (lo7 + natLimit * n7)).1 = lo7 := by
        unfold CodecPrimSpec.split56; unfold natLimit at *; omega
      have hsp2 : (CodecPrimSpec.split56 (lo7 + natLimit * n7)).2 = n7 := by
        unfold CodecPrimSpec.split56; unfold natLimit at *; omega
      refine ⟨rfl, ?_⟩
      simp only [decodeU64LENat, List.cons_append, List.nil_append]
      rw [hsp1, hsp2]
      exact ⟨hvU64, fun h8 => by omega, vRest, wRest, hRNL, hRTVR, rfl⟩
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
    rw [List.nil_append] at evArm
    have hfS : [("n", .field (n : F)), ("s", wIn)].find? (·.1 == "s") = some ("s", wIn) := by simp
    obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evArm
    have hne : n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 8 :=
      ⟨fun h => hne2 (by simp [h]), fun h => hne3 (by simp [h]),
       fun h => hne4 (by simp [h]), fun h => hne8 (by simp [h])⟩
    have hnone : decodeU64LENat n ns = none := by
      unfold decodeU64LENat; split <;> simp_all
    rw [hnone]; exact ⟨rfl, rfl⟩

private inductive TwoStreamRel (hS0 : Heap F) (a1 a2 b1 b2 : SourceValue F) :
    SourceValue F → SourceValue F → Prop where
  | field (x : F) : TwoStreamRel hS0 a1 a2 b1 b2 (.field x) (.field x)
  | tuple {xs ys : List (SourceValue F)}
      (items : List.Forall₂ (TwoStreamRel hS0 a1 a2 b1 b2) xs ys) :
      TwoStreamRel hS0 a1 a2 b1 b2 (.tuple xs) (.tuple ys)
  | leftA : TwoStreamRel hS0 a1 a2 b1 b2 a1 a2
  | leftB : TwoStreamRel hS0 a1 a2 b1 b2 b1 b2
  | otherPtr {u : SourceValue F} {addr : Nat} {v1 v2 : SourceValue F}
      (hcons : hS0[addr]? = some (.construct byteStreamEnum "Cons" [v1, v2]))
      (hnA : Value.ptr (.enum byteStreamEnum) addr ≠ a2)
      (hnB : Value.ptr (.enum byteStreamEnum) addr ≠ b2) :
      TwoStreamRel hS0 a1 a2 b1 b2 u (.ptr (.enum byteStreamEnum) addr)

omit [Field F] [DecidableEq F] in
private theorem twoStreamRel_inv_field {hS0 : Heap F} {a1 a2 b1 b2 u : SourceValue F} {x : F}
    (haP : ∃ k, a2 = .ptr (.enum byteStreamEnum) k)
    (hbP : ∃ k, b2 = .ptr (.enum byteStreamEnum) k)
    (h : TwoStreamRel hS0 a1 a2 b1 b2 u (.field x)) : u = .field x := by
  cases h with
  | field => rfl
  | leftA => obtain ⟨_, h⟩ := haP; cases h
  | leftB => obtain ⟨_, h⟩ := hbP; cases h

omit [Field F] [DecidableEq F] in
private theorem twoStreamRel_inv_leftA {hS0 : Heap F} {a1 a2 b1 b2 u : SourceValue F}
    (haP : ∃ k, a2 = .ptr (.enum byteStreamEnum) k)
    (hne : a2 ≠ b2)
    (h : TwoStreamRel hS0 a1 a2 b1 b2 u a2) : u = a1 := by
  cases h with
  | field => obtain ⟨_, h⟩ := haP; cases h
  | tuple _ => obtain ⟨_, h⟩ := haP; cases h
  | leftA => rfl
  | leftB => exact False.elim (hne rfl)
  | otherPtr _ hnA _ => exact False.elim (hnA rfl)

omit [DecidableEq F] in
private theorem twoStreamRel_inv_nil_leftB {hS0 : Heap F} {a1 a2 b1 b2 u restPtr : SourceValue F}
    (hNil : ByteStreamRel hS0 [] restPtr)
    (hNotNilA : ¬ ByteStreamRel hS0 [] a2)
    (h : TwoStreamRel hS0 a1 a2 b1 b2 u restPtr) : u = b1 := by
  cases hNil with | @nil aR hget =>
  cases h with
  | leftA => exact False.elim (hNotNilA (.nil hget))
  | leftB => rfl
  | otherPtr hcons _ _ => rw [hget] at hcons; simp at hcons

omit [Field F] [DecidableEq F] in
private theorem twoStreamRel_ofFieldOnly {hS0 : Heap F} {a1 a2 b1 b2 : SourceValue F} :
    ∀ {v : SourceValue F}, valIsFieldOnly v = true → TwoStreamRel hS0 a1 a2 b1 b2 v v
  | .field x, _ => .field x
  | .tuple xs, h => .tuple (by
      have hxs : ∀ y ∈ xs, valIsFieldOnly y = true := by
        simpa [valIsFieldOnly, List.all_eq_true] using h
      have go : ∀ ys, (∀ y ∈ ys, valIsFieldOnly y = true) →
          (∀ y ∈ ys, valIsFieldOnly y = true → TwoStreamRel hS0 a1 a2 b1 b2 y y) →
          List.Forall₂ (TwoStreamRel hS0 a1 a2 b1 b2) ys ys := by
        intro ys hys ih
        induction ys with
        | nil => exact .nil
        | cons y rest ihr =>
          exact .cons (ih y List.mem_cons_self (hys y List.mem_cons_self))
            (ihr (fun z hz => hys z (List.mem_cons_of_mem _ hz))
              (fun z hz => ih z (List.mem_cons_of_mem _ hz)))
      exact go xs hxs fun _ _ h' => twoStreamRel_ofFieldOnly h')
  | .ptr _ _, h => by simp [valIsFieldOnly] at h
  | .construct _ _ _, h => by simp [valIsFieldOnly] at h
termination_by v _ => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

omit [Field F] [DecidableEq F] in
private theorem pureValRelSpec_twoStream {hS0 : Heap F} {a1 a2 b1 b2 : SourceValue F} :
    PureValRelSpec (TwoStreamRel hS0 a1 a2 b1 b2) :=
  ⟨twoStreamRel_ofFieldOnly, fun h => .tuple h⟩

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_popDOneF {d : DataByteListDesc} {cur failD contD : Aiur.Generic.Expr F}
    {bVar rVar : String}
    (hc : Lower.isPlainExpr cur = true) (hf : Lower.isPlainExpr failD = true)
    (hk : Lower.isPlainExpr contD = true) :
    Lower.isPlainExpr (popDOneF d cur bVar rVar failD contD) = true := by
  simp [popDOneF, Lower.isPlainExpr, Lower.isPlainArms, hc, hf, hk]

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_popDBytesF {d : DataByteListDesc} {failD contD : Aiur.Generic.Expr F}
    (hf : Lower.isPlainExpr failD = true) (hk : Lower.isPlainExpr contD = true) :
    ∀ {bVars : List String} {cur : Aiur.Generic.Expr F} {restVar : String},
      Lower.isPlainExpr cur = true →
      Lower.isPlainExpr (popDBytesF d failD bVars cur restVar contD) = true
  | [], _, _, hc => by simp [popDBytesF, Lower.isPlainExpr, hc, hk]
  | [_], _, _, hc => isPlainExpr_popDOneF hc hf hk
  | _ :: _ :: _, _, _, hc =>
    isPlainExpr_popDOneF hc hf (isPlainExpr_popDBytesF hf hk (by simp [Lower.isPlainExpr]))

private theorem isPlainExpr_codecReadTagU64AddCont :
    Lower.isPlainExpr CodecPrimSpec.codecReadTagU64AddCont = true := by
  unfold CodecPrimSpec.codecReadTagU64AddCont
  simp [Lower.isPlainExpr, Lower.isPlainList, Lower.isPlainArms, CodecPrimSpec.u8ToF,
    CodecPrimSpec.pack7F, CodecPrimSpec.pack4F, CodecPrimSpec.pack3F, CodecPrimSpec.pack2F,
    callE, vE, litE, addE, CodecPrimSpec.mulE, matchE]

private theorem isCodecPure_codecReadTagU64AddCont :
    isCodecPure ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7", "h"]
      CodecPrimSpec.codecReadTagU64AddCont = true := by
  unfold CodecPrimSpec.codecReadTagU64AddCont
  simp [isCodecPure, isCodecPureList, isCodecPureArms, isFieldExpr, isFieldExprList,
    patSimpleBinds?, patSimpleBinds?.go, patLitOrWild, codecU8HelperArity?,
    CodecPrimSpec.u8ToF, CodecPrimSpec.pack7F, CodecPrimSpec.pack4F, CodecPrimSpec.pack3F,
    CodecPrimSpec.pack2F, callE, vE, litE, addE, CodecPrimSpec.mulE,
    matchE, strHasPrefix]

omit [DecidableEq F] in
private theorem elabNatExpr_popOneE_var_sb (curVar bVar rVar : String)
    (failE kE : Aiur.Generic.Expr Nat) :
    elabNatExpr (F := F) (CodecPrimSpec.popOneE .field (vE curVar) bVar rVar failE kE) =
      .matchValue (.load (.var curVar))
        [ (.construct (.named "Lists::Node" [.field]) "Nil" [], elabNatExpr failE)
        , (.construct (.named "Lists::Node" [.field]) "Cons" [.bind bVar, .bind rVar],
           elabNatExpr kE) ] := by
  simp [elabNatExpr, CodecPrimSpec.popOneE, CodecPrimSpec.listNilP, CodecPrimSpec.listConsP,
    matchE, vE, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]

omit [DecidableEq F] in
private theorem elabNatExpr_let_raw_add_sb (sNm cNm nm : String) (e2 body' : Aiur.Generic.Expr Nat) :
    elabNatExpr (F := F)
      (.letValue (.tuple [.bind sNm, .bind cNm])
        (.call "UInt8::raw_add" (some []) [CodecPrimSpec.u8ToF (.var nm), e2]) body') =
      .letValue (.tuple [.bind sNm, .bind cNm])
        (.call "UInt8::raw_add" (some []) [u8ToFF (.var nm), elabNatExpr e2])
        (elabNatExpr body') := by
  simp [elabNatExpr, CodecPrimSpec.u8ToF, u8ToFF, callE, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map]

private theorem rawAddByte_step_sb (fc : FieldCompatible F) {wD : World F} {dSub : Nat}
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    {loc : Environment F Nat} {nm : String} {n : Nat} {e2 body' : Aiur.Generic.Expr Nat}
    {h1 h2 : Heap F} {r' : SourceValue F} {sNm cNm : String}
    (hnL : n < natLimit) (hfn' : loc.find? (·.1 == nm) = some (nm, .field (n : F)))
    (evL : EvalExprN wD dSub [] loc
      (elabNatExpr (.letValue (.tuple [.bind sNm, .bind cNm])
        (.call "UInt8::raw_add" (some []) [CodecPrimSpec.u8ToF (.var nm), e2]) body')) h1 r' h2) :
    n < 256 ∧ ∃ vS vC hM,
      EvalExprN wD dSub [] ((sNm, vS) :: (cNm, vC) :: loc) (elabNatExpr body') hM r' h2 := by
  rw [elabNatExpr_let_raw_add_sb] at evL
  cases evL with
  | letValue evCall hmTup evB =>
    obtain ⟨_, va, vb, _, _, _, eA, eB, cal⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    obtain ⟨_, vb', _, _, eV, calTo⟩ := KernelPrimSpec.evalExprN_call1_inv eA
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfn' eV
    obtain ⟨rfl, rfl⟩ := hBaseD.u8_to_field _ _ _ _ calTo.toEvalFn
    obtain ⟨rfl, a, b, ha, hb, hva, _, rfl⟩ := hBaseD.u8_raw_add _ _ _ _ _ cal.toEvalFn
    have hEq : n = a := fc.natCast_inj56 hnL (by unfold natLimit; omega) (Value.field.inj hva)
    subst hEq
    simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
    subst hmTup
    exact ⟨ha, _, _, _, by simpa only [List.cons_append, List.nil_append] using evB⟩

private theorem codecReadTagU64AddCont_bytes_lt_256 (fc : FieldCompatible F) {wD : World F}
    {dSub : Nat} (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    {locC : Environment F Nat} {n0 n1 n2 n3 n4 n5 n6 n7 : Nat}
    {hD hD' : Heap F} {r : SourceValue F}
    (h0 : n0 < natLimit) (h1 : n1 < natLimit) (h2 : n2 < natLimit) (h3 : n3 < natLimit)
    (h4 : n4 < natLimit) (h5 : n5 < natLimit) (h6 : n6 < natLimit) (h7 : n7 < natLimit)
    (hf0 : locC.find? (·.1 == "b0") = some ("b0", .field (n0 : F)))
    (hf1 : locC.find? (·.1 == "b1") = some ("b1", .field (n1 : F)))
    (hf2 : locC.find? (·.1 == "b2") = some ("b2", .field (n2 : F)))
    (hf3 : locC.find? (·.1 == "b3") = some ("b3", .field (n3 : F)))
    (hf4 : locC.find? (·.1 == "b4") = some ("b4", .field (n4 : F)))
    (hf5 : locC.find? (·.1 == "b5") = some ("b5", .field (n5 : F)))
    (hf6 : locC.find? (·.1 == "b6") = some ("b6", .field (n6 : F)))
    (hf7 : locC.find? (·.1 == "b7") = some ("b7", .field (n7 : F)))
    (evC : EvalExprN wD dSub [] locC (elabNatExpr CodecPrimSpec.codecReadTagU64AddCont) hD r hD') :
    n0 < 256 ∧ n1 < 256 ∧ n2 < 256 ∧ n3 < 256 ∧ n4 < 256 ∧ n5 < 256 ∧ n6 < 256 ∧ n7 < 256 := by
  unfold CodecPrimSpec.codecReadTagU64AddCont at evC
  obtain ⟨hb0, _, _, _, evC1⟩ := rawAddByte_step_sb fc hBaseD h0 hf0 evC
  obtain ⟨hb1, _, _, _, evC2⟩ := rawAddByte_step_sb fc hBaseD h1 (by simp [hf1]) evC1
  obtain ⟨hb2, _, _, _, evC3⟩ := rawAddByte_step_sb fc hBaseD h2 (by simp [hf2]) evC2
  obtain ⟨hb3, _, _, _, evC4⟩ := rawAddByte_step_sb fc hBaseD h3 (by simp [hf3]) evC3
  obtain ⟨hb4, _, _, _, evC5⟩ := rawAddByte_step_sb fc hBaseD h4 (by simp [hf4]) evC4
  obtain ⟨hb5, _, _, _, evC6⟩ := rawAddByte_step_sb fc hBaseD h5 (by simp [hf5]) evC5
  obtain ⟨hb6, _, _, _, evC7⟩ := rawAddByte_step_sb fc hBaseD h6 (by simp [hf6]) evC6
  obtain ⟨hb7, _, _, _, _⟩ := rawAddByte_step_sb fc hBaseD h7 (by simp [hf7]) evC7
  exact ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩

private theorem decodeTagNWideNat_3_short {hVal : Nat} {ns : List Nat} (hlt : ns.length < 8) :
    decodeTagNWideNat 3 hVal ns = none := by
  rcases ns with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try rfl
  simp at hlt; omega

private theorem decodeTagNWideNat_3_cons8 (hVal n0 n1 n2 n3 n4 n5 n6 n7 : Nat) (rest : List Nat) :
    decodeTagNWideNat 3 hVal ([n0, n1, n2, n3, n4, n5, n6, n7] ++ rest) =
      if CodecPrimSpec.tagR5 hVal +
          (n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 +
            4294967296 * n4 + 1099511627776 * n5 + 281474976710656 * n6 + natLimit * n7) <
          CodecPrimSpec.u64Limit
      then some (CodecPrimSpec.tagR5 hVal +
          (n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 +
            4294967296 * n4 + 1099511627776 * n5 + 281474976710656 * n6 + natLimit * n7), rest)
      else none := by
  simp only [List.cons_append, List.nil_append, decodeTagNWideNat, decodeU64LENat]

private theorem decodeTagNWide_3_cons8_sb (hVal : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    CodecPrimSpec.decodeTagNWide 3 hVal [b0, b1, b2, b3, b4, b5, b6, b7] =
      if CodecPrimSpec.tagR5 hVal +
          (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
            4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat +
            natLimit * b7.toNat) < CodecPrimSpec.u64Limit
      then some (CodecPrimSpec.tagR5 hVal +
          (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
            4294967296 * b4.toNat + 1099511627776 * b5.toNat + 281474976710656 * b6.toNat +
            natLimit * b7.toNat), [])
      else none := by
  simp only [CodecPrimSpec.decodeTagNWide, CodecPrimSpec.decodeU64LE, CodecPrimSpec.packLE_8]

/-- Opaque predicate packaging `wS.prepare "IxCodec::read_tag_u64_add"` (keeps large AST out of
local contexts during `subst`). -/
def PrepReadTagU64Add (wS : World F) : Prop :=
  ∀ args : List (SourceValue F), args.length = 2 →
    wS.prepare "IxCodec::read_tag_u64_add" args =
      .ok ([], ["h", "s"].zip args, elabNatExpr (CodecPrimSpec.codecReadTagU64AddBody .field))

private theorem readTagU64Add_transport_to_stream (fc : FieldCompatible F) {wD wS : World F}
    {dSub hVal : Nat}
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepS : PrepReadTagU64Add wS)
    {locC : Environment F Nat} {hD hD' : Heap F} {wIn wRest r : SourceValue F}
    {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (hf0 : locC.find? (·.1 == "b0") = some ("b0", .field (b0.toNat : F)))
    (hf1 : locC.find? (·.1 == "b1") = some ("b1", .field (b1.toNat : F)))
    (hf2 : locC.find? (·.1 == "b2") = some ("b2", .field (b2.toNat : F)))
    (hf3 : locC.find? (·.1 == "b3") = some ("b3", .field (b3.toNat : F)))
    (hf4 : locC.find? (·.1 == "b4") = some ("b4", .field (b4.toNat : F)))
    (hf5 : locC.find? (·.1 == "b5") = some ("b5", .field (b5.toNat : F)))
    (hf6 : locC.find? (·.1 == "b6") = some ("b6", .field (b6.toNat : F)))
    (hf7 : locC.find? (·.1 == "b7") = some ("b7", .field (b7.toNat : F)))
    (hRF : locC.find? (·.1 == "rest") = some ("rest", wRest))
    (hpresC : ∀ x, (!strHasPrefix "_v_" x) = true →
      x ∉ ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] →
      (∀ b ∈ (["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] : List String).dropLast, x ≠ b ++ "_r") →
      x ≠ "rest" →
      locC.find? (·.1 == x) = [("h", .field (hVal : F)), ("s", wIn)].find? (·.1 == x))
    (evC : EvalExprN wD dSub [] locC (elabNatExpr CodecPrimSpec.codecReadTagU64AddCont) hD r hD') :
    hD' = hD ∧ ∃ (hS0 : Heap F) (a0 a8 : Nat) (rS : SourceValue F),
      ByteStreamRel hS0 [b0, b1, b2, b3, b4, b5, b6, b7] (.ptr (.enum byteStreamEnum) a0) ∧
      (¬ ByteStreamRel hS0 [] (.ptr (.enum byteStreamEnum) a0)) ∧
      ((Value.ptr (.enum byteStreamEnum) a0 : SourceValue F) ≠ .ptr (.enum byteStreamEnum) a8) ∧
      TwoStreamRel hS0 wIn (.ptr (.enum byteStreamEnum) a0) wRest (.ptr (.enum byteStreamEnum) a8) r rS ∧
      EvalFnN wS dSub "IxCodec::read_tag_u64_add"
        [.field (hVal : F), .ptr (.enum byteStreamEnum) a0] hS0 rS hS0 := by
  have hfH : locC.find? (·.1 == "h") = some ("h", .field (hVal : F)) := by
    rw [hpresC "h" (by decide) (by decide) (by decide) (by decide)]; simp
  obtain ⟨hS0, sFake, hBS0⟩ := byteStreamRel_exists_of_list (F := F) [b0, b1, b2, b3, b4, b5, b6, b7]
  have hBSOrig := hBS0
  cases hBS0 with | @cons _ _ a0 _ s1 hg0 hv0 hBS1 =>
  cases hBS1 with | @cons _ _ a1 _ s2 hg1 hv1 hBS2 =>
  cases hBS2 with | @cons _ _ a2 _ s3 hg2 hv2 hBS3 =>
  cases hBS3 with | @cons _ _ a3 _ s4 hg3 hv3 hBS4 =>
  cases hBS4 with | @cons _ _ a4 _ s5 hg4 hv4 hBS5 =>
  cases hBS5 with | @cons _ _ a5 _ s6 hg5 hv5 hBS6 =>
  cases hBS6 with | @cons _ _ a6 _ s7 hg6 hv6 hBS7 =>
  cases hBS7 with | @cons _ _ a7 _ s8 hg7 hv7 hBS8 =>
  cases hBS8 with | @nil a8 hg8 =>
  subst hv0; subst hv1; subst hv2; subst hv3; subst hv4; subst hv5; subst hv6; subst hv7
  have hNeBS : ∀ {bs1 bs2 : List UInt8} {u : SourceValue F},
      bs1.length ≠ bs2.length → ByteStreamRel hS0 bs1 u → ∀ {v}, ByteStreamRel hS0 bs2 v → u ≠ v := by
    intro bs1 bs2 u hlen hb1 v hb2 heq; subst heq
    have := byteStreamRel_det_sb fc hb1 hb2; rw [this] at hlen; exact hlen rfl
  have hBS1' : ByteStreamRel hS0 [b1, b2, b3, b4, b5, b6, b7] (.ptr (.enum byteStreamEnum) a1) := .cons hg1 rfl (.cons hg2 rfl (.cons hg3 rfl (.cons hg4 rfl (.cons hg5 rfl (.cons hg6 rfl (.cons hg7 rfl (.nil hg8)))))))
  have hBS2' : ByteStreamRel hS0 [b2, b3, b4, b5, b6, b7] (.ptr (.enum byteStreamEnum) a2) := .cons hg2 rfl (.cons hg3 rfl (.cons hg4 rfl (.cons hg5 rfl (.cons hg6 rfl (.cons hg7 rfl (.nil hg8))))))
  have hBS3' : ByteStreamRel hS0 [b3, b4, b5, b6, b7] (.ptr (.enum byteStreamEnum) a3) := .cons hg3 rfl (.cons hg4 rfl (.cons hg5 rfl (.cons hg6 rfl (.cons hg7 rfl (.nil hg8)))))
  have hBS4' : ByteStreamRel hS0 [b4, b5, b6, b7] (.ptr (.enum byteStreamEnum) a4) := .cons hg4 rfl (.cons hg5 rfl (.cons hg6 rfl (.cons hg7 rfl (.nil hg8))))
  have hBS5' : ByteStreamRel hS0 [b5, b6, b7] (.ptr (.enum byteStreamEnum) a5) := .cons hg5 rfl (.cons hg6 rfl (.cons hg7 rfl (.nil hg8)))
  have hBS6' : ByteStreamRel hS0 [b6, b7] (.ptr (.enum byteStreamEnum) a6) := .cons hg6 rfl (.cons hg7 rfl (.nil hg8))
  have hBS7' : ByteStreamRel hS0 [b7] (.ptr (.enum byteStreamEnum) a7) := .cons hg7 rfl (.nil hg8)
  have hBS8' : ByteStreamRel hS0 [] (.ptr (.enum byteStreamEnum) a8) := .nil hg8
  have hNeA8 : Value.ptr (.enum byteStreamEnum) a0 ≠ .ptr (.enum byteStreamEnum) a8 :=
    hNeBS (by simp) hBSOrig hBS8'
  let locS : Environment F Nat :=
    [ ("b7", .field (b7.toNat : F)), ("rest", .ptr (.enum byteStreamEnum) a8),
      ("b6", .field (b6.toNat : F)), ("b6_r", .ptr (.enum byteStreamEnum) a7),
      ("b5", .field (b5.toNat : F)), ("b5_r", .ptr (.enum byteStreamEnum) a6),
      ("b4", .field (b4.toNat : F)), ("b4_r", .ptr (.enum byteStreamEnum) a5),
      ("b3", .field (b3.toNat : F)), ("b3_r", .ptr (.enum byteStreamEnum) a4),
      ("b2", .field (b2.toNat : F)), ("b2_r", .ptr (.enum byteStreamEnum) a3),
      ("b1", .field (b1.toNat : F)), ("b1_r", .ptr (.enum byteStreamEnum) a2),
      ("b0", .field (b0.toNat : F)), ("b0_r", .ptr (.enum byteStreamEnum) a1),
      ("h", .field (hVal : F)), ("s", .ptr (.enum byteStreamEnum) a0) ]
  have hPure : isCodecPure ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7", "h"]
      (elabNatExpr (F := F) CodecPrimSpec.codecReadTagU64AddCont) = true := by
    rw [elabNatExpr, isCodecPure_map]; exact isCodecPure_codecReadTagU64AddCont
  have hEnvRel : EnvLookupRel (TwoStreamRel hS0 wIn (.ptr (.enum byteStreamEnum) a0)
      wRest (.ptr (.enum byteStreamEnum) a8)) locC locS := by
    intro x v1 hxNV hf1'
    by_cases hx0 : x = "b0"
    · subst hx0; rw [hf0, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx1 : x = "b1"
    · subst hx1; rw [hf1, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx2 : x = "b2"
    · subst hx2; rw [hf2, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx3 : x = "b3"
    · subst hx3; rw [hf3, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx4 : x = "b4"
    · subst hx4; rw [hf4, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx5 : x = "b5"
    · subst hx5; rw [hf5, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx6 : x = "b6"
    · subst hx6; rw [hf6, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hx7 : x = "b7"
    · subst hx7; rw [hf7, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .field _⟩
    by_cases hxR : x = "rest"
    · subst hxR; rw [hRF, Option.some.injEq, Prod.mk.injEq] at hf1'; rw [← hf1'.2]; exact ⟨_, by simp [locS], .leftB⟩
    by_cases hxr0 : x = "b0_r"
    · subst hxr0; exact ⟨_, by simp [locS], .otherPtr hg1 (hNeBS (by simp) hBS1' hBSOrig) (hNeBS (by simp) hBS1' hBS8')⟩
    by_cases hxr1 : x = "b1_r"
    · subst hxr1; exact ⟨_, by simp [locS], .otherPtr hg2 (hNeBS (by simp) hBS2' hBSOrig) (hNeBS (by simp) hBS2' hBS8')⟩
    by_cases hxr2 : x = "b2_r"
    · subst hxr2; exact ⟨_, by simp [locS], .otherPtr hg3 (hNeBS (by simp) hBS3' hBSOrig) (hNeBS (by simp) hBS3' hBS8')⟩
    by_cases hxr3 : x = "b3_r"
    · subst hxr3; exact ⟨_, by simp [locS], .otherPtr hg4 (hNeBS (by simp) hBS4' hBSOrig) (hNeBS (by simp) hBS4' hBS8')⟩
    by_cases hxr4 : x = "b4_r"
    · subst hxr4; exact ⟨_, by simp [locS], .otherPtr hg5 (hNeBS (by simp) hBS5' hBSOrig) (hNeBS (by simp) hBS5' hBS8')⟩
    by_cases hxr5 : x = "b5_r"
    · subst hxr5; exact ⟨_, by simp [locS], .otherPtr hg6 (hNeBS (by simp) hBS6' hBSOrig) (hNeBS (by simp) hBS6' hBS8')⟩
    by_cases hxr6 : x = "b6_r"
    · subst hxr6; exact ⟨_, by simp [locS], .otherPtr hg7 (hNeBS (by simp) hBS7' hBSOrig) (hNeBS (by simp) hBS7' hBS8')⟩
    have hNotInB : x ∉ ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] := by
      simp [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]
    have hNotInBR : ∀ b ∈ (["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] : List String).dropLast, x ≠ b ++ "_r" := by
      intro b hb; simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    rw [hpresC x hxNV hNotInB hNotInBR hxR] at hf1'
    by_cases hxH : x = "h"
    · subst hxH; simp at hf1'; subst hf1'; exact ⟨_, by simp [locS], .field _⟩
    by_cases hxS : x = "s"
    · subst hxS; simp at hf1'; subst hf1'; exact ⟨_, by simp [locS], .leftA⟩
    simp [beq_eq_false_iff_ne.mpr (Ne.symm hxH), beq_eq_false_iff_ne.mpr (Ne.symm hxS)] at hf1'
  have hfvaVars : FieldVarsAgree ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7", "h"] locC locS := by
    intro x hx _ v hfx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf0, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf1, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf2, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf3, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf4, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf5, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf6, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hf7, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
    · rw [hfH, Option.some.injEq, Prod.mk.injEq] at hfx; rw [← hfx.2]; exact ⟨by simp [locS], by simp [valIsFieldOnly]⟩
  obtain ⟨rfl, rS, hrS, evCS⟩ := evalExprN_isCodecPure pureValRelSpec_twoStream hHFBwd.u8
    (codecHelperFieldOnly_of_base hBaseD) (h2 := hS0) hPure hEnvRel hfvaVars evC
  have evS : EvalFnN wS dSub "IxCodec::read_tag_u64_add"
      [.field (hVal : F), .ptr (.enum byteStreamEnum) a0] hS0 rS hS0 := by
    refine EvalFnN.intro (hPrepS _ rfl) ?_
    simp only [List.zip, CodecPrimSpec.codecReadTagU64AddBody, CodecPrimSpec.popBytesE,
      elabNatExpr_popOneE_var_sb]
    exact popSOneE_build_cons (curVar := "s") (bVar := "b0") (rVar := "b0_r") (by simp) hg0 <|
      popSOneE_build_cons (curVar := "b0_r") (bVar := "b1") (rVar := "b1_r") (by simp) hg1 <|
      popSOneE_build_cons (curVar := "b1_r") (bVar := "b2") (rVar := "b2_r") (by simp) hg2 <|
      popSOneE_build_cons (curVar := "b2_r") (bVar := "b3") (rVar := "b3_r") (by simp) hg3 <|
      popSOneE_build_cons (curVar := "b3_r") (bVar := "b4") (rVar := "b4_r") (by simp) hg4 <|
      popSOneE_build_cons (curVar := "b4_r") (bVar := "b5") (rVar := "b5_r") (by simp) hg5 <|
      popSOneE_build_cons (curVar := "b5_r") (bVar := "b6") (rVar := "b6_r") (by simp) hg6 <|
      popSOneE_build_cons (curVar := "b6_r") (bVar := "b7") (rVar := "rest") (by simp) hg7 evCS
  exact ⟨rfl, hS0, a0, a8, rS, hBSOrig, fun h => hNeBS (by simp) hBSOrig h rfl, hNeA8, hrS, evS⟩

/-- 2. Backward `TVR` soundness of `vCodecQual d "read_tag_u64_add"` (reuses
`CodecPrimSpec.eval_read_tag_u64_add` directly — zero carry-chain proofs duplicated!). -/
theorem vCodec_read_tag_u64_add_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepS : PrepReadTagU64Add wS)
    (hVC : VCodecWorld wD d)
    {dSub hVal : Nat} (hh : hVal ≤ 64)
    {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag_u64_add") [.field (hVal : F), wIn] hD r hD') :
    TagWideBounds 3 ns ∧ hD' = hD ∧
    match decodeTagNWideNat 3 hVal ns with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag_u64_add hVC
  have hplain : Lower.isPlainExpr (vCodecReadTagU64AddBodyF (F := F) d) = true :=
    isPlainExpr_popDBytesF (by simp [Lower.isPlainExpr, Lower.isPlainList])
      (by rw [elabNatExpr, Lower.isPlainExpr_map]; exact isPlainExpr_codecReadTagU64AddCont)
      (by simp [Lower.isPlainExpr])
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn hplain ev
  rcases popDBytesF_inv_tvr L hqD hnilD hconsD
      (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]) (curVar := "s")
      (restVar := "rest") (by decide) (by decide) (by simp) hNL htvr body with
    ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, hpresC, hRF, evC⟩
  · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
      rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
    obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
    rw [decodeTagNWideNat_3_short (by simpa using hlt)]
    refine ⟨?_, rfl, rfl⟩
    rcases ns with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
    all_goals try simp [TagWideBounds, decodeU64LENat]
    simp at hlt; omega
  · rcases pop with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (have hlen := hBinds.length_eq; simp at hlen)
    rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _ | ⟨⟨h2, _, hf2⟩, _ | ⟨⟨h3, _, hf3⟩,
      _ | ⟨⟨h4, _, hf4⟩, _ | ⟨⟨h5, _, hf5⟩, _ | ⟨⟨h6, _, hf6⟩, _ | ⟨⟨h7, _, hf7⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ :=
      codecReadTagU64AddCont_bytes_lt_256 fc hBaseD h0 h1 h2 h3 h4 h5 h6 h7
        hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 evC
    let b0 := UInt8.ofNat n0; let b1 := UInt8.ofNat n1; let b2 := UInt8.ofNat n2; let b3 := UInt8.ofNat n3
    let b4 := UInt8.ofNat n4; let b5 := UInt8.ofNat n5; let b6 := UInt8.ofNat n6; let b7 := UInt8.ofNat n7
    have hbt0 : b0.toNat = n0 := by simp [b0, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb0]
    have hbt1 : b1.toNat = n1 := by simp [b1, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb1]
    have hbt2 : b2.toNat = n2 := by simp [b2, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb2]
    have hbt3 : b3.toNat = n3 := by simp [b3, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb3]
    have hbt4 : b4.toNat = n4 := by simp [b4, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb4]
    have hbt5 : b5.toNat = n5 := by simp [b5, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb5]
    have hbt6 : b6.toNat = n6 := by simp [b6, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb6]
    have hbt7 : b7.toNat = n7 := by simp [b7, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb7]
    obtain ⟨rfl, hS0, a0, a8, rS, hBSOrig, hNotNilA0, hNeA8, hrS, evS⟩ :=
      readTagU64Add_transport_to_stream fc hBaseD hHFBwd hPrepS
        (hbt0.symm ▸ hf0) (hbt1.symm ▸ hf1) (hbt2.symm ▸ hf2) (hbt3.symm ▸ hf3)
        (hbt4.symm ▸ hf4) (hbt5.symm ▸ hf5) (hbt6.symm ▸ hf6) (hbt7.symm ▸ hf7)
        hRF (fun x hxNV hxB hxR hxRest => by simpa [List.zip] using hpresC x hxNV hxB hxR hxRest) evC
    have hSpec := CodecPrimSpec.eval_read_tag_u64_add fc hCodecS hh hBSOrig evS.toEvalFn
    rw [decodeTagNWide_3_cons8_sb, hbt0, hbt1, hbt2, hbt3, hbt4, hbt5, hbt6, hbt7] at hSpec
    refine ⟨?_, rfl, ?_⟩
    · simp [TagWideBounds, TagWordBounds, decodeU64LENat, natLimit]
      omega
    rw [decodeTagNWideNat_3_cons8]
    by_cases hlt64 : CodecPrimSpec.tagR5 hVal +
        (n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 +
          4294967296 * n4 + 1099511627776 * n5 + 281474976710656 * n6 + natLimit * n7) <
        CodecPrimSpec.u64Limit
    · simp only [hlt64, ↓reduceIte] at hSpec ⊢
      obtain ⟨_, hvLt, restPtr, hRestBS, rfl⟩ := hSpec
      cases hrS with
      | tuple items =>
        rcases items with _ | ⟨h0', _ | ⟨h1', _ | ⟨h2', _ | ⟨h3', hnil⟩⟩⟩⟩
        cases hnil
        rw [twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h0',
            twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h1',
            twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h2',
            twoStreamRel_inv_nil_leftB hRestBS hNotNilA0 h3']
        exact ⟨hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩
    · simp only [hlt64, ↓reduceIte] at hSpec ⊢
      obtain ⟨_, rfl⟩ := hSpec
      cases hrS with
      | tuple items =>
        rcases items with _ | ⟨h0', _ | ⟨h1', _ | ⟨h2', _ | ⟨h3', hnil⟩⟩⟩⟩
        cases hnil
        rw [twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h0',
            twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h1',
            twoStreamRel_inv_field ⟨_, rfl⟩ ⟨_, rfl⟩ h2',
            twoStreamRel_inv_leftA ⟨_, rfl⟩ hNeA8 h3']

/-- Shared arm helper (`c = 0, 1, 2`) for `vCodec_read_tag_wide_bwd_tvr`. -/
private theorem vCodec_read_tag_wide_arm_bwd_tvr (fc : FieldCompatible F) {P : Program}
    {cert : ShapeCert} {wD : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub cVal hVal k rung : Nat} (hk : k ∈ [2, 3, 4])
    {rKExpr : Aiur.Generic.Expr F}
    {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hRung : ∀ locD' : Environment F Nat,
      locD'.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
      ∀ v h', EvalExprN wD dSub [] locD' rKExpr hD v h' → h' = hD ∧ v = .field (rung : F))
    (hRungSmall : rung + 4294967296 < natLimit)
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalExprN wD dSub []
      [("c", .field (cVal : F)), ("h", .field (hVal : F)), ("s", wIn)]
      (.letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
        (.call (vCodecQual d "read_u64_le") (some []) [.literal (k : F), .var "s"])
        (.matchValue (.var "ok")
          [ (.literal 1, .tuple [.literal 1, .binary .add rKExpr (.var "lo"), .literal 0, .var "rest"])
          , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .var "s"]) ])) hD r hD') :
    TagWordBounds k ns ∧ hD' = hD ∧
    match (decodeU64LENat k ns).map (fun (x, rs) => (rung + x, rs)) with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hkLt : k < natLimit := by simp at hk; unfold natLimit; omega
  cases ev with
  | letValue evCall hmTup evM =>
    obtain ⟨d1, vk, vs', _, _, _, eK, eS, cal⟩ := KernelPrimSpec.evalExprN_call2_inv evCall
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eK
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
    obtain ⟨rfl, hRes⟩ := vCodec_read_u64_le_bwd_tvr fc L hqD hnilD hconsD hu8 hVC hkLt hNL htvr cal
    cases hdec : decodeU64LENat k ns with
    | none =>
      rw [hdec] at hRes; subst hRes
      simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
      subst hmTup
      obtain ⟨_, _, _, _, evOk, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
      rcases selectArm_lit_step_sb hsel with ⟨h01, _, _⟩ | ⟨_, hselW⟩
      · exact False.elim (zero_ne_one_sb fc h01)
      · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
        rw [List.nil_append] at evArm
        have hfS : ((("ok", Value.field 0) :: ("lo", Value.field 0) :: ("rest", wIn) ::
            [("c", Value.field (cVal : F)), ("h", Value.field (hVal : F)), ("s", wIn)]).find?
            (·.1 == "s")) = some ("s", wIn) := by simp
        obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evArm
        exact ⟨by simp [TagWordBounds, hdec], rfl, rfl⟩
    | some p =>
      rcases p with ⟨x, restNs⟩
      rw [hdec] at hRes
      obtain ⟨_, hx4, vRest, wRest, hRNL, hRTVR, rfl⟩ := hRes
      have hxSmall : x < 4294967296 := hx4 (by simp at hk; omega)
      have hxLtNat : x < natLimit := by unfold natLimit; omega
      have hspX : CodecPrimSpec.split56 x = (x, 0) := CodecPrimSpec.split56_of_lt hxLtNat
      simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
      subst hmTup
      obtain ⟨_, _, _, _, evOk, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
      rcases selectArm_lit_step_sb hsel with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
      · rw [List.nil_append] at evArm
        obtain ⟨_, _, _, _, _, _, _, rfl, e1, eAdd, eZ, eR⟩ := evalExprN_tuple4_inv_sb evArm
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
        obtain ⟨vRK, vLo, _, evRK, evLo, hopAdd⟩ := Backward.evalExprN_binary_inv eAdd
        obtain ⟨rfl, rfl⟩ := hRung _ (by simp) _ _ evRK
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evLo (by simp; rfl)
        simp only [hspX, evalBinOp, Except.ok.injEq] at hopAdd; subst hopAdd
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
        have hvLtNat : rung + x < natLimit := by omega
        have hvU64 : rung + x < CodecPrimSpec.u64Limit := by unfold natLimit CodecPrimSpec.u64Limit at *; omega
        refine ⟨by simp [TagWordBounds, hdec, hxSmall], rfl, ?_⟩
        simp only [Option.map_some, CodecPrimSpec.split56_of_lt hvLtNat]
        exact ⟨hvU64, vRest, wRest, hRNL, hRTVR, by congr 1; simp [Nat.cast_add]⟩
      · exact False.elim (hne1 rfl)

/-- 3. Backward `TVR` soundness of `vCodecQual d "read_tag_wide"`. -/
theorem vCodec_read_tag_wide_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub cVal hVal : Nat} (hcLt : cVal < natLimit) (hh : hVal ≤ 64)
    {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag_wide")
      [.field (cVal : F), .field (hVal : F), wIn] hD r hD') :
    TagWideBounds cVal ns ∧ hD' = hD ∧
    match decodeTagNWideNat cVal hVal ns with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag_wide hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rw [vCodecReadTagWideBodyF, Lower.isPlainExpr_map]; rfl) ev
  simp only [vCodecReadTagWideBodyF, CodecPrimSpec.codecReadTagWideBody, matchE, vE, litE, addE,
    CodecPrimSpec.mulE, callE, elabNatExpr, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at body
  obtain ⟨vc, _, _, _, evC, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evC (by simp; rfl)
  have hR2 : ∀ locD' : Environment F Nat,
      locD'.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
      ∀ v h', EvalExprN wD dSub [] locD'
        (.binary .add (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
          (.binary .mul (.literal ((256 : Nat) : F)) (.var "h"))) hD v h' →
        h' = hD ∧ v = .field ((CodecPrimSpec.tagR2 hVal : Nat) : F) := by
    intro l hf v h' e
    obtain ⟨_, _, _, e1, e2, hop⟩ := Backward.evalExprN_binary_inv e
    obtain ⟨_, _, _, e2c, eh1, hm1⟩ := Backward.evalExprN_binary_inv e1
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2c
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf eh1
    obtain ⟨_, _, _, e256c, eh2, hm2⟩ := Backward.evalExprN_binary_inv e2
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e256c
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hf eh2
    simp only [evalBinOp, Except.ok.injEq] at hm1 hm2; subst hm1; subst hm2
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    exact ⟨rfl, by simp [CodecPrimSpec.tagR2]⟩
  rcases selectArm_lit_step_sb hsel with ⟨hc0, rfl, rfl⟩ | ⟨hne0, hsel1⟩
  · have hEq0 : cVal = 0 := fc.natCast_inj56 hcLt (by unfold natLimit; omega) hc0; subst hEq0
    rw [List.nil_append] at evArm
    exact vCodec_read_tag_wide_arm_bwd_tvr fc L hqD hnilD hconsD hu8 hVC (cVal := 0) (by decide)
      hR2 (by unfold CodecPrimSpec.tagR2 natLimit; omega) hNL htvr
      (by simpa only [List.zip, List.zipWith, Nat.cast_zero, Nat.cast_one] using evArm)
  rcases selectArm_lit_step_sb hsel1 with ⟨hc1, rfl, rfl⟩ | ⟨hne1, hsel2⟩
  · have hEq1 : cVal = 1 := fc.natCast_inj56 hcLt (by unfold natLimit; omega) hc1; subst hEq1
    rw [List.nil_append] at evArm
    have hR3 : ∀ locD' : Environment F Nat,
        locD'.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
        ∀ v h', EvalExprN wD dSub [] locD'
          (.binary .add (.binary .add (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
            (.binary .mul (.literal ((256 : Nat) : F)) (.var "h"))) (.literal ((65536 : Nat) : F)))
          hD v h' → h' = hD ∧ v = .field ((CodecPrimSpec.tagR3 hVal : Nat) : F) := by
      intro l hf v h' e
      obtain ⟨_, _, _, e1, e2, hop⟩ := Backward.evalExprN_binary_inv e
      obtain ⟨rfl, rfl⟩ := hR2 l hf _ _ e1
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      exact ⟨rfl, by simp [CodecPrimSpec.tagR3]⟩
    exact vCodec_read_tag_wide_arm_bwd_tvr fc L hqD hnilD hconsD hu8 hVC (cVal := 1) (by decide)
      hR3 (by unfold CodecPrimSpec.tagR3 CodecPrimSpec.tagR2 natLimit; omega) hNL htvr
      (by simpa only [List.zip, List.zipWith, Nat.cast_zero, Nat.cast_one] using evArm)
  rcases selectArm_lit_step_sb hsel2 with ⟨hc2, rfl, rfl⟩ | ⟨hne2, hsel3⟩
  · have hEq2 : cVal = 2 := fc.natCast_inj56 hcLt (by unfold natLimit; omega) hc2; subst hEq2
    rw [List.nil_append] at evArm
    have hR4 : ∀ locD' : Environment F Nat,
        locD'.find? (·.1 == "h") = some ("h", .field (hVal : F)) →
        ∀ v h', EvalExprN wD dSub [] locD'
          (.binary .add (.binary .add (.binary .add
            (.binary .mul (.literal ((2 : Nat) : F)) (.var "h"))
            (.binary .mul (.literal ((256 : Nat) : F)) (.var "h")))
            (.literal ((65536 : Nat) : F))) (.literal ((16777216 : Nat) : F)))
          hD v h' → h' = hD ∧ v = .field ((CodecPrimSpec.tagR4 hVal : Nat) : F) := by
      intro l hf v h' e
      obtain ⟨_, _, _, e1, e2, hop⟩ := Backward.evalExprN_binary_inv e
      obtain ⟨_, _, _, e1a, e1b, hop1⟩ := Backward.evalExprN_binary_inv e1
      obtain ⟨rfl, rfl⟩ := hR2 l hf _ _ e1a
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1b
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2
      simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      exact ⟨rfl, by simp [CodecPrimSpec.tagR4, CodecPrimSpec.tagR3]⟩
    exact vCodec_read_tag_wide_arm_bwd_tvr fc L hqD hnilD hconsD hu8 hVC (by decide)
      hR4 (by unfold CodecPrimSpec.tagR4 CodecPrimSpec.tagR3 CodecPrimSpec.tagR2 natLimit; omega) hNL htvr
      (by simpa only [List.zip, List.zipWith, Nat.cast_zero, Nat.cast_one] using evArm)
  rcases selectArm_lit_step_sb hsel3 with ⟨hc3, rfl, rfl⟩ | ⟨hne3, hselW⟩
  · have hEq3 : cVal = 3 := fc.natCast_inj56 hcLt (by unfold natLimit; omega) hc3; subst hEq3
    rw [List.nil_append] at evArm
    obtain ⟨d1, vh, vs', _, _, _, eH, eS, cal⟩ := KernelPrimSpec.evalExprN_call2_inv evArm
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eH (by simp; rfl)
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
    exact vCodec_read_tag_u64_add_bwd_tvr fc L hqD hnilD hconsD hCodecS hBaseD hHFBwd hPrepAddS
      hVC hh hNL htvr cal
  · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
    rw [List.nil_append] at evArm
    have hfS : (["c", "h", "s"].zip [.field (cVal : F), .field (hVal : F), wIn]).find? (·.1 == "s") = some ("s", wIn) := by
      simp [List.zip]
    obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS (by simpa [Nat.cast_zero] using evArm)
    have hne : cVal ≠ 0 ∧ cVal ≠ 1 ∧ cVal ≠ 2 ∧ cVal ≠ 3 :=
      ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]),
       fun h => hne2 (by simp [h]), fun h => hne3 (by simp [h])⟩
    have hnone : decodeTagNWideNat cVal hVal ns = none := by
      unfold decodeTagNWideNat; split <;> simp_all
    rw [hnone]
    refine ⟨?_, rfl, rfl⟩
    unfold TagWideBounds
    split <;> simp_all

/-- 4. Backward `TVR` soundness of `vCodecQual d "read_tag_tail"`. -/
theorem vCodec_read_tag_tail_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub qVal hVal : Nat} (hqLt : qVal < 256) (hh : hVal ≤ 64)
    {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag_tail")
      [.field (qVal : F), .field (hVal : F), wIn] hD r hD') :
    TagTailBounds qVal hVal ns ∧ hD' = hD ∧
    match decodeTagNTailNat qVal hVal ns with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag_tail hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  obtain ⟨vLt, _, _, _, evLt, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
  obtain ⟨_, vq, vh, _, _, _, eQ, eH, calLt⟩ := KernelPrimSpec.evalExprN_call2_inv evLt
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eQ (by simp; rfl)
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eH (by simp; rfl)
  obtain ⟨rfl, a, b, ha, hb, hva, hvb, rfl⟩ := hBaseD.u8_raw_lt _ _ _ _ _ calLt.toEvalFn
  have haE : qVal = a := fc.natCast_inj (by omega) (by omega) (Value.field.inj hva)
  have hbE : hVal = b := fc.natCast_inj (by omega) (by omega) (Value.field.inj hvb)
  subst haE; subst hbE
  by_cases hltQH : qVal < hVal
  · simp only [hltQH, ↓reduceIte] at hsel
    rcases selectArm_lit_step_sb hsel with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
    · rw [List.nil_append] at evArm
      rcases popDOneF_inv_tvr L hqD hnilD hconsD (by decide) (by simp) htvr evArm with
        ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, _, _, htlTVR, evC⟩
      · cases hNL with
        | nil _ =>
          have hfS : [("q", Value.field (qVal : F)), ("h", Value.field (hVal : F)), ("s", wIn)].find? (·.1 == "s") = some ("s", wIn) := by simp
          obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
          simp [TagTailBounds, decodeTagNTailNat, hltQH]
      · cases hNL with
        | cons _ htlNL =>
          obtain ⟨_, _, _, _, _, _, _, rfl, e1, eAdd, eZ, eR⟩ := evalExprN_tuple4_inv_sb evC
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
          obtain ⟨v1, v2, _, e12, eLo, hop2⟩ := Backward.evalExprN_binary_inv eAdd
          obtain ⟨va, vb, _, ea, eb, hop1⟩ := Backward.evalExprN_binary_inv e12
          obtain ⟨_, _, _, e2c, eh2, hmH⟩ := Backward.evalExprN_binary_inv ea
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2c
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eh2 (by simp; rfl)
          obtain ⟨_, _, _, e256c, eq2, hmQ⟩ := Backward.evalExprN_binary_inv eb
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e256c
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eq2 (by simp; rfl)
          obtain ⟨rfl, hbn, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 hnLt (by simp) eLo
          simp only [evalBinOp, Except.ok.injEq] at hmH hmQ; subst hmH; subst hmQ
          simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
          simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
          have hvLt : CodecPrimSpec.tagR1 hVal + 256 * qVal + n < natLimit := by
            unfold CodecPrimSpec.tagR1 natLimit; omega
          have hvU64 : CodecPrimSpec.tagR1 hVal + 256 * qVal + n < CodecPrimSpec.u64Limit := by
            unfold natLimit CodecPrimSpec.u64Limit at *; omega
          refine ⟨by simp [TagTailBounds, hltQH, hbn], rfl, ?_⟩
          simp only [decodeTagNTailNat, hltQH, ↓reduceIte, CodecPrimSpec.split56_of_lt hvLt]
          exact ⟨hvU64, vTl, wTl, htlNL, htlTVR, by
            congr 1; simp [CodecPrimSpec.tagR1]⟩
    · exact False.elim (hne1 (by simp))
  · simp only [hltQH, ↓reduceIte] at hsel
    rcases selectArm_lit_step_sb hsel with ⟨h01, _, _⟩ | ⟨_, hselW⟩
    · rw [Nat.cast_zero] at h01; exact False.elim (zero_ne_one_sb fc h01)
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
      rw [List.nil_append] at evArm
      cases evArm with
      | call _ haC calW =>
        cases haC with
        | cons eSub t1 =>
          cases t1 with
          | cons eH2 t2 =>
            cases t2 with
            | cons eS2 t3 =>
              cases t3
              obtain ⟨_, _, _, eQ2, eH1, hopSub⟩ := Backward.evalExprN_binary_inv eSub
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eQ2 (by simp; rfl)
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eH1 (by simp; rfl)
              simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eH2 (by simp; rfl)
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS2 (by simp; rfl)
              have hsub : (qVal : F) - (hVal : F) = ((qVal - hVal : Nat) : F) := by
                rw [Nat.cast_sub (by omega)]
              rw [hsub] at calW
              have hRes := vCodec_read_tag_wide_bwd_tvr fc L hqD hnilD hconsD hCodecS hBaseD hHFBwd
                hPrepAddS hu8 hVC (by unfold natLimit; omega) hh hNL htvr calW
              simpa [TagTailBounds, decodeTagNTailNat, hltQH] using hRes

omit [Field F] in
private theorem matchPattern_tuple4_inv_sb {wD : World F} {hD : Heap F}
    {n0 n1 n2 n3 : String} {v0 v1 v2 v3 : SourceValue F} {binds : Environment F Nat}
    (hm : wD.matchPattern [] hD (.tuple [.bind n0, .bind n1, .bind n2, .bind n3])
      (.tuple [v0, v1, v2, v3]) = .ok (some binds)) :
    binds = [(n0, v0), (n1, v1), (n2, v2), (n3, v3)] := by
  simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hm
  exact hm.symm

private theorem evalExprN_call3_inv_sb {w : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.call nm (some []) [e0, e1, e2]) h r h') :
    ∃ d1 v0 v1 v2 h1 h2 h3, d1 < d ∧
      EvalExprN w d [] loc e0 h v0 h1 ∧
      EvalExprN w d [] loc e1 h1 v1 h2 ∧
      EvalExprN w d [] loc e2 h2 v2 h3 ∧
      EvalFnN w d1 nm [v0, v1, v2] h3 r h' := by
  cases ev with
  | call hlt ha cal =>
    rcases ha with _ | ⟨ev0, _ | ⟨ev1, _ | ⟨ev2, hnil⟩⟩⟩
    cases hnil
    have hinst : instanceName [] nm (some []) = nm := by simp [instanceName, Instance.symbol]
    rw [hinst] at cal
    exact ⟨_, _, _, _, _, _, _, hlt, ev0, ev1, ev2, cal⟩

private theorem evalExprN_let_inv_sb {w : World F} {d : Nat} {loc : Environment F Nat}
    {pat : Aiur.Generic.Pattern F} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.letValue pat e body) h r h') :
    ∃ v1 h1 binds, EvalExprN w d [] loc e h v1 h1 ∧
      w.matchPattern [] h1 pat v1 = .ok (some binds) ∧
      EvalExprN w d [] (binds ++ loc) body h1 r h' := by
  cases ev with
  | letValue ev1 hm ev2 => exact ⟨_, _, _, ev1, hm, ev2⟩

private theorem vCodec_read_tag0_match_arm_bwd (fc : FieldCompatible F) {wD : World F}
    {dSub : Nat} {locD : Environment F Nat} {okVal loVal hiVal wRest wIn r : SourceValue F}
    {hD hD' : Heap F}
    (hfS : locD.find? (·.1 == "s") = some ("s", wIn))
    (evM2 : EvalExprN wD dSub []
      (("ok", okVal) :: ("lo", loVal) :: ("hi", hiVal) :: ("r", wRest) :: locD)
      (.matchValue (.var "ok")
        [ (.literal 1, .tuple [.literal 1, .var "lo", .var "hi", .var "r"])
        , (.wildcard, .tuple [.literal 0, .literal 0, .literal 0, .var "s"]) ]) hD r hD') :
    (okVal = .field 0 → hD' = hD ∧ r = .tuple [.field 0, .field 0, .field 0, wIn]) ∧
    (okVal = .field 1 → hD' = hD ∧ r = .tuple [.field 1, loVal, hiVal, wRest]) := by
  obtain ⟨_, _, _, _, evOk, hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv evM2
  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
  constructor
  · intro h0; subst h0
    rcases selectArm_lit_step_sb hsel2 with ⟨h01, _, _⟩ | ⟨_, hsel2W⟩
    · exact False.elim (zero_ne_one_sb fc h01)
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hsel2W
      rw [List.nil_append] at evArm2
      exact fail4_bwd_sb (by simp [hfS]) evArm2
  · intro h1; subst h1
    rcases selectArm_lit_step_sb hsel2 with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
    · rw [List.nil_append] at evArm2
      obtain ⟨_, _, _, _, _, _, _, rfl, e1, eLo, eHi, eR2⟩ := evalExprN_tuple4_inv_sb evArm2
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLo (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eHi (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR2 (by simp; rfl)
      exact ⟨rfl, rfl⟩
    · exact False.elim (hne1 rfl)

private theorem evalExprN_sub128_inv_sb {wD : World F} {dSub n : Nat}
    {locD : Environment F Nat} {hD hD' : Heap F} {v : SourceValue F}
    (hle : 128 ≤ n)
    (hfBf : locD.find? (·.1 == "bf") = some ("bf", .field (n : F)))
    (ev : EvalExprN wD dSub [] locD
      (.binary .sub (.var "bf") (.literal ((128 : Nat) : F))) hD v hD') :
    hD' = hD ∧ v = .field ((n - 128 : Nat) : F) := by
  obtain ⟨_, _, _, eBf2, e128', hopSub⟩ := Backward.evalExprN_binary_inv ev
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfBf eBf2
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e128'
  simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
  exact ⟨rfl, by rw [Nat.cast_sub hle]⟩

set_option maxRecDepth 2000 in
/-- 5. Backward `TVR` soundness of `vCodecQual d "read_tag0"`. -/
theorem vCodec_read_tag0_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag0") [wIn] hD r hD') :
    TagN0Bounds ns ∧ hD' = hD ∧
    match decodeTagN0Nat ns with
    | some (v, restNs) =>
      v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag0 hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  rcases popDOneF_inv_tvr L hqD hnilD hconsD (by decide) (by simp) htvr body with
    ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, _, _, htlTVR, evC⟩
  · cases hNL with
    | nil _ =>
      have hfS : [("s", wIn)].find? (·.1 == "s") = some ("s", wIn) := by simp
      obtain ⟨rfl, rfl⟩ := fail4_bwd_sb hfS evF
      exact ⟨trivial, rfl, rfl⟩
  · cases hNL with
    | cons _ htlNL =>
      obtain ⟨vbf, _, evBf, evM1⟩ := Backward.evalExprN_let_bind_inv evC
      obtain ⟨_, vb', _, _, evB, calTo⟩ := KernelPrimSpec.evalExprN_call1_inv evBf
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evB (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := hBaseD.u8_to_field _ _ _ _ calTo.toEvalFn
      obtain ⟨vLt, _, _, _, evLt, hsel1, evArm1⟩ := KernelPrimSpec.evalExprN_match_inv evM1
      obtain ⟨_, va, vb, _, _, _, eBf, e128, calLt⟩ := KernelPrimSpec.evalExprN_call2_inv evLt
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBf (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e128
      obtain ⟨rfl, a, b, ha, hb, hva, hvb, rfl⟩ := hBaseD.u8_raw_lt _ _ _ _ _ calLt.toEvalFn
      have haE : n = a := fc.natCast_inj56 hnLt (by unfold natLimit; omega) (Value.field.inj hva)
      have hbE : 128 = b := fc.natCast_inj (by omega) (by omega) (Value.field.inj hvb)
      subst haE; subst hbE
      by_cases hlt128 : n < 128
      · simp only [hlt128, ↓reduceIte] at hsel1
        rcases selectArm_lit_step_sb hsel1 with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
        · rw [List.nil_append] at evArm1
          obtain ⟨_, _, _, _, _, _, _, rfl, e1, eBf2, eZ, eR⟩ := evalExprN_tuple4_inv_sb evArm1
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBf2 (by simp; rfl)
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
          have hvLt : n < natLimit := by unfold natLimit; omega
          have hvU64 : n < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
          refine ⟨⟨by omega, fun h => (h hlt128).elim⟩, rfl, ?_⟩
          simp only [decodeTagN0Nat, hlt128, ↓reduceIte, CodecPrimSpec.split56_of_lt hvLt]
          exact ⟨hvU64, vTl, wTl, htlNL, htlTVR, by simp⟩
        · exact False.elim (hne1 (by simp))
      · simp only [hlt128, ↓reduceIte] at hsel1
        rcases selectArm_lit_step_sb hsel1 with ⟨h01, _, _⟩ | ⟨_, hselW⟩
        · rw [Nat.cast_zero] at h01; exact False.elim (zero_ne_one_sb fc h01)
        · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
          rw [List.nil_append] at evArm1
          obtain ⟨_, _, _, evTail, hmTup, evM2⟩ := evalExprN_let_inv_sb evArm1
          obtain ⟨_, _, _, _, _, _, _, _, eSub, e64, eR, calTail⟩ := evalExprN_call3_inv_sb evTail
          obtain ⟨rfl, rfl⟩ := evalExprN_sub128_inv_sb (Nat.le_of_not_lt hlt128) (by simp) eSub
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e64
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
          obtain ⟨hBounds, rfl, hTailRes⟩ := vCodec_read_tag_tail_bwd_tvr fc L hqD hnilD hconsD hCodecS
            hBaseD hHFBwd hPrepAddS hu8 hVC (qVal := n - 128) (hVal := 64)
            (by omega) (Nat.le_refl 64) htlNL htlTVR calTail
          refine ⟨⟨by omega, fun _ => hBounds⟩, ?_⟩
          simp only [decodeTagN0Nat, hlt128, ↓reduceIte]
          cases hdec : decodeTagNTailNat (n - 128) 64 _ with
          | none =>
            rw [hdec] at hTailRes; subst hTailRes
            have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
            exact (vCodec_read_tag0_match_arm_bwd fc rfl
              (by simpa only [List.cons_append, List.nil_append] using evM2)).1 rfl
          | some p =>
            rcases p with ⟨v, restNs⟩
            rw [hdec] at hTailRes
            obtain ⟨hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hTailRes
            have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
            obtain ⟨rfl, rfl⟩ := (vCodec_read_tag0_match_arm_bwd fc rfl
              (by simpa only [List.cons_append, List.nil_append] using evM2)).2 rfl
            exact ⟨rfl, hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩

/-- 6. Backward `TVR` soundness of `vCodecQual d "read_tag2"`. -/
theorem vCodec_read_tag2_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag2") [wIn] hD r hD') :
    TagN2Bounds ns ∧ hD' = hD ∧
    match decodeTagN2Nat ns with
    | some (flag, v, restNs) =>
      flag < 4 ∧ v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field (flag : F), .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag2 hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  rcases popDOneF_inv_tvr L hqD hnilD hconsD (by decide) (by simp) htvr body with
    ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, _, _, htlTVR, evC⟩
  · cases hNL with
    | nil _ =>
      have hfS : [("s", wIn)].find? (·.1 == "s") = some ("s", wIn) := by simp
      obtain ⟨rfl, rfl⟩ := fail5_bwd_sb hfS evF
      exact ⟨trivial, rfl, rfl⟩
  · cases hNL with
    | cons _ htlNL =>
      cases evC with
      | letValue evBD hmBD ev1 =>
        obtain ⟨_, vb', _, _, evB, calBD⟩ := KernelPrimSpec.evalExprN_call1_inv evBD
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evB (by simp; rfl)
        obtain ⟨rfl, bNat, hbLt, hvb, rfl⟩ := hBaseD.u8_bit_decomposition _ _ _ _ calBD.toEvalFn
        have hbE : n = bNat := fc.natCast_inj56 hnLt (by unfold natLimit; omega) (Value.field.inj hvb)
        subst hbE
        simp [List.range_succ, List.range_zero, World.matchPattern, matchPatternWith,
          matchListWith, bind, Except.bind, pure, Except.pure] at hmBD
        subst hmBD
        obtain ⟨vFl, _, evFl, ev2⟩ := Backward.evalExprN_let_bind_inv (by simpa using ev1)
        obtain ⟨_, _, _, eK6, e2K7, hopFl⟩ := Backward.evalExprN_binary_inv evFl
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK6 (by simp; rfl)
        obtain ⟨_, _, _, e2c, eK7, hmK7⟩ := Backward.evalExprN_binary_inv e2K7
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e2c
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK7 (by simp; rfl)
        simp only [evalBinOp, Except.ok.injEq] at hmK7; subst hmK7
        simp only [evalBinOp, Except.ok.injEq] at hopFl; subst hopFl
        have hFlagEq : (((n / 64) % 2 : Nat) : F) + 2 * (((n / 128) % 2 : Nat) : F) =
            ((n / 64 : Nat) : F) := by
          have h : (n / 64) % 2 + 2 * ((n / 128) % 2) = n / 64 := by omega
          calc (((n / 64) % 2 : Nat) : F) + 2 * (((n / 128) % 2 : Nat) : F)
              = (((n / 64) % 2 + 2 * ((n / 128) % 2) : Nat) : F) := by push_cast; rfl
            _ = ((n / 64 : Nat) : F) := by rw [h]
        rw [hFlagEq] at ev2
        obtain ⟨vLo, _, evLo, evM⟩ := Backward.evalExprN_let_bind_inv ev2
        obtain ⟨_, _, _, eL3, e16, hopL4⟩ := Backward.evalExprN_binary_inv evLo
        obtain ⟨_, _, _, eL2, e8, hopL3⟩ := Backward.evalExprN_binary_inv eL3
        obtain ⟨_, _, _, eL1, e4, hopL2⟩ := Backward.evalExprN_binary_inv eL2
        obtain ⟨_, _, _, eK0, e2, hopL1⟩ := Backward.evalExprN_binary_inv eL1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK0 (by simp; rfl)
        obtain ⟨_, _, _, ec1, ek1, hm1⟩ := Backward.evalExprN_binary_inv e2
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec1
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek1 (by simp; rfl)
        obtain ⟨_, _, _, ec2, ek2, hm2⟩ := Backward.evalExprN_binary_inv e4
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec2
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek2 (by simp; rfl)
        obtain ⟨_, _, _, ec3, ek3, hm3⟩ := Backward.evalExprN_binary_inv e8
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec3
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek3 (by simp; rfl)
        obtain ⟨_, _, _, ec4, ek4, hm4⟩ := Backward.evalExprN_binary_inv e16
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv ec4
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb ek4 (by simp; rfl)
        simp only [evalBinOp, Except.ok.injEq] at hm1; subst hm1
        simp only [evalBinOp, Except.ok.injEq] at hopL1; subst hopL1
        simp only [evalBinOp, Except.ok.injEq] at hm2; subst hm2
        simp only [evalBinOp, Except.ok.injEq] at hopL2; subst hopL2
        simp only [evalBinOp, Except.ok.injEq] at hm3; subst hm3
        simp only [evalBinOp, Except.ok.injEq] at hopL3; subst hopL3
        simp only [evalBinOp, Except.ok.injEq] at hm4; subst hm4
        simp only [evalBinOp, Except.ok.injEq] at hopL4; subst hopL4
        have hLowEq : ((((n % 2 : Nat) : F) + 2 * (((n / 2) % 2 : Nat) : F)) +
            4 * (((n / 4) % 2 : Nat) : F) +
            8 * (((n / 8) % 2 : Nat) : F) +
            16 * (((n / 16) % 2 : Nat) : F)) = ((n % 32 : Nat) : F) := by
          have h : n % 2 + 2 * ((n / 2) % 2) + 4 * ((n / 4) % 2) + 8 * ((n / 8) % 2) + 16 * ((n / 16) % 2) = n % 32 := by omega
          calc ((((n % 2 : Nat) : F) + 2 * (((n / 2) % 2 : Nat) : F)) +
                4 * (((n / 4) % 2 : Nat) : F) +
                8 * (((n / 8) % 2 : Nat) : F) +
                16 * (((n / 16) % 2 : Nat) : F))
              = ((n % 2 + 2 * ((n / 2) % 2) + 4 * ((n / 4) % 2) + 8 * ((n / 8) % 2) + 16 * ((n / 16) % 2) : Nat) : F) := by push_cast; rfl
            _ = ((n % 32 : Nat) : F) := by rw [h]
        rw [hLowEq] at evM
        obtain ⟨vk5, _, _, _, evK5, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evM
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evK5 (by simp; rfl)
        by_cases hlt32 : n % 64 < 32
        · have hk5Z : (n / 32) % 2 = 0 := by omega
          rw [hk5Z] at hsel
          rcases selectArm_lit_step_sb hsel with ⟨_, rfl, rfl⟩ | ⟨hne0, _⟩
          · rw [List.nil_append] at evArm
            obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e1, eF, eL, eZ, eR⟩ := evalExprN_tuple5_inv_sb evArm
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eF (by simp; rfl)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eL (by simp; rfl)
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
            have hpay : n % 64 = n % 32 := by omega
            have hvLt : n % 64 < natLimit := by unfold natLimit; omega
            have hvU64 : n % 64 < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
            refine ⟨⟨by omega, fun h => (h hlt32).elim⟩, rfl, ?_⟩
            simp only [decodeTagN2Nat, hlt32, ↓reduceIte, CodecPrimSpec.split56_of_lt hvLt]
            rw [hpay]
            exact ⟨by omega, by omega, vTl, wTl, htlNL, htlTVR, by simp⟩
          · exact False.elim (hne0 (by simp))
        · have hk5O : (n / 32) % 2 = 1 := by omega
          rw [hk5O] at hsel
          rcases selectArm_lit_step_sb hsel with ⟨h10, _, _⟩ | ⟨_, hselW⟩
          · rw [Nat.cast_one] at h10; exact False.elim (zero_ne_one_sb fc h10.symm)
          · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
            rw [List.nil_append] at evArm
            cases evArm with
            | letValue evTail hmTup evM2 =>
              obtain ⟨_, _, _, _, _, _, _, _, eLow2, e16', eR, calTail⟩ := evalExprN_call3_inv_sb evTail
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLow2 (by simp; rfl)
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e16'
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
              have hpaySub : n % 64 - 32 = n % 32 := by omega
              obtain ⟨hBounds, rfl, hTailRes⟩ := vCodec_read_tag_tail_bwd_tvr fc L hqD hnilD hconsD hCodecS
                hBaseD hHFBwd hPrepAddS hu8 hVC (qVal := n % 32) (hVal := 16) (by omega) (by omega) htlNL htlTVR
                (by simpa using calTail)
              refine ⟨⟨by omega, fun _ => by rw [hpaySub]; exact hBounds⟩, ?_⟩
              simp only [decodeTagN2Nat, hlt32, ↓reduceIte, hpaySub]
              cases hdec : decodeTagNTailNat (n % 32) 16 _ with
              | none =>
                rw [hdec] at hTailRes; subst hTailRes
                have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
                obtain ⟨_, _, _, _, evOk, hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa only [List.cons_append, List.nil_append] using evM2)
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
                rcases selectArm_lit_step_sb hsel2 with ⟨h01, _, _⟩ | ⟨_, hsel2W⟩
                · exact False.elim (zero_ne_one_sb fc h01)
                · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hsel2W
                  rw [List.nil_append] at evArm2
                  exact fail5_bwd_sb (by simp) evArm2
              | some p =>
                rcases p with ⟨v, restNs⟩
                rw [hdec] at hTailRes
                obtain ⟨hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hTailRes
                have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
                obtain ⟨_, _, _, _, evOk, hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa only [List.cons_append, List.nil_append] using evM2)
                obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
                rcases selectArm_lit_step_sb hsel2 with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
                · rw [List.nil_append] at evArm2
                  obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e1, eFl2, eLo2, eHi2, eR2⟩ := evalExprN_tuple5_inv_sb evArm2
                  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eFl2 (by simp; rfl)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLo2 (by simp; rfl)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eHi2 (by simp; rfl)
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR2 (by simp; rfl)
                  exact ⟨rfl, by omega, hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩
                · exact False.elim (hne1 rfl)

private theorem evalExprN_let_hint_tuple2_inv_bwd {w : World F} {d : Nat}
    {loc : Environment F Nat} {x y ch : String} {t : Generic.Ty}
    {key body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc
      (.letValue (.tuple [.bind x, .bind y]) (.hint t key ch) body) h r h') :
    ∃ (kw : SourceValue F) (hm : Heap F) (vx vy : SourceValue F),
      EvalExprN w d [] loc key h kw hm ∧
      EvalExprN w d [] ((x, vx) :: (y, vy) :: loc) body hm r h' := by
  cases ev with
  | letValue evH hmH evB =>
    cases evH with
    | hint evK _hty =>
      rename_i cw
      cases hcw : cw.toValue with
      | field _ | ptr _ _ | construct _ _ _ =>
        rw [hcw] at hmH; simp [World.matchPattern, matchPatternWith] at hmH
      | tuple vs =>
        rw [hcw] at hmH
        rcases vs with _ | ⟨vx, _ | ⟨vy, _ | _⟩⟩ <;>
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmH
        subst hmH
        exact ⟨_, _, vx, vy, evK, evB⟩

private theorem evalExprN_let_tuple2_wild2_inv_bwd {w : World F} {d : Nat}
    {loc : Environment F Nat} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.letValue (.tuple [.wildcard, .wildcard]) e body) h r h') :
    ∃ (v0 v1 : SourceValue F) (hm : Heap F),
      EvalExprN w d [] loc e h (.tuple [v0, v1]) hm ∧
      EvalExprN w d [] loc body hm r h' := by
  cases ev with
  | letValue evE hmE evB =>
    rename_i inp _ _
    cases inp with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith] at hmE
    | tuple vs =>
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmE
      subst hmE
      exact ⟨v0, v1, _, evE, evB⟩

/-- 7. Backward `TVR` soundness of `vCodecQual d "read_tag4"` (`ixcc.divmod` bit-split). -/
theorem vCodec_read_tag4_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD wS : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hCodecS : CodecPrimSpec.CodecPrimWorld wS)
    (hBaseD : CodecPrimSpec.CodecPrimBaseContracts wD)
    (hHFBwd : CodecHelperHeapFree wD wS)
    (hPrepAddS : PrepReadTagU64Add wS)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_tag4") [wIn] hD r hD') :
    TagN4Bounds ns ∧ hD' = hD ∧
    match decodeTagN4Nat ns with
    | some (flag, v, restNs) =>
      flag < 16 ∧ v < CodecPrimSpec.u64Limit ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .field (flag : F), .field ((CodecPrimSpec.split56 v).1 : F),
                    .field ((CodecPrimSpec.split56 v).2 : F), wRest]
    | none => r = .tuple [.field 0, .field 0, .field 0, .field 0, wIn] := by
  have hfn := vCodecWorld_hasFn_read_tag4 hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  rcases popDOneF_inv_tvr L hqD hnilD hconsD (by decide) (by simp) htvr body with
    ⟨c, rfl, hkNil, evF⟩ | ⟨c, n, addr, vTl, wTl, rfl, hkCons, hnLt, _, _, htlTVR, evC⟩
  · cases hNL with
    | nil _ =>
      have hfS : [("s", wIn)].find? (·.1 == "s") = some ("s", wIn) := by simp
      obtain ⟨rfl, rfl⟩ := fail5_bwd_sb hfS evF
      exact ⟨trivial, rfl, rfl⟩
  · cases hNL with
    | cons _ htlNL =>
      -- 1. bf = UInt8::from_field(b) ⇒ n < 256
      obtain ⟨vBf, _, evBf, ev1⟩ := Backward.evalExprN_let_bind_inv evC
      obtain ⟨rfl, hn256, rfl⟩ := evalExprN_u8FromFF_inv_nat fc hu8 hnLt (by simp) evBf
      -- 2. (flag, rem16) = hint(bf, 16)
      obtain ⟨_, _, vFlag, vRem16, evK1, ev2⟩ := evalExprN_let_hint_tuple2_inv_bwd ev1
      obtain ⟨_, _, _, rfl, eBf1, e16⟩ := evalExprN_tuple2_inv_sb evK1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBf1 (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e16
      -- 3. (k3, _low) = hint(rem16, 8)
      obtain ⟨_, _, vK3, vLowH, evK2, ev3⟩ := evalExprN_let_hint_tuple2_inv_bwd ev2
      obtain ⟨_, _, _, rfl, eRem, e8⟩ := evalExprN_tuple2_inv_sb evK2
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eRem (by simp; rfl)
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
      -- 4. low = (bf - 16 * flag) - 8 * k3
      obtain ⟨vLo, _, evLo, ev4⟩ := Backward.evalExprN_let_bind_inv ev3
      obtain ⟨_, _, _, eSub1, eMul8, opSub2⟩ := Backward.evalExprN_binary_inv evLo
      obtain ⟨_, _, _, eBf2, eMul16, opSub1⟩ := Backward.evalExprN_binary_inv eSub1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eBf2 (by simp; rfl)
      obtain ⟨_, vFlag', _, e16', eFl, opMul16⟩ := Backward.evalExprN_binary_inv eMul16
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e16'
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eFl (by simp; rfl)
      cases vFlag with
      | ptr _ _ | tuple _ | construct _ _ _ => simp [evalBinOp] at opMul16
      | field flF =>
        simp only [evalBinOp, Except.ok.injEq] at opMul16; subst opMul16
        simp only [evalBinOp, Except.ok.injEq] at opSub1; subst opSub1
        obtain ⟨_, vK3', _, e8', eK3, opMul8⟩ := Backward.evalExprN_binary_inv eMul8
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8'
        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK3 (by simp; rfl)
        cases vK3 with
        | ptr _ _ | tuple _ | construct _ _ _ => simp [evalBinOp] at opMul8
        | field k3F =>
          simp only [evalBinOp, Except.ok.injEq] at opMul8; subst opMul8
          simp only [evalBinOp, Except.ok.injEq] at opSub2; subst opSub2
          -- 5. (_, _) = UInt8::from_fields(32 * low, flag)
          obtain ⟨_, _, _, evFF, ev5⟩ := evalExprN_let_tuple2_wild2_inv_bwd ev4
          cases evFF with
          | call _ haFF calFF =>
            cases haFF with | cons eA1 t1 =>
            cases t1 with | cons eA2 t2 =>
            cases t2
            obtain ⟨_, _, _, e32, eLow1, op32⟩ := Backward.evalExprN_binary_inv eA1
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e32
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLow1 (by simp; rfl)
            simp only [evalBinOp, Except.ok.injEq] at op32; subst op32
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eA2 (by simp; rfl)
            simp only [instanceName, Option.getD_some, List.map_nil, Instance.symbol,
              List.isEmpty_nil, ↓reduceIte] at calFF
            obtain ⟨_, rfl, rNat, fNat, hrLt, hfLt, hrEqV, hfEqV⟩ :=
              hBaseD.u8_from_fields _ _ _ _ _ calFF.toEvalFn
            have hrEq : ((32 : Nat) : F) *
                ((n : F) - ((16 : Nat) : F) * flF - ((8 : Nat) : F) * k3F) = (rNat : F) :=
              Value.field.inj hrEqV
            have hfEq : flF = (fNat : F) := Value.field.inj hfEqV
            subst hfEq
            -- 6. assertEq(k3 * (k3 - 1), 0)
            obtain ⟨vAss, _, evAss, evM⟩ := Backward.evalExprN_let_wildcard_inv ev5
            cases evAss with
            | builtin haAss happ =>
              cases haAss with | cons eAssL t1 =>
              cases t1 with | cons eAssR t2 =>
              cases t2
              obtain ⟨_, _, _, eK3a, eSubK, opMulK⟩ := Backward.evalExprN_binary_inv eAssL
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK3a (by simp; rfl)
              obtain ⟨_, _, _, eK3b, eOne, opSubK⟩ := Backward.evalExprN_binary_inv eSubK
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eK3b (by simp; rfl)
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eOne
              simp only [evalBinOp, Except.ok.injEq] at opSubK; subst opSubK
              simp only [evalBinOp, Except.ok.injEq] at opMulK; subst opMulK
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eAssR
              simp only [Aiur.Generic.Builtin.apply, Aiur.evalAssertEq] at happ
              split at happ
              · split at happ
                · next hEqAss =>
                  have hbool : k3F * (k3F - (1 : F)) = (0 : F) := by
                    simpa [Nat.cast_one, Nat.cast_zero] using Value.field.inj hEqAss
                  obtain ⟨rfl, hk3Eq, hloEq⟩ :=
                    CodecPrimSpec.read_tag4_divmod_split_sound fc hn256 hrLt hfLt rfl hrEq hbool
                  rw [hloEq, hk3Eq] at evM
                  obtain ⟨vk3, _, _, _, evK3, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv evM
                  obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evK3 (by simp; rfl)
                  by_cases hlt8 : n % 16 < 8
                  · have hk3Z : (n / 8) % 2 = 0 := by omega
                    rw [hk3Z] at hsel
                    rcases selectArm_lit_step_sb hsel with ⟨_, rfl, rfl⟩ | ⟨hne0, _⟩
                    · rw [List.nil_append] at evArm
                      obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e1, eF, eL, eZ, eR⟩ := evalExprN_tuple5_inv_sb evArm
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eF (by simp; rfl)
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eL (by simp; rfl)
                      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv eZ
                      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
                      have hpay : n % 16 = n % 8 := by omega
                      have hvLt : n % 16 < natLimit := by unfold natLimit; omega
                      have hvU64 : n % 16 < CodecPrimSpec.u64Limit := by unfold CodecPrimSpec.u64Limit; omega
                      refine ⟨⟨by omega, fun h => (h hlt8).elim⟩, rfl, ?_⟩
                      simp only [decodeTagN4Nat, hlt8, ↓reduceIte, CodecPrimSpec.split56_of_lt hvLt]
                      rw [hpay]
                      exact ⟨by omega, by omega, vTl, wTl, htlNL, htlTVR, by simp⟩
                    · exact False.elim (hne0 (by simp))
                  · have hk3O : (n / 8) % 2 = 1 := by omega
                    rw [hk3O] at hsel
                    rcases selectArm_lit_step_sb hsel with ⟨h10, _, _⟩ | ⟨_, hselW⟩
                    · rw [Nat.cast_one] at h10; exact False.elim (zero_ne_one_sb fc h10.symm)
                    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
                      rw [List.nil_append] at evArm
                      cases evArm with
                      | letValue evTail hmTup evM2 =>
                        obtain ⟨_, _, _, _, _, _, _, _, eLow2, e4'', eR, calTail⟩ := evalExprN_call3_inv_sb evTail
                        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLow2 (by simp; rfl)
                        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e4''
                        obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR (by simp; rfl)
                        have hpaySub : n % 16 - 8 = n % 8 := by omega
                        obtain ⟨hBounds, rfl, hTailRes⟩ := vCodec_read_tag_tail_bwd_tvr fc L hqD hnilD hconsD hCodecS
                          hBaseD hHFBwd hPrepAddS hu8 hVC (qVal := n % 8) (hVal := 4) (by omega) (by omega) htlNL htlTVR
                          (by simpa using calTail)
                        refine ⟨⟨by omega, fun _ => by rw [hpaySub]; exact hBounds⟩, ?_⟩
                        simp only [decodeTagN4Nat, hlt8, ↓reduceIte, hpaySub]
                        cases hdec : decodeTagNTailNat (n % 8) 4 _ with
                        | none =>
                          rw [hdec] at hTailRes; subst hTailRes
                          have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
                          obtain ⟨_, _, _, _, evOk, hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa only [List.cons_append, List.nil_append] using evM2)
                          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
                          rcases selectArm_lit_step_sb hsel2 with ⟨h01, _, _⟩ | ⟨_, hsel2W⟩
                          · exact False.elim (zero_ne_one_sb fc h01)
                          · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hsel2W
                            rw [List.nil_append] at evArm2
                            exact fail5_bwd_sb (by simp) evArm2
                        | some p =>
                          rcases p with ⟨v, restNs⟩
                          rw [hdec] at hTailRes
                          obtain ⟨hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩ := hTailRes
                          have hB := matchPattern_tuple4_inv_sb hmTup; subst hB
                          obtain ⟨_, _, _, _, evOk, hsel2, evArm2⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa only [List.cons_append, List.nil_append] using evM2)
                          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
                          rcases selectArm_lit_step_sb hsel2 with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
                          · rw [List.nil_append] at evArm2
                            obtain ⟨_, _, _, _, _, _, _, _, _, rfl, e1, eFl2, eLo2, eHi2, eR2⟩ := evalExprN_tuple5_inv_sb evArm2
                            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eFl2 (by simp; rfl)
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eLo2 (by simp; rfl)
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eHi2 (by simp; rfl)
                            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR2 (by simp; rfl)
                            exact ⟨rfl, by omega, hvLt, vRest, wRest, hRNL, hRTVR, rfl⟩
                          · exact False.elim (hne1 rfl)
                · cases happ
              · cases happ

private theorem failAddr32_bwd_sb {wD : World F} {depth : Nat} {locD : Environment F Nat}
    {hD hD' : Heap F} {w0 r : SourceValue F}
    (hfS : locD.find? (·.1 == "s") = some ("s", w0))
    (ev : EvalExprN wD depth [] locD
      (.tuple [.literal 0,
               .array [.literal 0, .literal 0, .literal 0, .literal 0,
                       .literal 0, .literal 0, .literal 0, .literal 0],
               .var "s"]) hD r hD') :
    hD' = hD ∧ r = .tuple [.field 0, .tuple (List.replicate 8 (.field 0)), w0] := by
  obtain ⟨_, _, _, _, _, rfl, e0, eArr, eS⟩ := evalExprN_tuple3_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  cases eArr with
  | array haA =>
    rcases haA with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, hnil⟩⟩⟩⟩⟩⟩⟩⟩
    cases hnil
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a0
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a1
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a2
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a3
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a4
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a5
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a6
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv a7
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS eS
    exact ⟨rfl, rfl⟩

/-- Single 4-byte word step inversion for `vCodec_read_addr32_bwd_tvr`. -/
private theorem popDWord4F_inv_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hu8 : U8FromFieldSpec wD)
    {curVar wVar restVar : String} {contD : Aiur.Generic.Expr F}
    {locD : Environment F Nat} {hD hD' : Heap F} {ns : List Nat}
    {fv : Val} {wIn0 wCur r : SourceValue F}
    (hcurNV : (!strHasPrefix "_v_" curVar) = true)
    (hvars : popVarsOk ["_b0", "_b1", "_b2", "_b3"] restVar = true)
    (hwNeR : wVar ≠ restVar) (hwNeS : wVar ≠ "s") (hrestNeS : restVar ≠ "s")
    (hcur : locD.find? (·.1 == curVar) = some (curVar, wCur))
    (hsOrig : locD.find? (·.1 == "s") = some ("s", wIn0))
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wCur)
    (ev : EvalExprN wD depth [] locD
      (popDWord4F d (.var curVar) wVar restVar
        (.tuple [.literal 0,
                 .array [.literal 0, .literal 0, .literal 0, .literal 0,
                         .literal 0, .literal 0, .literal 0, .literal 0],
                 .var "s"]) contD) hD r hD') :
    (ns.length < 4 ∧ hD' = hD ∧ r = .tuple [.field 0, .tuple (List.replicate 8 (.field 0)), wIn0]) ∨
    (∃ b0 b1 b2 b3 restNs vRest wRest locD',
      ns = b0 :: b1 :: b2 :: b3 :: restNs ∧
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      FirNatListVal cNil.key cCons.key restNs vRest ∧
      TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
      locD'.find? (·.1 == wVar) = some (wVar, .field (((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 : Nat) : F))) ∧
      locD'.find? (·.1 == restVar) = some (restVar, wRest) ∧
      locD'.find? (·.1 == "s") = some ("s", wIn0) ∧
      (∀ x, (!strHasPrefix "_v_" x) = true → x ∉ ["_b0", "_b1", "_b2", "_b3"] →
        (∀ b ∈ (["_b0", "_b1", "_b2", "_b3"] : List String).dropLast, x ≠ b ++ "_r") →
        x ≠ restVar → x ≠ wVar → locD'.find? (·.1 == x) = locD.find? (·.1 == x)) ∧
      EvalExprN wD depth [] locD' contD hD r hD') := by
  rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := ["_b0", "_b1", "_b2", "_b3"])
      (curVar := curVar) (restVar := restVar) hcurNV hvars hcur hNL htvr ev with
    ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, hpresC, hRF, evC⟩
  · have hfS : locF.find? (·.1 == "s") = some ("s", wIn0) := by
      rw [hpresF "s" (by decide) (by decide) (by decide) hrestNeS.symm, hsOrig]
    obtain ⟨rfl, rfl⟩ := failAddr32_bwd_sb hfS evF
    exact Or.inl ⟨hlt, rfl, rfl⟩
  · rcases pop with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    all_goals try (have hlen := hBinds.length_eq; simp at hlen)
    rcases hBinds with _ | ⟨⟨h0, _, hf0⟩, _ | ⟨⟨h1, _, hf1⟩, _ | ⟨⟨h2, _, hf2⟩, _ | ⟨⟨h3, _, hf3⟩, _⟩⟩⟩⟩
    obtain ⟨vw, _, evW, evBody⟩ := Backward.evalExprN_let_bind_inv evC
    obtain ⟨rfl, hb0, hb1, hb2, hb3, rfl⟩ := evalExprN_pack4_bwd_nat fc hu8 h0 h1 h2 h3 hf0 hf1 hf2 hf3 evW
    have hfS : ((wVar, Value.field (((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 : Nat) : F))) :: locC).find? (·.1 == "s") = some ("s", wIn0) := by
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hwNeS]
      rw [hpresC "s" (by decide) (by decide) (by decide) hrestNeS.symm, hsOrig]
    refine Or.inr ⟨_, _, _, _, restNs, vRest, wRest, _, rfl, hb0, hb1, hb2, hb3, hRNL, hRTVR,
      by simp, by simp [beq_eq_false_iff_ne.mpr hwNeR, hRF], hfS, ?_, evBody⟩
    intro x hxNV hxB hxR hxRest hxW
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hxW.symm]
    exact hpresC x hxNV hxB hxR hxRest

/-- 8. Backward `TVR` soundness of `vCodecQual d "read_addr32"`. -/
theorem vCodec_read_addr32_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hu8 : U8FromFieldSpec wD) (hVC : VCodecWorld wD d)
    {dSub : Nat} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalFnN wD dSub (vCodecQual d "read_addr32") [wIn] hD r hD') :
    hD' = hD ∧
    match decodeAddr32Nat ns with
    | some (ws, restNs) =>
      ws.length = 8 ∧ (∀ x ∈ ws, x < 4294967296) ∧
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key restNs vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, .tuple (ws.map fun x => .field (x : F)), wRest]
    | none => r = .tuple [.field 0, .tuple (List.replicate 8 (.field 0)), wIn] := by
  have hfn := vCodecWorld_hasFn_read_addr32 hVC
  obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
  have hNoneShort : ∀ {xs : List Nat}, xs.length < 32 → decodeAddr32Nat xs = none := by
    intro xs hlt
    unfold decodeAddr32Nat; split
    · simp at hlt; omega
    · rfl
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "s") (wVar := "_w0") (restVar := "_s1") (wIn0 := wIn)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) hNL htvr body with
    ⟨hlt, rfl, rfl⟩ | ⟨a0, a1, a2, a3, r1, v1, w1, l1, rfl, ha0, ha1, ha2, ha3, hNL1, hTVR1, hw0, hs1, hS1, _, ev1⟩
  · rw [hNoneShort (by omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s1") (wVar := "_w1") (restVar := "_s2")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs1 hS1 hNL1 hTVR1 ev1 with
    ⟨hlt, rfl, rfl⟩ | ⟨a4, a5, a6, a7, r2, v2, w2, l2, rfl, ha4, ha5, ha6, ha7, hNL2, hTVR2, hw1, hs2, hS2, hp2, ev2⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s2") (wVar := "_w2") (restVar := "_s3")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs2 hS2 hNL2 hTVR2 ev2 with
    ⟨hlt, rfl, rfl⟩ | ⟨a8, a9, a10, a11, r3, v3, w3, l3, rfl, ha8, ha9, ha10, ha11, hNL3, hTVR3, hw2, hs3, hS3, hp3, ev3⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s3") (wVar := "_w3") (restVar := "_s4")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs3 hS3 hNL3 hTVR3 ev3 with
    ⟨hlt, rfl, rfl⟩ | ⟨a12, a13, a14, a15, r4, v4, w4, l4, rfl, ha12, ha13, ha14, ha15, hNL4, hTVR4, hw3, hs4, hS4, hp4, ev4⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s4") (wVar := "_w4") (restVar := "_s5")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs4 hS4 hNL4 hTVR4 ev4 with
    ⟨hlt, rfl, rfl⟩ | ⟨a16, a17, a18, a19, r5, v5, w5, l5, rfl, ha16, ha17, ha18, ha19, hNL5, hTVR5, hw4, hs5, hS5, hp5, ev5⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s5") (wVar := "_w5") (restVar := "_s6")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs5 hS5 hNL5 hTVR5 ev5 with
    ⟨hlt, rfl, rfl⟩ | ⟨a20, a21, a22, a23, r6, v6, w6, l6, rfl, ha20, ha21, ha22, ha23, hNL6, hTVR6, hw5, hs6, hS6, hp6, ev6⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s6") (wVar := "_w6") (restVar := "_s7")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs6 hS6 hNL6 hTVR6 ev6 with
    ⟨hlt, rfl, rfl⟩ | ⟨a24, a25, a26, a27, r7, v7, w7, l7, rfl, ha24, ha25, ha26, ha27, hNL7, hTVR7, hw6, hs7, hS7, hp7, ev7⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  rcases popDWord4F_inv_tvr fc L hqD hnilD hconsD hu8 (curVar := "_s7") (wVar := "_w7") (restVar := "_s8")
      (by decide) (by decide) (by decide) (by decide) (by decide) hs7 hS7 hNL7 hTVR7 ev7 with
    ⟨hlt, rfl, rfl⟩ | ⟨a28, a29, a30, a31, r8, v8, w8, l8, rfl, ha28, ha29, ha30, ha31, hNL8, hTVR8, hw7, hs8, _, hp8, ev8⟩
  · rw [hNoneShort (by simp; omega)]; exact ⟨rfl, rfl⟩
  -- Recover `_w0.._w7` in `l8` via `hp2..hp8`
  have hw0_8 :=
    (hp8 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp6 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp5 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp4 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp3 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp2 "_w0" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw0
  have hw1_8 :=
    (hp8 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp6 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp5 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp4 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp3 "_w1" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw1
  have hw2_8 :=
    (hp8 "_w2" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w2" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp6 "_w2" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp5 "_w2" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp4 "_w2" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw2
  have hw3_8 :=
    (hp8 "_w3" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w3" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp6 "_w3" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp5 "_w3" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw3
  have hw4_8 :=
    (hp8 "_w4" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w4" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp6 "_w4" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw4
  have hw5_8 :=
    (hp8 "_w5" (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (hp7 "_w5" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw5
  have hw6_8 :=
    (hp8 "_w6" (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw6
  obtain ⟨_, _, _, _, _, rfl, e1, eArr, eR⟩ := evalExprN_tuple3_inv_sb ev8
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
  cases eArr with
  | array haA =>
    rcases haA with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, hnil⟩⟩⟩⟩⟩⟩⟩⟩
    cases hnil
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw0_8 x0
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw1_8 x1
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw2_8 x2
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw3_8 x3
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw4_8 x4
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw5_8 x5
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw6_8 x6
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hw7 x7
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hs8 eR
    refine ⟨rfl, rfl, ?_, v8, w8, hNL8, hTVR8, rfl⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem failSkip_bwd_sb {wD : World F} {depth : Nat} {locD : Environment F Nat}
    {hD hD' : Heap F} {w0 r : SourceValue F}
    (hfS : locD.find? (·.1 == "s") = some ("s", w0))
    (ev : EvalExprN wD depth [] locD (.tuple [.literal 0, .var "s"]) hD r hD') :
    hD' = hD ∧ r = .tuple [.field 0, w0] := by
  obtain ⟨_, _, _, rfl, e0, eS⟩ := evalExprN_tuple2_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS eS
  exact ⟨rfl, rfl⟩

/-- Shared arm helper (`1..7`) for `vCodec_skip_bytes_n_bwd_tvr`. -/
private theorem skipArm_bwd_tvr {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    {bVars : List String} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hvars : popVarsOk bVars "rest" = true)
    (hsNotB : "s" ∉ bVars)
    (hsNotBR : ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r")
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalExprN wD depth [] [("n", .field (bVars.length : F)), ("s", wIn)]
      (popDBytesF d (.tuple [.literal 0, .var "s"]) bVars (.var "s") "rest"
        (.tuple [.literal 1, .var "rest"])) hD r hD') :
    hD' = hD ∧
    (if bVars.length ≤ ns.length then
      ∃ vRest wRest, FirNatListVal cNil.key cCons.key (ns.drop bVars.length) vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, wRest]
     else r = .tuple [.field 0, wIn]) := by
  rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := bVars) (curVar := "s") (restVar := "rest")
      (by decide) hvars (by simp) hNL htvr ev with
    ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
  · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
      rw [hpresF "s" (by decide) hsNotB hsNotBR (by decide)]; simp
    obtain ⟨rfl, rfl⟩ := failSkip_bwd_sb hfS evF
    have hnot : ¬ (bVars.length ≤ ns.length) := by omega
    simp [hnot]
  · obtain ⟨_, _, _, rfl, e1, eR⟩ := evalExprN_tuple2_inv_sb evC
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
    have hlen : pop.length = bVars.length := hBinds.length_eq.symm
    have hle : bVars.length ≤ (pop ++ restNs).length := by simp [hlen]
    have hdrop : (pop ++ restNs).drop bVars.length = restNs := by rw [← hlen, List.drop_left]
    refine ⟨rfl, ?_⟩
    simp only [hle, ↓reduceIte, hdrop]
    exact ⟨vRest, wRest, hRNL, hRTVR, rfl⟩

/-- 9. Backward `TVR` soundness + exact depth bound (`Nat.min n ns.length ≤ 8 * (dSub + 1)`) for
`vCodecQual d "skip_bytes_n"` (works on arbitrary `List Nat` tails without traversing untouched tails!). -/
theorem vCodec_skip_bytes_n_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hVC : VCodecWorld wD d) :
    ∀ (dSub : Nat) {n : Nat} (_ : n < natLimit)
      {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F},
      FirNatListVal cNil.key cCons.key ns fv →
      TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn →
      EvalFnN wD dSub (vCodecQual d "skip_bytes_n") [.field (n : F), wIn] hD r hD' →
      hD' = hD ∧ Nat.min n ns.length ≤ 8 * (dSub + 1) ∧
      (if n ≤ ns.length then
        ∃ vRest wRest, FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
          TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) vRest wRest ∧
          r = .tuple [.field 1, wRest]
       else r = .tuple [.field 0, wIn]) := by
  intro dSub
  induction dSub using Nat.strongRecOn with
  | ind dSub ih =>
    intro n hnLt ns fv wIn r hD hD' hNL htvr ev
    have hfn := vCodecWorld_hasFn_skip_bytes_n hVC
    obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evN (by simp; rfl)
    rcases selectArm_lit_step_sb hsel with ⟨hn0, rfl, rfl⟩ | ⟨hne0, hsel1⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn0; subst this
      rw [List.nil_append] at evArm
      obtain ⟨_, _, _, rfl, e1, eS⟩ := evalExprN_tuple2_inv_sb evArm
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
      refine ⟨rfl, by simp, ?_⟩
      simp only [Nat.zero_le, ↓reduceIte, List.drop_zero]
      exact ⟨fv, wIn, hNL, htvr, rfl⟩
    rcases selectArm_lit_step_sb hsel1 with ⟨hn1, rfl, rfl⟩ | ⟨hne1, hsel2⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn1; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel2 with ⟨hn2, rfl, rfl⟩ | ⟨hne2, hsel3⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn2; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel3 with ⟨hn3, rfl, rfl⟩ | ⟨hne3, hsel4⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn3; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel4 with ⟨hn4, rfl, rfl⟩ | ⟨hne4, hsel5⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn4; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel5 with ⟨hn5, rfl, rfl⟩ | ⟨hne5, hsel6⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn5; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel6 with ⟨hn6, rfl, rfl⟩ | ⟨hne6, hsel7⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn6; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4", "b5"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel7 with ⟨hn7, rfl, rfl⟩ | ⟨hne7, hselW⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn7; subst this
      rw [List.nil_append] at evArm
      obtain ⟨rfl, hR⟩ := skipArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨rfl, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
      rw [List.nil_append] at evArm
      have hnGe8 : 8 ≤ n := by
        have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
          ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]), fun h => hne2 (by simp [h]),
           fun h => hne3 (by simp [h]), fun h => hne4 (by simp [h]), fun h => hne5 (by simp [h]),
           fun h => hne6 (by simp [h]), fun h => hne7 (by simp [h])⟩
        omega
      rcases popDBytesF_inv_tvr L hqD hnilD hconsD
          (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]) (curVar := "s")
          (restVar := "r8") (by decide) (by decide) (by simp) hNL htvr evArm with
        ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vR8, wR8, locC, rfl, hRNL, hRTVR, hBinds, hpresC, hRF, evC⟩
      · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
          rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
        obtain ⟨rfl, rfl⟩ := failSkip_bwd_sb hfS evF
        have hlt8 : ns.length < 8 := by simpa using hlt
        have hnot : ¬ (n ≤ ns.length) := by omega
        exact ⟨rfl, Nat.le_trans (Nat.min_le_right _ _) (by omega), by simp [hnot]⟩
      · have hfN : locC.find? (·.1 == "n") = some ("n", .field (n : F)) := by
          rw [hpresC "n" (by decide) (by decide) (by decide) (by decide)]; simp
        have hfS : locC.find? (·.1 == "s") = some ("s", wIn) := by
          rw [hpresC "s" (by decide) (by decide) (by decide) (by decide)]; simp
        cases evC with
        | letValue evRec hmTup evM =>
          obtain ⟨d1, vsub, vr8, _, _, hltD, eSub, eR8, calRec⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
          obtain ⟨_, _, _, eNv, e8, hopSub⟩ := Backward.evalExprN_binary_inv eSub
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfN eNv
          obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
          simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR8
          rw [show (n : F) - ((8 : Nat) : F) = ((n - 8 : Nat) : F) from by rw [Nat.cast_sub hnGe8]] at calRec
          obtain ⟨rfl, hMinRec, hRec⟩ := ih d1 hltD (by omega) hRNL hRTVR calRec
          have hPopLen : pop.length = 8 := hBinds.length_eq.symm
          have hMinAll : Nat.min n (pop ++ restNs).length ≤ 8 * (dSub + 1) := by
            simp only [List.length_append, hPopLen, Nat.min_def] at hMinRec ⊢
            split at hMinRec <;> split <;> omega
          by_cases hle : n - 8 ≤ restNs.length
          · simp only [hle, ↓reduceIte] at hRec
            obtain ⟨vRest, wRest, hDropNL, hDropTVR, rfl⟩ := hRec
            simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
            subst hmTup
            obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
            rcases selectArm_lit_step_sb hselM with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
            · rw [List.nil_append] at evArmM
              obtain ⟨_, _, _, rfl, e1, eR2⟩ := evalExprN_tuple2_inv_sb evArmM
              obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
              obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR2 (by simp; rfl)
              have hleAll : n ≤ (pop ++ restNs).length := by simp [hPopLen]; omega
              have hdropAll : (pop ++ restNs).drop n = restNs.drop (n - 8) := by
                rw [List.drop_append, hPopLen, List.drop_eq_nil_of_le (by omega), List.nil_append]
              refine ⟨rfl, hMinAll, ?_⟩
              simp only [hleAll, ↓reduceIte, hdropAll]
              exact ⟨vRest, wRest, hDropNL, hDropTVR, rfl⟩
            · exact False.elim (hne1 rfl)
          · simp only [hle, ↓reduceIte] at hRec
            subst hRec
            simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
            subst hmTup
            obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
            rcases selectArm_lit_step_sb hselM with ⟨h01, _, _⟩ | ⟨_, hselMW⟩
            · exact False.elim (zero_ne_one_sb fc h01)
            · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselMW
              rw [List.nil_append] at evArmM
              obtain ⟨rfl, rfl⟩ := failSkip_bwd_sb (w0 := wIn) (by simp [hfS]) evArmM
              have hnotAll : ¬ (n ≤ (pop ++ restNs).length) := by simp [hPopLen]; omega
              exact ⟨rfl, hMinAll, by simp only [hnotAll, ↓reduceIte]⟩

/-- General `TVR` inversion of `consDVarsF` on arbitrary `List Nat` heads satisfying `TVR` on `L.shHead`
(for `vCodec_read_bytes_slice_bwd_tvr` on arbitrary `List Nat` tails!). -/
private theorem evalExprN_consDVarsF_bwd_tvr_nat {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    {locD : Environment F Nat} {tailExpr : Aiur.Generic.Expr F} :
    ∀ {bVars : List String} {xs : List Nat} {hD hD' : Heap F} {vOutD : SourceValue F},
      List.Forall₂ (fun nm x =>
        TypedBackward.TVR P cert (scanFeatures P) hD
          (TypedRep.repOf P cert (scanFeatures P) L.shHead) (.lit (.nat x)) (.field (x : F)) ∧
        locD.find? (·.1 == nm) = some (nm, .field (x : F))) bVars xs →
      EvalExprN wD depth [] locD (consDVarsF d bVars tailExpr) hD vOutD hD' →
      ∃ hTail vTailD,
        EvalExprN wD depth [] locD tailExpr hD vTailD hTail ∧
        Heap.Extends hTail hD' ∧
        (∀ {tailNs : List Nat} {vTailFir : Val},
          Heap.Extends hD hTail →
          FirNatListVal cNil.key cCons.key tailNs vTailFir →
          TypedBackward.TVR P cert (scanFeatures P) hTail (.data dByte) vTailFir vTailD →
          ∃ vOutFir, FirNatListVal cNil.key cCons.key (xs ++ tailNs) vOutFir ∧
            TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) vOutFir vOutD)
  | [], [], _, _, _, .nil, ev =>
    ⟨_, _, ev, Heap.Extends.refl _, fun _ hNL hT => ⟨_, hNL, hT⟩⟩
  | bVar :: more, x :: rest, hD, hD', vOutD, .cons ⟨hHead, hfx⟩ hfl, ev => by
    simp only [consDVarsF] at ev
    cases ev with
    | construct ha =>
      rcases ha with _ | ⟨eHd, _ | ⟨eTl, hnil⟩⟩
      cases hnil
      obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfx eHd
      obtain ⟨vMid, hMid, evMid, rfl, rfl⟩ := Backward.evalExprN_store_inv eTl
      obtain ⟨hTail, vTailD, evTail, ext1, hRec⟩ :=
        evalExprN_consDVarsF_bwd_tvr_nat L hqD hconsD hfl evMid
      have hinstD : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
        simp [instanceName, Instance.symbol]
      refine ⟨hTail, vTailD, evTail, ext1.trans (Heap.Extends.snoc _ _), ?_⟩
      intro tailNs vTailFir ext0T hNL hT
      obtain ⟨vMidFir, hMidNL, hMidTVR⟩ := hRec ext0T hNL hT
      have htyMid : vMid.type = .enum (dataQName dByte) := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
          TypedBackward.TVR_data_noPtr_inv L.hnoPtr hMidTVR
        simp
      have extAll := ext0T.trans (ext1.trans (Heap.Extends.snoc hMid vMid))
      rw [hinstD, hqD, hconsD, htyMid]
      exact ⟨.ctor cCons [.lit (.nat x), vMidFir], .cons rfl hMidNL,
        TVR_dataByteList_cons_head L (hHead.extend extAll) (by simp)
          (hMidTVR.extend (Heap.Extends.snoc hMid vMid))⟩

private theorem evalExprN_dataNilF_inv {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {hD hD' : Heap F} {v : SourceValue F}
    (ev : EvalExprN wD depth [] locD (dataNilF d) hD v hD') :
    hD' = hD ∧ v = .construct (qualified d.enumName) d.nilCtor [] := by
  have hinstD : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
    simp [instanceName, Instance.symbol]
  cases ev with
  | construct ha => cases ha; rw [hinstD]; exact ⟨rfl, rfl⟩

private theorem failSlice_bwd_sb {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {locD : Environment F Nat} {hD hD' : Heap F} {w0 r : SourceValue F}
    (hfS : locD.find? (·.1 == "s") = some ("s", w0))
    (ev : EvalExprN wD depth [] locD (.tuple [.literal 0, dataNilF d, .var "s"]) hD r hD') :
    hD' = hD ∧ r = .tuple [.field 0, .construct (qualified d.enumName) d.nilCtor [], w0] := by
  obtain ⟨_, _, _, _, _, rfl, e0, eNil, eS⟩ := evalExprN_tuple3_inv_sb ev
  obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
  obtain ⟨rfl, rfl⟩ := evalExprN_dataNilF_inv eNil
  obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfS eS
  exact ⟨rfl, rfl⟩

/-- Shared arm helper (`1..7`) for `vCodec_read_bytes_slice_bwd_tvr`. -/
private theorem sliceArm_bwd_tvr {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc} {depth : Nat}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    {bVars : List String} {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F}
    (hvars : popVarsOk bVars "rest" = true)
    (hsNotB : "s" ∉ bVars)
    (hsNotBR : ∀ b ∈ bVars.dropLast, "s" ≠ b ++ "_r")
    (hNL : FirNatListVal cNil.key cCons.key ns fv)
    (htvr : TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn)
    (ev : EvalExprN wD depth [] [("n", .field (bVars.length : F)), ("s", wIn)]
      (popDBytesF d (.tuple [.literal 0, dataNilF d, .var "s"]) bVars (.var "s") "rest"
        (.tuple [.literal 1, consDVarsF d bVars (dataNilF d), .var "rest"])) hD r hD') :
    Heap.Extends hD hD' ∧
    (if bVars.length ≤ ns.length then
      ∃ vSl wSl vRest wRest,
        FirNatListVal cNil.key cCons.key (ns.take bVars.length) vSl ∧
        TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) vSl wSl ∧
        FirNatListVal cNil.key cCons.key (ns.drop bVars.length) vRest ∧
        TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) vRest wRest ∧
        r = .tuple [.field 1, wSl, wRest]
     else
      ∃ wNil,
        TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) (.ctor cNil []) wNil ∧
        r = .tuple [.field 0, wNil, wIn]) := by
  rcases popDBytesF_inv_tvr L hqD hnilD hconsD (bVars := bVars) (curVar := "s") (restVar := "rest")
      (by decide) hvars (by simp) hNL htvr ev with
    ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vRest, wRest, locC, rfl, hRNL, hRTVR, hBinds, _, hRF, evC⟩
  · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
      rw [hpresF "s" (by decide) hsNotB hsNotBR (by decide)]; simp
    obtain ⟨rfl, rfl⟩ := failSlice_bwd_sb hfS evF
    have hnot : ¬ (bVars.length ≤ ns.length) := by omega
    simp only [hnot, ↓reduceIte]
    exact ⟨Heap.Extends.refl _, _, hqD ▸ hnilD ▸ TVR_dataByteList_nil L _, rfl⟩
  · obtain ⟨_, _, _, _, _, rfl, e1, eCons, eR⟩ := evalExprN_tuple3_inv_sb evC
    obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
    obtain ⟨hTail, vTailD, evNil, extD, hConsTVR⟩ :=
      evalExprN_consDVarsF_bwd_tvr_nat L hqD hconsD (hBinds.imp fun _ _ h => ⟨h.2.1, h.2.2⟩) eCons
    obtain ⟨rfl, rfl⟩ := evalExprN_dataNilF_inv evNil
    obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR
    have hNilTVR : TypedBackward.TVR P cert (scanFeatures P) hTail (.data dByte) (.ctor cNil [])
        (.construct (qualified d.enumName) d.nilCtor []) := by
      rw [hqD, hnilD]; exact TVR_dataByteList_nil L hTail
    obtain ⟨vSl, hSlNL, hSlTVR⟩ := hConsTVR (Heap.Extends.refl _) (.nil rfl) hNilTVR
    have hlen : pop.length = bVars.length := hBinds.length_eq.symm
    have hle : bVars.length ≤ (pop ++ restNs).length := by simp [hlen]
    have htake : (pop ++ restNs).take bVars.length = pop ++ [] := by
      rw [← hlen, List.take_left, List.append_nil]
    have hdrop : (pop ++ restNs).drop bVars.length = restNs := by rw [← hlen, List.drop_left]
    simp only [hle, ↓reduceIte, htake, hdrop]
    exact ⟨extD, vSl, _, vRest, wRest, hSlNL, hSlTVR, hRNL, hRTVR.extend extD, rfl⟩

/-- 10. Backward `TVR` soundness + exact depth bound (`Nat.min n ns.length ≤ 8 * (dSub + 1)`) for
`vCodecQual d "read_bytes_slice"` (works on arbitrary `List Nat` tails without traversing untouched tails!). -/
theorem vCodec_read_bytes_slice_bwd_tvr (fc : FieldCompatible F) {P : Program} {cert : ShapeCert}
    {wD : World F} {d : DataByteListDesc}
    {dByte idxNil idxCons : Nat} {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (L : DataByteListLayout P cert dByte cNil cCons idxNil idxCons eNil eCons)
    (hqD : qualified d.enumName = dataQName dByte)
    (hnilD : d.nilCtor = Lower.ctorNameOf idxNil cNil.key)
    (hconsD : d.consCtor = Lower.ctorNameOf idxCons cCons.key)
    (hVC : VCodecWorld wD d) :
    ∀ (dSub : Nat) {n : Nat} (_ : n < natLimit)
      {ns : List Nat} {fv : Val} {wIn r : SourceValue F} {hD hD' : Heap F},
      FirNatListVal cNil.key cCons.key ns fv →
      TypedBackward.TVR P cert (scanFeatures P) hD (.data dByte) fv wIn →
      EvalFnN wD dSub (vCodecQual d "read_bytes_slice") [.field (n : F), wIn] hD r hD' →
      Heap.Extends hD hD' ∧ Nat.min n ns.length ≤ 8 * (dSub + 1) ∧
      (if n ≤ ns.length then
        ∃ vSl wSl vRest wRest,
          FirNatListVal cNil.key cCons.key (ns.take n) vSl ∧
          TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) vSl wSl ∧
          FirNatListVal cNil.key cCons.key (ns.drop n) vRest ∧
          TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) vRest wRest ∧
          r = .tuple [.field 1, wSl, wRest]
       else
        ∃ wNil,
          TypedBackward.TVR P cert (scanFeatures P) hD' (.data dByte) (.ctor cNil []) wNil ∧
          r = .tuple [.field 0, wNil, wIn]) := by
  intro dSub
  induction dSub using Nat.strongRecOn with
  | ind dSub ih =>
    intro n hnLt ns fv wIn r hD hD' hNL htvr ev
    have hfn := vCodecWorld_hasFn_read_bytes_slice hVC
    obtain ⟨_, body⟩ := Backward.evalFnN_plain_inv hfn (by rfl) ev
    obtain ⟨vn, _, _, _, evN, hsel, evArm⟩ := KernelPrimSpec.evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evN (by simp; rfl)
    rcases selectArm_lit_step_sb hsel with ⟨hn0, rfl, rfl⟩ | ⟨hne0, hsel1⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn0; subst this
      rw [List.nil_append] at evArm
      obtain ⟨_, _, _, _, _, rfl, e1, eNil, eS⟩ := evalExprN_tuple3_inv_sb evArm
      obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
      obtain ⟨rfl, rfl⟩ := evalExprN_dataNilF_inv eNil
      obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp; rfl)
      refine ⟨Heap.Extends.refl _, by simp, ?_⟩
      simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero]
      exact ⟨.ctor cNil [], _, fv, wIn, .nil rfl, hqD ▸ hnilD ▸ TVR_dataByteList_nil L _,
        hNL, htvr, rfl⟩
    rcases selectArm_lit_step_sb hsel1 with ⟨hn1, rfl, rfl⟩ | ⟨hne1, hsel2⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn1; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel2 with ⟨hn2, rfl, rfl⟩ | ⟨hne2, hsel3⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn2; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel3 with ⟨hn3, rfl, rfl⟩ | ⟨hne3, hsel4⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn3; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel4 with ⟨hn4, rfl, rfl⟩ | ⟨hne4, hsel5⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn4; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel5 with ⟨hn5, rfl, rfl⟩ | ⟨hne5, hsel6⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn5; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel6 with ⟨hn6, rfl, rfl⟩ | ⟨hne6, hsel7⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn6; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4", "b5"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    rcases selectArm_lit_step_sb hsel7 with ⟨hn7, rfl, rfl⟩ | ⟨hne7, hselW⟩
    · have := fc.natCast_inj56 hnLt (by unfold natLimit; omega) hn7; subst this
      rw [List.nil_append] at evArm
      obtain ⟨extD, hR⟩ := sliceArm_bwd_tvr L hqD hnilD hconsD (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6"])
        (by decide) (by decide) (by decide) hNL htvr evArm
      exact ⟨extD, Nat.le_trans (Nat.min_le_left _ _) (by omega), hR⟩
    · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselW
      rw [List.nil_append] at evArm
      have hnGe8 : 8 ≤ n := by
        have : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
          ⟨fun h => hne0 (by simp [h]), fun h => hne1 (by simp [h]), fun h => hne2 (by simp [h]),
           fun h => hne3 (by simp [h]), fun h => hne4 (by simp [h]), fun h => hne5 (by simp [h]),
           fun h => hne6 (by simp [h]), fun h => hne7 (by simp [h])⟩
        omega
      rcases popDBytesF_inv_tvr L hqD hnilD hconsD
          (bVars := ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"]) (curVar := "s")
          (restVar := "r8") (by decide) (by decide) (by simp) hNL htvr evArm with
        ⟨hlt, locF, hpresF, evF⟩ | ⟨pop, restNs, vR8, wR8, locC, rfl, hRNL, hRTVR, hBinds, hpresC, hRF, evC⟩
      · have hfS : locF.find? (·.1 == "s") = some ("s", wIn) := by
          rw [hpresF "s" (by decide) (by decide) (by decide) (by decide)]; simp
        obtain ⟨rfl, rfl⟩ := failSlice_bwd_sb hfS evF
        have hlt8 : ns.length < 8 := by simpa using hlt
        have hnot : ¬ (n ≤ ns.length) := by omega
        exact ⟨Heap.Extends.refl _, Nat.le_trans (Nat.min_le_right _ _) (by omega), by
          simp only [hnot, ↓reduceIte]
          exact ⟨_, hqD ▸ hnilD ▸ TVR_dataByteList_nil L _, rfl⟩⟩
      · have hfN : locC.find? (·.1 == "n") = some ("n", .field (n : F)) := by
          rw [hpresC "n" (by decide) (by decide) (by decide) (by decide)]; simp
        have hfS : locC.find? (·.1 == "s") = some ("s", wIn) := by
          rw [hpresC "s" (by decide) (by decide) (by decide) (by decide)]; simp
        obtain ⟨vRec, hRecHeap, bindsRec, evRec, hmTup, evM⟩ := evalExprN_let_inv_sb evC
        obtain ⟨d1, vsub, vr8, _, _, hltD, eSub, eR8, calRec⟩ := KernelPrimSpec.evalExprN_call2_inv evRec
        obtain ⟨_, _, _, eNv, e8, hopSub⟩ := Backward.evalExprN_binary_inv eSub
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hfN eNv
        obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e8
        simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
        obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hRF eR8
        rw [show (n : F) - ((8 : Nat) : F) = ((n - 8 : Nat) : F) from by rw [Nat.cast_sub hnGe8]] at calRec
        obtain ⟨ext1, hMinRec, hRec⟩ := ih d1 hltD (by omega) hRNL hRTVR calRec
        have hPopLen : pop.length = 8 := hBinds.length_eq.symm
        have hMinAll : Nat.min n (pop ++ restNs).length ≤ 8 * (dSub + 1) := by
          simp only [List.length_append, hPopLen, Nat.min_def] at hMinRec ⊢
          split at hMinRec <;> split <;> omega
        by_cases hle : n - 8 ≤ restNs.length
        · simp only [hle, ↓reduceIte] at hRec
          obtain ⟨vSl1, wSl1, vRest, wRest, hSl1NL, hSl1TVR, hDropNL, hDropTVR, rfl⟩ := hRec
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
          subst hmTup
          obtain ⟨_, _, _, hOkHeap, evOk, hselM, evArmM⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
          rcases selectArm_lit_step_sb hselM with ⟨_, rfl, rfl⟩ | ⟨hne1, _⟩
          · rw [List.nil_append] at evArmM
            obtain ⟨_, _, _, h1t, _, rfl, e1, eCons, eR2⟩ := evalExprN_tuple3_inv_sb evArmM
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e1
            have hBinds2 : List.Forall₂ (fun nm x =>
                TypedBackward.TVR P cert (scanFeatures P) h1t
                  (TypedRep.repOf P cert (scanFeatures P) L.shHead) (.lit (.nat x)) (.field (x : F)) ∧
                (("ok", .field 1) :: ("tl", wSl1) :: ("rest", wRest) :: locC).find? (·.1 == nm) =
                  some (nm, .field (x : F)))
                ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] pop := by
              rcases hBinds with _ | ⟨⟨_,ht0,h0⟩, _ | ⟨⟨_,ht1,h1⟩, _ | ⟨⟨_,ht2,h2⟩, _ | ⟨⟨_,ht3,h3⟩,
                _ | ⟨⟨_,ht4,h4⟩, _ | ⟨⟨_,ht5,h5⟩, _ | ⟨⟨_,ht6,h6⟩, _ | ⟨⟨_,ht7,h7⟩, hnilB⟩⟩⟩⟩⟩⟩⟩⟩
              cases hnilB
              exact .cons ⟨ht0.extend ext1, by simp [h0]⟩ <|
                .cons ⟨ht1.extend ext1, by simp [h1]⟩ <|
                .cons ⟨ht2.extend ext1, by simp [h2]⟩ <|
                .cons ⟨ht3.extend ext1, by simp [h3]⟩ <|
                .cons ⟨ht4.extend ext1, by simp [h4]⟩ <|
                .cons ⟨ht5.extend ext1, by simp [h5]⟩ <|
                .cons ⟨ht6.extend ext1, by simp [h6]⟩ <|
                .cons ⟨ht7.extend ext1, by simp [h7]⟩ .nil
            obtain ⟨hTail, vTl', evTl, extCons, hConsTVR⟩ :=
              evalExprN_consDVarsF_bwd_tvr_nat L hqD hconsD hBinds2 eCons
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evTl (by simp; rfl)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eR2 (by simp; rfl)
            obtain ⟨vOutFir, hOutNL, hOutTVR⟩ := hConsTVR (Heap.Extends.refl _) hSl1NL hSl1TVR
            have hleAll : n ≤ (pop ++ restNs).length := by simp [hPopLen]; omega
            have htakeAll : (pop ++ restNs).take n = pop ++ restNs.take (n - 8) := by
              rw [List.take_append, hPopLen, List.take_of_length_le (by omega)]
            have hdropAll : (pop ++ restNs).drop n = restNs.drop (n - 8) := by
              rw [List.drop_append, hPopLen, List.drop_eq_nil_of_le (by omega), List.nil_append]
            refine ⟨ext1.trans extCons, hMinAll, ?_⟩
            simp only [hleAll, ↓reduceIte, htakeAll, hdropAll]
            exact ⟨vOutFir, _, vRest, wRest,
              hOutNL, hOutTVR, hDropNL, hDropTVR.extend extCons, rfl⟩
          · exact False.elim (hne1 rfl)
        · simp only [hle, ↓reduceIte] at hRec
          obtain ⟨wNil, hNilTVR, rfl⟩ := hRec
          simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure] at hmTup
          subst hmTup
          obtain ⟨_, _, _, _, evOk, hselM, evArmM⟩ := KernelPrimSpec.evalExprN_match_inv (by simpa using evM)
          obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb evOk (by simp; rfl)
          rcases selectArm_lit_step_sb hselM with ⟨h01, _, _⟩ | ⟨_, hselMW⟩
          · exact False.elim (zero_ne_one_sb fc h01)
          · obtain ⟨rfl, rfl⟩ := selectArm_wild_only_sb hselMW
            rw [List.nil_append] at evArmM
            obtain ⟨_, _, _, _, _, rfl, e0, eTl, eS⟩ := evalExprN_tuple3_inv_sb evArmM
            obtain ⟨rfl, rfl⟩ := Backward.evalExprN_literal_inv e0
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eTl (by simp; rfl)
            obtain ⟨rfl, rfl⟩ := evalExprN_var_inv_sb eS (by simp [hfS]; rfl)
            have hnotAll : ¬ (n ≤ (pop ++ restNs).length) := by simp [hPopLen]; omega
            exact ⟨ext1, hMinAll, by simp only [hnotAll, ↓reduceIte]; exact ⟨wNil, hNilTVR, rfl⟩⟩

end VCodecMirrors


end IxCC.AiurBackend.StreamElimStageB
