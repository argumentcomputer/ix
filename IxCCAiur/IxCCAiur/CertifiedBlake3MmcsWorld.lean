import IxCCAiur.CompressionIntrinsicsStarkWireProof
import IxCCAiur.CertifiedBlake3World

/-! # Blake3 compression intrinsics over the compression sub-world

`evalExpr_blake3CompressStructBody_sound` and `evalExpr_blake3MmcsCompressBody_sound` restated with
the premise `Blake3Spec.CW.Blake3CompressWorld` in place of `Blake3Spec.Blake3LibraryWorld`, with
the proofs of `CompressionIntrinsicsStarkWireProof`. The premise holds for any source whose
`UInt8`/`UInt32`/`UInt64`/`Fields` modules and Blake3 compression functions are those of the
library, including the narrow Blake3 library. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.CW

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon
   vE litE letE callE)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalExpr_literal_inv evalExpr_var_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_array3_inv evalExpr_let_bind_inv
   evalExpr_let_wildcard_inv evalExpr_let_tuple2_inv
   evalExpr_binary_inv evalExpr_assertEq_inv evalExpr_hint_inv
   isU64Val)
open IxCC.AiurBackend.Blake3Spec
  (evalExpr_var_eq wv vecV stateV stateL Stream Blake3Contracts checkBlake3World)
open IxCC.AiurBackend.Blake3KeyedSpec
  (eval_compress_custom_state)
open IxCC.AiurBackend.WitnessIO
  (DataByteListDesc DataByteListRel IxVMIOWorld
   dataByteListToStreamName dataByteListToStreamBody dataByteListToStream_sound)
open IxCC.AiurBackend.FieldLower (checkFieldsIsZero)
open IxCC.AiurBackend.FieldLowerProof (FieldsIsZeroSpec fieldsIsZeroSpec_of_check)
open IxCC.AiurBackend.CompressionIntrinsics
open private unwrapScalarParam from IxCCAiur.CompressionIntrinsics
open private matchPattern_fieldOrObj_inv from IxCCAiur.CompressionIntrinsicsStarkWireProof
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF ExtGL glModulus glVal egVal packBytes8 gl_lt_p_eq_one_iff
   GoldilocksContracts GoldilocksU8Contracts goldilocksU8Contracts_of_u8
   GoldilocksEmulatedWorld EmulatedGLBounds
   emulatedGLBounds_bn254 emulatedGLBounds_bls12381
   emulPackBytesBody emulGlLtPBody
   WorldHasTypedFn checkTypedFn worldHasTypedFn_of_check
   evalFn_noControl_typed_inv
   eval_emulated_checked_bytes eval_emulated_pack_bytes eval_emulated_gl_lt_p
   checkGoldilocksNativeWorld checkGoldilocksEmulatedWorld
   goldilocksEmulatedWorld_of_check
   blake3Contracts_goldilocks
   blake3Contracts_bn254
   blake3Contracts_bls12381)
open IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof

section Helpers

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map {A B : Type} (g : A → B)
    (f : B → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (xs : List A) (vs : List (SourceValue F)) :
    matchListWith f (xs.map g) vs = matchListWith (fun x v => f (g x) v) xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, matchListWith, bind, Except.bind]
      cases f (g x) v with
      | error e => rfl
      | ok o =>
        cases o with
        | none => rfl
        | some bs => simp [ih]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_attach {A : Type}
    (f : A → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (xs : List A) (vs : List (SourceValue F)) :
    matchListWith (fun p v => f p.val v) xs.attach vs = matchListWith f xs vs := by
  rw [← matchListWith_map Subtype.val f]
  have hmap : xs.attach.map Subtype.val = xs := by simp
  rw [hmap]

private theorem constructorName_named_nil (nm : String) :
    constructorName [] (.named nm []) = nm := by
  simp [constructorName, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]

private theorem evalExpr_idx_var_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {i : Nat} {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlook : locals.find? (·.1 == nm) = some (nm, .tuple vs))
    (ev : EvalExpr world [] locals (qualifyExprF F (.index (vE nm) i)) h r h') :
    projectValue (.tuple vs) i = .ok r ∧ h' = h := by
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evt
  exact ⟨hpr, rfl⟩

private theorem evalExpr_construct_inv {world : World F} {locals : Environment F Nat}
    {ty : String} {ctor : String} {xs : List (Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.construct ty (some []) ctor xs) h r h') :
    ∃ vs, EvalArgs world [] locals xs h vs h' ∧ r = .construct ty ctor vs := by
  cases ev with
  | construct hargs => exact ⟨_, hargs, rfl⟩

private theorem evalExpr_call0_inv {world : World F} {locals : Environment F Nat}
    {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) []) h r h') :
    EvalFn world name [] h r h' := by
  obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
  cases eva
  exact hcal

private theorem evalArgs_append_inv {world : World F} {locals : Environment F Nat}
    {xs ys : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals (xs ++ ys) h vs h') :
    ∃ v1 v2 hm, vs = v1 ++ v2 ∧
      EvalArgs world [] locals xs h v1 hm ∧
      EvalArgs world [] locals ys hm v2 h' := by
  induction xs generalizing h vs with
  | nil => exact ⟨[], vs, h, rfl, .nil, ev⟩
  | cons x xs ih =>
    cases ev with
    | cons evx evRest =>
      obtain ⟨v1, v2, hm, rfl, h1, h2⟩ := ih evRest
      exact ⟨_ :: v1, v2, hm, rfl, .cons evx h1, h2⟩

private theorem evalArgs_map_inv {world : World F} {locals : Environment F Nat}
    {α : Type} (xs : List α) (f : α → Aiur.Generic.Expr F) (g : α → SourceValue F)
    (hstep : ∀ a ∈ xs, ∀ ha v hb, EvalExpr world [] locals (f a) ha v hb → v = g a ∧ hb = ha)
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals (xs.map f) h vs h') :
    vs = xs.map g ∧ h' = h := by
  induction xs generalizing h vs with
  | nil => cases ev; exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    cases ev with
    | cons ev1 evRest =>
      obtain ⟨rfl, rfl⟩ := hstep a List.mem_cons_self _ _ _ ev1
      obtain ⟨rfl, rfl⟩ := ih (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) evRest
      exact ⟨rfl, rfl⟩

private theorem find?_append_left {α : Type} {p : α → Bool} {xs ys : List α} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  rw [List.find?_append, h]; rfl

private theorem find?_append_right {α : Type} {p : α → Bool} {xs ys : List α}
    (h : ∀ x ∈ xs, p x = false) : (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons, h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

omit [Field F] [DecidableEq F] in
private theorem find?_zip_nodup {ks : List String} {vs : List (SourceValue F)}
    (hnd : ks.Nodup) (hlen : ks.length = vs.length)
    {i : Nat} (hi : i < ks.length) :
    (ks.zip vs).find? (·.1 == ks[i]) = some (ks[i], vs[i]'(hlen ▸ hi)) := by
  induction ks generalizing vs i with
  | nil => simp at hi
  | cons k ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < ks.length := by simp at hi; omega
        have hne : k ≠ ks[j] := fun heq => hnd.1 (heq ▸ List.getElem_mem hj)
        simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, beq_false_of_ne hne]
        exact ih hnd.2 hlen hj

omit [DecidableEq F] in
private theorem proj_vecV {n : Nat} (v : Vector UInt32 n) (i : Nat) (hi : i < n) :
    projectValue (vecV (F := F) v) i = .ok (wv v[i]) := by
  simp [vecV, projectValue, hi]

omit [Field F] [DecidableEq F] in
private theorem proj_egVal [NatCast F] (a : ExtGL) :
    projectValue (egVal F a) 0 = .ok (glVal F a.c0) ∧
    projectValue (egVal F a) 1 = .ok (glVal F a.c1) ∧
    projectValue (egVal F a) 2 = .ok (glVal F a.c2) := by
  simp [projectValue]

private theorem evalExpr_vars3_array_inv {world : World F} {locals : Environment F Nat}
    {n0 n1 n2 : String} {v0 v1 v2 : SourceValue F} {a : ExtGL} {h h' : Heap F}
    (hl0 : locals.find? (·.1 == n0) = some (n0, v0))
    (hl1 : locals.find? (·.1 == n1) = some (n1, v1))
    (hl2 : locals.find? (·.1 == n2) = some (n2, v2))
    (ev : EvalExpr world [] locals
      (.array [.var n0, .var n1, .var n2]) h (egVal F a) h') :
    v0 = glVal F a.c0 ∧ v1 = glVal F a.c1 ∧ v2 = glVal F a.c2 ∧ h' = h := by
  obtain ⟨r0, r1, r2, _, _, e0, e1, e2, htup⟩ := evalExpr_array3_inv ev
  injection htup with hc0; injection hc0 with h0 hc1; injection hc1 with h1 hc2; injection hc2 with h2 _
  subst h0 h1 h2
  obtain ⟨he0, rfl⟩ := evalExpr_var_eq hl0 e0
  obtain ⟨he1, rfl⟩ := evalExpr_var_eq hl1 e1
  obtain ⟨he2, rfl⟩ := evalExpr_var_eq hl2 e2
  exact ⟨he0.symm, he1.symm, he2.symm, rfl⟩

end Helpers

section KeyedPair

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F}

open IxCC.AiurBackend.Blake3KeyedSpec in
/-- `Blake3::compress_init` on a 2-to-1 pair under a protocol domain computes the domain's
pair digest. -/
theorem eval_compress_init_domain_pair (hc : U32.Compatible F)
    (lib : Blake3Spec.CW.Blake3CompressWorld world)
    (d : ProtocolDomain) (left right : Blake3.Pure.CV)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress_init"
      [vecV d.pinnedCV, vecV (left ++ right), Blake3Spec.u64v 0, .field (64 : F),
       .field ((d.domainFlags ||| 11).toNat : F)] h r h') :
    r = vecV (d.digestCVPure
      ((Blake3.Pure.cvBytes left).toList ++ (Blake3.Pure.cvBytes right).toList)) ∧ h' = h := by
  have h64 : (64 : F) = ((64 : Nat) : F) := by simp
  rw [h64] at ev
  obtain ⟨rfl, rfl⟩ := Blake3Spec.CW.eval_compress_init' hc lib (by omega)
    (or_lt_256_of_validDomainFlags d.validDomainFlags (bFlags := 11) (by decide)) ev
  rw [d.digestCVPure_eq_digestCVWith, digestCVWith_pair]
  exact ⟨rfl, rfl⟩

end KeyedPair

section Bodies

variable {F : Type} [Field F] [DecidableEq F]

private theorem u64OfLoHi_toNat (lo hi : UInt32) :
    (u64OfLoHi lo hi).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
  have hlo : lo.toNat < 2 ^ 32 := lo.toNat_lt
  have hhi : hi.toNat < 2 ^ 32 := hi.toNat_lt
  have hlt : lo.toNat + hi.toNat * 2 ^ 32 < 2 ^ 64 := by omega
  unfold u64OfLoHi
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

omit [Field F] in
private theorem matchListWith_binds {world : World F} {h : Heap F} :
    ∀ (ns : List String) (vs : List (SourceValue F)),
      ns.length = vs.length →
      matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
        (ns.map (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F)) vs =
        .ok (some (ns.zip vs))
  | [], [], _ => rfl
  | _ :: _, [], hlen => by simp at hlen
  | [], _ :: _, hlen => by simp at hlen
  | n :: ns, v :: vs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure,
      matchListWith_binds ns vs hlen]

private theorem matchPattern_u32StructPat {world : World F} {h : Heap F}
    {s : U32StructSpec} {pfx : String} {n : Nat} {vs : List (SourceValue F)}
    (hlen : vs.length = n) :
    world.matchPattern [] h (qualifyPatF F (u32StructPat s pfx n))
      (.construct (qualifyName s.enumName) s.mkCtor vs) =
      .ok (some (((List.range n).map fun i => pfx ++ String.ofList (Lower.natDigits i)).zip vs)) := by
  have hpat : qualifyPatF F (u32StructPat s pfx n) =
      .construct (.named (qualifyName s.enumName) []) s.mkCtor
        (((List.range n).map fun i => pfx ++ String.ofList (Lower.natDigits i)).map
          (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F)) := by
    simp [u32StructPat, qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map,
      List.map_map, Function.comp_def]
  rw [hpat]
  simp only [World.matchPattern, matchPatternWith, constructorName_named_nil, matchListWith_attach,
    List.length_map, List.length_range, hlen, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  exact matchListWith_binds _ vs (by simp [hlen])

private theorem string_ne_of_get_prefix {a b : String} (h : a.toList.take 5 ≠ b.toList.take 5) :
    (a == b) = false :=
  beq_false_of_ne fun heq => h (heq ▸ rfl)

private theorem prefixed_natDigits_nodup (pfx : String) (n : Nat) :
    ((List.range n).map fun i => pfx ++ String.ofList (Lower.natDigits i)).Nodup := by
  refine List.Nodup.map (fun a b hab => ?_) List.nodup_range
  have h1 : pfx.toList ++ Lower.natDigits a = pfx.toList ++ Lower.natDigits b := by
    have := congrArg String.toList hab
    simpa [String.toList_append] using this
  exact Lower.localName_inj (congrArg (fun d => String.ofList ('l' :: d)) (List.append_cancel_left h1))

private theorem b3cNames_nodup :
    ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)).Nodup :=
  prefixed_natDigits_nodup "_b3_c" 8

private theorem b3mNames_nodup :
    ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)).Nodup :=
  prefixed_natDigits_nodup "_b3_m" 16

private theorem b3c_ne_lob :
    ∀ k ∈ ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)),
      ("_b3_lob" == k) = false := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3c_ne_hib :
    ∀ k ∈ ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)),
      ("_b3_hib" == k) = false := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3m_ne_lob :
    ∀ k ∈ ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)),
      ("_b3_lob" == k) = false := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3m_ne_hib :
    ∀ k ∈ ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)),
      ("_b3_hib" == k) = false := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3m_ne_b3c :
    ∀ k ∈ ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)),
    ∀ c ∈ ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)),
      (c == k) = false := by
  intro k hk c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
  exact string_ne_of_get_prefix (by simp [String.toList_append])

private theorem b3scalars_ne_b3c :
    ∀ k ∈ ["_b3_lo", "_b3_hi", "_b3_len", "_b3_fl"],
    ∀ c ∈ ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)),
      (c == k) = false := by
  intro k hk c hc
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
  rcases List.mem_cons.mp hk with rfl | hk
  · exact string_ne_of_get_prefix (by simp [String.toList_append])
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact string_ne_of_get_prefix (by simp [String.toList_append])
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact string_ne_of_get_prefix (by simp [String.toList_append])
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact string_ne_of_get_prefix (by simp [String.toList_append])
        · cases hk

private theorem b3scalars_ne_b3m :
    ∀ k ∈ ["_b3_lo", "_b3_hi", "_b3_len", "_b3_fl"],
    ∀ m ∈ ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)),
      (m == k) = false := by
  intro k hk m hm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
  rcases List.mem_cons.mp hk with rfl | hk
  · exact string_ne_of_get_prefix (by simp [String.toList_append])
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact string_ne_of_get_prefix (by simp [String.toList_append])
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact string_ne_of_get_prefix (by simp [String.toList_append])
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact string_ne_of_get_prefix (by simp [String.toList_append])
        · cases hk

private theorem u64b_u64OfLoHi_lo (lo hi : UInt32) (i : Nat) (hi4 : i < 4) :
    Blake3Spec.u64b (u64OfLoHi lo hi) i = (Blake3.Pure.wordBytes lo)[i] := by
  have hloEq := congrArg UInt32.toNat (Blake3Spec.wv_bytes lo)
  rw [Aiur.Library.Blake3.wordOfBytes_toNat] at hloEq
  simp only [U32.pack] at hloEq
  have hb0 := (Blake3.Pure.wordBytes lo)[0].toNat_lt
  have hb1 := (Blake3.Pure.wordBytes lo)[1].toNat_lt
  have hb2 := (Blake3.Pure.wordBytes lo)[2].toNat_lt
  have hb3 := (Blake3.Pure.wordBytes lo)[3].toNat_lt
  apply UInt8.ext
  unfold Blake3Spec.u64b
  rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', u64OfLoHi_toNat, ← hloEq]
  match i, hi4 with
  | 0, _ => change (_ / 1) % 256 = _; omega
  | 1, _ => change (_ / 256) % 256 = _; omega
  | 2, _ => change (_ / 65536) % 256 = _; omega
  | 3, _ => change (_ / 16777216) % 256 = _; omega

private theorem u64b_u64OfLoHi_hi (lo hi : UInt32) (i : Nat) (hi4 : i < 4) :
    Blake3Spec.u64b (u64OfLoHi lo hi) (4 + i) = (Blake3.Pure.wordBytes hi)[i] := by
  have hhiEq := congrArg UInt32.toNat (Blake3Spec.wv_bytes hi)
  rw [Aiur.Library.Blake3.wordOfBytes_toNat] at hhiEq
  simp only [U32.pack] at hhiEq
  have hloLt := lo.toNat_lt
  have hb0 := (Blake3.Pure.wordBytes hi)[0].toNat_lt
  have hb1 := (Blake3.Pure.wordBytes hi)[1].toNat_lt
  have hb2 := (Blake3.Pure.wordBytes hi)[2].toNat_lt
  have hb3 := (Blake3.Pure.wordBytes hi)[3].toNat_lt
  apply UInt8.ext
  unfold Blake3Spec.u64b
  rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', u64OfLoHi_toNat, ← hhiEq]
  match i, hi4 with
  | 0, _ => change (_ / 4294967296) % 256 = _; omega
  | 1, _ => change (_ / 1099511627776) % 256 = _; omega
  | 2, _ => change (_ / 281474976710656) % 256 = _; omega
  | 3, _ => change (_ / 72057594037927936) % 256 = _; omega

omit [DecidableEq F] in
private theorem u64v_of_lo_hi (lo hi : UInt32) :
    Value.tuple
      ([0, 1, 2, 3].map (fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes lo)[i] else .tuple []) ++
       [0, 1, 2, 3].map (fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes hi)[i] else .tuple [])) =
    Blake3Spec.u64v (F := F) (u64OfLoHi lo hi) := by
  simp only [Blake3Spec.u64v, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceDIte]
  rw [u64b_u64OfLoHi_lo lo hi 0 (by decide), u64b_u64OfLoHi_lo lo hi 1 (by decide),
      u64b_u64OfLoHi_lo lo hi 2 (by decide), u64b_u64OfLoHi_lo lo hi 3 (by decide),
      u64b_u64OfLoHi_hi lo hi 0 (by decide), u64b_u64OfLoHi_hi lo hi 1 (by decide),
      u64b_u64OfLoHi_hi lo hi 2 (by decide), u64b_u64OfLoHi_hi lo hi 3 (by decide)]

/-- `Blake3::compress` on arbitrary `UInt32` `len`/`fl` fields automatically enforces `< 256`
through its internal `UInt8::from_field` calls and therefore computes `Blake3.Pure.compress`
without requiring external `< 256` preconditions. -/
private theorem eval_compress_u32_sound
    {world : World F} (hc : U32.Compatible F) (lib : Blake3Spec.CW.Blake3CompressWorld world)
    {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64} {len fl : UInt32}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress"
      [vecV cv, vecV m, Blake3Spec.u64v c, .field (len.toNat : F), .field (fl.toNat : F)] h r h') :
    r = vecV (Blake3.Pure.compress cv m c len fl) ∧ h' = h := by
  obtain ⟨_, body⟩ := Blake3Spec.evalFn_noControl_inv lib.blake3_compress rfl ev
  obtain ⟨viv, _, eviv, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨rfl, rfl⟩ := Blake3Spec.CW.eval_iv lib (evalExpr_call0_inv eviv)
  obtain ⟨viv0, _, eviv0, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vt0, evt0, pr0⟩ := evalExpr_index_inv eviv0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt0
  obtain rfl := Except.ok.inj ((Blake3Spec.proj_vecV Blake3.Pure.iv 0 (by decide)).symm.trans pr0)
  obtain ⟨viv1, _, eviv1, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨vt1, evt1, pr1⟩ := evalExpr_index_inv eviv1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt1
  obtain rfl := Except.ok.inj ((Blake3Spec.proj_vecV Blake3.Pure.iv 1 (by decide)).symm.trans pr1)
  obtain ⟨viv2, _, eviv2, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨vt2, evt2, pr2⟩ := evalExpr_index_inv eviv2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt2
  obtain rfl := Except.ok.inj ((Blake3Spec.proj_vecV Blake3.Pure.iv 2 (by decide)).symm.trans pr2)
  obtain ⟨viv3, _, eviv3, k5⟩ := evalExpr_let_bind_inv k4
  obtain ⟨vt3, evt3, pr3⟩ := evalExpr_index_inv eviv3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt3
  obtain rfl := Except.ok.inj ((Blake3Spec.proj_vecV Blake3.Pure.iv 3 (by decide)).symm.trans pr3)
  obtain ⟨vcl, _, evcl, k6⟩ := evalExpr_let_bind_inv k5
  obtain ⟨vsl, _, evsl, calCL⟩ := evalExpr_call1_inv evcl
  obtain ⟨vc1, evc1, hsl1⟩ := Blake3Spec.evalExpr_slice_inv evsl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
  obtain rfl := Except.ok.inj ((show sliceValue (Blake3Spec.u64v c : SourceValue F) 0 (some 4) =
    .ok (Blake3Spec.w4 (Blake3Spec.u64b c 0) (Blake3Spec.u64b c 1) (Blake3Spec.u64b c 2) (Blake3Spec.u64b c 3)) from rfl).symm.trans hsl1)
  obtain ⟨rfl, rfl⟩ := Blake3Spec.CW.eval_u32_from_bytes lib calCL
  obtain ⟨vch, _, evch, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨vsh, _, evsh, calCH⟩ := evalExpr_call1_inv evch
  obtain ⟨vc2, evc2, hsl2⟩ := Blake3Spec.evalExpr_slice_inv evsh
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc2
  obtain rfl := Except.ok.inj ((show sliceValue (Blake3Spec.u64v c : SourceValue F) 4 (some 8) =
    .ok (Blake3Spec.w4 (Blake3Spec.u64b c 4) (Blake3Spec.u64b c 5) (Blake3Spec.u64b c 6) (Blake3Spec.u64b c 7)) from rfl).symm.trans hsl2)
  obtain ⟨rfl, rfl⟩ := Blake3Spec.CW.eval_u32_from_bytes lib calCH
  obtain ⟨vlen, _, evlen, k8⟩ := evalExpr_let_bind_inv k7
  obtain ⟨vla, _, evla, calLen⟩ := evalExpr_call1_inv evlen
  obtain ⟨l0, l1, l2, l3, _, _, _, el0, el1, el2, el3, rfl⟩ := TypedGadgets.evalExpr_array4_inv evla
  obtain ⟨vlf, _, evlf, calLFF⟩ := evalExpr_call1_inv el0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlf
  obtain ⟨bl, hblEq, rfl, rfl⟩ := Blake3Spec.CW.eval_u8_from_field lib calLFF
  have hlenEq : len.toNat = bl.toNat :=
    Blake3Spec.u32Compat_natCast_inj hc
      (lt_trans len.toNat_lt (by decide))
      (lt_trans bl.toNat_lt (by decide))
      (Value.field.inj hblEq)
  have hlenLt : len.toNat < 256 := hlenEq ▸ bl.toNat_lt
  obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el1
  obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el2
  obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el3
  obtain ⟨rfl, rfl⟩ := Blake3Spec.CW.eval_u32_from_bytes lib calLen
  obtain ⟨vfl, _, evfl, _⟩ := evalExpr_let_bind_inv k8
  obtain ⟨vfa, _, evfa, _⟩ := evalExpr_call1_inv evfl
  obtain ⟨f0, f1, f2, f3, _, _, _, ef0, _, _, _, rfl⟩ := TypedGadgets.evalExpr_array4_inv evfa
  obtain ⟨vff, _, evff, calFFF⟩ := evalExpr_call1_inv ef0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evff
  obtain ⟨bfl, hbflEq, _, _⟩ := Blake3Spec.CW.eval_u8_from_field lib calFFF
  have hflEq : fl.toNat = bfl.toNat :=
    Blake3Spec.u32Compat_natCast_inj hc
      (lt_trans fl.toNat_lt (by decide))
      (lt_trans bfl.toNat_lt (by decide))
      (Value.field.inj hbflEq)
  have hflLt : fl.toNat < 256 := hflEq ▸ bfl.toNat_lt
  obtain ⟨rfl, rfl⟩ := Blake3Spec.CW.eval_compress hc lib hlenLt hflLt ev
  rw [show len.toNat.toUInt32 = len from UInt32.ofNat_toNat,
      show fl.toNat.toUInt32 = fl from UInt32.ofNat_toNat]
  exact ⟨rfl, rfl⟩

/-- **Certified backward soundness for 6-argument `blake3.compress`**:
evaluating `blake3CompressStructBody` on any nominal `Digest32` chaining value `cvV`, nominal
`Block16` message block `mV`, and arbitrary `UInt32` `(lo, hi, len, fl)` under
`Blake3LibraryWorld` (connecting directly to 5-argument `Blake3::compress`) produces the exact
nominal `Digest32StructVal` of `Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl` with
unchanged heap. -/
theorem evalExpr_blake3CompressStructBody_sound
    {world : World F} (hc : U32.Compatible F) (lib : Blake3Spec.CW.Blake3CompressWorld world)
    {sCv sM sOut : U32StructSpec}
    {cv m ctrLo ctrHi blockLen flags : String}
    (hnd : [cv, m, ctrLo, ctrHi, blockLen, flags].Nodup)
    {cvV : Blake3.Pure.CV} {mV : Blake3.Pure.Block}
    {lo hi len fl : UInt32} {vCv vM : SourceValue F}
    (hCv : Digest32StructVal F sCv cvV vCv)
    (hM : Block16StructVal F sM mV vM)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world []
      [(cv, vCv), (m, vM), (ctrLo, wv lo), (ctrHi, wv hi), (blockLen, wv len), (flags, wv fl)]
      (qualifyExprF F (blake3CompressStructBody sCv sM sOut cv m ctrLo ctrHi blockLen flags))
      h r h') :
    Digest32StructVal F sOut (Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) r ∧ h' = h := by
  subst hCv; subst hM
  set cvList : List (SourceValue F) := List.ofFn fun k : Fin 8 => wv cvV[k]
  set mList : List (SourceValue F) := List.ofFn fun k : Fin 16 => wv mV[k]
  set loc0 : Environment F Nat :=
    [(cv, .construct (qualifyName sCv.enumName) sCv.mkCtor cvList),
     (m, .construct (qualifyName sM.enumName) sM.mkCtor mList),
     (ctrLo, wv lo), (ctrHi, wv hi), (blockLen, wv len), (flags, wv fl)]
  have hloc0 : ∀ {i : Nat} (hidx : i < 6),
      loc0.find? (·.1 == [cv, m, ctrLo, ctrHi, blockLen, flags][i]) =
        some ([cv, m, ctrLo, ctrHi, blockLen, flags][i],
          [ .construct (qualifyName sCv.enumName) sCv.mkCtor cvList
          , .construct (qualifyName sM.enumName) sM.mkCtor mList
          , wv lo, wv hi, wv len, wv fl ][i]) :=
    fun hidx => find?_zip_nodup (vs :=
          [ .construct (qualifyName sCv.enumName) sCv.mkCtor cvList
          , .construct (qualifyName sM.enumName) sM.mkCtor mList
          , wv lo, wv hi, wv len, wv fl ]) hnd rfl hidx
  unfold blake3CompressStructBody at ev
  simp only [vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  cases ev with
  | letValue evTup hm evLob =>
    cases evTup with
    | tuple hargs =>
      cases hargs with | cons eCv t0 =>
      cases t0 with | cons eM t1 =>
      cases t1 with | cons eLo t2 =>
      cases t2 with | cons eHi t3 =>
      cases t3 with | cons eLen t4 =>
      cases t4 with | cons eFl t5 =>
      cases t5
      obtain ⟨hv0, hh0⟩ := evalExpr_var_eq (hloc0 (i := 0) (by decide)) eCv
      obtain ⟨hv1, hh1⟩ := evalExpr_var_eq (hloc0 (i := 1) (by decide)) eM
      obtain ⟨hv2, hh2⟩ := evalExpr_var_eq (hloc0 (i := 2) (by decide)) eLo
      obtain ⟨hv3, hh3⟩ := evalExpr_var_eq (hloc0 (i := 3) (by decide)) eHi
      obtain ⟨hv4, hh4⟩ := evalExpr_var_eq (hloc0 (i := 4) (by decide)) eLen
      obtain ⟨hv5, hh5⟩ := evalExpr_var_eq (hloc0 (i := 5) (by decide)) eFl
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hv0 hv1 hv2 hv3 hv4 hv5
      rw [hh0] at hh1; rw [hh1] at hh2; rw [hh2] at hh3; rw [hh3] at hh4; rw [hh4] at hh5
      rw [hv0, hv1, hv2, hv3, hv4, hv5, hh5] at hm
      rw [hh5] at evLob
      have hmCv := matchPattern_u32StructPat (world := world) (h := h) (s := sCv) (pfx := "_b3_c")
        (n := 8) (vs := cvList) (by simp [cvList])
      have hmM := matchPattern_u32StructPat (world := world) (h := h) (s := sM) (pfx := "_b3_m")
        (n := 16) (vs := mList) (by simp [mList])
      simp only [World.matchPattern, matchPatternWith, matchListWith_attach,
        bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · cases hm
      · simp only [matchListWith, bind, Except.bind] at hm
        simp only [World.matchPattern, qualifyPatF] at hmCv hmM
        rw [hmCv, hmM] at hm
        simp only [matchPatternWith, pure, Except.pure, List.append_nil,
          Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        set cvBinds := ((List.range 8).map fun i => "_b3_c" ++ String.ofList (Lower.natDigits i)).zip cvList
        set mBinds := ((List.range 16).map fun i => "_b3_m" ++ String.ofList (Lower.natDigits i)).zip mList
        set scBinds : Environment F Nat :=
          [("_b3_lo", wv lo), ("_b3_hi", wv hi), ("_b3_len", wv len), ("_b3_fl", wv fl)]
        set locBase : Environment F Nat := (cvBinds ++ (mBinds ++ scBinds)) ++ loc0
        have hLookScBase : ∀ (k : String) (v : SourceValue F),
            k ∈ ["_b3_lo", "_b3_hi", "_b3_len", "_b3_fl"] →
            scBinds.find? (·.1 == k) = some (k, v) →
            locBase.find? (·.1 == k) = some (k, v) := by
          intro k v hk hsc
          simp only [locBase, List.append_assoc]
          rw [find?_append_right (fun p hp => b3scalars_ne_b3c _ hk p.1 (List.of_mem_zip hp).1)]
          rw [find?_append_right (fun p hp => b3scalars_ne_b3m _ hk p.1 (List.of_mem_zip hp).1)]
          exact find?_append_left hsc
        simp only [letE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
          Aiur.Generic.Pattern.map] at evLob
        obtain ⟨vLob, h1, evLobCall, evHib⟩ := evalExpr_let_bind_inv evLob
        have hU32TB : qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" := rfl
        simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hU32TB] at evLobCall
        obtain ⟨vLoArg, h1a, evLoArg, calLob⟩ := evalExpr_call1_inv evLobCall
        obtain ⟨rfl, hh1a⟩ := evalExpr_var_eq
          (hLookScBase "_b3_lo" (wv lo) (by simp) (by simp [scBinds])) evLoArg
        rw [hh1a] at calLob
        obtain ⟨rfl, hh1⟩ := Blake3Spec.CW.eval_u32_to_bytes lib calLob
        rw [hh1] at evHib
        obtain ⟨vHib, h2, evHibCall, evWrap⟩ := evalExpr_let_bind_inv evHib
        simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hU32TB] at evHibCall
        obtain ⟨vHiArg, h2a, evHiArg, calHib⟩ := evalExpr_call1_inv evHibCall
        obtain ⟨rfl, hh2a⟩ := evalExpr_var_eq (by
          simp only [List.find?_cons]
          exact hLookScBase "_b3_hi" (wv hi) (by simp) (by simp [scBinds])) evHiArg
        rw [hh2a] at calHib
        obtain ⟨rfl, hh2⟩ := Blake3Spec.CW.eval_u32_to_bytes lib calHib
        rw [hh2] at evWrap
        refine evalExpr_wrapDigest32Result_inv (H := (· = h))
          (cv := Blake3.Pure.compress cvV mV (u64OfLoHi lo hi) len fl) evWrap ?_
        intro r0 h3 evComp
        set loc1 : Environment F Nat := ("_b3_hib", wv hi) :: ("_b3_lob", wv lo) :: locBase
        have hLookCv : ∀ (i : Nat) (hi8 : i < 8),
            loc1.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_c" ++ String.ofList (Lower.natDigits i), wv cvV[i]) := by
          intro i hi8
          have hmem : "_b3_c" ++ String.ofList (Lower.natDigits i) ∈
              (List.range 8).map fun j => "_b3_c" ++ String.ofList (Lower.natDigits j) :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi8, rfl⟩
          have h1 : cvBinds.find? (·.1 == "_b3_c" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_c" ++ String.ofList (Lower.natDigits i), wv cvV[i]) := by
            have hz := find?_zip_nodup (ks := (List.range 8).map fun j => "_b3_c" ++ String.ofList (Lower.natDigits j))
              (vs := cvList) b3cNames_nodup (by simp [cvList]) (i := i) (by simp [hi8])
            have hget : cvList[i]'(by simp [cvList, hi8]) = wv cvV[i] := by
              simp only [cvList, List.getElem_ofFn]; rfl
            simpa only [cvBinds, List.getElem_map, List.getElem_range, hget] using hz
          simp only [loc1, locBase, List.find?_cons, b3c_ne_hib _ hmem, b3c_ne_lob _ hmem,
            List.append_assoc]
          exact find?_append_left h1
        have hLookM : ∀ (i : Nat) (hi16 : i < 16),
            loc1.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_m" ++ String.ofList (Lower.natDigits i), wv mV[i]) := by
          intro i hi16
          have hmem : "_b3_m" ++ String.ofList (Lower.natDigits i) ∈
              (List.range 16).map fun j => "_b3_m" ++ String.ofList (Lower.natDigits j) :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi16, rfl⟩
          have h1 : mBinds.find? (·.1 == "_b3_m" ++ String.ofList (Lower.natDigits i)) =
              some ("_b3_m" ++ String.ofList (Lower.natDigits i), wv mV[i]) := by
            have hz := find?_zip_nodup (ks := (List.range 16).map fun j => "_b3_m" ++ String.ofList (Lower.natDigits j))
              (vs := mList) b3mNames_nodup (by simp [mList]) (i := i) (by simp [hi16])
            have hget : mList[i]'(by simp [mList, hi16]) = wv mV[i] := by
              simp only [mList, List.getElem_ofFn]; rfl
            simpa only [mBinds, List.getElem_map, List.getElem_range, hget] using hz
          simp only [loc1, locBase, List.find?_cons, b3m_ne_hib _ hmem, b3m_ne_lob _ hmem,
            List.append_assoc]
          rw [find?_append_right (fun p hp => b3m_ne_b3c _ hmem p.1 (List.of_mem_zip hp).1)]
          exact find?_append_left h1
        have hB3Comp : qualifyName "Blake3::compress" = "Blake3::compress" := rfl
        have hB3PW : qualifyName "Blake3::pack_word" = "Blake3::pack_word" := rfl
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          hB3Comp, hB3PW] at evComp
        obtain ⟨vCvOut, vMOut, vCtrOut, vLenOut, vFlOut, hc1, hc2, hc3, hc4, hcm,
          evCvArr, evMArr, evCtrArr, evLenCall, evFlCall, hcal⟩ :=
          Blake3Spec.evalExpr_call5_inv evComp
        cases evCvArr with
        | array hCvOut =>
          simp only [List.map_map, Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map] at hCvOut
          obtain ⟨hvCvOut, hhc1⟩ := evalArgs_map_inv (List.range 8)
            (f := fun i => Aiur.Generic.Expr.var ("_b3_c" ++ String.ofList (Lower.natDigits i)))
            (g := fun i => if hi8 : i < 8 then wv cvV[i] else .tuple [])
            (fun i hi8 _ _ _ evi => by
              have hilt : i < 8 := List.mem_range.mp hi8
              simp only [hilt, ↓reduceDIte]
              exact evalExpr_var_eq (hLookCv i hilt) evi) hCvOut
          rw [hhc1] at evMArr
          cases evMArr with
          | array hMOut =>
            simp only [List.map_map, Function.comp_def, qualifyExpr, Aiur.Generic.Expr.map] at hMOut
            obtain ⟨hvMOut, hhc2⟩ := evalArgs_map_inv (List.range 16)
              (f := fun i => Aiur.Generic.Expr.var ("_b3_m" ++ String.ofList (Lower.natDigits i)))
              (g := fun i => if hi16 : i < 16 then wv mV[i] else .tuple [])
              (fun i hi16 _ _ _ evi => by
                have hilt : i < 16 := List.mem_range.mp hi16
                simp only [hilt, ↓reduceDIte]
                exact evalExpr_var_eq (hLookM i hilt) evi) hMOut
            rw [hhc2] at evCtrArr
            cases evCtrArr with
            | array hCtrOut =>
              simp only [List.map_append] at hCtrOut
              obtain ⟨vLoB, vHiB, hmidC, hvCtrEq, hLoB, hHiB⟩ := evalArgs_append_inv hCtrOut
              have hLoB' : EvalArgs world [] loc1
                  ([0, 1, 2, 3].map fun i => Aiur.Generic.Expr.index (.var "_b3_lob") i)
                  h vLoB hmidC := by
                simpa only [loc1, locBase, scBinds, List.cons_append, List.nil_append,
                  List.map_cons, List.map_nil, qualifyExpr, Aiur.Generic.Expr.map] using hLoB
              obtain ⟨hvLoB, hhmidC⟩ := evalArgs_map_inv [0, 1, 2, 3]
                (f := fun i => Aiur.Generic.Expr.index (.var "_b3_lob") i)
                (g := fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes lo)[i] else .tuple [])
                (fun i hmemI _ _ _ evi => by
                  obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv evi
                  obtain ⟨hvt, hha⟩ := evalExpr_var_eq (v := wv (F := F) lo) (by simp [loc1]) evt
                  rw [hvt] at hpr
                  rcases List.mem_cons.mp hmemI with rfl | hmemI
                  · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                  · rcases List.mem_cons.mp hmemI with rfl | hmemI
                    · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                    · rcases List.mem_cons.mp hmemI with rfl | hmemI
                      · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                      · rcases List.mem_cons.mp hmemI with rfl | hmemI
                        · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                        · cases hmemI) hLoB'
              rw [hhmidC] at hHiB
              have hHiB' : EvalArgs world [] loc1
                  ([0, 1, 2, 3].map fun i => Aiur.Generic.Expr.index (.var "_b3_hib") i)
                  h vHiB hc3 := by
                simpa only [loc1, locBase, scBinds, List.cons_append, List.nil_append,
                  List.map_cons, List.map_nil, qualifyExpr, Aiur.Generic.Expr.map] using hHiB
              obtain ⟨hvHiB, hhc3⟩ := evalArgs_map_inv [0, 1, 2, 3]
                (f := fun i => Aiur.Generic.Expr.index (.var "_b3_hib") i)
                (g := fun i => if hi4 : i < 4 then Blake3Spec.bv (F := F) (Blake3.Pure.wordBytes hi)[i] else .tuple [])
                (fun i hmemI _ _ _ evi => by
                  obtain ⟨vt, evt, hpr⟩ := evalExpr_index_inv evi
                  obtain ⟨hvt, hha⟩ := evalExpr_var_eq (v := wv (F := F) hi) (by simp [loc1]) evt
                  rw [hvt] at hpr
                  rcases List.mem_cons.mp hmemI with rfl | hmemI
                  · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                  · rcases List.mem_cons.mp hmemI with rfl | hmemI
                    · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                    · rcases List.mem_cons.mp hmemI with rfl | hmemI
                      · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                      · rcases List.mem_cons.mp hmemI with rfl | hmemI
                        · simp [wv, Blake3Spec.w4, projectValue] at hpr; exact ⟨hpr.symm, hha⟩
                        · cases hmemI) hHiB'
              rw [hhc3] at evLenCall
              obtain ⟨vLenArg, hL1, evLenArg, calLenPW⟩ := evalExpr_call1_inv evLenCall
              obtain ⟨rfl, hhL1⟩ := evalExpr_var_eq (by
                simp only [List.find?_cons]
                exact hLookScBase "_b3_len" (wv len) (by simp) (by simp [scBinds])) evLenArg
              rw [hhL1] at calLenPW
              obtain ⟨rfl, hhc4⟩ := Blake3Spec.CW.eval_pack_word lib calLenPW
              rw [hhc4] at evFlCall
              obtain ⟨vFlArg, hF1, evFlArg, calFlPW⟩ := evalExpr_call1_inv evFlCall
              obtain ⟨rfl, hhF1⟩ := evalExpr_var_eq (by
                simp only [List.find?_cons]
                exact hLookScBase "_b3_fl" (wv fl) (by simp) (by simp [scBinds])) evFlArg
              rw [hhF1] at calFlPW
              obtain ⟨rfl, hhcm⟩ := Blake3Spec.CW.eval_pack_word lib calFlPW
              rw [hhcm] at hcal
              rw [hvCvOut, hvMOut, hvCtrEq, hvLoB, hvHiB] at hcal
              have hCvEq : Value.tuple
                  ((List.range 8).map fun i => if hi8 : i < 8 then wv (F := F) cvV[i] else .tuple []) =
                  vecV cvV := by
                simp only [vecV]; rfl
              have hMEq : Value.tuple
                  ((List.range 16).map fun i => if hi16 : i < 16 then wv (F := F) mV[i] else .tuple []) =
                  vecV mV := by
                simp only [vecV]; rfl
              rw [hCvEq, hMEq, u64v_of_lo_hi] at hcal
              exact eval_compress_u32_sound hc lib hcal

private theorem matchListWith_u64Bytes_inv {world : World F} {h : Heap F}
    {isObjs : List Bool} {pfx : String} {w : Nat} :
    ∀ (js : List Nat) (vs : List (SourceValue F)) (bs : Environment F Nat),
      matchListWith (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
        (js.map fun j =>
          qualifyPatF F (if isObjs.getD j false then
            Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))
          else .bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j)))))
        vs = .ok (some bs) →
      ∃ xs : List (SourceValue F),
        xs.length = js.length ∧
        bs = (js.map fun j => pfx ++ String.ofList (Lower.natDigits (8 * w + j))).zip xs ∧
        vs = (js.zip xs).map fun p =>
          if isObjs.getD p.1 false then .construct (qualified Lower.objName) "N" [p.2] else p.2
  | [], vs, bs, hm => by
    cases vs with
    | nil =>
      simp only [List.map_nil, matchListWith, pure, Except.pure, Except.ok.injEq,
        Option.some.injEq] at hm
      exact ⟨[], rfl, hm.symm, rfl⟩
    | cons _ _ => simp [matchListWith] at hm
  | j :: rest, vs, bs, hm => by
    cases vs with
    | nil => simp [matchListWith] at hm
    | cons v vrest =>
      simp only [List.map_cons, matchListWith, bind, Except.bind] at hm
      cases hm1 : matchPatternWith world.constant world.constDepth [] h
          (qualifyPatF F (if isObjs.getD j false then
            Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))
          else .bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))) v with
      | error e => rw [hm1] at hm; cases hm
      | ok o1 =>
        rw [hm1] at hm
        cases o1 with
        | none => cases hm
        | some b1 =>
          obtain ⟨x, rfl, rfl⟩ := matchPattern_fieldOrObj_inv (world := world) (h := h) hm1
          cases hm2 : matchListWith
              (fun pat value => matchPatternWith world.constant world.constDepth [] h pat value)
              (rest.map fun j =>
                qualifyPatF F (if isObjs.getD j false then
                  Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))
                else .bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))) vrest with
          | error e => rw [hm2] at hm; cases hm
          | ok o2 =>
            rw [hm2] at hm
            cases o2 with
            | none => cases hm
            | some b2 =>
              simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
              obtain ⟨xs, hlen, rfl, rfl⟩ := matchListWith_u64Bytes_inv rest vrest b2 hm2
              refine ⟨x :: xs, by simp [hlen], ?_, rfl⟩
              rw [← hm]; rfl

private theorem matchPattern_u64BytesStruct_inv {world : World F} {h : Heap F}
    {s : DigestBytesStructSpec} {pfx : String} {w : Nat}
    {v : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h
      (qualifyPatF F (.construct (.named s.u64Desc.enumName []) s.u64Desc.mkCtor
        ((List.range 8).map fun j =>
          let nm := pfx ++ String.ofList (Lower.natDigits (8 * w + j))
          if s.u64IsObjs.getD j false then Lower.pN (.bind nm) else .bind nm)))
      v = .ok (some bs)) :
    ∃ xs : List (SourceValue F),
      xs.length = 8 ∧
      bs = ((List.range 8).map fun j => pfx ++ String.ofList (Lower.natDigits (8 * w + j))).zip xs ∧
      v = .construct (qualifyName s.u64Desc.enumName) s.u64Desc.mkCtor
        ((List.range 8).map fun j =>
          let fVal := xs.getD j (.tuple [])
          if s.u64IsObjs.getD j false then .construct (qualified Lower.objName) "N" [fVal] else fVal) := by
  have hq : qualifyPatF F (.construct (.named s.u64Desc.enumName []) s.u64Desc.mkCtor
        ((List.range 8).map fun j =>
          let nm := pfx ++ String.ofList (Lower.natDigits (8 * w + j))
          if s.u64IsObjs.getD j false then Lower.pN (.bind nm) else .bind nm)) =
      .construct (.named (qualifyName s.u64Desc.enumName) []) s.u64Desc.mkCtor
        ((List.range 8).map fun j =>
          qualifyPatF F (if s.u64IsObjs.getD j false then
            Lower.pN (.bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))
          else .bind (pfx ++ String.ofList (Lower.natDigits (8 * w + j))))) := by
    simp [qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map,
      List.map_map, Function.comp_def]
  rw [hq] at hm
  simp only [World.matchPattern] at hm
  cases v with
  | field _ | tuple _ | ptr _ _ => simp [matchPatternWith] at hm
  | construct nm' ctor' vs' =>
    simp only [matchPatternWith, constructorName_named_nil, matchListWith_attach, List.length_map,
      List.length_range] at hm
    split at hm
    · cases hm
    · next hne =>
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hne
      obtain ⟨⟨rfl, rfl⟩, _⟩ := hne
      obtain ⟨xs, hlen, rfl, rfl⟩ := matchListWith_u64Bytes_inv (List.range 8) vs' bs hm
      simp only [List.length_range] at hlen
      refine ⟨xs, hlen, rfl, congrArg (Value.construct (qualifyName s.u64Desc.enumName) s.u64Desc.mkCtor) ?_⟩
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 _
        have hi : i < 8 := by simp [hlen] at h1; exact h1
        simp [hi, List.getD_eq_getElem?_getD, hlen]

private theorem matchPattern_digestBytesStructPat_inv {world : World F} {h : Heap F}
    {s : DigestBytesStructSpec} {pfx : String} {v : SourceValue F} {bs : Environment F Nat}
    (hm : world.matchPattern [] h (qualifyPatF F (digestBytesStructPat s pfx)) v = .ok (some bs)) :
    ∃ vals : List (SourceValue F),
      vals.length = 32 ∧
      bs = ((List.range 32).map fun i => pfx ++ String.ofList (Lower.natDigits i)).zip vals ∧
      v = .construct (qualifyName s.enumName) s.mkCtor
        ((List.range 4).map fun w =>
          .construct (qualifyName s.u64Desc.enumName) s.u64Desc.mkCtor
            ((List.range 8).map fun j =>
              let fVal := vals.getD (8 * w + j) (.tuple [])
              if s.u64IsObjs.getD j false then .construct (qualified Lower.objName) "N" [fVal] else fVal)) := by
  have hq : qualifyPatF F (digestBytesStructPat s pfx) =
      .construct (.named (qualifyName s.enumName) []) s.mkCtor
        ((List.range 4).map fun w =>
          qualifyPatF F (.construct (.named s.u64Desc.enumName []) s.u64Desc.mkCtor
            ((List.range 8).map fun j =>
              let nm := pfx ++ String.ofList (Lower.natDigits (8 * w + j))
              if s.u64IsObjs.getD j false then Lower.pN (.bind nm) else .bind nm))) := by
    simp [digestBytesStructPat, qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map,
      List.map_map, Function.comp_def]
  rw [hq] at hm
  simp only [World.matchPattern] at hm
  cases v with
  | field _ | tuple _ | ptr _ _ => simp [matchPatternWith] at hm
  | construct nm' ctor' vs' =>
    simp only [matchPatternWith, constructorName_named_nil, matchListWith_attach, List.length_map,
      List.length_range] at hm
    split at hm
    · cases hm
    · next hne =>
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hne
      obtain ⟨⟨rfl, rfl⟩, hlen4⟩ := hne
      rcases vs' with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
      all_goals try (simp at hlen4; done)
      have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
      rw [hr4] at hm
      simp only [List.map_cons, List.map_nil, matchListWith, bind, Except.bind] at hm
      cases h0 : matchPatternWith world.constant world.constDepth [] h _ v0 with
      | error _ => rw [h0] at hm; cases hm
      | ok o0 =>
        rw [h0] at hm; cases o0 with | none => cases hm | some b0 =>
        obtain ⟨x0, hl0, rfl, rfl⟩ := matchPattern_u64BytesStruct_inv (world := world) (h := h) h0
        cases h1 : matchPatternWith world.constant world.constDepth [] h _ v1 with
        | error _ => rw [h1] at hm; cases hm
        | ok o1 =>
          rw [h1] at hm; cases o1 with | none => cases hm | some b1 =>
          obtain ⟨x1, hl1, rfl, rfl⟩ := matchPattern_u64BytesStruct_inv (world := world) (h := h) h1
          cases h2 : matchPatternWith world.constant world.constDepth [] h _ v2 with
          | error _ => rw [h2] at hm; cases hm
          | ok o2 =>
            rw [h2] at hm; cases o2 with | none => cases hm | some b2 =>
            obtain ⟨x2, hl2, rfl, rfl⟩ := matchPattern_u64BytesStruct_inv (world := world) (h := h) h2
            cases h3 : matchPatternWith world.constant world.constDepth [] h _ v3 with
            | error _ => rw [h3] at hm; cases hm
            | ok o3 =>
              rw [h3] at hm; cases o3 with | none => cases hm | some b3 =>
              obtain ⟨x3, hl3, rfl, rfl⟩ := matchPattern_u64BytesStruct_inv (world := world) (h := h) h3
              simp only [pure, Except.pure, List.append_nil, Except.ok.injEq,
                Option.some.injEq] at hm
              refine ⟨x0 ++ (x1 ++ (x2 ++ x3)), by simp [hl0, hl1, hl2, hl3], ?_, ?_⟩
              · rw [← hm]
                apply List.ext_getElem
                · simp [hl0, hl1, hl2, hl3]
                · intro i hi1 _
                  simp only [List.length_append, List.length_zip, List.length_map,
                    List.length_range, hl0, hl1, hl2, hl3] at hi1
                  have hlt : i < 32 := by omega
                  simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
                  by_cases c0 : i < 8
                  · rw [List.getElem_append_left (by simp [hl0]; omega),
                        List.getElem_append_left (by omega)]
                    simp
                  · by_cases c1 : i < 16
                    · rw [List.getElem_append_right (by simp [hl0]; omega),
                          List.getElem_append_left (by simp [hl0, hl1]; omega),
                          List.getElem_append_right (by omega),
                          List.getElem_append_left (by omega)]
                      simp [hl0, show 8 + (i - 8) = i by omega]
                    · by_cases c2 : i < 24
                      · rw [List.getElem_append_right (by simp [hl0]; omega),
                            List.getElem_append_right (by simp [hl0, hl1]; omega),
                            List.getElem_append_left (by simp [hl0, hl1, hl2]; omega),
                            List.getElem_append_right (by omega),
                            List.getElem_append_right (by omega),
                            List.getElem_append_left (by omega)]
                        simp [hl0, hl1, show 16 + (i - 8 - 8) = i by omega]
                      · rw [List.getElem_append_right (by simp [hl0]; omega),
                            List.getElem_append_right (by simp [hl0, hl1]; omega),
                            List.getElem_append_right (by simp [hl0, hl1, hl2]; omega),
                            List.getElem_append_right (by omega),
                            List.getElem_append_right (by omega),
                            List.getElem_append_right (by omega)]
                        simp [hl0, hl1, hl2, show 24 + (i - 8 - 8 - 8) = i by omega]
              · rw [hr4]
                simp only [List.map_cons, List.map_nil]
                congr 1
                have hget : ∀ (k : Nat) (hk : k < 8),
                    (x0 ++ (x1 ++ (x2 ++ x3)))[k]?.getD (.tuple []) = x0[k]?.getD (.tuple []) ∧
                    (x0 ++ (x1 ++ (x2 ++ x3)))[8 + k]?.getD (.tuple []) = x1[k]?.getD (.tuple []) ∧
                    (x0 ++ (x1 ++ (x2 ++ x3)))[16 + k]?.getD (.tuple []) = x2[k]?.getD (.tuple []) ∧
                    (x0 ++ (x1 ++ (x2 ++ x3)))[24 + k]?.getD (.tuple []) = x3[k]?.getD (.tuple []) := by
                  intro k hk
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · rw [List.getElem?_append_left (by omega)]
                  · rw [List.getElem?_append_right (by omega),
                        List.getElem?_append_left (by omega)]
                    simp [hl0]
                  · rw [List.getElem?_append_right (by omega),
                        List.getElem?_append_right (by omega),
                        List.getElem?_append_left (by omega)]
                    simp [hl0, hl1, show 16 + k - 8 - 8 = k by omega]
                  · rw [List.getElem?_append_right (by omega),
                        List.getElem?_append_right (by omega),
                        List.getElem?_append_right (by omega)]
                    simp [hl0, hl1, hl2, show 24 + k - 8 - 8 - 8 = k by omega]
                refine List.ext_getElem rfl fun w hw _ => ?_
                have hw4 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by simp at hw; omega
                rcases hw4 with rfl | rfl | rfl | rfl
                · simp only [List.getElem_cons_zero]
                  congr 1; apply List.ext_getElem (by simp)
                  intro j hj _; have hj8 : j < 8 := by simpa using hj
                  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
                    show 8 * 0 + j = j from Nat.zero_add j]
                  rw [(hget j hj8).1]
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                  congr 1; apply List.ext_getElem (by simp)
                  intro j hj _; have hj8 : j < 8 := by simpa using hj
                  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
                    show 8 * 1 + j = 8 + j from rfl]
                  rw [(hget j hj8).2.1]
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                  congr 1; apply List.ext_getElem (by simp)
                  intro j hj _; have hj8 : j < 8 := by simpa using hj
                  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
                    show 8 * 2 + j = 16 + j from rfl]
                  rw [(hget j hj8).2.2.1]
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                  congr 1; apply List.ext_getElem (by simp)
                  intro j hj _; have hj8 : j < 8 := by simpa using hj
                  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
                    show 8 * 3 + j = 24 + j from rfl]
                  rw [(hget j hj8).2.2.2]

private theorem evalArgs_u32WordsFromAddrVar_inv {world : World F}
    (lib : Blake3Spec.CW.Blake3CompressWorld world)
    {locals : Environment F Nat} {arrVar : String} {d : Blake3.Pure.Digest}
    (hlook : locals.find? (·.1 == arrVar) = some (arrVar, Blake3Spec.digestV d))
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals ((u32WordsFromAddrVar arrVar).map (qualifyExprF F)) h vs h') :
    vs = List.ofFn (fun k : Fin 8 => wv (cvOfDigest d)[k]) ∧ h' = h := by
  have hEach : ∀ w ∈ List.range 8, ∀ h1 rv h2,
      EvalExpr world [] locals
        (qualifyExprF F (callE "UInt32::from_bytes"
          [.array ((List.range 4).map fun j => .index (vE arrVar) (4 * w + j))])) h1 rv h2 →
      rv = (if hw : w < 8 then wv (cvOfDigest d)[w] else .tuple []) ∧ h2 = h1 := by
    intro w hw h1 rv h2 ew
    have hw8 : w < 8 := List.mem_range.mp hw
    have hFB : qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" := rfl
    simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
      hFB, List.range_succ, List.range_zero, List.nil_append, List.cons_append] at ew
    obtain ⟨vArr, hm, eArr, hcal⟩ := evalExpr_call1_inv ew
    obtain ⟨rfl, rfl⟩ := Blake3Spec.CW.eval_u32_from_bytes lib hcal
    cases eArr with
    | array hargs =>
      cases hargs with | cons e0 t0 =>
      cases t0 with | cons e1 t1 =>
      cases t1 with | cons e2 t2 =>
      cases t2 with | cons e3 t3 =>
      cases t3
      obtain ⟨vd0, ev0, p0⟩ := evalExpr_index_inv e0
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev0
      have h0 : _ = Blake3Spec.bv d[4 * w + 0] :=
        Except.ok.inj (p0.symm.trans (Blake3Spec.proj_digestV d (4 * w + 0) (by omega)))
      obtain ⟨vd1, ev1, p1⟩ := evalExpr_index_inv e1
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev1
      have h1' : _ = Blake3Spec.bv d[4 * w + 1] :=
        Except.ok.inj (p1.symm.trans (Blake3Spec.proj_digestV d (4 * w + 1) (by omega)))
      obtain ⟨vd2, ev2, p2⟩ := evalExpr_index_inv e2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev2
      have h2' : _ = Blake3Spec.bv d[4 * w + 2] :=
        Except.ok.inj (p2.symm.trans (Blake3Spec.proj_digestV d (4 * w + 2) (by omega)))
      obtain ⟨vd3, ev3, p3⟩ := evalExpr_index_inv e3
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev3
      have h3' : _ = Blake3Spec.bv d[4 * w + 3] :=
        Except.ok.inj (p3.symm.trans (Blake3Spec.proj_digestV d (4 * w + 3) (by omega)))
      rw [h0, h1', h2', h3']
      refine ⟨?_, rfl⟩
      simp only [hw8, ↓reduceDIte, cvOfDigest, Vector.getElem_ofFn, Blake3Spec.wv_wordOfBytes]
      rfl
  have hMap : (u32WordsFromAddrVar arrVar).map (qualifyExprF F) =
      (List.range 8).map (fun w => qualifyExprF F (callE "UInt32::from_bytes"
        [.array ((List.range 4).map fun j => .index (vE arrVar) (4 * w + j))])) := by
    simp [u32WordsFromAddrVar, List.map_map, Function.comp_def]
  rw [hMap] at ev
  obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 8) _ _ hEach ev
  refine ⟨?_, rfl⟩
  apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < 8 := by simp at h1; exact h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hi, ↓reduceDIte]
    rfl

private theorem evalExpr_wrapDigestBytesResult_inv {world : World F}
    {locals : Environment F Nat} {s : DigestBytesStructSpec} {fsVar : String}
    {d : Blake3.Pure.Digest}
    (hlook : locals.find? (·.1 == fsVar) =
      some (fsVar, .tuple ((Aiur.Library.Blake3.addressToFields F d).toList.map .field)))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (wrapDigestBytesResult s fsVar)) h r h') :
    DigestBytesStructVal F s d r ∧ h' = h := by
  have hProj : ∀ (i : Nat) (hi : i < 32),
      projectValue (.tuple ((Aiur.Library.Blake3.addressToFields F d).toList.map .field) : SourceValue F) i =
        .ok (.field ((d[i].toNat : Nat) : F)) := by
    intro i hi
    have hl : i < ((Aiur.Library.Blake3.addressToFields F d).toList.map (Value.field : F → SourceValue F)).length := by
      simpa using hi
    rw [Blake3Spec.proj_getElem _ _ hl]
    simp [Aiur.Library.Blake3.addressToFields]
  have hQ : qualifyExprF F (wrapDigestBytesResult s fsVar) =
      .construct (qualifyName s.enumName) (some []) s.mkCtor
        ((List.range 4).map fun w =>
          .construct (qualifyName s.u64Desc.enumName) (some []) s.u64Desc.mkCtor
            ((List.range 8).map fun j =>
              qualifyExprF F (let e : Lower.Expr := .index (vE fsVar) (8 * w + j)
                if s.u64IsObjs.getD j false then Lower.natE e else e))) := by
    simp [wrapDigestBytesResult, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      List.map_map, Function.comp_def]
  rw [hQ] at ev
  cases ev with
  | construct hargs =>
    have hOuter : ∀ w ∈ List.range 4, ∀ h1 rv h2,
        EvalExpr world [] locals
          (.construct (qualifyName s.u64Desc.enumName) (some []) s.u64Desc.mkCtor
            ((List.range 8).map fun j =>
              qualifyExprF F (let e : Lower.Expr := .index (vE fsVar) (8 * w + j)
                if s.u64IsObjs.getD j false then Lower.natE e else e))) h1 rv h2 →
        rv = .construct (qualifyName s.u64Desc.enumName) s.u64Desc.mkCtor
          ((List.range 8).map fun j =>
            let fVal : SourceValue F :=
              if hlt : 8 * w + j < 32 then .field ((d[8 * w + j].toNat : Nat) : F) else .tuple []
            if s.u64IsObjs.getD j false then .construct (qualified Lower.objName) "N" [fVal] else fVal) ∧
        h2 = h1 := by
      intro w hw h1 rv h2 ew
      have hw4 : w < 4 := List.mem_range.mp hw
      cases ew with
      | construct hinner =>
        have hEachJ : ∀ j ∈ List.range 8, ∀ h3 rj h4,
            EvalExpr world [] locals
              (qualifyExprF F (let e : Lower.Expr := .index (vE fsVar) (8 * w + j)
                if s.u64IsObjs.getD j false then Lower.natE e else e)) h3 rj h4 →
            rj = (let fVal : SourceValue F :=
                    if hlt : 8 * w + j < 32 then .field ((d[8 * w + j].toNat : Nat) : F) else .tuple []
                  if s.u64IsObjs.getD j false then .construct (qualified Lower.objName) "N" [fVal] else fVal) ∧
            h4 = h3 := by
          intro j hj h3 rj h4 ej
          have hj8 : j < 8 := List.mem_range.mp hj
          have hlt : 8 * w + j < 32 := by omega
          cases hobj : s.u64IsObjs.getD j false with
          | false =>
            simp only [hobj, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, vE,
              qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ej ⊢
            obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv ej
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evt
            exact ⟨Except.ok.inj (pr.symm.trans (hProj (8 * w + j) hlt)), rfl⟩
          | true =>
            have hObjNoCol : hasDoubleColon Lower.objName.toList = false := rfl
            simp only [hobj, ↓reduceIte, hlt, ↓reduceDIte, Lower.natE, Lower.mk, vE, qualifyExprF,
              qualifyExpr, Aiur.Generic.Expr.map, List.map, qualifyName, hObjNoCol,
              Bool.false_eq_true] at ej ⊢
            cases ej with
            | construct h1a =>
              cases h1a with | cons eidx hnil =>
              cases hnil
              obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv eidx
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evt
              have hrEq := Except.ok.inj (pr.symm.trans (hProj (8 * w + j) hlt))
              rw [hrEq]; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 8) _ _ hEachJ hinner
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 4) _ _ hOuter hargs
    exact ⟨rfl, rfl⟩

private theorem v6MerkleCompressCvDigest_eq :
    cvOfDigest (Vector.ofFn fun i : Fin 32 => UInt8.ofNat (v6MerkleCompressCvBytes.getD i.val 0)) =
      Blake3KeyedSpec.ProtocolDomain.v6MerkleCompress.pinnedCV := by
  decide

omit [DecidableEq F] in
private theorem u64v_zero_eq :
    (Blake3Spec.u64v 0 : SourceValue F) = .tuple (List.replicate 8 (Blake3Spec.bv 0)) := by
  simp [Blake3Spec.u64v, Blake3Spec.u64b, List.ofFn, List.replicate]; rfl

omit [DecidableEq F] in
private theorem vecV_toList_eq {n : Nat} (v : Vector UInt32 n) :
    (List.ofFn (fun k : Fin n => wv v[k]) : List (SourceValue F)) = v.toList.map wv := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]; rfl

omit [DecidableEq F] in
private theorem vecV_append_8 (a b : Vector UInt32 8) :
    (Value.tuple (List.ofFn (fun k : Fin 8 => wv a[k]) ++
      List.ofFn (fun k : Fin 8 => wv b[k])) : SourceValue F) =
      vecV (a ++ b) := by
  rw [vecV_toList_eq a, vecV_toList_eq b, vecV, vecV_toList_eq (a ++ b),
    Vector.toList_append, List.map_append]

/-- **Certified backward soundness of `blake3MmcsCompressBody`**:
evaluating `blake3MmcsCompressBody` on arbitrary nominal `DigestBytes` inputs `vA`, `vB` under
`U32.Compatible F` and `Blake3LibraryWorld` validates all 64 input bytes (`dA`, `dB`), runs
`Blake3::compress_init(v6MerkleCompressCv, dA ‖ dB, 0, 64, 75)`, and yields `DigestBytesStructVal`
of the exact Protocol `v6` Merkle compression
`Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress" (dA.toList ++ dB.toList)`
with unchanged heap. -/
theorem evalExpr_blake3MmcsCompressBody_sound
    {world : World F} (hc : U32.Compatible F) (lib : Blake3Spec.CW.Blake3CompressWorld world)
    {sA sB sOut : DigestBytesStructSpec} {a b : String} (hne : a ≠ b)
    {vA vB : SourceValue F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] [(a, vA), (b, vB)]
      (qualifyExprF F (blake3MmcsCompressBody sA sB sOut a b)) h r h') :
    ∃ (dA dB : Blake3.Pure.Digest),
      DigestBytesStructVal F sA dA vA ∧
      DigestBytesStructVal F sB dB vB ∧
      DigestBytesStructVal F sOut
        (Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress"
          (dA.toList ++ dB.toList)) r ∧
      h' = h := by
  have hfindA : ([(a, vA), (b, vB)] : Environment F Nat).find? (·.1 == a) = some (a, vA) := by
    simp
  have hfindB : ([(a, vA), (b, vB)] : Environment F Nat).find? (·.1 == b) = some (b, vB) := by
    simp [beq_false_of_ne hne]
  unfold blake3MmcsCompressBody at ev
  simp only [letE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, List.map] at ev
  cases ev with
  | letValue evTup hmPat evRest =>
    cases evTup with | tuple hta =>
    cases hta with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2
    obtain ⟨hv0, hh0⟩ := evalExpr_var_eq hfindA ev0
    rw [hh0] at ev1
    obtain ⟨hv1, hh1⟩ := evalExpr_var_eq hfindB ev1
    rw [hv0, hv1, hh1] at hmPat
    rw [hh1] at evRest
    simp only [World.matchPattern, matchPatternWith, matchListWith_attach, List.length_cons,
      List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      matchListWith, bind, Except.bind, pure, Except.pure] at hmPat
    cases hmA : matchPatternWith world.constant world.constDepth [] h
        (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) (qualifyPat (digestBytesStructPat sA "_b3_a"))) vA with
    | error _ => rw [hmA] at hmPat; cases hmPat
    | ok oA =>
      rw [hmA] at hmPat; cases oA with | none => cases hmPat | some bsA =>
      obtain ⟨valsA, hlA, rfl, hvA⟩ :=
        matchPattern_digestBytesStructPat_inv (world := world) (h := h) hmA
      cases hmB : matchPatternWith world.constant world.constDepth [] h
          (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) (qualifyPat (digestBytesStructPat sB "_b3_b"))) vB with
      | error _ => rw [hmB] at hmPat; cases hmPat
      | ok oB =>
        rw [hmB] at hmPat; cases oB with | none => cases hmPat | some bsB =>
        obtain ⟨valsB, hlB, rfl, hvB⟩ :=
          matchPattern_digestBytesStructPat_inv (world := world) (h := h) hmB
        simp only [List.append_nil, Except.ok.injEq, Option.some.injEq] at hmPat
        subst hmPat
        set env1 : Environment F Nat :=
          (((List.range 32).map fun i => "_b3_a" ++ String.ofList (Lower.natDigits i)).zip valsA ++
           ((List.range 32).map fun i => "_b3_b" ++ String.ofList (Lower.natDigits i)).zip valsB) ++
          [(a, vA), (b, vB)]
        -- 1. Invert `_b3_cv = Blake3::address_from_fields(cvArr)`.
        obtain ⟨vCv, hm1, evCvCall, evAfterCv⟩ := evalExpr_let_bind_inv evRest
        have hAF : qualifyName "Blake3::address_from_fields" = "Blake3::address_from_fields" := rfl
        simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hAF] at evCvCall
        obtain ⟨vCvRaw, hm1', evCvArr, hcalCv⟩ := evalExpr_call1_inv evCvCall
        have hCvArrEq : vCvRaw = .tuple (v6MerkleCompressCvBytes.map fun (n : Nat) => .field (n : F)) ∧
            hm1' = h := by
          have hMapL :
              List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))
                (List.map qualifyExpr (v6MerkleCompressCvBytes.map litE)) =
              v6MerkleCompressCvBytes.map (fun (n : Nat) => Aiur.Generic.Expr.literal (n : F)) := by
            simp [litE, qualifyExpr, Aiur.Generic.Expr.map, List.map_map, Function.comp_def]
          cases evCvArr with
          | array hargs =>
            have hEachL : ∀ n ∈ v6MerkleCompressCvBytes, ∀ h1 rv h2,
                EvalExpr world [] env1 (.literal (n : F)) h1 rv h2 →
                rv = .field (n : F) ∧ h2 = h1 := fun _ _ _ _ _ el => evalExpr_literal_inv el
            rw [hMapL] at hargs
            obtain ⟨rfl, rfl⟩ := evalArgs_map_inv v6MerkleCompressCvBytes _ _ hEachL hargs
            exact ⟨rfl, rfl⟩
        obtain ⟨hvCvRaw, hh1'⟩ := hCvArrEq
        rw [hvCvRaw, hh1'] at hcalCv
        obtain ⟨dCv, hvCv, hCvProj, hh1⟩ := Blake3Spec.CW.eval_address_from_fields lib hcalCv
        rw [hvCv, hh1] at evAfterCv
        let dCv0 : Blake3.Pure.Digest :=
          Vector.ofFn fun i : Fin 32 => UInt8.ofNat (v6MerkleCompressCvBytes.getD i.val 0)
        have hdCvEq : dCv = dCv0 := by
          ext i hi
          have hpi := hCvProj i hi
          have hlenCv : i < (v6MerkleCompressCvBytes.map fun (n : Nat) => (Value.field (n : F) : SourceValue F)).length := by
            simpa [v6MerkleCompressCvBytes] using hi
          rw [Blake3Spec.proj_getElem _ _ hlenCv] at hpi
          have hfEq : ((v6MerkleCompressCvBytes.getD i 0 : Nat) : F) = (dCv[i].toNat : F) := by
            have hget : (v6MerkleCompressCvBytes.map fun (n : Nat) => (Value.field (n : F) : SourceValue F))[i] =
                .field ((v6MerkleCompressCvBytes.getD i 0 : Nat) : F) := by
              simp [List.getD_eq_getElem?_getD, show i < v6MerkleCompressCvBytes.length by
                simpa [v6MerkleCompressCvBytes] using hi]
            rw [hget] at hpi
            exact Value.field.inj (Except.ok.inj hpi)
          have hltCv : v6MerkleCompressCvBytes.getD i 0 < 256 := by
            have : ∀ k < 32, v6MerkleCompressCvBytes.getD k 0 < 256 := by decide
            exact this i hi
          have hNatEq : v6MerkleCompressCvBytes.getD i 0 = dCv[i].toNat :=
            Blake3Spec.u32Compat_byte_inj hc hltCv (Blake3Spec.byte_lt dCv[i]) hfEq
          simp only [dCv0, Vector.getElem_ofFn, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hltCv]
          exact hNatEq.symm
        subst hdCvEq
        -- 2. Invert `_b3_ab = Blake3::address_from_fields(aArr)`.
        obtain ⟨vAb, hm2, evAbCall, evAfterAb⟩ := evalExpr_let_bind_inv evAfterCv
        simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hAF] at evAbCall
        obtain ⟨vAbRaw, hm2', evAbArr, hcalAb⟩ := evalExpr_call1_inv evAbCall
        have hndA : ((List.range 32).map fun i => "_b3_a" ++ String.ofList (Lower.natDigits i)).Nodup :=
          prefixed_natDigits_nodup "_b3_a" 32
        have hndB : ((List.range 32).map fun i => "_b3_b" ++ String.ofList (Lower.natDigits i)).Nodup :=
          prefixed_natDigits_nodup "_b3_b" 32
        have haNeCv : ∀ i < 32, ("_b3_cv" == "_b3_a" ++ String.ofList (Lower.natDigits i)) = false := by
          intro i _; exact string_ne_of_get_prefix (by simp [String.toList_append])
        have hAbArrEq : vAbRaw = .tuple valsA ∧ hm2' = h := by
          cases evAbArr with
          | array hargs =>
            have hMapA :
                List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))
                  (List.map qualifyExpr ((List.range 32).map fun i => .var ("_b3_a" ++ String.ofList (Lower.natDigits i)))) =
                (List.range 32).map (fun i => .var ("_b3_a" ++ String.ofList (Lower.natDigits i))) := by
              simp [qualifyExpr, Aiur.Generic.Expr.map, List.map_map, Function.comp_def]
            rw [hMapA] at hargs
            have hEachA : ∀ i ∈ List.range 32, ∀ h1 rv h2,
                EvalExpr world [] (("_b3_cv", Blake3Spec.digestV dCv0) :: env1)
                  (.var ("_b3_a" ++ String.ofList (Lower.natDigits i))) h1 rv h2 →
                rv = valsA.getD i (.tuple []) ∧ h2 = h1 := by
              intro i hi h1 rv h2 ei
              have hi32 : i < 32 := List.mem_range.mp hi
              have hlookI : (("_b3_cv", Blake3Spec.digestV dCv0) :: env1).find?
                  (·.1 == "_b3_a" ++ String.ofList (Lower.natDigits i)) =
                  some ("_b3_a" ++ String.ofList (Lower.natDigits i), valsA[i]'(hlA ▸ hi32)) := by
                simp only [List.find?_cons, haNeCv i hi32, env1, List.find?_append]
                have hfA := find?_zip_nodup (vs := valsA) hndA (by simp [hlA]) (i := i) (by simp [hi32])
                simp only [List.getElem_map, List.getElem_range] at hfA
                rw [hfA]; rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlookI ei
              exact ⟨by simp [List.getD_eq_getElem?_getD, hlA, hi32], rfl⟩
            obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 32) _ _ hEachA hargs
            refine ⟨congrArg Value.tuple ?_, rfl⟩
            apply List.ext_getElem
            · simp [hlA]
            · intro i h1 _
              have hi32 : i < 32 := by simp at h1; exact h1
              simp [List.getD_eq_getElem?_getD, hlA, hi32]
        obtain ⟨hvAbRaw, hh2'⟩ := hAbArrEq
        rw [hvAbRaw, hh2'] at hcalAb
        obtain ⟨dA, hvAb, hAProj, hh2⟩ := Blake3Spec.CW.eval_address_from_fields lib hcalAb
        rw [hvAb, hh2] at evAfterAb
        -- 3. Invert `_b3_bb = Blake3::address_from_fields(bArr)`.
        obtain ⟨vBb, hm3, evBbCall, evAfterBb⟩ := evalExpr_let_bind_inv evAfterAb
        simp only [callE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hAF] at evBbCall
        obtain ⟨vBbRaw, hm3', evBbArr, hcalBb⟩ := evalExpr_call1_inv evBbCall
        have hbNeCv : ∀ i < 32, ("_b3_cv" == "_b3_b" ++ String.ofList (Lower.natDigits i)) = false := by
          intro i _; exact string_ne_of_get_prefix (by simp [String.toList_append])
        have hbNeAb : ∀ i < 32, ("_b3_ab" == "_b3_b" ++ String.ofList (Lower.natDigits i)) = false := by
          intro i _; exact string_ne_of_get_prefix (by simp [String.toList_append])
        have hbNeA : ∀ j < 32, ∀ i < 32,
            ("_b3_a" ++ String.ofList (Lower.natDigits j) ==
             "_b3_b" ++ String.ofList (Lower.natDigits i)) = false := by
          intro j _ i _; exact string_ne_of_get_prefix (by simp [String.toList_append])
        have hBbArrEq : vBbRaw = .tuple valsB ∧ hm3' = h := by
          cases evBbArr with
          | array hargs =>
            have hMapB :
                List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))
                  (List.map qualifyExpr ((List.range 32).map fun i => .var ("_b3_b" ++ String.ofList (Lower.natDigits i)))) =
                (List.range 32).map (fun i => .var ("_b3_b" ++ String.ofList (Lower.natDigits i))) := by
              simp [qualifyExpr, Aiur.Generic.Expr.map, List.map_map, Function.comp_def]
            rw [hMapB] at hargs
            have hEachB : ∀ i ∈ List.range 32, ∀ h1 rv h2,
                EvalExpr world [] (("_b3_ab", Blake3Spec.digestV dA) :: ("_b3_cv", Blake3Spec.digestV dCv0) :: env1)
                  (.var ("_b3_b" ++ String.ofList (Lower.natDigits i))) h1 rv h2 →
                rv = valsB.getD i (.tuple []) ∧ h2 = h1 := by
              intro i hi h1 rv h2 ei
              have hi32 : i < 32 := List.mem_range.mp hi
              have hNoneA : (((List.range 32).map fun j => "_b3_a" ++ String.ofList (Lower.natDigits j)).zip valsA).find?
                  (·.1 == "_b3_b" ++ String.ofList (Lower.natDigits i)) = none := by
                rw [List.find?_eq_none]
                intro p hp
                have hmem := List.of_mem_zip hp
                obtain ⟨j, hj, hjEq⟩ := List.mem_map.mp hmem.1
                rw [← hjEq]
                simp [hbNeA j (List.mem_range.mp hj) i hi32]
              have hlookI : (("_b3_ab", Blake3Spec.digestV dA) :: ("_b3_cv", Blake3Spec.digestV dCv0) :: env1).find?
                  (·.1 == "_b3_b" ++ String.ofList (Lower.natDigits i)) =
                  some ("_b3_b" ++ String.ofList (Lower.natDigits i), valsB[i]'(hlB ▸ hi32)) := by
                simp only [List.find?_cons, hbNeAb i hi32, hbNeCv i hi32, env1, List.find?_append,
                  hNoneA, Option.none_or]
                have hfB := find?_zip_nodup (vs := valsB) hndB (by simp [hlB]) (i := i) (by simp [hi32])
                simp only [List.getElem_map, List.getElem_range] at hfB
                rw [hfB]; rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlookI ei
              exact ⟨by simp [List.getD_eq_getElem?_getD, hlB, hi32], rfl⟩
            obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 32) _ _ hEachB hargs
            refine ⟨congrArg Value.tuple ?_, rfl⟩
            apply List.ext_getElem
            · simp [hlB]
            · intro i h1 _
              have hi32 : i < 32 := by simp at h1; exact h1
              simp [List.getD_eq_getElem?_getD, hlB, hi32]
        obtain ⟨hvBbRaw, hh3'⟩ := hBbArrEq
        rw [hvBbRaw, hh3'] at hcalBb
        obtain ⟨dB, hvBb, hBProj, hh3⟩ := Blake3Spec.CW.eval_address_from_fields lib hcalBb
        rw [hvBb, hh3] at evAfterBb
        -- 4. Invert `_b3_z = UInt8::from_field(0)`.
        obtain ⟨vZ, hm4, evZCall, evAfterZ⟩ := evalExpr_let_bind_inv evAfterBb
        have hFF : qualifyName "UInt8::from_field" = "UInt8::from_field" := rfl
        simp only [callE, litE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hFF] at evZCall
        obtain ⟨vZArg, hm4', evZLit, hcalZ⟩ := evalExpr_call1_inv evZCall
        obtain ⟨hvZArg, hh4'⟩ := evalExpr_literal_inv evZLit
        rw [hvZArg, hh4'] at hcalZ
        obtain ⟨hvZ, hh4⟩ := Blake3Spec.CW.eval_u8_from_field_lit lib (x := 0) hcalZ
        rw [hvZ, hh4] at evAfterZ
        simp only [Nat.cast_zero] at evAfterZ
        -- 5. Invert `_b3_fs = Blake3::address_to_fields(Blake3::digest_bytes(Blake3::compress_init(...)))`.
        obtain ⟨vFs, hm5, evFsCall, evWrap⟩ := evalExpr_let_bind_inv evAfterZ
        have hAT : qualifyName "Blake3::address_to_fields" = "Blake3::address_to_fields" := rfl
        have hDB : qualifyName "Blake3::digest_bytes" = "Blake3::digest_bytes" := rfl
        have hCI : qualifyName "Blake3::compress_init" = "Blake3::compress_init" := rfl
        simp only [callE, litE, qualifyExpr, Aiur.Generic.Expr.map, List.map, hAT, hDB, hCI] at evFsCall
        obtain ⟨vDig, hm5a, evDigCall, hcalAT⟩ := evalExpr_call1_inv evFsCall
        obtain ⟨vOutCv, hm5b, evCompCall, hcalDB⟩ := evalExpr_call1_inv evDigCall
        obtain ⟨compArgs, hm5c, evCompArgs, hcalCI⟩ := evalExpr_call_inv evCompCall
        cases evCompArgs with | cons eCvW t1 =>
        cases t1 with | cons eMW t2 =>
        cases t2 with | cons eCtr t3 =>
        cases t3 with | cons eLen t4 =>
        cases t4 with | cons eFl t5 =>
        cases t5
        set envZ : Environment F Nat :=
          ("_b3_z", .field (0 : F)) :: ("_b3_bb", Blake3Spec.digestV dB) ::
          ("_b3_ab", Blake3Spec.digestV dA) :: ("_b3_cv", Blake3Spec.digestV dCv0) :: env1
        have hlookCv : envZ.find? (·.1 == "_b3_cv") = some ("_b3_cv", Blake3Spec.digestV dCv0) := by
          simp [envZ]
        have hlookAb : envZ.find? (·.1 == "_b3_ab") = some ("_b3_ab", Blake3Spec.digestV dA) := by
          simp [envZ]
        have hlookBb : envZ.find? (·.1 == "_b3_bb") = some ("_b3_bb", Blake3Spec.digestV dB) := by
          simp [envZ]
        have hlookZ : envZ.find? (·.1 == "_b3_z") = some ("_b3_z", .field (0 : F)) := by
          simp [envZ]
        -- 5a. `cvWords` evaluates to `vecV ProtocolDomain.v6MerkleCompress.pinnedCV`.
        have hCompQ : (Aiur.Generic.Expr.map (Nat.cast : Nat → F) ∘ qualifyExpr) = qualifyExprF F := rfl
        cases eCvW with | array hargsCv =>
        rw [List.map_map, hCompQ] at hargsCv
        obtain ⟨hvCvW, hhCvW⟩ := evalArgs_u32WordsFromAddrVar_inv lib hlookCv hargsCv
        rw [hhCvW] at eMW
        rw [hvCvW] at hcalCI
        have hCvWEq : (Value.tuple (List.ofFn (fun k : Fin 8 => wv (cvOfDigest dCv0)[k])) : SourceValue F) =
            vecV Blake3KeyedSpec.ProtocolDomain.v6MerkleCompress.pinnedCV := by
          rw [show cvOfDigest dCv0 = Blake3KeyedSpec.ProtocolDomain.v6MerkleCompress.pinnedCV from
            v6MerkleCompressCvDigest_eq]; rfl
        rw [hCvWEq] at hcalCI
        -- 5b. `mWords` evaluates to `vecV (cvOfDigest dA ++ cvOfDigest dB)`.
        cases eMW with | array hargsM =>
        rw [List.map_map, hCompQ, List.map_append] at hargsM
        obtain ⟨vs1, vs2, hmid, hvsM, eva1, eva2⟩ := evalArgs_append_inv hargsM
        obtain ⟨hvs1, hhmid1⟩ := evalArgs_u32WordsFromAddrVar_inv lib hlookAb eva1
        rw [hhmid1] at eva2
        obtain ⟨hvs2, hhMW⟩ := evalArgs_u32WordsFromAddrVar_inv lib hlookBb eva2
        rw [hhMW] at eCtr
        rw [hvsM, hvs1, hvs2] at hcalCI
        rw [vecV_append_8] at hcalCI
        -- 5c. `ctrArr` evaluates to `u64v 0`.
        cases eCtr with | array hargsCtr =>
        have hEachZ : ∀ _ ∈ List.replicate 8 (), ∀ h1 rv h2,
            EvalExpr world [] envZ (.var "_b3_z") h1 rv h2 →
            rv = Blake3Spec.bv 0 ∧ h2 = h1 := fun _ _ _ _ _ ez => by
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlookZ ez
          exact ⟨by simp [Blake3Spec.bv], rfl⟩
        rw [show List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))
              (List.map qualifyExpr (List.replicate 8 (.var "_b3_z"))) =
            (List.replicate 8 ()).map (fun _ => .var "_b3_z") by
            simp [qualifyExpr, Aiur.Generic.Expr.map]] at hargsCtr
        obtain ⟨hvCtr, hhCtr⟩ := evalArgs_map_inv (List.replicate 8 ()) _ _ hEachZ hargsCtr
        rw [hhCtr] at eLen
        rw [hvCtr] at hcalCI
        have hCtrEq : (Value.tuple ((List.replicate 8 ()).map fun _ => Blake3Spec.bv 0) : SourceValue F) =
            Blake3Spec.u64v 0 := by
          simp [u64v_zero_eq]
        rw [hCtrEq] at hcalCI
        obtain ⟨hvLen, hhLen⟩ := evalExpr_literal_inv eLen
        rw [hhLen] at eFl
        rw [hvLen] at hcalCI
        obtain ⟨hvFl, hhFl⟩ := evalExpr_literal_inv eFl
        rw [hvFl, hhFl] at hcalCI
        -- 5d. Apply `eval_compress_init_domain_pair hc lib .v6MerkleCompress`, `Blake3Spec.CW.eval_digest_bytes lib`, `Blake3Spec.CW.eval_address_to_fields_digestV lib`.
        have h64 : ((64 : Nat) : F) = (64 : F) := by simp
        have h75 : ((75 : Nat) : F) =
            ((Blake3KeyedSpec.ProtocolDomain.v6MerkleCompress.domainFlags ||| 11).toNat : F) := rfl
        rw [h64, h75] at hcalCI
        obtain ⟨hvOutCv, hh5b⟩ := eval_compress_init_domain_pair hc lib .v6MerkleCompress (cvOfDigest dA) (cvOfDigest dB) hcalCI
        rw [hvOutCv, hh5b] at hcalDB
        obtain ⟨hvDig, hh5a⟩ := Blake3Spec.CW.eval_digest_bytes lib hcalDB
        rw [hvDig, hh5a] at hcalAT
        obtain ⟨hvFs, hh5⟩ := Blake3Spec.CW.eval_address_to_fields_digestV lib hcalAT
        rw [hvFs, hh5] at evWrap
        -- 6. Invert `wrapDigestBytesResult`.
        have hOutEq : Blake3.Pure.cvBytes
            (Blake3KeyedSpec.ProtocolDomain.v6MerkleCompress.digestCVPure
              ((Blake3.Pure.cvBytes (cvOfDigest dA)).toList ++
               (Blake3.Pure.cvBytes (cvOfDigest dB)).toList)) =
            Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress"
              (dA.toList ++ dB.toList) := by
          rw [cvBytes_cvOfDigest, cvBytes_cvOfDigest]; rfl
        rw [hOutEq] at evWrap
        have hWrapRes := evalExpr_wrapDigestBytesResult_inv (s := sOut) (fsVar := "_b3_fs")
          (d := Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress" (dA.toList ++ dB.toList))
          (by simp) evWrap
        refine ⟨dA, dB, ?_, ?_, hWrapRes.1, hWrapRes.2⟩
        · rw [hvA]
          unfold DigestBytesStructVal
          congr 1; apply List.ext_getElem (by simp)
          intro w hw _; have hw4 : w < 4 := by simpa using hw
          simp only [List.getElem_map, List.getElem_range]
          congr 1; apply List.ext_getElem (by simp)
          intro j hj _; have hj8 : j < 8 := by simpa using hj
          have hlt : 8 * w + j < 32 := by omega
          have hpi := hAProj (8 * w + j) hlt
          rw [Blake3Spec.proj_getElem _ _ (hlA ▸ hlt)] at hpi
          have hvalEq : valsA.getD (8 * w + j) (.tuple []) = .field ((dA[8 * w + j].toNat : Nat) : F) := by
            have := Except.ok.inj hpi
            simpa [List.getD_eq_getElem?_getD, hlA, hlt, Blake3Spec.bv] using this
          simp only [List.getElem_map, List.getElem_range, hlt, ↓reduceDIte, hvalEq]
        · rw [hvB]
          unfold DigestBytesStructVal
          congr 1; apply List.ext_getElem (by simp)
          intro w hw _; have hw4 : w < 4 := by simpa using hw
          simp only [List.getElem_map, List.getElem_range]
          congr 1; apply List.ext_getElem (by simp)
          intro j hj _; have hj8 : j < 8 := by simpa using hj
          have hlt : 8 * w + j < 32 := by omega
          have hpi := hBProj (8 * w + j) hlt
          rw [Blake3Spec.proj_getElem _ _ (hlB ▸ hlt)] at hpi
          have hvalEq : valsB.getD (8 * w + j) (.tuple []) = .field ((dB[8 * w + j].toNat : Nat) : F) := by
            have := Except.ok.inj hpi
            simpa [List.getD_eq_getElem?_getD, hlB, hlt, Blake3Spec.bv] using this
          simp only [List.getElem_map, List.getElem_range, hlt, ↓reduceDIte, hvalEq]


end Bodies

end IxCC.AiurBackend.CompressionIntrinsicsStarkWireProof.CW
