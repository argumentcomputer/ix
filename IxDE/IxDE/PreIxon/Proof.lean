import IxDE.PreIxon.Core

/-!
# `IxDE.PreIxon.Proof` — Machine-Checked Soundness & α-Invariance Proofs under `64 B` `B2M16`

Proves (standard Lean axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`):
1. **Exact α-invariance under `64 B` `B2M16` (`Address.b2m16Pure`):**
   `hashPreExpr_lam_alpha`, `hashPreExpr_pi_alpha`, `hashPreExpr_let_alpha`,
   `hashPreExpr_form_bind_alpha`, `hashPreDecl_defn_alpha`, `hashPreDecl_lam_alpha`,
   `hashPreDecl_form_bind_alpha`.
2. **Exact `64 B` digest width theorems:**
   `hashPreExpr_size`, `hashPreDecl_size`, `hashPreModule_size`.
3. **Exact binary `E9 1D` codec roundtrip theorems:**
   `decBinderInfo_encBinderInfo`, `decPreDefKind_encPreDefKind`, `decPreIndKind_encPreIndKind`,
   `decNat_encNat_small`, `decU32LE_encU32LE`, `decU64LE_encU64LE`, `decAddr64_encAddr64`,
   `decPreRef_encPreRef_hash`, `decPreLit_encPreLit_char`, `decPreLit_encPreLit_nat_small`,
   `decPreExpr_encPreExpr_var_small`, `decPreExpr_encPreExpr_hole_none`,
   `stripPreIxonHeader_preIxonHeader`, and fail-closed rejection of legacy `"IXPR"` and `0xFF.*`.
4. **Reference rename & dependency extraction lemmas.**
5. **Non-vacuity `#guard` witnesses + standard-axiom `#guard_msgs in #print axioms` fences.**
-/

set_option autoImplicit false

namespace IxDE.PreIxon

/-! ## 1. α-Invariance Theorems (Universal Over All Binder Names, `64 B` `B2M16`) -/

theorem stripPreBinder_name_indep (n1 n2 : String) (bi : BinderInfo) (ty? : Option PreExpr) :
    stripPreBinder (.mk n1 bi ty?) = stripPreBinder (.mk n2 bi ty?) := rfl

theorem hashPreExpr_lam_alpha (n1 n2 : String) (bi : BinderInfo)
    (ty? : Option PreExpr) (body : PreExpr) :
    hashPreExpr (.lam [.mk n1 bi ty?] body) =
    hashPreExpr (.lam [.mk n2 bi ty?] body) := by
  unfold hashPreExpr
  simp [stripPreExpr, stripBinders, stripPreBinder]

theorem hashPreExpr_pi_alpha (n1 n2 : String) (bi : BinderInfo)
    (ty? : Option PreExpr) (ret : PreExpr) :
    hashPreExpr (.pi [.mk n1 bi ty?] ret) =
    hashPreExpr (.pi [.mk n2 bi ty?] ret) := by
  unfold hashPreExpr
  simp [stripPreExpr, stripBinders, stripPreBinder]

theorem hashPreExpr_let_alpha (n1 n2 : String) (bi : BinderInfo)
    (ty? : Option PreExpr) (val body : PreExpr) :
    hashPreExpr (.letE (.mk n1 bi ty?) val body) =
    hashPreExpr (.letE (.mk n2 bi ty?) val body) := by
  unfold hashPreExpr
  simp [stripPreExpr, stripPreBinder]

theorem hashPreExpr_form_bind_alpha (head : PreRef) (n1 n2 : String) (bi : BinderInfo)
    (ty? : Option PreExpr) (body : FormArg) :
    hashPreExpr (.form head [.bind [.mk n1 bi ty?] body]) =
    hashPreExpr (.form head [.bind [.mk n2 bi ty?] body]) := by
  unfold hashPreExpr
  simp [stripPreExpr, stripFormArgs, stripFormArg, stripBinders, stripPreBinder]

theorem hashPreDecl_defn_alpha (k : PreDefKind) (nm : String) (us : List String)
    (n1 n2 : String) (bi : BinderInfo) (ty? : Option PreExpr)
    (rt? : Option PreExpr) (body : PreExpr) (attrs : List String) :
    hashPreDecl (.defn k nm us [.mk n1 bi ty?] rt? body attrs) =
    hashPreDecl (.defn k nm us [.mk n2 bi ty?] rt? body attrs) := by
  unfold hashPreDecl
  simp [stripPreDecl, stripBinders, stripPreBinder]

theorem hashPreDecl_lam_alpha (k : PreDefKind) (nm : String) (us : List String)
    (bs : List PreBinder) (rt? : Option PreExpr)
    (n1 n2 : String) (bi : BinderInfo) (ty? : Option PreExpr)
    (body : PreExpr) (attrs : List String) :
    hashPreDecl (.defn k nm us bs rt? (.lam [.mk n1 bi ty?] body) attrs) =
    hashPreDecl (.defn k nm us bs rt? (.lam [.mk n2 bi ty?] body) attrs) := by
  unfold hashPreDecl
  simp [stripPreDecl, stripPreExpr, stripBinders, stripPreBinder]

theorem hashPreDecl_form_bind_alpha (k : PreDefKind) (nm : String) (us : List String)
    (bs : List PreBinder) (rt? : Option PreExpr) (head : PreRef)
    (n1 n2 : String) (bi : BinderInfo) (ty? : Option PreExpr)
    (fbody : FormArg) (attrs : List String) :
    hashPreDecl (.defn k nm us bs rt? (.form head [.bind [.mk n1 bi ty?] fbody]) attrs) =
    hashPreDecl (.defn k nm us bs rt? (.form head [.bind [.mk n2 bi ty?] fbody]) attrs) := by
  unfold hashPreDecl
  simp [stripPreDecl, stripPreExpr, stripFormArgs, stripFormArg, stripBinders, stripPreBinder]

/-! ## 2. Exact `64 B` `B2M16` Digest Width Theorems -/

theorem hashPreExpr_size (e : PreExpr) : (hashPreExpr e).hash.size = 64 :=
  Address.b2m16Pure_size _

theorem hashPreDecl_size (d : PreDecl) : (hashPreDecl d).hash.size = 64 :=
  Address.b2m16Pure_size _

theorem hashPreModule_size (m : PreModule) : (hashPreModule m).hash.size = 64 :=
  Address.b2m16Pure_size _

/-! ## 3. Exact Binary `E9 1D` Codec Roundtrip Theorems -/

theorem stripPreIxonHeader_preIxonHeader (sk : UInt8) (rest : List UInt8) :
    stripPreIxonHeader sk (preIxonHeader sk Ix.IxVersion.current ++ rest) = some rest := by
  simp [stripPreIxonHeader, preIxonHeader, Ix.IxVersion.current, Ix.IxVersion.validateProduction,
    Ix.IxVersion.MAJOR_CURRENT, Ix.IxVersion.MINOR_CURRENT, Ix.IxVersion.MAJOR_DEV]

theorem decodePreModule_rejects_legacy_ixpr :
    decodePreModule (ByteArray.mk #[0x49, 0x58, 0x50, 0x52, 0x01]) = none := rfl

theorem decodePreModule_rejects_dev_version (min : UInt8) (rest : List UInt8) :
    decodePreModuleBytes (0xE9 :: 0x1D :: 0xFF :: min :: 0x00 :: rest) = none := by
  simp [decodePreModuleBytes, stripPreIxonHeader, PREIXON_TAG_B0, PREIXON_TAG_B1,
    PREIXON_SUBKIND_MODULE, Ix.IxVersion.dev_always_rejected]

theorem decBinderInfo_encBinderInfo (bi : BinderInfo) :
    decBinderInfo (encBinderInfo bi) = some bi := by
  cases bi <;> rfl

theorem decPreDefKind_encPreDefKind (k : PreDefKind) :
    decPreDefKind (encPreDefKind k) = some k := by
  cases k <;> rfl

theorem decPreIndKind_encPreIndKind (k : PreIndKind) :
    decPreIndKind (encPreIndKind k) = some k := by
  cases k <;> rfl

theorem decNat_encNat_small (n : Nat) (hn : n < 128) (rest : List UInt8) :
    decNat (encNat n ++ rest) = some (n, rest) := by
  unfold decNat decNatAux encNat encNatAux
  simp only [hn, ↓reduceIte, List.cons_append, List.nil_append]
  have h1 : (UInt8.ofNat n).toNat = n := by
    simp [Nat.mod_eq_of_lt (by omega : n < 256)]
  simp [h1, hn]

theorem decNat_rejects_overlong_zero :
    decNat [0x80, 0x00] = none := by
  decide

theorem decNat_rejects_overlong_nonzero :
    decNat [0x85, 0x00] = none := by
  decide

theorem encNatChecked_rejects_overflow :
    (encNatChecked (MAX_CANONICAL_LEB128 + 1)).isOk = false := by
  decide

private theorem bit255_lt8 : ∀ k : Nat, k < 8 → (255#32).getLsbD k = true := by
  intro k hk
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | k + 8 => omega

theorem decU32LE_encU32LE (w : UInt32) (rest : List UInt8) :
    decU32LE (encU32LE w ++ rest) = some (w, rest) := by
  unfold decU32LE encU32LE
  simp only [List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_and, UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcases with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
  · simp [hi, h0, bit255_lt8 i h0, show i < 16 by omega, show i < 24 by omega]
  · have h8 : i - 8 < 8 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [hi, show ¬(i < 8) by omega, h8, bit255_lt8 (i - 8) h8, hadd,
      show i < 16 by omega, show i < 24 by omega]
  · have h8 : i - 16 < 8 := by omega
    have hadd : 16 + (i - 16) = i := by omega
    simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, h8,
      bit255_lt8 (i - 16) h8, hadd, show ¬(i < 16) by omega, show i < 24 by omega]
  · have h8 : i - 24 < 8 := by omega
    have hadd : 24 + (i - 24) = i := by omega
    simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      h8, bit255_lt8 (i - 24) h8, hadd, show ¬(i < 16) by omega, show ¬(i < 24) by omega]

private theorem bit255_64_lt8 : ∀ k : Nat, k < 8 → (255#64).getLsbD k = true := by
  intro k hk
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | k + 8 => omega

theorem decU64LE_encU64LE (w : UInt64) (rest : List UInt8) :
    decU64LE (encU64LE w ++ rest) = some (w, rest) := by
  unfold decU64LE encU64LE
  simp only [List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_and, UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  have hq : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := Nat.mod_lt i (by omega)
  match hdiv : i / 8 with
  | 0 =>
    have h0 : i < 8 := by omega
    simp [hi, h0, bit255_64_lt8 i h0,
      show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  | 1 =>
    have h8 : i - 8 < 8 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [hi, show ¬(i < 8) by omega, h8, bit255_64_lt8 (i - 8) h8, hadd,
      show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  | 2 =>
    have h8 : i - 16 < 8 := by omega
    have hadd : 16 + (i - 16) = i := by omega
    simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, h8,
      bit255_64_lt8 (i - 16) h8, hadd,
      show ¬(i < 16) by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  | 3 =>
    have h8 : i - 24 < 8 := by omega
    have hadd : 24 + (i - 24) = i := by omega
    simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      h8, bit255_64_lt8 (i - 24) h8, hadd,
      show ¬(i < 16) by omega, show ¬(i < 24) by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  | 4 =>
    have h8 : i - 32 < 8 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show ¬(i - 24 < 8) by omega, h8, bit255_64_lt8 (i - 32) h8, hadd,
      show ¬(i < 16) by omega, show ¬(i < 24) by omega, show ¬(i < 32) by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  | 5 =>
    have h8 : i - 40 < 8 := by omega
    have hadd : 40 + (i - 40) = i := by omega
    simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, h8,
      bit255_64_lt8 (i - 40) h8, hadd,
      show ¬(i < 16) by omega, show ¬(i < 24) by omega, show ¬(i < 32) by omega,
      show ¬(i < 40) by omega, show i < 48 by omega, show i < 56 by omega]
  | 6 =>
    have h8 : i - 48 < 8 := by omega
    have hadd : 48 + (i - 48) = i := by omega
    simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
      h8, bit255_64_lt8 (i - 48) h8, hadd,
      show ¬(i < 16) by omega, show ¬(i < 24) by omega, show ¬(i < 32) by omega,
      show ¬(i < 40) by omega, show ¬(i < 48) by omega, show i < 56 by omega]
  | 7 =>
    have h8 : i - 56 < 8 := by omega
    have hadd : 56 + (i - 56) = i := by omega
    simp [hi, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
      show ¬(i - 48 < 8) by omega, h8, bit255_64_lt8 (i - 56) h8, hadd,
      show ¬(i < 16) by omega, show ¬(i < 24) by omega, show ¬(i < 32) by omega,
      show ¬(i < 40) by omega, show ¬(i < 48) by omega, show ¬(i < 56) by omega]
  | _ + 8 => omega

theorem takeBytesAux_append (xs rest acc : List UInt8) :
    takeBytesAux xs.length (xs ++ rest) acc = some (acc.reverse ++ xs, rest) := by
  induction xs generalizing acc with
  | nil => simp [takeBytesAux]
  | cons b bs ih =>
    simp only [List.length_cons, List.cons_append, takeBytesAux]
    rw [ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

theorem decAddr64_encAddr64 (a : Address) (ha : a.hash.size = 64) (rest : List UInt8) :
    decAddr64 (encAddr64 a ++ rest) = some (a, rest) := by
  cases a with
  | mk h =>
    cases h with
    | mk arr =>
      have hlen : arr.toList.length = 64 := by
        simpa [ByteArray.size] using ha
      unfold decAddr64 encAddr64
      simp only [hlen, beq_self_eq_true, ↓reduceIte]
      have htake := takeBytesAux_append arr.toList rest []
      rw [hlen] at htake
      rw [htake]
      simp

theorem decPreRef_encPreRef_hash (a : Address) (ha : a.hash.size = 64) (rest : List UInt8) :
    decPreRef (encPreRef (.hash a) ++ rest) = some (.hash a, rest) := by
  simp [encPreRef, decPreRef, decAddr64_encAddr64 a ha]

theorem decPreLit_encPreLit_char (c : UInt32) (rest : List UInt8) :
    decPreLit (encPreLit (.char c) ++ rest) = some (.char c, rest) := by
  simp [encPreLit, decPreLit, decU32LE_encU32LE]

theorem decPreLit_encPreLit_nat_small (n : Nat) (hn : n < 128) (rest : List UInt8) :
    decPreLit (encPreLit (.nat n) ++ rest) = some (.nat n, rest) := by
  simp [encPreLit, decPreLit, decNat_encNat_small n hn]

theorem decPreExpr_encPreExpr_var_small (i : Nat) (hi : i < 128) (rest : List UInt8) :
    decPreExpr (encPreExpr (.var i) ++ rest) = some (.var i, rest) := by
  simp [decPreExpr, encPreExpr, decPreExprAux, decNat_encNat_small i hi]

theorem decPreExpr_encPreExpr_hole_none (rest : List UInt8) :
    decPreExpr (encPreExpr (.hole none) ++ rest) = some (.hole none, rest) := by
  simp [decPreExpr, encPreExpr, decPreExprAux]

/-! ## 4. Reference Renaming & Dependency Extraction Properties -/

theorem renamePreRef_self (oldName newName : String) :
    renamePreRef oldName newName (.name oldName) = .name newName := by
  simp [renamePreRef]

theorem renamePreRef_hash_unchanged (oldName newName : String) (h : Address) :
    renamePreRef oldName newName (.hash h) = .hash h := rfl

theorem renamePreDecl_updates_defn_name (k : PreDefKind) (oldName newName : String)
    (us : List String) (bs : List PreBinder) (rt? : Option PreExpr)
    (bd : PreExpr) (attrs : List String) :
    preDeclName (renamePreDecl oldName newName true (.defn k oldName us bs rt? bd attrs)) =
    newName := by
  simp [renamePreDecl, preDeclName]

theorem insertSortedUniqueStr_mem_self (s : String) (xs : List String) :
    s ∈ insertSortedUniqueStr s xs := by
  induction xs with
  | nil => simp [insertSortedUniqueStr]
  | cons x rest ih =>
    unfold insertSortedUniqueStr
    split
    · rename_i heq
      have h : s = x := beq_iff_eq.mp heq
      simp [h]
    · split
      · simp
      · exact List.mem_cons_of_mem x ih

/-! ## 5. Non-Vacuity Full-Module Roundtrip Guards (`E9 1D` Binary + S-Expr + `64 B` `B2M16`) -/

private def sampleHashRef : Address :=
  Address.b2m16Pure "ixde-preixon-sample-ref".toUTF8

private def sampleModule : PreModule :=
  let natRef := PreExpr.ref (.name "Nat") []
  let addRef := PreExpr.ref (.name "Nat.add") []
  let eqRef  := PreExpr.ref (.name "Eq") []
  { imports := [.hash sampleHashRef]
    decls := [
      .induct .inductive "Box" [] [] (some (.sort (.succ .zero)))
        [{ name := "mk", binders := [.mk "v" .default (some natRef)], retTy? := none }] [],
      .defn .defn "unboxAdd" [] [.mk "b" .default (some (.ref (.name "Box") []))] (some natRef)
        (.form (.name "Core.match") [
          .seq [.expr (.var 0)],
          .seq [.bind [.mk "n" .default none]
            (.seq [
              .expr (.app false (.ref (.name "Box.mk") []) [.mk .explicit (.var 0)]),
              .expr (.app false addRef [.mk .explicit (.var 0), .mk .explicit (.lit (.nat 1))])])]
        ]) [],
      .defn .theorem "ok" [] []
        (some (.app false eqRef [
          .mk .explicit (.app false addRef [.mk .explicit (.lit (.nat 2)), .mk .explicit (.lit (.nat 3))]),
          .mk .explicit (.lit (.nat 5))]))
        (.form (.name "Core.by") [.seq [.expr (.form (.name "Tactic.rfl") [])]]) []
    ] }

#guard (decodePreModule (encodePreModule sampleModule) == some sampleModule)
#guard match parsePreModule (printPreModule sampleModule) with
       | .ok m => m == sampleModule
       | .error _ => false
#guard (hashPreExpr (.lam [.mk "x" .default none] (.var 0)) ==
        hashPreExpr (.lam [.mk "renamedVar" .default none] (.var 0)))
#guard ((hashPreModule sampleModule).hash.size == 64)

/-! ## 6. Standard-Axiom Fences (`#guard_msgs in #print axioms`) -/

/--
info: 'IxDE.PreIxon.hashPreExpr_lam_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.PreIxon.hashPreExpr_lam_alpha

/--
info: 'IxDE.PreIxon.hashPreExpr_form_bind_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.PreIxon.hashPreExpr_form_bind_alpha

/--
info: 'IxDE.PreIxon.hashPreDecl_defn_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.PreIxon.hashPreDecl_defn_alpha

/--
info: 'IxDE.PreIxon.hashPreDecl_lam_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.PreIxon.hashPreDecl_lam_alpha

/--
info: 'IxDE.PreIxon.hashPreDecl_form_bind_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.PreIxon.hashPreDecl_form_bind_alpha

/--
info: 'IxDE.PreIxon.decAddr64_encAddr64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.PreIxon.decAddr64_encAddr64

/--
info: 'IxDE.PreIxon.decU64LE_encU64LE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.PreIxon.decU64LE_encU64LE

/--
info: 'IxDE.PreIxon.decPreExpr_encPreExpr_var_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxDE.PreIxon.decPreExpr_encPreExpr_var_small

end IxDE.PreIxon
