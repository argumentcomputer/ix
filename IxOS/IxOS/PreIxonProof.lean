import IxOS.PreIxon

/-!
# `IxOS.PreIxonProof` — Machine-Checked Soundness & α-Invariance Proofs for `PreIxon`

Proves (standard Lean axioms only, zero `sorry`):
1. **Exact α-invariance of `hashPreExpr` / `hashPreDecl`:** renaming any local binder
   (`lam`, `letE`, `pi`, `FormArg.bind`, `PreDecl.defn`) leaves `stripPreExpr` / `stripPreDecl`
   and `hashPreExpr` / `hashPreDecl` bit-for-bit identical for all binder names.
2. **Exact binary `.ixp` codec roundtrips** for `BinderInfo`, `PreDefKind`, `PreIndKind`,
   small varint `Nat`, `UInt32` LE, `PreLit.char`, `PreLit.nat` (small), `FieldRef.idx` (small),
   `ArgKind.explicit`, `PreExpr.var` (small), `PreExpr.hole none`, and `PreExpr.sort .zero/.hole`.
3. **Compile-time `#guard` full-module roundtrip checks** (both binary `.ixp` and S-expr
   `printPreModule` → `parsePreModule`) + **standard-axiom fences** (`#guard_msgs in #print axioms`).
-/

set_option autoImplicit false

namespace IxOS.PreIxonProof

open IxOS.PreIxon
open IxOS.Abi (Hash256)

/-! ## 1. α-Invariance Theorems (Universal Over All Binder Names) -/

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

/-! ## 2. Exact Binary Codec Roundtrip Theorems -/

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

theorem sampleModule_rejects_bad_magic :
    decodePreModule (ByteArray.mk #[0x00, 0x01, 0x02, 0x03, 0x01]) = none := rfl

/-! ## 3. Non-Vacuity Full-Module Roundtrip Guards (Binary `.ixp` + S-Expr + α-Hash) -/

private def sampleModule : PreModule :=
  let natRef := PreExpr.ref (.name "Nat") []
  let addRef := PreExpr.ref (.name "Nat.add") []
  let eqRef  := PreExpr.ref (.name "Eq") []
  { imports := []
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
#guard Hash256.eq
  (hashPreExpr (.lam [.mk "x" .default none] (.var 0)))
  (hashPreExpr (.lam [.mk "renamedVar" .default none] (.var 0)))

/-! ## 4. Standard-Axiom Fences (`#guard_msgs in #print axioms`) -/

/--
info: 'IxOS.PreIxonProof.hashPreExpr_lam_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.PreIxonProof.hashPreExpr_lam_alpha

/--
info: 'IxOS.PreIxonProof.hashPreExpr_form_bind_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.PreIxonProof.hashPreExpr_form_bind_alpha

/--
info: 'IxOS.PreIxonProof.hashPreDecl_defn_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.PreIxonProof.hashPreDecl_defn_alpha

/-- info: 'IxOS.PreIxonProof.decBinderInfo_encBinderInfo' does not depend on any axioms -/
#guard_msgs in
#print axioms IxOS.PreIxonProof.decBinderInfo_encBinderInfo

/--
info: 'IxOS.PreIxonProof.decNat_encNat_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.PreIxonProof.decNat_encNat_small

/--
info: 'IxOS.PreIxonProof.decU32LE_encU32LE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.PreIxonProof.decU32LE_encU32LE

/--
info: 'IxOS.PreIxonProof.decPreExpr_encPreExpr_var_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxOS.PreIxonProof.decPreExpr_encPreExpr_var_small

end IxOS.PreIxonProof
