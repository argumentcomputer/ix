import IxCK.Kernel.Verify.Utf8Nat
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports

/-!
# Axiom, import, and executable `#guard` audit for pure-`Nat` UTF-8 decoding

Verifies:
1. `IxCK.Kernel.Checker.Utf8Nat` and `IxCK.Kernel.Verify.Utf8Nat` stay strictly inside
   the kernel import allowlist (no Mathlib, no `Lean` outside the ruled elaboration-time
   importer, no `Admission`/`Audit` imports).
2. Every safe declaration across both modules depends only on Lean's standard logical
   axioms `[propext, Classical.choice, Quot.sound]` (`#guard_module_axioms`).
3. Headline equivalence theorems are pinned with `#guard_msgs` `#print axioms` and
   `#guard_kernel_axioms`.
4. Executable `#guard` checks exercise empty, 1-byte ASCII (incl. `U+0000`, `U+007F`),
   2-byte (`U+0080`, `éñλ`, `U+07FF`), 3-byte (`U+0800`, `∀∈ℕ漢字`, `U+D7FF`, `U+E000`,
   `U+FFFF`), 4-byte (`U+10000`, `𝄞🚀𝔽`, `U+10FFFF`), and mixed multi-width UTF-8 strings.
-/

namespace Ix.Kernel.Utf8NatAudit

private def utf8NatImportAllowlist : Array Lean.Name :=
  #[`Init, `Std, `IxCK.Kernel, `IxCK.Address.Core, `IxCK.Ixon.Types]

private def utf8NatElabImports : Ix.Kernel.Audit.ElaborationImports :=
  { importers := #[`IxCK.Kernel.BasisGen], allowed := #[`Init, `Std, `Lean, `IxCK.Kernel] }

private def utf8NatImportDenylist : Array Lean.Name :=
  #[`IxCK.Kernel.Admission, `IxCK.Kernel.Audit]

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Checker.Utf8Nat, `IxCK.Kernel.Verify.Utf8Nat] utf8NatImportAllowlist utf8NatElabImports utf8NatImportDenylist

#guard_module_axioms
  IxCK.Kernel.Checker.Utf8Nat
  IxCK.Kernel.Verify.Utf8Nat

/-! ## Exact axiom fences for headline equivalence theorems -/

/-- info: 'Ix.Kernel.strLitToConstructorBytesFO_eq_natList' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Ix.Kernel.strLitToConstructorBytesFO_eq_natList

/-- info: 'Ix.Kernel.utf8DecodeStringNat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.utf8DecodeStringNat_eq

/-- info: 'Ix.Kernel.strLitToConstructorListNatFO_eq_strLitList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.strLitToConstructorListNatFO_eq_strLitList

/-- info: 'Ix.Kernel.strLitToConstructorNatFO_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.strLitToConstructorNatFO_eq

#guard_kernel_axioms Ix.Kernel.utf8DecodeStringNat_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.strLitToConstructorListNatFO_eq_strLitList [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.strLitToConstructorNatFO_eq [propext, Classical.choice, Quot.sound]

/-! ## Executable `#guard` tests across all four UTF-8 byte widths and boundaries -/

private def checkUtf8Parity (s : String) : Bool :=
  (Ix.Kernel.utf8DecodeStringNat s == s.toList.map Char.toNat) &&
  (Ix.Kernel.strLitToConstructorListNatFO (md := .anon) s ==
    Ix.Kernel.strLitList (md := .anon) s.toList) &&
  (Ix.Kernel.strLitToConstructorNatFO (md := .anon) s ==
    Ix.Kernel.strLitToConstructor (md := .anon) s)

-- Empty and 1-byte ASCII (including NUL U+0000 and DEL U+007F boundaries)
#guard checkUtf8Parity ""
#guard checkUtf8Parity "Hello, IxCK! 0123\n\t"
#guard checkUtf8Parity (String.ofList [Char.ofNat 0x00, 'A', Char.ofNat 0x7F])

-- 2-byte UTF-8 (U+0080..U+07FF boundaries and Latin/Greek)
#guard checkUtf8Parity "éñλΩ"
#guard checkUtf8Parity (String.ofList [Char.ofNat 0x80, Char.ofNat 0xFF, Char.ofNat 0x7FF])

-- 3-byte UTF-8 (U+0800..U+FFFF including surrogate-gap boundaries U+D7FF / U+E000)
#guard checkUtf8Parity "∀x∈ℕ, → ↔ ∅ 漢字"
#guard checkUtf8Parity (String.ofList [Char.ofNat 0x800, Char.ofNat 0xD7FF, Char.ofNat 0xE000, Char.ofNat 0xFFFF])

-- 4-byte UTF-8 (U+10000..U+10FFFF boundaries and astral symbols)
#guard checkUtf8Parity "𝄞🚀𝔽"
#guard checkUtf8Parity (String.ofList [Char.ofNat 0x10000, Char.ofNat 0x1F680, Char.ofNat 0x10FFFF])

-- Mixed 1-, 2-, 3-, and 4-byte UTF-8 sequence
#guard checkUtf8Parity
  ("a" ++ String.ofList [Char.ofNat 0x7F, Char.ofNat 0x80, Char.ofNat 0x7FF,
    Char.ofNat 0x800, Char.ofNat 0xD7FF, Char.ofNat 0xE000, Char.ofNat 0xFFFF,
    Char.ofNat 0x10000, Char.ofNat 0x10FFFF] ++ "λ∀𝄞!")

-- Exact codepoint spot checks across widths 1, 2, 3, 4
#guard Ix.Kernel.utf8DecodeStringNat "Aλ∀🚀" == [0x41, 0x03BB, 0x2200, 0x1F680]

end Ix.Kernel.Utf8NatAudit
