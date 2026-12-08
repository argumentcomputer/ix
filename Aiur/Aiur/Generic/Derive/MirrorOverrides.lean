set_option autoImplicit false

/-! # Hand-written mirror overrides for standard Aiur library functions

Mirrors for standard library functions whose bodies the automatic mirror deriver does not
read directly (a hint whose value the mirror computes, or a read of several stream cells),
each paired with the helper definitions its lemma unfolds besides it.

Shared across `IxVM` (`IxVM-A`), `MultiStarkSource`, and `Refine.Outer` so neutral proof
modules do not need to import `IxVM.Derive`. -/

namespace Aiur.Generic.Derive

/-- The standard library mirrors written by hand, each with the helper definitions its
lemma unfolds besides it. -/
def mirrorOverrides : List (String × String × List String) := [
  ("IxonDeserialize::get_address",
    "def «IxonDeserialize::get_address» : Nat → Heap F → SourceValue F → Option (SourceValue F × Heap F)\n" ++
    "  | 0, _, _ => none\n" ++
    "  | _ + 1, h, x_stream =>\n" ++
    "      (readStreamBytes 32 h x_stream).map fun p =>\n" ++
    "        let v : SourceValue F := .tuple p.1\n" ++
    "        (.tuple [.ptr v.type h.length, p.2], h ++ [v])\n",
    ["readStreamBytes"]),
  ("UInt32::less_than_fields",
    "def «UInt32::less_than_fields» : Nat → Heap F → SourceValue F → SourceValue F → Option (SourceValue F × Heap F)\n" ++
    "  | 0, _, _, _ => none\n" ++
    "  | _ + 1, h, .field a, .field b =>\n" ++
    "      if a.val < 4294967296 ∧ b.val < 4294967296 then\n" ++
    "        some (.field (if a.val < b.val then 1 else 0), h)\n" ++
    "      else none\n" ++
    "  | _ + 1, _, _, _ => none\n", []),
  ("UInt64::from_field",
    "def «UInt64::from_field» : Nat → Heap F → SourceValue F → Option (SourceValue F × Heap F)\n" ++
    "  | 0, _, _ => none\n" ++
    "  | _ + 1, h, .field v =>\n" ++
    "      if v.val < 72057594037927936 then\n" ++
    "        some (.tuple [\n" ++
    "          .field ((v.val % 256 : Nat) : F),\n" ++
    "          .field (((v.val / 256) % 256 : Nat) : F),\n" ++
    "          .field (((v.val / 65536) % 256 : Nat) : F),\n" ++
    "          .field (((v.val / 16777216) % 256 : Nat) : F),\n" ++
    "          .field (((v.val / 4294967296) % 256 : Nat) : F),\n" ++
    "          .field (((v.val / 1099511627776) % 256 : Nat) : F),\n" ++
    "          .field (((v.val / 281474976710656) % 256 : Nat) : F),\n" ++
    "          .field 0], h)\n" ++
    "      else none\n" ++
    "  | _ + 1, _, _ => none\n", []),
  ("UInt64::mul_column",
    "def «UInt64::mul_column» : Nat → Heap F → SourceValue F → Option (SourceValue F × Heap F)\n" ++
    "  | 0, _, _ => none\n" ++
    "  | _ + 1, h, .field x =>\n" ++
    "      if x.val < 1099511627776 then\n" ++
    "        some (.tuple [\n" ++
    "          .tuple [.field ((x.val % 256 : Nat) : F), .field (((x.val / 256) % 256 : Nat) : F)],\n" ++
    "          .tuple [.field (((x.val / 65536) % 256 : Nat) : F),\n" ++
    "                  .field (((x.val / 16777216) % 256 : Nat) : F),\n" ++
    "                  .field (((x.val / 4294967296) % 256 : Nat) : F)]], h)\n" ++
    "      else none\n" ++
    "  | _ + 1, _, _ => none\n", [])]

end Aiur.Generic.Derive
