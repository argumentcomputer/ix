import IxCC.Ixon.Address

/-! Object provenance type referenced by `Recheck.Config`. -/
namespace IxCC.X86.ELF

open IxCC.Ixon (Address)

/-- Mandatory object provenance. -/
inductive Provenance where
  | ixir1Policy (root : Address) (loweringVersion passPolicyVersion : UInt32)
  | ixir2 (root : Address)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

end IxCC.X86.ELF
