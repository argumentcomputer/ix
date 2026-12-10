/-! Primitive x86-64 register vocabulary referenced by `Recheck.Config` and `Recheck.Cert`. -/
namespace IxCC.X86

/-- The sixteen integer registers in 64-bit mode. -/
inductive GPR where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

namespace SysV

def callerSaved : Array GPR :=
  #[.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

end SysV

end IxCC.X86
