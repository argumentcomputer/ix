import Ix.Cert.TableAdmission
import Tests.Ix.Kernel.LeanRecEq

/-! # Wrapper validation at table admission

The two binary definitions are well typed at the same type. No recursor in
the test uses either definition. A binding still has to establish the
identity on the first argument at the role's arity.
-/

namespace Tests.Ix.Kernel.WrapperBinding

open _root_.Ix.Kernel
open _root_.Ix.Kernel.Reader

private def unary := LeanRecEqTest.wrapperRecord
  (.all (.sort 0) (.sort 0)) (.lam (.sort 0) (.var 0))

private def binary (index : UInt64) := LeanRecEqTest.wrapperRecord
  (.all (.sort 0) (.all (.sort 0) (.sort 0))) (.lam (.sort 0) (.lam (.sort 0) (.var index)))

private def checkRole (r : Role) (c : Ixon.Constant) : Except String Bool := do
  let base ← defaultTable
  let records ← preludeRecords
  let pre := records.foldl (fun e (a, ci) => Ixon.Env.storeConst e a ci) ({} : Ixon.Env)
  let a := Address.blake3Pure (Ixon.serConstant c)
  let bound := base.bound.filter fun (role, _) => preludeShape.flatten.contains role
  let t : RoleTable := ⟨specVersion, bound.push (r, a), #[]⟩
  t.check
  let bytes := t.toBytes
  return Ix.Cert.TableAdmission.check ⟨Address.blake3Pure bytes, bytes⟩ (pre.storeConst a c)

#guard
  let a := Address.blake3Pure (Ixon.serConstant unary)
  let old : RoleTable := ⟨4, #[], #[]⟩
  let duplicate : RoleTable := ⟨specVersion, #[(.outParam, a), (.autoParam, a)], #[]⟩
  let evidence : RoleTable := ⟨specVersion, #[(.outParam, a)], #[(.outParam, #[.defeq])]⟩
  [old, duplicate, evidence].all fun table =>
    let bytes := table.toBytes
    match Admission.admitBinding Address.blake3Pure ⟨Address.blake3Pure bytes, bytes⟩ with
    | .error (.malformed _) => true
    | _ => false

private def monomorphic : Ixon.Constant :=
  { unary with univs := #[.zero], info := match unary.info with
    | .defn d => .defn { d with lvls := 0 }
    | other => other }

#guard (checkRole .outParam monomorphic).toOption == some false
#guard (checkRole .outParam unary).toOption == some true
#guard (checkRole .autoParam (binary 1)).toOption == some true
#guard (checkRole .optParam (binary 1)).toOption == some true
#guard (checkRole .autoParam (binary 0)).toOption == some false
#guard (checkRole .optParam unary).toOption == some false
#guard (checkRole .outParam (binary 1)).toOption == some false

end Tests.Ix.Kernel.WrapperBinding
