import Ix.Cert.CompileCorrect
import LSpec

/-!
  Executable tests and axiom fences for `R56` alias-fiber auditing contracts
  (`Ix.Cert.aliasFiberAuditCheck`, `Ix.Cert.AliasFiberAuditContract`,
  `Ix.Cert.NoAliasFiberCollapse`, and `Ix.Cert.CompileCorrect.finalizedCheckedFull`).
-/

set_option autoImplicit false

namespace Tests.Ix.CompileAliasFiberAudit

open LSpec LSpec.Prop Ix.Cert

/-- info: 'Ix.Cert.aliasFiberAuditCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.aliasFiberAuditCheck_sound

/-- info: 'Ix.Cert.noAliasFiberCollapse_of_auditCheck_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.noAliasFiberCollapse_of_auditCheck_nil

/-- info: 'Ix.Cert.IxonCommutesCovering.aliasFiberAudited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.IxonCommutesCovering.aliasFiberAudited

/--
info: 'Ix.Cert.IxonCommutesCovering.quotientKey_injOn_of_noAliasCollapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.IxonCommutesCovering.quotientKey_injOn_of_noAliasCollapse

/-- info: 'Ix.Cert.CompileCorrect.finalizedCheckedFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.CompileCorrect.finalizedCheckedFull

/-- info: 'Ix.Cert.CompileCorrect.finalizedAliasFiberAudited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.CompileCorrect.finalizedAliasFiberAudited

private def nA : Ix.Name := Ix.Name.mkStr Ix.Name.mkAnon "AliasA"
private def nB : Ix.Name := Ix.Name.mkStr Ix.Name.mkAnon "AliasB"
private def nC : Ix.Name := Ix.Name.mkStr Ix.Name.mkAnon "DistinctC"
private def nGhost : Ix.Name := Ix.Name.mkStr Ix.Name.mkAnon "Ghost"

private def a1 : Address := Address.blake3Pure "alias-fiber-1".toUTF8
private def a2 : Address := Address.blake3Pure "alias-fiber-2".toUTF8

private def dummyCi (n : Ix.Name) : Ix.ConstantInfo :=
  .axiomInfo { cnst := { name := n, levelParams := #[], type := Ix.Expr.mkSort Ix.Level.mkZero }, isUnsafe := false }

private def subABC : Ix.Environment :=
  { consts := ({} : Std.HashMap Ix.Name Ix.ConstantInfo)
      |>.insert nA (dummyCi nA)
      |>.insert nB (dummyCi nB)
      |>.insert nC (dummyCi nC) }

private def ixeDistinct : Ixon.Env :=
  { named := ({} : Std.HashMap Ix.Name Ixon.Named)
      |>.insert nA { addr := a1 }
      |>.insert nB { addr := a2 } }

private def ixeCollapsed : Ixon.Env :=
  { named := ({} : Std.HashMap Ix.Name Ixon.Named)
      |>.insert nA { addr := a1 }
      |>.insert nB { addr := a1 }
      |>.insert nC { addr := a2 } }

public def suite : LSpec.Spec := do
  itBool "distinct published addresses pass empty alias-fiber audit"
    ((aliasFiberAuditCheck ixeDistinct subABC []).isOk)
  itBool "collapsed alias fiber fails empty audit"
    (!(aliasFiberAuditCheck ixeCollapsed subABC []).isOk)
  itBool "collapsed alias fiber passes when audited (forward order)"
    ((aliasFiberAuditCheck ixeCollapsed subABC [(nA, nB)]).isOk)
  itBool "collapsed alias fiber passes when audited (reverse order)"
    ((aliasFiberAuditCheck ixeCollapsed subABC [(nB, nA)]).isOk)
  itBool "self-pair audit entry rejected"
    (!(aliasFiberAuditCheck ixeCollapsed subABC [(nA, nB), (nA, nA)]).isOk)
  itBool "distinct-address audit entry rejected"
    (!(aliasFiberAuditCheck ixeCollapsed subABC [(nA, nB), (nA, nC)]).isOk)
  itBool "absent/ghost audit entry rejected"
    (!(aliasFiberAuditCheck ixeCollapsed subABC [(nA, nB), (nA, nGhost)]).isOk)
  itBool "distinct-address env rejects spurious audit entry"
    (!(aliasFiberAuditCheck ixeDistinct subABC [(nA, nB)]).isOk)

end Tests.Ix.CompileAliasFiberAudit
