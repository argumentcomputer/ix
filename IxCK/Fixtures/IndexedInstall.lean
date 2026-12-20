import IxCK.Kernel.Cached.UniformBlock
import IxCK.Fixtures.CheapProj

/-! # Install-time lookups at provisional prefixes -/

namespace Tests.Ix.Kernel.IndexedInstall

open _root_.Ix.Kernel _root_.Ix.Kernel.Cached CheapProjFixtures

private def staged : Env .source :=
  ⟨ax "u" tyA :: ax "x" tyC :: env.consts⟩

private def altered : Env .source :=
  ⟨env.consts.take 1 ++ [ax "x" tyC]⟩

#guard
  let fe := mkFEnv env
  let lookup := indexedView fe staged
  lookup.find? (key "x") == some (ax "x" tyC) &&
    lookup.find? (key "u") == some (ax "u" tyA) &&
    lookup.find? (key "a") == env.find? (key "a") &&
    lookup.findProj? (key "C") 1 == env.findProj? (key "C") 1 &&
    (lookup.findProj? (key "C") 2).isNone &&
    ((indexedView fe altered).find? (key "x") == some (ax "x" tyC)) &&
    ((indexedView fe altered).find? (key "a")).isNone &&
    ((indexedView fe .empty).find? (key "a")).isNone

#guard
  let ops := indexedOps .verified (mkFEnv env)
  match ops.inferType staged 0 (c "x"), ops.inferType env 0 (c "x"),
      ops.inferType altered 0 (c "a") with
  | .ok x, .ok y, .error _ => x == tyC && y == tyA
  | _, _, _ => false

end Tests.Ix.Kernel.IndexedInstall
