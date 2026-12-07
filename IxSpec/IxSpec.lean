import IxSpec.IxCK

/-!
# IxSpec — Navigable Main Theorem Statements for Ix

A compact, standalone Lean 4.34.1 project holding the exact definitions and main
theorem statements (with `sorry` proof bodies) for navigating the formal
specification of `IxCK` (and, next, `IxCC`).

Start navigating here:
* `IxSpec.IxCK` — certified Ixon kernel (`IxCK`):
  * `IxSpec.IxCK.Admission` — byte-level certified entry (`checkBytes`)
  * `IxSpec.IxCK.Kernel` — core declaration fold (`Cached.checkDecls`)
  * `IxSpec.IxCK.Tier` — typing tier (`partial` / `unsafe` fence & typing)
  * `IxSpec.IxCK.Resource` — resource mode-checker soundness (`CheckSound`, `ModeSafe`)
-/
