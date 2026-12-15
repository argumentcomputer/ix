module

public import Ix.Compile.SourceContract.Basic
public import Ix.Compile.SourceContract.Resolve

/-! # Source Contracts for the Ix Frontend (`open scoped Ix.Modes`)

Maps scoped `@[...]` mode annotations and definition attributes directly onto the Ixon v5
mode vocabulary (`IxCK/Ixon/Types/Modes.lean`), resolving exact binder occurrences, constructor
field modes, and definition assertions before canonicalization and sharing.

### Activation & Lexer Hygiene
* Activate locally with `import Ix.Compile.SourceContract.Elab` and `open scoped Ix.Modes`.
* Every mode block uses `atomic ("@[" >> sepBy1 ... "," >> "]")` with `nonReservedSymbol`,
  adding **zero** entries to Lean's `TokenTable` (so `@unique_fn`, `@id`, `@&`, `(unique x : Nat)`,
  `let @Prod.mk ... := p`, and `let borrow v := ...` parse identically).

### 1-to-1 Mode Bijection with `Ixon.Types.Modes`
* **Binder modes (7, composable, order-insensitive, immediately after `(`, `{`, `⦃`, `[`):**
  unmarked `.many` (0), `@[borrowed]` (1), `@[unique]` (2), `@[unique, borrowed]` (3),
  `@[once]` (4), `@[once, borrowed]` (5), `@[erased]` (6). Illegal pairs (`@[erased]` with
  others, `@[once, unique]`, duplicates) and mid-group placement are rejected.
* **Result modes (4, after `:` in `def`/`abbrev`/`opaque`/`axiom`, `→`, or `∀ ...,`):**
  unmarked `.shared` (0), `@[borrowed]` (1), `@[unique]` (2), `@[unique, borrowed]` (3).
* **`let` and `do`-block `let` (8, unparenthesized):** all 7 binder modes plus
  `let @[borrow] v := owner` (`LetMode.borrow`, wire code 7).
* **Structure / inductive fields:** `@[shared]` (`FieldMode.shared`), `@[erased]` (erased
  constructor binder), unmarked (`FieldMode.inherited`). Combining `@[shared]` and `@[erased]`
  is rejected.
* **Definition assertions (6, scoped Lean attributes):** `@[no_rc]` (1), `@[no_alloc]` (2),
  `@[bounded_stack]` (4), `@[no_rc, bounded_stack]` (5), `@[no_alloc, bounded_stack]` (6);
  rejected on `theorem`, `partial`, `unsafe`, and conflicting/duplicate pairs.

Markers (`ix.source.binder`) and semantic transport frames (`ix.contract`) use schema v4
(direct v5 wire codes). Tested by `source-contract-tests` and `IxTests resource-modes`. -/
