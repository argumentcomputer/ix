module

public import Lean
public meta import Lean
public import IxCK.Source.Asserts
public meta import IxCK.Source.Asserts

/-!
# The definition-assertion attributes: `@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]`, `@[in_place]`, `@[unboxed]`

Native Lean attributes that record Ixon v5 `Definition.asserts` (`Ixon.DefAsserts`) in the
registry `Ix.Compile.sourceDefAssertsExtension` (`IxCK.Source.Asserts`), active only under
`open scoped Ix.Modes`:

```lean
import IxCK.Source.AssertsAttr   -- or the root package's `Ix.Compile.SourceContract.Elab`
open scoped Ix.Modes

@[no_alloc, bounded_stack]
def loop … := …
```

* `@[no_rc]` → `{ alloc := .noRc }`, `@[no_alloc]` → `{ alloc := .noAlloc }`,
  `@[bounded_stack]` → `{ boundedStack := true }`, `@[in_place]` → `{ inPlace := true }`,
  `@[unboxed]` → `{ unboxed := true }`; they combine (`@[no_rc, bounded_stack]`,
  `@[no_alloc, bounded_stack]`), and duplicates, `@[no_rc]` with `@[no_alloc]`, and a target that is
  not a safe definition are refused (`Ix.Compile.addDefAssertsEntry`).
* The keyword parsers use `nonReservedSymbol`: they add no entry to Lean's `TokenTable`, and they
  are registered only `scoped` under `namespace Ix.Modes`, so importing this module changes nothing
  until `open scoped Ix.Modes`.

Moved here from the root package (`Ix/Compile/SourceContract/Syntax.lean` and `Elab.lean`) with
their names unchanged (`Ix.Compile.SourceSyntax.ix_modes_no_rc`, …, the attributes
`ix_modes_no_rc`, …), so that IxCC's libraries, which may import `IxCK` but not the root package,
can carry the assertions; the root's `Ix.Compile.SourceContract.Elab` imports this module, so
every existing source keeps compiling unchanged.
-/

public meta section

namespace Ix.Compile.SourceSyntax

open Lean Parser

/-! ### Scoped `DefAsserts` attribute parsers (ZERO `TokenTable` entries) -/

@[expose] def ix_modes_no_rc := leading_parser nonReservedSymbol "no_rc"
@[expose] def ix_modes_no_alloc := leading_parser nonReservedSymbol "no_alloc"
@[expose] def ix_modes_bounded_stack := leading_parser nonReservedSymbol "bounded_stack"
@[expose] def ix_modes_in_place := leading_parser nonReservedSymbol "in_place"
@[expose] def ix_modes_unboxed := leading_parser nonReservedSymbol "unboxed"

-- Register syntax node kinds locally without exporting ANY global parser.
section
attribute [local attr_parser] ix_modes_no_rc ix_modes_no_alloc ix_modes_bounded_stack
  ix_modes_in_place ix_modes_unboxed
end

end Ix.Compile.SourceSyntax

end

public section

namespace Ix.Compile.SourceElab

open Lean Elab

/-! ### Native scoped `DefAsserts` attributes (`@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]`, `@[in_place]`, `@[unboxed]`) -/

private meta def addDefAssertsAttr (asserts : Ixon.DefAsserts) (declName : Lean.Name) :
    AttrM Unit := do
  let env ← getEnv
  let some source := (env.setExporting false).find? declName
    | throwUnknownConstant declName
  match Ix.Compile.addDefAssertsEntry env { source, asserts } with
  | .ok env => setEnv env
  | .error err => throwError "{err.message}"

meta initialize registerBuiltinAttribute {
  name := `ix_modes_no_rc
  descr := "Assert that a definition performs no reference-counting operations (Ixon.AllocAssert.noRc)."
  add := fun decl _ kind => do
    unless kind == AttributeKind.global do
      throwError "@[no_rc] cannot be local or scoped"
    addDefAssertsAttr { alloc := .noRc } decl
}

meta initialize registerBuiltinAttribute {
  name := `ix_modes_no_alloc
  descr := "Assert that a definition performs no heap allocation (Ixon.AllocAssert.noAlloc)."
  add := fun decl _ kind => do
    unless kind == AttributeKind.global do
      throwError "@[no_alloc] cannot be local or scoped"
    addDefAssertsAttr { alloc := .noAlloc } decl
}

meta initialize registerBuiltinAttribute {
  name := `ix_modes_bounded_stack
  descr := "Assert that a definition's call graph has bounded stack depth (Ixon.DefAsserts.boundedStack)."
  add := fun decl _ kind => do
    unless kind == AttributeKind.global do
      throwError "@[bounded_stack] cannot be local or scoped"
    addDefAssertsAttr { boundedStack := true } decl
}

meta initialize registerBuiltinAttribute {
  name := `ix_modes_in_place
  descr := "Assert that every heap update of a definition and of its call graph is performed in place, on a statically unique object, without growth (Ixon.DefAsserts.inPlace)."
  add := fun decl _ kind => do
    unless kind == AttributeKind.global do
      throwError "@[in_place] cannot be local or scoped"
    addDefAssertsAttr { inPlace := true } decl
}

meta initialize registerBuiltinAttribute {
  name := `ix_modes_unboxed
  descr := "Assert that a definition and its call graph compute on unboxed values only (Ixon.DefAsserts.unboxed)."
  add := fun decl _ kind => do
    unless kind == AttributeKind.global do
      throwError "@[unboxed] cannot be local or scoped"
    addDefAssertsAttr { unboxed := true } decl
}

end Ix.Compile.SourceElab

/-! ### Scoped activation (`open scoped Ix.Modes`) -/

namespace Ix.Modes

attribute [scoped attr_parser 2000]
  Ix.Compile.SourceSyntax.ix_modes_no_rc
  Ix.Compile.SourceSyntax.ix_modes_no_alloc
  Ix.Compile.SourceSyntax.ix_modes_bounded_stack
  Ix.Compile.SourceSyntax.ix_modes_in_place
  Ix.Compile.SourceSyntax.ix_modes_unboxed

end Ix.Modes

end
