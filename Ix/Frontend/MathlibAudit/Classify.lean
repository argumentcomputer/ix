/-
  Ix.Frontend.MathlibAudit.Classify: Empirical Failure-Mode Bucketing for
  `Ix.Frontend.Parser` and `Ix.Frontend.Elab` Against Real Lean 4 / Mathlib Code.

  Maps raw parser and elaborator errors (augmented with the offending token, column,
  and line snippet) into crisp, actionable engineering buckets for Ix 0.7 ("Gauss")
  hill-climbing.
-/
import Ix.Frontend.MathlibAudit.Chunker

set_option autoImplicit false

namespace Ix.Frontend.MathlibAudit

/-- Classification result for a single parser or elaborator failure. -/
structure FailureClass where
  bucket           : String
  isExternalImport : Bool := false
  deriving Repr, Inhabited, BEq

/-- True if `s` contains any non-ASCII Unicode scalar. -/
private def hasNonAsciiChar (s : String) : Bool :=
  s.toList.any fun c => c.toNat >= 128

/-- True if `s` is one of the built-in Unicode tokens already in `Ix.Frontend.Parser.defaultTokenSymbols`. -/
private def isBuiltinUnicodeTok (s : String) : Bool :=
  s == "→" || s == "←" || s == "↔" || s == "↦" || s == "·" || s == "∀" || s == "∃" ||
  s == "λ" || s == "≤" || s == "≥" || s == "≠" || s == "∧" || s == "∨" || s == "¬" ||
  s == "⟨" || s == "⟩" || s == "⦃" || s == "⦄"

/-- True if `s` contains a non-ASCII math symbol not in `defaultTokenSymbols`. -/
private def isCustomUnicodeMathTok (s : String) : Bool :=
  hasNonAsciiChar s && !isBuiltinUnicodeTok s

/-- True if `ln` ends with standalone ` in` or contains ` in ` as a word after a scoped command. -/
private def hasStandaloneInKeyword (ln : String) : Bool :=
  ln.endsWith " in" || hasSubstr ln " in " || hasSubstr ln ") in\t"

/-- True if a line contains common ASCII/Unicode compound Mathlib operators not built into `Ix.Frontend`. -/
private def hasCompoundMathlibOp (ln tok : String) : Bool :=
  hasSubstr ln "→+" || hasSubstr ln "→*" || hasSubstr ln "→ₗ" || hasSubstr ln "→ₐ" ||
  hasSubstr ln "→ᵃ" || hasSubstr ln "≃*" || hasSubstr ln "≃+" || hasSubstr ln "≃ₗ" ||
  hasSubstr ln "≃" || hasSubstr ln "∈" || hasSubstr ln "∉" || hasSubstr ln "⊆" ||
  hasSubstr ln "⊂" || hasSubstr ln "∪" || hasSubstr ln "∩" || hasSubstr ln "⁻¹" ||
  hasSubstr ln "•" || hasSubstr ln "∘" || hasSubstr ln "∑" || hasSubstr ln "∏" ||
  hasSubstr ln "×" || hasSubstr ln "⁅" || hasSubstr ln "⟪" || hasSubstr ln "‖" ||
  hasSubstr ln "∣" || hasSubstr ln "⊥" || hasSubstr ln "⊤" || hasSubstr ln "⊔" ||
  hasSubstr ln "⊓" || hasSubstr ln "⨆" || hasSubstr ln "⨅" || hasSubstr ln "⋃" ||
  hasSubstr ln "⋂" || hasSubstr ln "⟶" || hasSubstr ln "≫" || hasSubstr ln "≅" ||
  hasSubstr ln "↑" || hasSubstr ln "⇑" || hasSubstr ln "↿" || hasSubstr ln "⁻¹'" ||
  hasSubstr ln "''" || hasSubstr ln "⋆" || hasSubstr ln "⊗" || hasSubstr ln "⊕" ||
  hasSubstr ln "∂" || hasSubstr ln "∫" || hasSubstr ln "∞" || hasSubstr ln "∅" ||
  hasSubstr ln "ℕ" || hasSubstr ln "ℤ" || hasSubstr ln "ℚ" || hasSubstr ln "ℝ" ||
  hasSubstr ln "ℂ" || hasSubstr ln "▸" || hasSubstr ln "≍" || hasSubstr ln "⥤" ||
  (tok == "+" && hasSubstr ln "→+")

/-- Classify a parser error `(errMsg, tokAtErr, rawLine, colNo, chunkDeclKw, chunkRaw)`
    into a canonical engineering bucket. -/
def classifyParserFailure (errMsg tokAtErr rawLine : String) (colNo : Nat)
    (chunkKw chunkRaw : String) : FailureClass :=
  let msg := errMsg
  let tok := tokAtErr
  let ln := trimStr rawLine
  let inAttr := isColInsideAttr rawLine colNo
  -- 1. Lean 4.22+ module system headers & visibility
  if tok == "module" || tok == "public" || tok == "meta" ||
     chunkKw == "module" || chunkKw == "public import" || chunkKw == "meta import" ||
     chunkKw == "public section" || chunkKw == "meta section" ||
     hasPrefix ln "module" || hasPrefix ln "public import" || hasPrefix ln "meta import" ||
     hasPrefix ln "public section" || hasPrefix ln "@[expose] public section" ||
     hasPrefix ln "@[expose] public " || hasPrefix ln "meta section" then
    { bucket := "P01_module_system_and_public_visibility" }
  -- 2. Attribute arguments, scoped/local attrs, nested `(attr := ...)` (strictly when error is inside `@[...]`)
  else if inAttr || tok == "@[" ||
          (hasPrefix ln "@[" && (hasSubstr msg "expected ]" || hasSubstr msg "expected ','" || hasSubstr msg "expected identifier")) then
    { bucket := "P02_attribute_args_and_scoped_attrs" }
  -- 3. `Type*` / `Sort*` universe wildcard syntax
  else if hasSubstr ln "Type*" || hasSubstr ln "Sort*" || (tok == "*" && hasSubstr ln "Type") then
    { bucket := "P03_type_star_and_sort_star" }
  -- 4. `set_option` command (with or without `in`)
  else if tok == "set_option" || chunkKw == "set_option" || hasPrefix ln "set_option " then
    { bucket := "P06_cmd_set_option" }
  -- 5. Scoped command `... in <decl>` (`variable ... in`, `open ... in`, `universe ... in`)
  else if tok == "in" ||
          ((hasPrefix ln "variable " || hasPrefix ln "open " || hasPrefix ln "universe ") &&
           hasStandaloneInKeyword ln) then
    { bucket := "P08_scoped_cmd_in_modifier" }
  -- 6. `attribute [...]` / `scoped[...]` / `local ...` / `example` / `elab` / `deriving instance`
  else if tok == "attribute" || chunkKw == "attribute" || hasPrefix ln "attribute " then
    { bucket := "P07_cmd_attribute_and_scoped_local" }
  else if (hasSubstr msg "unexpected identifier at top level" ||
           hasSubstr msg "unexpected keyword at top level" ||
           hasSubstr msg "expected top-level command") &&
          (tok == "scoped" || tok == "local" || tok == "elab" || tok == "elab_rules" ||
           tok == "declare_syntax_cat" || tok == "initialize" || tok == "deriving" ||
           tok == "example" || chunkKw == "example" || chunkKw == "deriving" ||
           chunkKw == "elab" || chunkKw == "initialize") then
    { bucket := "P07_cmd_attribute_and_scoped_local" }
  -- 7. Structure/class field modifiers (`protected`/`private` field) or `def ... where` / `class inductive`
  else if (hasSubstr msg "expected declaration keyword after modifiers" &&
           (leadingSpaces rawLine > 0 || chunkKw == "structure" || chunkKw == "class")) ||
          (tok == "where" && hasSubstr msg "expected :=") ||
          (tok == "inductive" && hasPrefix ln "class inductive") then
    { bucket := "P11_struct_class_def_where_syntax" }
  -- 8. Unsupported Mathlib / Lean 4 top-level commands (`assert_not_exists`, `alias`, `include`, `omit`, `prelude`, `simproc_decl`, `library_note`, `#...`)
  else if hasSubstr msg "unexpected identifier at top level" ||
          hasSubstr msg "unexpected keyword at top level" ||
          hasSubstr msg "expected top-level command" ||
          hasSubstr msg "expected declaration keyword after modifiers" then
    { bucket := "P05_cmd_mathlib_and_lean4_top_cmds" }
  -- 9. `open scoped`, `open ... hiding`, `open ... renaming`
  else if chunkKw == "open" || hasPrefix ln "open " || tok == "hiding" || tok == "renaming" then
    { bucket := "P09_open_scoped_hiding_renaming" }
  -- 10. Notation / Macro / Syntax DSL (`macro (priority := ...)`, `syntax`, `notation`, `infix*`)
  else if chunkKw == "notation" || chunkKw == "macro" || chunkKw == "macro_rules" ||
          chunkKw == "syntax" || chunkKw == "infix" || chunkKw == "infixl" || chunkKw == "infixr" ||
          chunkKw == "prefix" || chunkKw == "postfix" then
    { bucket := "P15_notation_macro_syntax_dsl" }
  -- 11. Named arguments `(motive := ...)`, `(priority := ...)`, `(generalizing := ...)`, optParam `(c : Char := ...)`
  else if tok == ":=" && (hasSubstr msg "expected )" || hasSubstr msg "expected |" || hasSubstr msg "expected }") then
    { bucket := "P13_named_args_optparam_and_priority" }
  -- 12. Lexer `}}` maximal-munch bug on `.{u}}` or `#[]`/`#_` `hashRef` collision
  else if tok == "}}" || tok == "#" || tok == "#_" || hasPrefix tok "#[" then
    { bucket := "P16_lexer_rbrace2_and_hashref_collision" }
  -- 13. Newline-separated structure literal `{ f := v \n g := w }` or `{ s with ... }` / `{ __ := ... }` / `{x // p x}`
  else if (hasSubstr msg "expected }" && (hasSubstr ln ":=" || hasSubstr ln "//" || hasSubstr chunkRaw "{ " || hasSubstr chunkRaw "with")) ||
          hasSubstr ln "{ __ :=" || hasSubstr ln "__ :=" then
    { bucket := "P12_newline_struct_lit_with_and_subtype" }
  -- 14. Custom Mathlib / Unicode operators & notations
  else if hasSubstr msg "unexpected character" || isCustomUnicodeMathTok tok ||
          hasCompoundMathlibOp ln tok then
    { bucket := "P04_unicode_and_custom_mathlib_notation" }
  -- 15. Tactic syntax & Mathlib tactics inside `by` blocks
  else if hasSubstr msg "tactic" || hasSubstr msg "in 'suffices'" ||
          hasSubstr ln ":= by" || hasPrefix ln "by " || ln == "by" ||
          tok == "simpa" || tok == "simp_rw" || tok == "rwa" || tok == "erw" || tok == "grind" ||
          tok == "aesop" || tok == "gcongr" || tok == "fun_prop" || tok == "positivity" ||
          tok == "lia" || tok == "convert" || tok == "classical" || tok == "infer_instance" ||
          tok == "filter_upwards" || tok == "split_ifs" || tok == "push_neg" || tok == "norm_cast" ||
          tok == "push_cast" || tok == "field_simp" || tok == "abel" || tok == "group" ||
          tok == "cat_disch" || tok == "dsimp" || tok == "replace" || tok == "set" || tok == "use" ||
          tok == "refine'" || tok == "convert!" || tok == "grw" || tok == "tauto" || tok == "decide" ||
          tok == "haveI" || tok == "letI" || tok == "exactI" || tok == "obtain" || tok == "rcases" then
    { bucket := "P10_tactic_syntax_and_mathlib_tactics" }
  -- 16. Structure / Class / Instance `where` & `extends` & `deriving` syntax
  else if chunkKw == "structure" || chunkKw == "class" || chunkKw == "instance" ||
          hasSubstr msg "structure fields" || hasSubstr msg "where block" then
    { bucket := "P11_struct_class_def_where_syntax" }
  -- 17. Term sugar: destructuring `fun ⟨a, b⟩ ↦`, `.ctor`, `·`, `..`, `haveI`/`letI`, `| a | b =>`, `?_`, `do`, `match`, `calc`
  else if tok == "fun" || tok == "↦" || tok == "." || hasPrefix tok "." || tok == "·" ||
          tok == "do" || tok == "match" || tok == "if" || tok == "let" || tok == "have" ||
          tok == "|>" || tok == "?_" || tok == "|" || hasPrefix tok ".." ||
          hasSubstr ln "haveI " || hasSubstr ln "letI " || hasSubstr ln "fun ⟨" || hasSubstr ln "↦" then
    { bucket := "P14_term_sugar_dot_funpat_orarm_cdot" }
  -- 18. Binder syntax (`variable`, extended binders)
  else if chunkKw == "variable" || hasSubstr msg "binder" then
    { bucket := "P13_named_args_optparam_and_priority" }
  else if hasSubstr msg "fuel exhausted" then
    { bucket := "P18_parser_fuel_exhausted" }
  else
    { bucket := "P17_other_term_syntax" }

/-- Classify an elaborator error `(errMsg, tokAtErr, lineSnippet)` into a canonical bucket,
    explicitly flagging `isExternalImport` when the failure is an unresolved imported constant. -/
def classifyElabFailure (errMsg tokAtErr lineSnippet : String) : FailureClass :=
  let msg := errMsg
  let _ := tokAtErr
  let _ := lineSnippet
  if hasSubstr msg "unknown identifier" then
    { bucket := "E01_unknown_identifier_missing_import", isExternalImport := true }
  else if hasSubstr msg "synthesize" || hasSubstr msg "typeclass" || hasSubstr msg "instance" then
    { bucket := "E02_typeclass_synthesis_failure" }
  else if hasSubstr msg "type mismatch" || hasSubstr msg "not definitionally equal" then
    { bucket := "E03_type_mismatch_or_missing_coercion" }
  else if hasSubstr msg "unsolved metavariable" || hasSubstr msg "universe level" || hasSubstr msg "level metavariable" then
    { bucket := "E04_unsolved_mvars_or_univ_levels" }
  else if hasSubstr msg "unknown field" || hasSubstr msg "project" || hasSubstr msg "structure" then
    { bucket := "E05_dot_notation_and_struct_proj" }
  else if hasSubstr msg "tactic" || hasSubstr msg "'rfl'" || hasSubstr msg "'apply'" ||
          hasSubstr msg "'rw'" || hasSubstr msg "'simp'" || hasSubstr msg "'intro'" ||
          hasSubstr msg "'exact'" || hasSubstr msg "'assumption'" || hasSubstr msg "'contradiction'" ||
          hasSubstr msg "'trivial'" || hasSubstr msg "no goals left" || hasSubstr msg "decideCert" ||
          hasSubstr msg "decision" || hasSubstr msg "goals remaining" || hasSubstr msg "unsolved goals" then
    { bucket := "E06_tactic_execution_failure" }
  else if hasSubstr msg "unresolved recursion" || hasSubstr msg "recursive" || hasSubstr msg "termination" then
    { bucket := "E07_non_structural_or_wf_recursion" }
  else if hasSubstr msg "match" || hasSubstr msg "casesOn" || hasSubstr msg "non-exhaustive" ||
          hasSubstr msg "constructor" || hasSubstr msg "pattern" then
    { bucket := "E08_pattern_match_and_eqn_compiler" }
  else if hasSubstr msg "binary operator" || hasSubstr msg "unary operator" || hasSubstr msg "operator" then
    { bucket := "E09_unknown_operator_or_notation" }
  else if hasSubstr msg "anonymous constructor" || hasSubstr msg "structure literal" || hasSubstr msg "expected inductive" then
    { bucket := "E10_anon_ctor_or_struct_lit_expected_type" }
  else if hasSubstr msg "function expected" || hasSubstr msg "expected function" || hasSubstr msg "too many arguments" then
    { bucket := "E11_application_and_type_underscore" }
  else if hasSubstr msg "fuel exhausted" then
    { bucket := "E12_elaborator_fuel_exhausted" }
  else if hasSubstr msg "unsafe" || hasSubstr msg "partial" || hasSubstr msg "sorry" then
    { bucket := "E13_safety_partial_unsafe_sorry" }
  else if hasSubstr msg "expected a type" || hasSubstr msg "expected Sort" || hasSubstr msg "type expected" || hasSubstr msg "non-sort" || hasSubstr msg "Sort" then
    { bucket := "E14_expected_sort_or_type" }
  else if hasSubstr msg "64-hex-char content address" then
    { bucket := "E15_hashref_cardinal_collision" }
  else if hasSubstr msg "SCC" || hasSubstr msg "cyclic" || hasSubstr msg "duplicate" || hasSubstr msg "schedule" then
    { bucket := "E16_scc_or_module_index_error" }
  else
    { bucket := "E17_other_elab_error" }

end Ix.Frontend.MathlibAudit
