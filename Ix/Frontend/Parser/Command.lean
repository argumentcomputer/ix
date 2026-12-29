/-
  Ix.Frontend.Parser.Command: Pure, total top-level command and module parser
  for the Ix Frontend (`import #<hash>`, `import Mod`, `map Name := #<hash>`,
  `def`, `abbrev`, `theorem`, `axiom`, `opaque`, `instance`, `inductive`,
  `structure`, `class`, `namespace`, `section`, `end`, `variable`, `universe`,
  `open`, `mutual`, and operator declarations).
-/
module

public import Ix.Frontend.Parser.Term

@[expose] public section

namespace Ix.Frontend.Parser

/-! ## Declaration Modifiers & Header Helpers -/

/-- Monomorphic helper: push all `Stx` children onto `ParserState`. -/
def pushStxList (s : ParserState) : List Stx → ParserState
  | [] => s
  | a :: rest => pushStxList (s.pushSyntax a) rest

/-- Consume balanced tokens inside an attribute argument list until top-level (depth 0) `,` or `]`. -/
def skipAttrArgsLoop (ctx : IxParserContext) (s : ParserState) (depth : Nat) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "attribute argument list too long")
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | none => s.mkEOIError [(s% "]")]
      | some tok =>
        if Nat.beq depth 0 && (stxIsAtom tok (s% ",") || stxIsAtom tok (s% "]")) then
          s
        else if stxIsAtom tok (s% "(") || stxIsAtom tok (s% "[") || stxIsAtom tok (s% "{") ||
                stxIsAtom tok (s% "⟨") || stxIsAtom tok (s% "⦃") || stxIsAtom tok (s% "#[") then
          let s1 := (tokenFn ctx s).popSyntax
          skipAttrArgsLoop ctx s1 (Nat.add depth 1) fuel
        else if stxIsAtom tok (s% ")") || stxIsAtom tok (s% "]") || stxIsAtom tok (s% "}") ||
                stxIsAtom tok (s% "⟩") || stxIsAtom tok (s% "⦄") then
          let s1 := (tokenFn ctx s).popSyntax
          skipAttrArgsLoop ctx s1 (Nat.sub depth 1) fuel
        else
          let s1 := (tokenFn ctx s).popSyntax
          skipAttrArgsLoop ctx s1 depth fuel

/-- Parse comma-separated attribute items inside `@[ ... ]` or `attribute [ ... ]`, supporting
    `-attr`, `local attr`, `scoped [Ns] attr`, nested `(attr := ...)`, string/term args,
    `simp [a, -b]`, `to_additive (attr := ...)`, `deprecated (since := "...")`, `grind =`, etc.
    Pushes primary (non-erased) attribute identifier tokens onto `s.stxStack` for `Elab` compat! -/
def parseAttrItemsLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "attribute list too long")
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | none => s.mkEOIError [(s% "]")]
      | some tok =>
        if stxIsAtom tok (s% "]") then s
        else
          -- Optional prefix: `-` (erase), `local`, `scoped` (`[Ns]?`)
          let isNeg := stxIsAtom tok (s% "-")
          let s :=
            if isNeg then (tokenFn ctx s).popSyntax
            else if stxIsWord tok (s% "local") then (tokenFn ctx s).popSyntax
            else if stxIsWord tok (s% "scoped") then
              let s1 := (tokenFn ctx s).popSyntax
              bindPeek ctx s1 fun bt? s1 =>
                if tokIsAtom bt? (s% "[") then
                  let s2 := (tokenFn ctx s1).popSyntax
                  let s3 := skipAttrArgsLoop ctx s2 0 64
                  if s3.hasError then s3 else (symbolFn (s% "]") ctx s3).popSyntax
                else s1
            else s
          if s.hasError then s else
          -- Primary attribute name (ident or keyword like `instance`, `macro`, `inline`)
          bindPeek ctx s fun nameTok? s =>
            let sAfterName := match nameTok? with
              | some (.ident ..) =>
                if isNeg then (tokenFn ctx s).popSyntax else tokenFn ctx s
              | some (.atom info kw) =>
                if Sym.beq kw (s% "]") || Sym.beq kw (s% ",") then s
                else
                  let s1 := (tokenFn ctx s).popSyntax
                  if isNeg then s1 else s1.pushSyntax (Syntax.mkIdentF info kw (FName.simple kw))
              | _ => s
            if sAfterName.hasError then sAfterName else
            let sAfterArgs := skipAttrArgsLoop ctx sAfterName 0 512
            if sAfterArgs.hasError then sAfterArgs else
            bindPeek ctx sAfterArgs fun sep? sAfterArgs =>
              if tokIsAtom sep? (s% ",") then
                let sNext := (tokenFn ctx sAfterArgs).popSyntax
                parseAttrItemsLoop ctx sNext fuel
              else
                sAfterArgs

/-- Parse zero or more declaration modifiers (`@[attr1, ...]`, `private`, `protected`,
    `noncomputable`, `partial`, `unsafe`, `public`, `meta`, `nonrec`, `local`, `scoped[Ns]`). -/
def declModifiersLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | some (.atom _ kw) =>
        match kw with
        | .cons b0 rest =>
          if (Nat.beq b0 112 && (Sym.beq rest (s% "rivate") || Sym.beq rest (s% "rotected") || Sym.beq rest (s% "artial"))) ||
             (Nat.beq b0 110 && Sym.beq rest (s% "oncomputable")) ||
             (Nat.beq b0 117 && Sym.beq rest (s% "nsafe")) then
            (tokenFn ctx s).bindState fun s =>
              declModifiersLoop ctx s fuel
          else if Nat.beq b0 64 && Sym.beq rest (s% "[") then
            (symbolFn (s% "@[") ctx s).bindState fun s =>
              let s := s.popSyntax
              (parseAttrItemsLoop ctx s 64).bindState fun s =>
                if s.hasError then s else
                (symbolFn (s% "]") ctx s).bindState fun s =>
                  if s.hasError then s else
                  declModifiersLoop ctx s.popSyntax fuel
          else s
        | .nil => s
      | some (.ident info _ (.str .anon word)) =>
        if Sym.beq word (s% "public") || Sym.beq word (s% "meta") ||
           Sym.beq word (s% "nonrec") || Sym.beq word (s% "local") then
          (tokenFn ctx s).bindState fun s =>
            let s := s.popSyntax
            let s := s.pushSyntax (Syntax.mkAtomF info word)
            declModifiersLoop ctx s fuel
        else if Sym.beq word (s% "scoped") then
          (tokenFn ctx s).bindState fun s =>
            let s := s.popSyntax
            let s := s.pushSyntax (Syntax.mkAtomF info word)
            bindPeek ctx s fun bt? s =>
              if tokIsAtom bt? (s% "[") then
                let s1 := (tokenFn ctx s).popSyntax
                let s2 := skipAttrArgsLoop ctx s1 0 64
                if s2.hasError then s2 else
                let s3 := (symbolFn (s% "]") ctx s2).popSyntax
                if s3.hasError then s3 else declModifiersLoop ctx s3 fuel
              else
                declModifiersLoop ctx s fuel
        else s
      | _ => s

def declModifiersFn : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize
    (declModifiersLoop ctx s 32).bindState fun s =>
      s.mkNode SyntaxKindF.modifiersKind iniSz

/-- Parse a declaration identifier with optional `.{u, v}` universe parameters:
    pushes `ident` and a `SyntaxKindF.univParamsKind` node. -/
def declIdFn : ParserFn := fun ctx s =>
  (identFn ctx s).bindState fun s =>
    if s.hasError then s else
    bindPeek ctx s fun tok? s =>
      if tokIsAtom (tok?) (s% ".{") then
        let iniSz := s.stackSize
        (symbolFn (s% ".{") ctx s).bindState fun s =>
        (sepBy1IdentCommaFn ctx s).bindState fun s =>
        (symbolFn (s% "}") ctx s).bindState fun s =>
          if s.hasError then s else
          let paramsNull := s.stxStack.getD (iniSz + 1)
          let s := s.shrinkStack iniSz
          s.pushSyntax (Syntax.mkNodeF SyntaxKindF.univParamsKind (Syntax.getArgsStx paramsNull))
      else
        s.pushSyntax (Syntax.mkNodeF SyntaxKindF.univParamsKind .snil)

/-- Parse a single declaration binder: either a bracketed binder `(...)`/`{...}`/`[...]`/`⦃...⦄`/`{{...}}`
    or a bare untyped binder ident `i`/`_` (like `theorem prod_insertNth i x (p : Fin n → M) : ...`),
    strictly stopping at declaration/body delimiters and col-0 commands. -/
def declSingleBinderFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  bindPeek ctx s fun tok? s =>
    match tok? with
    | some tok =>
      if stxIsAtom tok (s% "(") || stxIsAtom tok (s% "{") ||
         stxIsAtom tok (s% "⦃") || stxIsAtom tok (s% "[") then
        bracketedBinderFn (termStep parseFuel) ctx s
      else if stxIsAtom tok (s% "_") then
        let iniSz := s.stackSize
        let s := tokenFn ctx s
        let idStx := s.stxStack.back
        let s := s.shrinkStack iniSz
        s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.explicitBinder
          [Syntax.mkNodeF SyntaxKindF.binderPrefix .snil,
           Syntax.mkNodeListF SyntaxKindF.nullKind [idStx],
           Syntax.mkNodeF SyntaxKindF.valuePrefix .snil, Syntax.mkNullNodeF .snil])
      else
        match tok with
        | .ident _ _ (.str .anon w) =>
          if Sym.beq w (s% "termination_by") || Sym.beq w (s% "decreasing_by") ||
             Sym.beq w (s% "from") || Sym.beq w (s% "for") ||
             (hasLeadingNewline tok && Nat.beq (peekedTokCol s) 0) then
            s.mkUnexpectedError (s% "end of declaration binders")
          else
            let iniSz := s.stackSize
            let s := tokenFn ctx s
            let idStx := s.stxStack.back
            let s := s.shrinkStack iniSz
            s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.explicitBinder
              [Syntax.mkNodeF SyntaxKindF.binderPrefix .snil,
               Syntax.mkNodeListF SyntaxKindF.nullKind [idStx],
               Syntax.mkNodeF SyntaxKindF.valuePrefix .snil, Syntax.mkNullNodeF .snil])
        | _ => s.mkUnexpectedError (s% "end of declaration binders")
    | none => s.mkUnexpectedError (s% "end of declaration binders")

def manyDeclBinderLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := declSingleBinderFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyDeclBinderLoop ctx s' fuel

/-- Parse zero or more bracketed or bare untyped binders on a declaration signature. -/
def declBindersFn : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  (manyDeclBinderLoop ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Parse optional `: valuePrefix? type` return type annotation on a declaration.
    Pushes `valuePrefix` and `typeOrNull`. Resets `currLineIndent := 0` inside top-level
    declaration types so multi-line col-4 signatures apply cleanly across lines! -/
def optDeclSigTypeFn : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% ":") then
      (symbolFn (s% ":") ctx s).bindState fun s =>
        let s := s.popSyntax -- drop `:`
        (valuePrefixFn ctx s).bindState fun s =>
          if s.hasError then s else
          withPrecFn 0 termFn ctx { s with currLineIndent := 0 }
    else
      let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
      s.pushSyntax (Syntax.mkNullNodeF .snil)

/-- Parse `: valuePrefix? type` (required) on `axiom` / `theorem` / `instance`.
    Pushes `valuePrefix` and `type`. -/
def reqDeclSigTypeFn : ParserFn := fun ctx s =>
  (symbolFn (s% ":") ctx s).bindState fun s =>
    if s.hasError then s else
    let s := s.popSyntax -- drop `:`
    (valuePrefixFn ctx s).bindState fun s =>
      if s.hasError then s else
      withPrecFn 0 termFn ctx { s with currLineIndent := 0 }

/-! ## Inductive Constructors & Structure Fields -/

/-- Cold helper: check if an atom keyword starting with `a..v` starts a top-level command. -/
def isCommandStartAtom (b0 : Nat) (rest : Sym) : Bool :=
  if Nat.beq b0 100 then Sym.beq rest (s% "ef") || Sym.beq rest (s% "eriving")
  else if Nat.beq b0 116 then Sym.beq rest (s% "heorem")
  else if Nat.beq b0 115 then Sym.beq rest (s% "tructure") || Sym.beq rest (s% "ection")
  else if Nat.beq b0 105 then Sym.beq rest (s% "nductive") || Sym.beq rest (s% "nstance") || Sym.beq rest (s% "mport")
  else if Nat.beq b0 97 then Sym.beq rest (s% "bbrev") || Sym.beq rest (s% "xiom")
  else if Nat.beq b0 99 then Sym.beq rest (s% "lass")
  else if Nat.beq b0 101 then Sym.beq rest (s% "nd") || Sym.beq rest (s% "xport")
  else if Nat.beq b0 108 then Sym.beq rest (s% "emma")
  else if Nat.beq b0 109 then Sym.beq rest (s% "utual")
  else if Nat.beq b0 110 then Sym.beq rest (s% "amespace") || Sym.beq rest (s% "oncomputable")
  else if Nat.beq b0 111 then Sym.beq rest (s% "pen") || Sym.beq rest (s% "paque")
  else if Nat.beq b0 112 then Sym.beq rest (s% "rivate") || Sym.beq rest (s% "rotected") || Sym.beq rest (s% "artial")
  else if Nat.beq b0 117 then Sym.beq rest (s% "niverse") || Sym.beq rest (s% "nsafe")
  else if Nat.beq b0 118 then Sym.beq rest (s% "ariable")
  else if Nat.beq b0 64 then Sym.beq rest (s% "[")
  else if Nat.beq b0 35 then Sym.beq rest (s% "merge")
  else false

/-- Cold helper: check if a non-reserved identifier word starts a top-level command
    (Lean 4.37 module headers, notation/macro DSL, Mathlib commands, etc.). -/
def isCommandStartWord (b0 : Nat) (rest : Sym) : Bool :=
  if Nat.beq b0 109 then -- m: map, macro, macro_rules, module, meta, mk_iff_of_inductive_prop
    Sym.beq rest (s% "ap") || Sym.beq rest (s% "acro") || Sym.beq rest (s% "acro_rules") ||
    Sym.beq rest (s% "odule") || Sym.beq rest (s% "eta") || Sym.beq rest (s% "k_iff_of_inductive_prop")
  else if Nat.beq b0 105 then -- i: infixl, infixr, infix, include, initialize*, irreducible_def, init_quot
    Sym.beq rest (s% "nfixl") || Sym.beq rest (s% "nfixr") || Sym.beq rest (s% "nfix") ||
    Sym.beq rest (s% "nclude") || Sym.beq rest (s% "nitialize") ||
    Sym.beq rest (s% "nitialize_simps_projections") || Sym.beq rest (s% "nitialize_simps_projections?") ||
    Sym.beq rest (s% "rreducible_def") || Sym.beq rest (s% "nit_quot")
  else if Nat.beq b0 112 then -- p: prefix, postfix, public, prelude
    Sym.beq rest (s% "refix") || Sym.beq rest (s% "ostfix") ||
    Sym.beq rest (s% "ublic") || Sym.beq rest (s% "relude")
  else if Nat.beq b0 110 then -- n: notation, notation3, nonrec
    Sym.beq rest (s% "otation") || Sym.beq rest (s% "otation3") || Sym.beq rest (s% "onrec")
  else if Nat.beq b0 115 then -- s: syntax, set_option, scoped, simproc*
    Sym.beq rest (s% "yntax") || Sym.beq rest (s% "et_option") || Sym.beq rest (s% "coped") ||
    Sym.beq rest (s% "improc") || Sym.beq rest (s% "improc_decl")
  else if Nat.beq b0 97 then -- a: attribute, alias, assert_not_exists, assert_not_imported, add_decl_doc
    Sym.beq rest (s% "ttribute") || Sym.beq rest (s% "lias") ||
    Sym.beq rest (s% "ssert_not_exists") || Sym.beq rest (s% "ssert_not_imported") ||
    Sym.beq rest (s% "dd_decl_doc")
  else if Nat.beq b0 101 then -- e: example, elab, elab_rules, extend_docs
    Sym.beq rest (s% "xample") || Sym.beq rest (s% "lab") ||
    Sym.beq rest (s% "lab_rules") || Sym.beq rest (s% "xtend_docs")
  else if Nat.beq b0 108 then -- l: local, library_note
    Sym.beq rest (s% "ocal") || Sym.beq rest (s% "ibrary_note")
  else if Nat.beq b0 111 then -- o: omit
    Sym.beq rest (s% "mit")
  else if Nat.beq b0 114 then -- r: recommended_spelling, register_*, run_cmd
    Sym.beq rest (s% "ecommended_spelling") || Sym.beq rest (s% "egister_simp_attr") ||
    Sym.beq rest (s% "egister_option") || Sym.beq rest (s% "egister_linter_set") ||
    Sym.beq rest (s% "egister_builtin_option") || Sym.beq rest (s% "egister_error_explanation") ||
    Sym.beq rest (s% "egister_tactic_extension") || Sym.beq rest (s% "egister_label_attr") ||
    Sym.beq rest (s% "egister_try?_tactic") || Sym.beq rest (s% "egister_grind_attr") ||
    Sym.beq rest (s% "un_cmd")
  else if Nat.beq b0 100 then -- d: deprecated_module, declare_*, dsimproc*, derive_handler
    Sym.beq rest (s% "eprecated_module") || Sym.beq rest (s% "eclare_syntax_cat") ||
    Sym.beq rest (s% "eclare_aesop_rule_sets") || Sym.beq rest (s% "eclare_command_config_elab") ||
    Sym.beq rest (s% "eclare_config_elab") || Sym.beq rest (s% "eclare_simp_like_tactic") ||
    Sym.beq rest (s% "simproc") || Sym.beq rest (s% "simproc_decl") ||
    Sym.beq rest (s% "erive_handler")
  else if Nat.beq b0 116 then -- t: to_dual_*, to_additive_*
    Sym.beq rest (s% "o_dual_for") || Sym.beq rest (s% "o_dual_name_hint") ||
    Sym.beq rest (s% "o_dual_insert_cast") || Sym.beq rest (s% "o_additive_do_translate") ||
    Sym.beq rest (s% "o_additive_dont_translate") || Sym.beq rest (s% "o_additive_relevant_arg") ||
    Sym.beq rest (s% "o_additive_reorder") || Sym.beq rest (s% "o_additive_change_numeral")
  else if Nat.beq b0 117 then -- u: universes, unif_hint
    Sym.beq rest (s% "niverses") || Sym.beq rest (s% "nif_hint")
  else if Nat.beq b0 103 then -- g: grind_pattern, gen_injective_theorems
    Sym.beq rest (s% "rind_pattern") || Sym.beq rest (s% "en_injective_theorems") ||
    Sym.beq rest (s% "en_injective_theorems%")
  else if Nat.beq b0 98 then -- b: builtin_*
    Sym.beq rest (s% "uiltin_initialize") || Sym.beq rest (s% "uiltin_syntax") ||
    Sym.beq rest (s% "uiltin_macro") || Sym.beq rest (s% "uiltin_macro_rules") ||
    Sym.beq rest (s% "uiltin_elab") || Sym.beq rest (s% "uiltin_elab_rules") ||
    Sym.beq rest (s% "uiltin_simproc") || Sym.beq rest (s% "uiltin_dsimproc") ||
    Sym.beq rest (s% "uiltin_simproc_decl") || Sym.beq rest (s% "uiltin_dsimproc_decl")
  else if Nat.beq b0 99 then -- c: copy_metadata
    Sym.beq rest (s% "opy_metadata")
  else false

/-- Check if the next token starts a new top-level command (O(1) first-byte dispatch!). -/
def isCommandStart (tok : Stx) : Bool :=
  match tok with
  | .atom _ (.cons b0 rest) =>
    if (Nat.ble 97 b0 && Nat.ble b0 118) || Nat.beq b0 64 || Nat.beq b0 35 then
      if Nat.beq b0 35 && Sym.isEmpty rest then true -- `#check`, `#adaptation_note`, `#guard_msgs`, etc.
      else isCommandStartAtom b0 rest
    else false
  | .ident _ _ (.str .anon (.cons b0 rest)) =>
    if Nat.ble 97 b0 && Nat.ble b0 117 then
      isCommandStartWord b0 rest
    else false
  | _ => false

/-- True if `tok` is a declaration/command keyword that CANNOT be a structure field name
    after a `private`/`protected`/`@[...]` modifier! -/
def isUnambiguousDeclOrCmdAfterMod (tok : Stx) : Bool :=
  match tok with
  | .atom _ kw =>
    Sym.beq kw (s% "def") || Sym.beq kw (s% "theorem") || Sym.beq kw (s% "lemma") ||
    Sym.beq kw (s% "abbrev") || Sym.beq kw (s% "axiom") || Sym.beq kw (s% "opaque") ||
    Sym.beq kw (s% "instance") || Sym.beq kw (s% "inductive") || Sym.beq kw (s% "structure") ||
    Sym.beq kw (s% "class") || Sym.beq kw (s% "section") || Sym.beq kw (s% "namespace") ||
    Sym.beq kw (s% "end") || Sym.beq kw (s% "import") || Sym.beq kw (s% "variable") ||
    Sym.beq kw (s% "universe") || Sym.beq kw (s% "open") || Sym.beq kw (s% "mutual") ||
    Sym.beq kw (s% "deriving") || Sym.beq kw (s% "export")
  | .ident _ _ (.str .anon w) =>
    Sym.beq w (s% "example") || Sym.beq w (s% "attribute") || Sym.beq w (s% "alias") ||
    Sym.beq w (s% "notation") || Sym.beq w (s% "notation3") || Sym.beq w (s% "infix") ||
    Sym.beq w (s% "infixl") || Sym.beq w (s% "infixr") || Sym.beq w (s% "prefix") ||
    Sym.beq w (s% "postfix") || Sym.beq w (s% "macro") || Sym.beq w (s% "macro_rules") ||
    Sym.beq w (s% "syntax") || Sym.beq w (s% "elab") || Sym.beq w (s% "elab_rules") ||
    Sym.beq w (s% "initialize") || Sym.beq w (s% "builtin_initialize") ||
    Sym.beq w (s% "irreducible_def") || Sym.beq w (s% "set_option") ||
    Sym.beq w (s% "assert_not_exists") || Sym.beq w (s% "include") || Sym.beq w (s% "omit")
  | _ => false

/-- Parse a single inductive constructor `| [private|protected] ctorName binders* [: type]`. -/
def ctorDeclFn : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize
    (symbolFn (s% "|") ctx s).bindState fun s =>
      if s.hasError then s else
      -- Optional `private` / `protected` modifier on constructor
      let s := bindPeek ctx s fun mt? s =>
        if tokIsAtom mt? (s% "private") || tokIsAtom mt? (s% "protected") then
          (tokenFn ctx s).popSyntax
        else s
      -- Constructor name: identifier OR reserved keyword (e.g. `| namespace (ns : Name)` in `Init/Prelude.lean:5135`!)
      let sName := bindPeek ctx s fun nt? s =>
        match nt? with
        | some (.atom info kw) =>
          if Sym.beq kw (s% "|") || Sym.beq kw (s% ":") || Sym.beq kw (s% ":=") then
            s.mkUnexpectedError (s% "expected constructor name")
          else
            let s1 := (tokenFn ctx s).popSyntax
            s1.pushSyntax (Syntax.mkIdentF info kw (FName.simple kw))
        | _ => identFn ctx s
      sName.bindState fun s =>
        if s.hasError then s else
        (declBindersFn ctx s).bindState fun s =>
          if s.hasError then s else
          (optDeclSigTypeFn ctx s).bindState fun s =>
            if s.hasError then s else
            s.mkNode SyntaxKindF.ctorDecl iniSz

/-- Parse an optional `deriving C1, C2` clause at the end of an `inductive` or `structure`. -/
def optDerivingFn : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% "deriving") then
      -- Guard against a following top-level `deriving instance ... for ...` command!
      let iniSz := s.stackSize
      let iniPos := s.pos
      let iniBytes := s.remBytes
      let s1 := (symbolFn (s% "deriving") ctx s).popSyntax
      bindPeek ctx s1 fun nt? s1 =>
        if tokIsAtom nt? (s% "instance") then
          (s1.restore iniSz iniPos iniBytes).pushSyntax (Syntax.mkNullNodeF .snil)
        else
          sepBy1IdentCommaFn ctx s1
    else
      s.pushSyntax (Syntax.mkNullNodeF .snil)

/-- True if `tok` is a modifier that may precede a structure/class field (`protected`, `private`,
    `public`, `noncomputable`, `@[...]`). -/
def isFieldModifierStart (tok : Stx) : Bool :=
  stxIsAtom tok (s% "protected") || stxIsAtom tok (s% "private") ||
  stxIsAtom tok (s% "noncomputable") || stxIsAtom tok (s% "@[") ||
  stxIsWord tok (s% "public")

/-- Parse a single structure/class field declaration:
    - `(@[shared] field1 field2 : Type [:= default])` or `{...}` or `[...]`
    - `[protected|private|@[...]] field1 [binders*] : Type [:= default]`
    - `[protected|private] parentField [binders*] := default` (parent default override!). -/
def structFieldDeclFn : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    match tok? with
    | none => s.mkEOIError [(s% "field declaration")]
    | some tok =>
      -- NOTE: `map` is a very common structure/class field name (`Functor.map`, `Category.map`),
      -- NEVER a top-level Ix `map Name := #hash` command inside a structure/class body!
      if Syntax.getAtomSym tok == (s% "|") ||
         (isCommandStart tok && !isFieldModifierStart tok && !stxIsWord tok (s% "map")) then
        s.mkUnexpectedError (s% "end of structure fields")
      else
        let iniSz := s.stackSize
        let iniPos := s.pos
        let iniBytes := s.remBytes
        if stxIsAtom (tok) (s% "(") || stxIsAtom (tok) (s% "{") || stxIsAtom (tok) (s% "[") then
          let closeSym :=
            if Syntax.getAtomSym tok == (s% "(") then (s% ")")
            else if Syntax.getAtomSym tok == (s% "[") then (s% "]")
            else (s% "}")
          (tokenFn ctx s).bindState fun s =>
          (fieldPrefixFn false ctx s).bindState fun s =>
            if s.hasError then s else
            (many1IdentFn ctx s).bindState fun s =>
              if s.hasError then s else
              (symbolFn (s% ":") ctx s).bindState fun s =>
                if s.hasError then s else
                let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                (withPrecFn 0 termFn ctx s).bindState fun s =>
                (optionalFn (seqFn (symbolFn (s% ":=")) (withPrecFn 0 termFn)) ctx s).bindState fun s =>
                (symbolFn closeSym ctx s).bindState fun s =>
                  s.mkNode SyntaxKindF.fieldDecl iniSz
        else
          -- Try substructural field mode `@[shared]` / `@[erased]` first (preserving exact AST!)
          let sFieldPref :=
            if stxIsAtom tok (s% "@[") then fieldPrefixFn true ctx s
            else s.pushSyntax (Syntax.mkNodeF SyntaxKindF.binderPrefix .snil)
          if sFieldPref.hasError then sFieldPref else
          let consumedModeAttr := stxIsAtom tok (s% "@[") && !Nat.beq sFieldPref.pos iniPos
          let sAfterMods :=
            if consumedModeAttr then sFieldPref
            else
              -- Consume optional `protected` / `private` / `public` / `@[...]` modifiers and check
              -- whether a top-level declaration keyword follows (backtracking cleanly if so!).
              let sClean := if stxIsAtom tok (s% "@[") then sFieldPref.restore iniSz iniPos iniBytes else s
              let mSz := sClean.stackSize
              let sMods := declModifiersLoop ctx sClean 16
              if sMods.hasError then sMods.restore iniSz iniPos iniBytes
              else
                let (afterTok?, sMods) := peekToken ctx sMods
                match afterTok? with
                | none => (sMods.restore iniSz iniPos iniBytes).mkUnexpectedError (s% "end of structure fields")
                | some atok =>
                  if isUnambiguousDeclOrCmdAfterMod atok || stxIsAtom atok (s% "|") then
                    (sMods.restore iniSz iniPos iniBytes).mkUnexpectedError (s% "end of structure fields")
                  else
                    (sMods.shrinkStack mSz).pushSyntax (Syntax.mkNodeF SyntaxKindF.binderPrefix .snil)
          if sAfterMods.hasError then sAfterMods else
          (many1IdentFn ctx sAfterMods).bindState fun s =>
            if s.hasError then s else
            -- Optional field binders `(x : T)` before `:` or `:=`
            let bSz := s.stackSize
            let sB := manyBracketedBinderFn (termStep parseFuel) ctx s
            let s := if sB.hasError then s else sB.shrinkStack bSz
            bindPeek ctx s fun sep? s =>
              if tokIsAtom sep? (s% ":=") then
                -- Parent field default override (`nsmul := nsmulRec`) without `: Type`!
                let s := s.pushSyntax (Syntax.mkSimpleAtomF (s% ":"))
                let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                let s := s.pushSyntax (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")])
                (optionalFn (seqFn (symbolFn (s% ":=")) (withPrecFn 0 termFn)) ctx s).bindState fun s =>
                  s.mkNode SyntaxKindF.fieldDecl iniSz
              else
                (symbolFn (s% ":") ctx s).bindState fun s =>
                  if s.hasError then s else
                  let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.valuePrefix .snil)
                  (withPrecFn 0 termFn ctx s).bindState fun s =>
                  (optionalFn (seqFn (symbolFn (s% ":=")) (withPrecFn 0 termFn)) ctx s).bindState fun s =>
                    s.mkNode SyntaxKindF.fieldDecl iniSz

/-- First-order zero-or-more `ctorDeclFn` loop. -/
def manyCtorDeclLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := ctorDeclFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyCtorDeclLoop ctx s' fuel

def manyCtorDeclFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manyCtorDeclLoop ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order zero-or-more `structFieldDeclFn` loop. -/
def manyStructFieldDeclLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := structFieldDeclFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyStructFieldDeclLoop ctx s' fuel

def manyStructFieldDeclFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manyStructFieldDeclLoop ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-! ## Top-Level Command Parser -/

/-- Parse a single `where` helper binding (supporting `@[...]`, `private`, `protected`,
    `noncomputable`, `partial`, `map`, and doc comments before each helper!). -/
def whereItemFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iSz := s.stackSize
  let iniPos := s.pos
  let iniBytes := s.remBytes
  let st := (optionalFn (symbolFn (s% "|")) ctx s).popSyntax
  bindPeek ctx st fun nextTok? st =>
    match nextTok? with
    | none => (st.restore iSz iniPos iniBytes).mkUnexpectedError (s% "end of where block")
    | some t =>
      if isCommandStart t && !isFieldModifierStart t && !stxIsWord t (s% "map") then
        (st.restore iSz iniPos iniBytes).mkUnexpectedError (s% "end of where block")
      else
        -- Consume optional `@[...]` / `private` / `protected` / `noncomputable` modifiers and
        -- backtrack cleanly if a top-level declaration keyword follows!
        let stAfterMods :=
          if isFieldModifierStart t then
            let mSz := st.stackSize
            let sMods := declModifiersLoop ctx st 16
            if sMods.hasError then sMods.restore iSz iniPos iniBytes
            else
              let (afterTok?, sMods) := peekToken ctx sMods
              match afterTok? with
              | none => (sMods.restore iSz iniPos iniBytes).mkUnexpectedError (s% "end of where block")
              | some atok =>
                if isUnambiguousDeclOrCmdAfterMod atok then
                  (sMods.restore iSz iniPos iniBytes).mkUnexpectedError (s% "end of where block")
                else sMods.shrinkStack mSz
          else st
        if stAfterMods.hasError then stAfterMods else
        let st := binderPrefixFn ctx stAfterMods
        let st := identFn ctx st
        if st.hasError then st else
        let st := manySimpleOrBracketedBinderFn (termStep parseFuel) ctx st
        let st := optionalFn (fun c2 st2 =>
          let st2 := symbolFn (s% ":") c2 st2
          if st2.hasError then st2 else
          let st2 := valuePrefixFn c2 st2
          if st2.hasError then st2 else
          withPrecFn 0 termFn c2 st2) ctx st
        if st.hasError then st else
        bindPeek ctx st fun rhsTok? st =>
          let stAfterRhs :=
            if tokIsAtom (rhsTok?) (s% "|") then
              let st := st.pushSyntax (Syntax.mkSimpleAtomF (s% ":="))
              many1MatchAltFn (termStep parseFuel) ctx st
            else
              let st := symbolFn (s% ":=") ctx st
              if st.hasError then st else withPrecFn 0 termFn ctx st
          stAfterRhs.mkNode SyntaxKindF.nullKind iSz

def manyWhereItemLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := whereItemFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyWhereItemLoop ctx s' fuel

def many1WhereItemFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := whereItemFn ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyWhereItemLoop ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Monomorphic helper: wrap `bodyStx` in nested `letRecTerm` nodes for `where` items. -/
def wrapWhereItems (bodyStx : Stx) : List Stx → Stx
  | [] => bodyStx
  | item :: rest =>
    let accBody := wrapWhereItems bodyStx rest
    let bPref     := Syntax.getArg item 0
    let idStx     := Syntax.getArg item 1
    let binders   := Syntax.getArg item 2
    let optTy     := Syntax.getArg item 3
    let colEq     := Syntax.getArg item 4
    let valOrAlts := Syntax.getArg item 5
    Syntax.mkNodeListF SyntaxKindF.letRecTerm
      [Syntax.mkSimpleAtomF (s% "let"), Syntax.mkSimpleAtomF (s% "rec"),
        bPref, idStx, binders, optTy, colEq, valOrAlts, Syntax.mkNullNodeF .snil, accBody]

/-- Parse an optional `where` block at the end of a `def`/`theorem`, wrapping the body
    on top of the syntax stack in nested `SyntaxKindF.letRecTerm` nodes (and also handling
    Lean 4 `where finally <tacSeq>` proof obligation blocks!). -/
def optWhereClauseFn : ParserFn := fun ctx s =>
  bindPeek ctx s fun tok? s =>
    if tokIsAtom (tok?) (s% "where") then
      (symbolFn (s% "where") ctx s).bindState fun s =>
        let s := s.popSyntax -- drop `where`
        bindPeek ctx s fun afterW? s =>
          if tokIsWord afterW? (s% "finally") then
            let fSz := s.stackSize
            let s1 := (tokenFn ctx s).popSyntax
            let s2 := tacticSeqStep (termStep parseFuel) parseFuel ctx s1
            if s2.hasError then s2 else s2.shrinkStack fSz
          else
            (many1WhereItemFn ctx s).bindState fun s =>
              if s.hasError then s else
              let itemsNull := s.stxStack.back
              let s := s.popSyntax
              let bodyStx := s.stxStack.back
              let s := s.popSyntax
              let wrappedBody := wrapWhereItems bodyStx (Syntax.getArgs itemsNull).toList
              s.pushSyntax wrappedBody
    else
s

/-- Parse items of a `notation`, `syntax`, or `macro` pattern until `=>`, `↦`, or trailing `: cat`.
    Structurally recursive on `fuel : Nat`. -/
def parseNotationItemsLoop : Nat → IxParserContext → ParserState → ParserState
  | 0, _, s => s
  | fuel + 1, ctx, s =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | none => s
      | some (.atom _ sym) =>
        if Sym.beq sym (s% "=>") || Sym.beq sym (s% "↦") then s
        else if Sym.beq sym (s% ":") then
          (symbolFn (s% ":") ctx s).bindState fun s =>
            let s := s.popSyntax
            (identFn ctx s).bindState fun s =>
              if s.hasError then s else s.popSyntax
        else if Sym.beq sym (s% "(") then
          let pSz := s.stackSize
          (symbolFn (s% "(") ctx s).bindState fun s =>
            let s := s.popSyntax
            (identFn ctx s).bindState fun s =>
              if s.hasError then s else
              (optionalFn (seqFn (symbolFn (s% ":")) (orelseFn numLitFn identFn)) ctx s).bindState fun s =>
                let s := s.popSyntax
                (symbolFn (s% ")") ctx s).bindState fun s =>
                  if s.hasError then s else
                  let idStx := s.stxStack.getD pSz
                  let s := s.shrinkStack pSz
                  let s := s.pushSyntax idStx
                  parseNotationItemsLoop fuel ctx s
        else s
      | some (.node _ k _) =>
        if k == SyntaxKindF.strLit then
          (tokenFn ctx s).bindState fun s =>
            parseNotationItemsLoop fuel ctx s
        else
          s
      | some (.ident ..) =>
        let iSz := s.stackSize
        (identFn ctx s).bindState fun s =>
          bindPeek ctx s fun next? s =>
            if tokIsAtom (next?) (s% ":") then
              let afterColonAttempt : ParserFn := fun c st =>
                (symbolFn (s% ":") c st).bindState fun st =>
                  let st := st.popSyntax
                  (orelseFn numLitFn identFn c st).bindState fun st =>
                    if st.hasError then st else
                    let isNumPrec := Syntax.isOfKindF st.stxStack.back SyntaxKindF.numLit
                    bindPeek c st fun afterCat? st =>
                      -- Only treat `: cat =>` as trailing category when `cat` is an identifier, NOT `:0 =>`!
                      if !isNumPrec && (tokIsAtom (afterCat?) (s% "=>") || tokIsAtom (afterCat?) (s% "↦")) then
                        st.mkUnexpectedError (s% "trailing category")
                      else
                        st.mkNode SyntaxKindF.nullKind iSz
              let plainVar : ParserFn := fun _ st => st
              (tryOrElseFn afterColonAttempt plainVar ctx s).bindState fun s =>
                parseNotationItemsLoop fuel ctx s
            else
              parseNotationItemsLoop fuel ctx s
      | _ => s

/-- Parse optional `termination_by ...` and/or `decreasing_by ...` clauses on `def`/`theorem`/`instance`. -/
def optTerminationClauseFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let s1 := bindPeek ctx s fun tok? s =>
    if tokIsWord tok? (s% "termination_by") then
      let tSz := s.stackSize
      let s := (tokenFn ctx s).popSyntax
      -- Skip optional `structural` or bound vars + `=>` before measure term
      let s := bindPeek ctx s fun nt? s =>
        if tokIsWord nt? (s% "structural") then (tokenFn ctx s).popSyntax else s
      let s := withPrecFn 0 termFn ctx s
      if s.hasError then s else
      bindPeek ctx s fun aTok? s =>
        if tokIsAtom aTok? (s% "=>") || tokIsAtom aTok? (s% "↦") then
          let s := (tokenFn ctx s).popSyntax
          let s := withPrecFn 0 termFn ctx s
          if s.hasError then s else s.shrinkStack tSz
        else s.shrinkStack tSz
    else s
  if s1.hasError then s1 else
  bindPeek ctx s1 fun tok? s1 =>
    if tokIsWord tok? (s% "decreasing_by") then
      let dSz := s1.stackSize
      let s := (tokenFn ctx s1).popSyntax
      let s := tacticSeqStep (termStep parseFuel) parseFuel ctx s
      if s.hasError then s else s.shrinkStack dSz
    else s1

/-- Skip optional `(name := ...)`, `(priority := ...)`, `(kind := ...)` parenthesized options
    on `notation`, `syntax`, `macro`, `infix*`, `instance`, etc. -/
def skipParenCommandOptsLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      if tokIsAtom tok? (s% "(") then
        let iniSz := s.stackSize
        let iniPos := s.pos
        let iniBytes := s.remBytes
        let s1 := tokenFn ctx s
        let s2 := identFn ctx s1
        if s2.hasError then s2.restore iniSz iniPos iniBytes
        else
          let s3 := symbolFn (s% ":=") ctx s2
          if s3.hasError then s3.restore iniSz iniPos iniBytes
          else
            let s4 := withPrecFn 0 termFn ctx s3
            if s4.hasError then s4.restore iniSz iniPos iniBytes
            else
              let s5 := symbolFn (s% ")") ctx s4
              if s5.hasError then s5.restore iniSz iniPos iniBytes
              else skipParenCommandOptsLoop ctx (s5.shrinkStack iniSz) fuel
      else s

/-- Helper: build a `SyntaxKindF.structInst` node from a `nullKind` list of `instanceFieldAssignFn`
    nodes (for `def ... where` / `abbrev ... where` / `theorem ... where`). -/
def normWhereFieldAssigns : List Stx → List Stx
  | [] => []
  | fa :: rest =>
    let fId := Syntax.getArg fa 0
    let fBinders := Syntax.getArg fa 1
    let fRhs := Syntax.getArg fa 3
    let rhsTerm :=
      if (Syntax.getArgs fBinders).isEmpty then fRhs
      else Syntax.mkNodeListF SyntaxKindF.funTerm
        [Syntax.mkSimpleAtomF (s% "fun"), fBinders, Syntax.mkSimpleAtomF (s% "=>"), fRhs]
    let norm := Syntax.mkNodeListF SyntaxKindF.structFieldAssign
      [fId, Syntax.mkSimpleAtomF (s% ":="), rhsTerm]
    norm :: normWhereFieldAssigns rest

/-- First-order `instance ... where` / `def ... where` field assignment item (guarded against
    top-level commands and supporting optional `|`, binders, `:= term`, or `| pat => rhs`). -/
def instanceFieldAssignFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  bindPeek ctx s fun tok? s =>
    match tok? with
    | none => s.mkUnexpectedError (s% "end of where fields")
    | some tok =>
      if (isCommandStart tok && !stxIsAtom tok (s% "|") && !stxIsWord tok (s% "map")) ||
         stxIsAtom tok (s% "where") || stxIsWord tok (s% "termination_by") ||
         stxIsWord tok (s% "decreasing_by") then
        s.mkUnexpectedError (s% "end of where fields")
      else
        let fSz := s.stackSize
        let iniPos := s.pos
        let iniBytes := s.remBytes
        let st := (optionalFn (symbolFn (s% "|")) ctx s).popSyntax
        let st := identFn ctx st
        if st.hasError then st.restore fSz iniPos iniBytes |>.mkUnexpectedError (s% "end of where fields")
        else
        let st := manySimpleOrBracketedBinderFn (termStep parseFuel) ctx st
        bindPeek ctx st fun sep? st =>
          if tokIsAtom sep? (s% "|") then
            -- Pattern-matching field `field x | p1 => e1 | p2 => e2`
            let st := st.pushSyntax (Syntax.mkSimpleAtomF (s% ":="))
            let st := many1MatchAltFn (termStep parseFuel) ctx st
            if st.hasError then st else
            let altsNode := st.stxStack.back
            let st := st.popSyntax
            let matchNode := Syntax.mkNodeListF SyntaxKindF.matchTerm
              [Syntax.mkSimpleAtomF (s% "match"),
               Syntax.mkNodeListF SyntaxKindF.nullKind [Syntax.mkSimpleIdentF (FName.simple (s% "_x"))],
               Syntax.mkSimpleAtomF (s% "with"), altsNode]
            (st.pushSyntax matchNode).mkNode SyntaxKindF.structFieldAssign fSz
          else
            let st := symbolFn (s% ":=") ctx st
            if st.hasError then st else
            -- Optional Lean 4.37 `:= private ...` body visibility modifier (`Init/Data/Option/Basic.lean:501`)
            let st := bindPeek ctx st fun p? st =>
              if tokIsAtom p? (s% "private") then (tokenFn ctx st).popSyntax else st
            let st := withPrecFn 0 termFn ctx st
            st.mkNode SyntaxKindF.structFieldAssign fSz

def manyInstanceFieldAssignLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := instanceFieldAssignFn ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyInstanceFieldAssignLoop ctx s' fuel

def manyInstanceFieldAssignFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (manyInstanceFieldAssignLoop ctx s parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Parse a `def`, `abbrev`, `theorem`/`lemma`, or `opaque` declaration after its modifiers.
    Supports `:= body [where helpers]`, `| pat => rhs [where helpers]`, `where field := val ...`,
    and optional `termination_by` / `decreasing_by` clauses! -/
def parseValueDecl (kind : FName) : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize - 1 -- include the already-pushed `modifiers` node
    (tokenFn ctx s).bindState fun s =>       -- consume keyword (`def`, `theorem`, etc.)
    (declIdFn ctx s).bindState fun s =>
      if s.hasError then s else
      (declBindersFn ctx s).bindState fun s =>
        if s.hasError then s else
        (optDeclSigTypeFn ctx s).bindState fun s =>
          if s.hasError then s else
          bindPeek ctx s fun tok? s =>
            if tokIsAtom (tok?) (s% ":=") then
              (symbolFn (s% ":=") ctx s).bindState fun s =>
              -- Optional Lean 4.37 `:= private ...` body visibility modifier
              let s := bindPeek ctx s fun p? s =>
                if tokIsAtom p? (s% "private") then (tokenFn ctx s).popSyntax else s
              (withPrecFn 0 termFn ctx s).bindState fun s =>
                if s.hasError then s else
                (optTerminationClauseFn ctx s).bindState fun s =>
                  if s.hasError then s else
                  (optWhereClauseFn ctx s).bindState fun s =>
                    if s.hasError then s else
                    (optTerminationClauseFn ctx s).bindState fun s =>
                      if s.hasError then s else
                      let s := (optDerivingFn ctx s).popSyntax
                      s.mkNode kind iniSz
            else if tokIsAtom (tok?) (s% "where") then
              -- Structure-value definition `def Foo (x : A) : Struct where f := v ...`
              (symbolFn (s% "where") ctx s).bindState fun s =>
                let s := s.popSyntax
                (manyInstanceFieldAssignFn ctx s).bindState fun s =>
                  if s.hasError then s else
                  let fieldsNull := s.stxStack.back
                  let s := s.popSyntax
                  let normAssigns := normWhereFieldAssigns (Syntax.getArgs fieldsNull).toList
                  let structLit := Syntax.mkNodeListF SyntaxKindF.structInst
                    [Syntax.mkSimpleAtomF (s% "{"), Syntax.mkNullNodeF .snil,
                     Syntax.mkNodeListF SyntaxKindF.nullKind normAssigns, Syntax.mkSimpleAtomF (s% "}")]
                  let s := (s.pushSyntax (Syntax.mkSimpleAtomF (s% ":="))).pushSyntax structLit
                  (optTerminationClauseFn ctx s).bindState fun s =>
                    if s.hasError then s else
                    (optWhereClauseFn ctx s).bindState fun s =>
                      if s.hasError then s else
                      let s := (optDerivingFn ctx s).popSyntax
                      s.mkNode kind iniSz
            else if tokIsAtom (tok?) (s% "|") then
              -- Pattern-matching definition `def f : Nat → Nat | 0 => 1 | n => n`
              (many1MatchAltFn (termStep parseFuel) ctx s).bindState fun s =>
                if s.hasError then s else
                (optTerminationClauseFn ctx s).bindState fun s =>
                  if s.hasError then s else
                  (optWhereClauseFn ctx s).bindState fun s =>
                    if s.hasError then s else
                    (optTerminationClauseFn ctx s).bindState fun s =>
                      s.mkNode kind iniSz
            else if kind == SyntaxKindF.opaqueDecl then
              -- Bodyless `opaque foo : T` (common in `Init`)
              let s := (s.pushSyntax (Syntax.mkSimpleAtomF (s% ":="))).pushSyntax
                (Syntax.mkNodeListF SyntaxKindF.holeTerm [Syntax.mkSimpleAtomF (s% "_")])
              s.mkNode kind iniSz
            else
              (symbolFn (s% ":=") ctx s).bindState fun s =>
                s.mkNode kind iniSz

/-- Parse an `axiom` declaration after its modifiers. -/
def parseAxiomDecl : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize - 1
    (tokenFn ctx s).bindState fun s => -- consume `axiom`
    (declIdFn ctx s).bindState fun s =>
      if s.hasError then s else
      (declBindersFn ctx s).bindState fun s =>
        if s.hasError then s else
        (reqDeclSigTypeFn ctx s).bindState fun s =>
          s.mkNode SyntaxKindF.axiomDecl iniSz

/-- Parse an `instance` declaration after its modifiers:
    `instance [(priority := ...)] [name?] binders* : Class args (:= body | where field := val ... | | pat => ...)`. -/
def parseInstanceDecl : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize - 1
    (tokenFn ctx s).bindState fun s => -- consume `instance`
    (skipParenCommandOptsLoop ctx s 4).bindState fun s =>
      bindPeek ctx s fun tok? s =>
        let sAfterId := match tok? with
          | some (.ident ..) => declIdFn ctx s
          | _ =>
            let s := s.pushSyntax (Syntax.mkSimpleIdentF FName.anon)
            s.pushSyntax (Syntax.mkNodeF SyntaxKindF.univParamsKind .snil)
        sAfterId.bindState fun s =>
          if s.hasError then s else
          (declBindersFn ctx s).bindState fun s =>
            if s.hasError then s else
            (reqDeclSigTypeFn ctx s).bindState fun s =>
              if s.hasError then s else
              bindPeek ctx s fun bodyTok? s =>
                if tokIsAtom (bodyTok?) (s% "where") then
                  (symbolFn (s% "where") ctx s).bindState fun s =>
                    (manyInstanceFieldAssignFn ctx s).bindState fun s =>
                      if s.hasError then s else
                      (optTerminationClauseFn ctx s).bindState fun s =>
                        s.mkNode SyntaxKindF.instanceDecl iniSz
                else if tokIsAtom (bodyTok?) (s% "|") then
                  (many1MatchAltFn (termStep parseFuel) ctx s).bindState fun s =>
                    if s.hasError then s else
                    let alts := s.stxStack.back
                    let s := s.popSyntax
                    let s := (s.pushSyntax (Syntax.mkSimpleAtomF (s% ":="))).pushSyntax
                      (Syntax.mkNodeListF SyntaxKindF.matchTerm
                        [Syntax.mkSimpleAtomF (s% "match"),
                         Syntax.mkNodeListF SyntaxKindF.nullKind [Syntax.mkSimpleIdentF (FName.simple (s% "_x"))],
                         Syntax.mkSimpleAtomF (s% "with"), alts])
                    s.mkNode SyntaxKindF.instanceDecl iniSz
                else
                  (symbolFn (s% ":=") ctx s).bindState fun s =>
                  (withPrecFn 0 termFn ctx s).bindState fun s =>
                    if s.hasError then s else
                    (optTerminationClauseFn ctx s).bindState fun s =>
                      if s.hasError then s else
                      (optWhereClauseFn ctx s).bindState fun s =>
                        s.mkNode SyntaxKindF.instanceDecl iniSz

/-- Parse an `inductive` declaration after its modifiers. -/
def parseInductiveDecl : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize - 1
    (tokenFn ctx s).bindState fun s => -- consume `inductive`
    (declIdFn ctx s).bindState fun s =>
      if s.hasError then s else
      (declBindersFn ctx s).bindState fun s =>
        if s.hasError then s else
        (optDeclSigTypeFn ctx s).bindState fun s =>
          if s.hasError then s else
          (optionalFn (symbolFn (s% "where")) ctx s).bindState fun s =>
            let s := s.popSyntax -- drop optional `where` wrapper
            (manyCtorDeclFn ctx s).bindState fun s =>
              if s.hasError then s else
              -- Optional Lean 4 computed fields (`inductive Name where ... with @[computed_field] ...`)
              let s := bindPeek ctx s fun wt? s =>
                if tokIsAtom wt? (s% "with") then
                  let wSz := s.stackSize
                  let s1 := (tokenFn ctx s).popSyntax
                  -- Consume computed field declarations until `deriving` or col-0 command start
                  let rec skipComputedFields : Nat → ParserState → ParserState
                    | 0, st => st
                    | k + 1, st =>
                      bindPeek ctx st fun tk? st =>
                        match tk? with
                        | none => st
                        | some tk =>
                          if hasLeadingNewline tk && Nat.beq (peekedTokCol st) 0 && isCommandStart tk then st
                          else if stxIsAtom tk (s% "deriving") then st
                          else skipComputedFields k (tokenFn ctx st).popSyntax
                  (skipComputedFields 512 s1).shrinkStack wSz
                else s
              (optDerivingFn ctx s).bindState fun s =>
                s.mkNode SyntaxKindF.inductiveDecl iniSz

/-- Parse one parent item in `structure ... extends P1, toFoo : P2`. -/
def extendsParentItemFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let namedParent : ParserFn := fun c st =>
    let pSz := st.stackSize
    let st := identFn c st
    if st.hasError then st else
    let st := symbolFn (s% ":") c st
    if st.hasError then st else
    withPrecFn 0 termFn c (st.shrinkStack pSz)
  tryOrElseFn namedParent (withPrecFn 0 termFn) ctx s

def sepByExtendsParentLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let sepIniSz := s.stackSize
    let sepIniPos := s.pos
    let sepIniBytes := s.remBytes
    let sSep := symbolFn (s% ",") ctx s
    if sSep.hasError then
      if Nat.beq sSep.pos sepIniPos then sSep.restore sepIniSz sepIniPos sepIniBytes else sSep
    else
      let sElem := extendsParentItemFn ctx (sSep.shrinkStack sepIniSz)
      if sElem.hasError then sElem
      else sepByExtendsParentLoop ctx sElem fuel

def sepBy1ExtendsParentFn (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := extendsParentItemFn ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (sepByExtendsParentLoop ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Parse a `structure` or `class` declaration after its modifiers (also handles `class inductive`!). -/
def parseStructureOrClassDecl (kind : FName) : ParserFn := fun ctx s =>
  s.bindState fun s =>
    let iniSz := s.stackSize - 1
    (tokenFn ctx s).bindState fun s => -- consume `structure` or `class`
      bindPeek ctx s fun afterKw? s =>
        if kind == SyntaxKindF.classDecl && tokIsAtom afterKw? (s% "inductive") then
          -- `class inductive Foo ... where | ...`
          let s := s.popSyntax -- pop `class` atom so `parseInductiveDecl` sees `modifiers` right below
          parseInductiveDecl ctx s
        else
          (declIdFn ctx s).bindState fun s =>
            if s.hasError then s else
            (declBindersFn ctx s).bindState fun s =>
              if s.hasError then s else
              -- Optional `extends P1, toP2 : P2`
              bindPeek ctx s fun extTok? s =>
                let sAfterExt :=
                  if tokIsAtom (extTok?) (s% "extends") || tokIsAtom (extTok?) (s% "extending") then
                    (tokenFn ctx s).bindState fun s =>
                      let s := s.popSyntax
                      sepBy1ExtendsParentFn ctx s
                  else
                    s.pushSyntax (Syntax.mkNullNodeF .snil)
                sAfterExt.bindState fun s =>
                  if s.hasError then s else
                  (optDeclSigTypeFn ctx s).bindState fun s =>
                    if s.hasError then s else
                    -- Also support `: Prop extends P1, P2` (type annotation BEFORE `extends`!)
                    let sAfterPostExt := bindPeek ctx s fun postExt? s =>
                      if tokIsAtom postExt? (s% "extends") || tokIsAtom postExt? (s% "extending") then
                        let s := (tokenFn ctx s).popSyntax
                        let s := sepBy1ExtendsParentFn ctx s
                        if s.hasError then s else
                        -- Move `postExtParents` into the `extends` slot (2 positions below `valPref`, `optTy`)
                        match s.stxStack.rev with
                        | postExt :: optTy :: valPref :: _ :: restRev =>
                          let newStack : SyntaxStack := ⟨optTy :: valPref :: postExt :: restRev, Nat.sub s.stxStack.len 1⟩
                          ⟨newStack, s.lhsPrec, s.pos, s.remBytes, s.cache, s.errorMsg, s.lastTokStop, s.currLineIndent⟩
                        | _ => s
                      else s
                    sAfterPostExt.bindState fun s =>
                    if s.hasError then s else
                    bindPeek ctx s fun whereTok? s =>
                      let sAfterBody :=
                        if tokIsAtom (whereTok?) (s% "where") || tokIsAtom (whereTok?) (s% ":=") then
                          (tokenFn ctx s).bindState fun s =>
                            let s := s.popSyntax
                            let customCtorAttempt : ParserFn := fun c st =>
                              let st := bindPeek c st fun mt? st =>
                                if tokIsAtom mt? (s% "private") || tokIsAtom mt? (s% "protected") then
                                  (tokenFn c st).popSyntax
                                else st
                              (identFn c st).bindState fun st =>
                                if st.hasError then st else
                                (symbolFn (s% "::") c st).bindState fun st =>
                                  if st.hasError then st else
                                  st.popSyntax -- keep just `ident`
                            let noCustomCtor : ParserFn := fun _ st =>
                              st.pushSyntax (Syntax.mkNullNodeF .snil)
                            (tryOrElseFn customCtorAttempt noCustomCtor ctx s).bindState fun s =>
                              bindPeek ctx s fun next? s =>
                                if tokIsAtom (next?) (s% "|") then
                                  manyCtorDeclFn ctx s
                                else
                                  manyStructFieldDeclFn ctx s
                        else
                          let s := s.pushSyntax (Syntax.mkNullNodeF .snil)
                          s.pushSyntax (Syntax.mkNullNodeF .snil)
                      sAfterBody.bindState fun s =>
                      (optDerivingFn ctx s).bindState fun s =>
                        s.mkNode kind iniSz

/-- First-order `mutual ... end` command loop. -/
def mutualCmdItemFn (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  bindPeek ctx s fun t? st =>
    if tokIsAtom (t?) (s% "end") || (t?).isNone then st.mkUnexpectedError (s% "end of mutual block")
    else
cmdRec ctx st

def manyMutualCmdLoop (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := mutualCmdItemFn cmdRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyMutualCmdLoop cmdRec ctx s' fuel

def many1MutualCmdFn (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := mutualCmdItemFn cmdRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyMutualCmdLoop cmdRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- First-order `#merge ... end` arm loop. -/
def mergeArmItemFn (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let armSz := s.stackSize
  let st := symbolFn (s% "|") ctx s
  if st.hasError then st else
  let st := identFn ctx st
  if st.hasError then st else
  let st := orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx st
  if st.hasError then st else
  let st := cmdRec ctx st
  st.mkNode SyntaxKindF.mergeArm armSz

def manyMergeArmLoop (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s.mkUnexpectedError (s% "parser fuel exhausted")
  | fuel + 1 =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let s' := mergeArmItemFn cmdRec ctx s
    if s'.hasError then
      if Nat.beq s'.pos iniPos then s'.restore iniSz iniPos iniBytes else s'
    else if Nat.beq s'.pos iniPos then s'
    else manyMergeArmLoop cmdRec ctx s' fuel

def many1MergeArmFn (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  let s1 := mergeArmItemFn cmdRec ctx s
  if s1.hasError then s1.mkNode SyntaxKindF.nullKind iniSz
  else (manyMergeArmLoop cmdRec ctx s1 parseFuel).mkNode SyntaxKindF.nullKind iniSz

/-- Helper: wrap a scoped `in <cmd>` directive (like `variable ... in cmd` or `open ... in cmd`)
    into a `SyntaxKindF.mutualDecl` `[sectionDecl, dirCmd, targetCmd, endDecl]` so `Scope.lean`
    scopes `dirCmd` strictly to `targetCmd` and restores scope immediately afterward! -/
def wrapScopedInCmd (dirCmd targetCmd : Stx) : Stx :=
  let secNode := Syntax.mkNodeListF SyntaxKindF.sectionDecl
    [Syntax.mkSimpleAtomF (s% "section"), Syntax.mkNullNodeF .snil]
  let endNode := Syntax.mkNodeListF SyntaxKindF.endDecl
    [Syntax.mkSimpleAtomF (s% "end"), Syntax.mkNullNodeF .snil]
  Syntax.mkNodeListF SyntaxKindF.mutualDecl
    [Syntax.mkSimpleAtomF (s% "mutual"),
     Syntax.mkNodeListF SyntaxKindF.nullKind [secNode, dirCmd, targetCmd, endNode],
     Syntax.mkSimpleAtomF (s% "end")]

/-- Helper: consume balanced tokens for a metadata/declarative command up to the next
    new-line top-level command start (never swallowing a following declaration!). -/
def skipBalancedCmdTailLoop (ctx : IxParserContext) (s : ParserState) (depth : Nat) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | none => s
      | some tok =>
        if Nat.beq depth 0 then
          if hasLeadingNewline tok && isCommandStart tok then s
          else if stxIsAtom tok (s% "(") || stxIsAtom tok (s% "[") || stxIsAtom tok (s% "{") ||
                  stxIsAtom tok (s% "⟨") || stxIsAtom tok (s% "⦃") || stxIsAtom tok (s% "#[") then
            skipBalancedCmdTailLoop ctx (tokenFn ctx s).popSyntax 1 fuel
          else
            skipBalancedCmdTailLoop ctx (tokenFn ctx s).popSyntax 0 fuel
        else
          if stxIsAtom tok (s% "(") || stxIsAtom tok (s% "[") || stxIsAtom tok (s% "{") ||
             stxIsAtom tok (s% "⟨") || stxIsAtom tok (s% "⦃") || stxIsAtom tok (s% "#[") then
            skipBalancedCmdTailLoop ctx (tokenFn ctx s).popSyntax (Nat.add depth 1) fuel
          else if stxIsAtom tok (s% ")") || stxIsAtom tok (s% "]") || stxIsAtom tok (s% "}") ||
                  stxIsAtom tok (s% "⟩") || stxIsAtom tok (s% "⦄") then
            skipBalancedCmdTailLoop ctx (tokenFn ctx s).popSyntax (Nat.sub depth 1) fuel
          else
            skipBalancedCmdTailLoop ctx (tokenFn ctx s).popSyntax depth fuel

/-- Helper: parse `import [all] (ModName [@ #hash] | #hash)` after `import` token is peeked. -/
def parseImportCmdBody (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (symbolFn (s% "import") ctx s).bindState fun s =>
    -- Optional Lean 4.37 `all` keyword (`import all Mod` / `public import all Mod`)
    let s := bindPeek ctx s fun allTok? s =>
      if tokIsWord allTok? (s% "all") then (tokenFn ctx s).popSyntax else s
    bindPeek ctx s fun next? s =>
      match next? with
      | some (.node _ k _) =>
        if k == SyntaxKindF.hashRef then
          (hashRefFn ctx s).bindState fun s =>
            s.mkNode SyntaxKindF.hashImport iniSz
        else
          s.mkUnexpectedError (s% "expected module name or #<hash> after 'import'")
      | _ =>
        (identFn ctx s).bindState fun s =>
          if s.hasError then s else
          bindPeek ctx s fun atTok? s =>
            let sAfterAt :=
              if tokIsAtom (atTok?) (s% "@") then
                (symbolFn (s% "@") ctx s).bindState fun s =>
                  let s := s.popSyntax
                  hashRefFn ctx s
              else
                s.pushSyntax (Syntax.mkNullNodeF .snil)
            sAfterAt.bindState fun s =>
              s.mkNode SyntaxKindF.importDecl iniSz

/-- Helper: parse `open [scoped] ... [in <cmd>]`, supporting `open Ns`, `open scoped Ns`,
    `open Ns (a b)`, `open Ns hiding a b`, `open Ns renaming a → b, c → d`. -/
def skipOpenModifiersLoop (ctx : IxParserContext) (s : ParserState) : Nat → ParserState
  | 0 => s
  | fuel + 1 =>
    bindPeek ctx s fun tok? s =>
      if tokIsWord tok? (s% "hiding") then
        let s := (tokenFn ctx s).popSyntax
        let s := (many1SameLineIdentFn ctx s).popSyntax
        skipOpenModifiersLoop ctx s fuel
      else if tokIsWord tok? (s% "renaming") then
        let s := (tokenFn ctx s).popSyntax
        let rec skipRenames : Nat → ParserState → ParserState
          | 0, st => st
          | k + 1, st =>
            let st1 := identFn ctx st
            if st1.hasError then st else
            let st2 := orelseFn (symbolFn (s% "→")) (symbolFn (s% "->")) ctx st1.popSyntax
            if st2.hasError then st else
            let st3 := identFn ctx st2.popSyntax
            if st3.hasError then st else
            let st4 := st3.popSyntax
            bindPeek ctx st4 fun c? st4 =>
              if tokIsAtom c? (s% ",") then skipRenames k (tokenFn ctx st4).popSyntax
              else st4
        skipOpenModifiersLoop ctx (skipRenames 32 s) fuel
      else s

/-- Helper: handle an optional trailing `in <cmd>` clause on scoped directives (`open`, `variable`,
    `universe`, `set_option`, `attribute`, `include`, `omit`, `notation`, `infix*`, `#guard_msgs`).
    Gracefully accepts standalone `... in` at EOI (when the chunker splits a directive line from
    the following declaration!), while wrapping/parsing `cmdRec` whenever another command follows! -/
def optTrailingInCmd (cmdRec : ParserFn) (iniSz : Nat) (dirNode : Stx) (wrapWithDir : Bool)
    (ctx : IxParserContext) (s : ParserState) : ParserState :=
  bindPeek ctx s fun inTok? s =>
    if tokIsAtom inTok? (s% "in") then
      let s := (symbolFn (s% "in") ctx (s.shrinkStack iniSz)).popSyntax
      if atEOI ctx s then
        s.pushSyntax dirNode
      else
        (cmdRec ctx s).bindState fun s =>
          if s.hasError then s else
          if wrapWithDir then
            let innerCmd := s.stxStack.back
            (s.shrinkStack iniSz).pushSyntax (wrapScopedInCmd dirNode innerCmd)
          else s
    else s

def parseOpenCmdBody (cmdRec : ParserFn) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  let iniSz := s.stackSize
  (symbolFn (s% "open") ctx s).bindState fun s =>
    let (isScoped, s) := bindPeek ctx s fun sc? s =>
      if tokIsWord sc? (s% "scoped") then (true, (tokenFn ctx s).popSyntax)
      else (false, s)
    -- Parse one or more open namespace idents (stopping at `in`, `hiding`, `renaming`, `(`, or newline command)
    let nssSz := s.stackSize
    let rec collectOpenNss : Nat → ParserState → ParserState
      | 0, st => st
      | k + 1, st =>
        bindPeek ctx st fun nt? st =>
          match nt? with
          | some tok@(.ident ..) =>
            if stxIsWord tok (s% "hiding") || stxIsWord tok (s% "renaming") ||
               (hasLeadingNewline tok && isCommandStart tok) then st
            else
              let st1 := tokenFn ctx st
              let st2 := skipOpenModifiersLoop ctx st1 4
              collectOpenNss k st2
          | _ => st
    let s := (collectOpenNss 32 s).mkNode SyntaxKindF.nullKind nssSz
    let s := optionalFn (fun c st =>
      (symbolFn (s% "(") c st).bindState fun st =>
      (many1IdentFn c st).bindState fun st =>
        symbolFn (s% ")") c st) ctx s
    let s := skipOpenModifiersLoop ctx s 4
    -- Encode `scoped` tag in a 4th child atom when `open scoped` so `parseModuleLoop` can activate scoped buckets!
    let s := if isScoped then s.pushSyntax (Syntax.mkSimpleAtomF (s% "scoped")) else s
    let s := s.mkNode SyntaxKindF.openDecl iniSz
    if s.hasError then s else
    optTrailingInCmd cmdRec iniSz s.stxStack.back true ctx s

/-- Cold helper: parse non-declaration keyword commands (`import`, `namespace`, `section`,
    `end`, `universe`, `variable`, `open`, `export`, `deriving`, `mutual`, `#merge`, `#...`). -/
def commandNonDeclFn (cmdRec : ParserFn) (kw : Sym) (ctx : IxParserContext) (s : ParserState) :
    Option ParserState :=
  if Sym.beq kw (s% "import") then
    some (parseImportCmdBody ctx s)
  else if Sym.beq kw (s% "namespace") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "namespace") ctx s).bindState fun s =>
      (identFn ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.namespaceDecl iniSz)
  else if Sym.beq kw (s% "section") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "section") ctx s).bindState fun s =>
      (optionalFn sameLineIdentFn ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.sectionDecl iniSz)
  else if Sym.beq kw (s% "end") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "end") ctx s).bindState fun s =>
      (optionalFn sameLineIdentFn ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.endDecl iniSz)
  else if Sym.beq kw (s% "universe") then
    let iniSz := s.stackSize
    let s := (symbolFn (s% "universe") ctx s).bindState fun s =>
      (many1SameLineIdentFn ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.universeDecl iniSz
    if s.hasError then some s else
    some (optTrailingInCmd cmdRec iniSz s.stxStack.back true ctx s)
  else if Sym.beq kw (s% "variable") then
    let iniSz := s.stackSize
    let s := (symbolFn (s% "variable") ctx s).bindState fun s =>
      (many1BracketedBinderFn (termStep parseFuel) ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.variableDecl iniSz
    if s.hasError then some s else
    some (optTrailingInCmd cmdRec iniSz s.stxStack.back true ctx s)
  else if Sym.beq kw (s% "open") then
    some (parseOpenCmdBody cmdRec ctx s)
  else if Sym.beq kw (s% "export") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "export") ctx s).bindState fun s =>
      (identFn ctx s).bindState fun s =>
        if s.hasError then s else
        (symbolFn (s% "(") ctx s).bindState fun s =>
        (many1IdentFn ctx s).bindState fun s =>
        (symbolFn (s% ")") ctx s).bindState fun s =>
          s.mkNode SyntaxKindF.headerKind iniSz)
  else if Sym.beq kw (s% "deriving") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "deriving") ctx s).bindState fun s =>
      let s := (symbolFn (s% "instance") ctx s)
      if s.hasError then s else
      let s := sepBy1IdentCommaFn ctx s
      if s.hasError then s else
      let s := nonReservedSymbolFn (s% "for") ctx s
      if s.hasError then s else
      let s := sepBy1IdentCommaFn ctx s
      s.mkNode SyntaxKindF.headerKind iniSz)
  else if Sym.beq kw (s% "mutual") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "mutual") ctx s).bindState fun s =>
      (many1MutualCmdFn cmdRec ctx s).bindState fun s =>
      (symbolFn (s% "end") ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.mutualDecl iniSz)
  else if Sym.beq kw (s% "#merge") then
    let iniSz := s.stackSize
    some ((symbolFn (s% "#merge") ctx s).bindState fun s =>
      (many1MergeArmFn cmdRec ctx s).bindState fun s =>
      (symbolFn (s% "end") ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.mergeConflictDecl iniSz)
  else if Sym.beq kw (s% "#") then
    -- `#adaptation_note`, `#guard_msgs [...] in <cmd>`, `#check`, `#print`, `#eval`, `#synth`, `#align`, `#lint`, etc.
    let iniSz := s.stackSize
    some ((symbolFn (s% "#") ctx s).bindState fun s =>
      bindPeek ctx s fun cmdTok? s =>
        if tokIsWord cmdTok? (s% "adaptation_note") then
          let s := (tokenFn ctx s).popSyntax
          s.mkNode SyntaxKindF.headerKind iniSz
        else if tokIsWord cmdTok? (s% "guard_msgs") then
          let s := (tokenFn ctx s).popSyntax
          let s := skipParenCommandOptsLoop ctx s 4
          let hdrNode := Syntax.mkNodeListF SyntaxKindF.headerKind [Syntax.mkSimpleAtomF (s% "#")]
          optTrailingInCmd cmdRec iniSz hdrNode false ctx (s.mkNode SyntaxKindF.headerKind iniSz)
        else
          let s := skipBalancedCmdTailLoop ctx s 0 256
          s.mkNode SyntaxKindF.headerKind iniSz)
  else
    none

/-- Parse `example binders* [: type] (:= body | where fields | | matchAlts)` -> `SyntaxKindF.headerKind`. -/
def parseExampleDecl : ParserFn := fun ctx s =>
  let iniSz := s.stackSize - 1
  (tokenFn ctx s).bindState fun s =>
  (declBindersFn ctx s).bindState fun s =>
    if s.hasError then s else
    (optDeclSigTypeFn ctx s).bindState fun s =>
      if s.hasError then s else
      bindPeek ctx s fun tok? s =>
        if tokIsAtom tok? (s% ":=") then
          (symbolFn (s% ":=") ctx s).bindState fun s =>
          (withPrecFn 0 termFn ctx s).bindState fun s =>
            if s.hasError then s else
            (optWhereClauseFn ctx s).bindState fun s =>
              s.mkNode SyntaxKindF.headerKind iniSz
        else if tokIsAtom tok? (s% "where") then
          (symbolFn (s% "where") ctx s).bindState fun s =>
          (manyInstanceFieldAssignFn ctx s).bindState fun s =>
            s.mkNode SyntaxKindF.headerKind iniSz
        else if tokIsAtom tok? (s% "|") then
          (many1MatchAltFn (termStep parseFuel) ctx s).bindState fun s =>
            s.mkNode SyntaxKindF.headerKind iniSz
        else
          (symbolFn (s% ":=") ctx s).bindState fun s =>
            s.mkNode SyntaxKindF.headerKind iniSz

/-- Parse `attribute [...] names... [in <cmd>]`, supporting multi-line target lists
    (`attribute [instance] a b\n  c d`) and standalone `... in` chunks at EOI! -/
def parseAttributeCmd (cmdRec : ParserFn) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  (tokenFn ctx s).bindState fun s => -- consume `attribute`
  (symbolFn (s% "[") ctx s).bindState fun s =>
    let s := s.popSyntax
    (parseAttrItemsLoop ctx s 64).bindState fun s =>
      if s.hasError then s else
      (symbolFn (s% "]") ctx s).bindState fun s =>
        if s.hasError then s else
        let s := s.popSyntax
        -- Consume one or more target declaration names (across indented continuations, stopping at `in` or command)
        let s := identFn ctx s
        if s.hasError then s else
        let rec collectAttrTargets : Nat → ParserState → ParserState
          | 0, st => st
          | k + 1, st =>
            bindPeek ctx st fun tk? st =>
              match tk? with
              | some tk@(.ident ..) =>
                if hasLeadingNewline tk && (Nat.beq (peekedTokCol st) 0 && isCommandStart tk) then st
                else if hasLeadingNewline tk && isCommandStart tk && !stxIsWord tk (s% "map") then st
                else collectAttrTargets k (tokenFn ctx st)
              | _ => st
        let s := collectAttrTargets 128 s
        let s := s.mkNode SyntaxKindF.headerKind iniSz
        optTrailingInCmd cmdRec iniSz s.stxStack.back false ctx s

/-- Parse `alias foo := bar` or `alias ⟨fwd, bwd⟩ := bar` or `alias foo ↔ fwd bwd`. -/
def parseAliasCmd : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  (tokenFn ctx s).bindState fun s => -- consume `alias`
    bindPeek ctx s fun tok? s =>
      if tokIsAtom tok? (s% "⟨") then
        (symbolFn (s% "⟨") ctx s).bindState fun s =>
        (sepBy1TermCommaFn (termStep parseFuel) true ctx s).bindState fun s =>
        (symbolFn (s% "⟩") ctx s).bindState fun s =>
        (symbolFn (s% ":=") ctx s).bindState fun s =>
        (identFn ctx s).bindState fun s =>
          s.mkNode SyntaxKindF.headerKind iniSz
      else
        (identFn ctx s).bindState fun s =>
          if s.hasError then s else
          bindPeek ctx s fun op? s =>
            if tokIsAtom op? (s% ":=") then
              (symbolFn (s% ":=") ctx s).bindState fun s =>
              (identFn ctx s).bindState fun s =>
                s.mkNode SyntaxKindF.headerKind iniSz
            else if tokIsAtom op? (s% "↔") || tokIsAtom op? (s% "<->") then
              (tokenFn ctx s).bindState fun s =>
              (binderIdentFn ctx s).bindState fun s =>
              (binderIdentFn ctx s).bindState fun s =>
                s.mkNode SyntaxKindF.headerKind iniSz
            else
              s.mkNode SyntaxKindF.headerKind iniSz

/-- Parse `set_option <key> <val> [in <cmd>]`. -/
def parseSetOptionCmd (cmdRec : ParserFn) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  (tokenFn ctx s).bindState fun s => -- consume `set_option`
  (identFn ctx s).bindState fun s => -- option key (dotted ident)
    if s.hasError then s else
    -- Value: bool/ident/numLit/strLit/neg numLit
    let s := bindPeek ctx s fun vt? s =>
      if tokIsAtom vt? (s% "-") then
        let s1 := tokenFn ctx s
        tokenFn ctx s1
      else tokenFn ctx s
    if s.hasError then s else
    let s := s.mkNode SyntaxKindF.headerKind iniSz
    optTrailingInCmd cmdRec iniSz s.stxStack.back false ctx s

/-- Parse `include` / `omit` items (idents or `[Class]` bracketed terms) with optional `in <cmd>`. -/
def parseIncludeOmitCmd (cmdRec : ParserFn) : ParserFn := fun ctx s =>
  let iniSz := s.stackSize
  (tokenFn ctx s).bindState fun s =>
    let rec skipItems : Nat → ParserState → ParserState
      | 0, st => st
      | k + 1, st =>
        bindPeek ctx st fun nt? st =>
          match nt? with
          | none => st
          | some tok =>
            if hasLeadingNewline tok || stxIsAtom tok (s% "in") then st
            else if stxIsAtom tok (s% "[") || stxIsAtom tok (s% "(") || stxIsAtom tok (s% "{") then
              let bSz := st.stackSize
              let st1 := bracketedBinderFn (termStep parseFuel) ctx st
              if st1.hasError then st else skipItems k (st1.shrinkStack bSz)
            else if stxIsIdent tok then
              skipItems k (tokenFn ctx st).popSyntax
            else st
    let s := skipItems 32 s
    let s := s.mkNode SyntaxKindF.headerKind iniSz
    optTrailingInCmd cmdRec iniSz s.stxStack.back false ctx s

/-- Cold helper: parse identifier-led soft-keyword commands (`map`, `module`, `prelude`,
    `set_option`, `attribute`, `alias`, `assert_not_exists`, `include`, `omit`, `universes`,
    `infix*`, `notation`, `macro*`, `syntax`, Mathlib metadata commands, etc.).
    Takes `visTag?` (`none` = global, `some (s% "local")` = local, `some (s% "scoped")` = scoped). -/
def commandWordFnWith (cmdRec : ParserFn) (visTag? : Option Sym) (word : Sym)
    (ctx : IxParserContext) (s : ParserState) : ParserState :=
  if word == (s% "map") then
    let iniSz := s.stackSize
    (nonReservedSymbolFn (s% "map") ctx s).bindState fun s =>
    (identFn ctx s).bindState fun s =>
    (symbolFn (s% ":=") ctx s).bindState fun s =>
    (hashRefFn ctx s).bindState fun s =>
      s.mkNode SyntaxKindF.buildMapDecl iniSz
  else if word == (s% "module") || word == (s% "prelude") || word == (s% "init_quot") then
    let iniSz := s.stackSize
    (tokenFn ctx s).mkNode SyntaxKindF.headerKind iniSz
  else if word == (s% "set_option") then
    parseSetOptionCmd cmdRec ctx s
  else if word == (s% "attribute") then
    parseAttributeCmd cmdRec ctx s
  else if word == (s% "alias") then
    parseAliasCmd ctx s
  else if word == (s% "assert_not_exists") || word == (s% "assert_not_imported") then
    let iniSz := s.stackSize
    let s := tokenFn ctx s
    let s := sepBy1IdentCommaFn ctx s
    let s := (manySameLineIdentLoop ctx s 32)
    s.mkNode SyntaxKindF.headerKind iniSz
  else if word == (s% "include") || word == (s% "omit") then
    parseIncludeOmitCmd cmdRec ctx s
  else if word == (s% "universes") then
    let iniSz := s.stackSize
    let s := (tokenFn ctx s).bindState fun s =>
      (many1SameLineIdentFn ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.universeDecl iniSz
    if s.hasError then s else
    optTrailingInCmd cmdRec iniSz s.stxStack.back true ctx s
  else if word == (s% "infixl") || word == (s% "infixr") || word == (s% "infix") ||
          word == (s% "prefix") || word == (s% "postfix") then
    let iniSz := s.stackSize
    (tokenFn ctx s).bindState fun s =>
    (optionalFn (seqFn (symbolFn (s% ":")) (orelseFn numLitFn identFn)) ctx s).bindState fun s =>
    (skipParenCommandOptsLoop ctx s 4).bindState fun s =>
    (strLitFn ctx s).bindState fun s =>
    (orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s).bindState fun s =>
    (withPrecFn 0 termFn ctx s).bindState fun s =>
      let s := match visTag? with
        | some vSym => s.pushSyntax (Syntax.mkSimpleAtomF vSym)
        | none => s
      let s := s.mkNode SyntaxKindF.notationDecl iniSz
      if s.hasError then s else
      optTrailingInCmd cmdRec iniSz s.stxStack.back true ctx s
  else if word == (s% "notation") || word == (s% "syntax") then
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let sStructured :=
      (tokenFn ctx s).bindState fun s =>
      (optionalFn (seqFn (symbolFn (s% ":")) (orelseFn numLitFn identFn)) ctx s).bindState fun s =>
      (skipParenCommandOptsLoop ctx s 4).bindState fun s =>
        let itemsSz := s.stackSize
        (parseNotationItemsLoop 64 ctx s).bindState fun s =>
        (s.mkNode SyntaxKindF.nullKind itemsSz).bindState fun s =>
          if word == (s% "syntax") then
            let s := skipBalancedCmdTailLoop ctx s 0 64
            let s := match visTag? with
              | some vSym => s.pushSyntax (Syntax.mkSimpleAtomF vSym)
              | none => s
            s.mkNode SyntaxKindF.notationDecl iniSz
          else
            (orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s).bindState fun s =>
            (withPrecFn 0 termFn ctx s).bindState fun s =>
              let s := match visTag? with
                | some vSym => s.pushSyntax (Syntax.mkSimpleAtomF vSym)
                | none => s
              let s := s.mkNode SyntaxKindF.notationDecl iniSz
              if s.hasError then s else
              optTrailingInCmd cmdRec iniSz s.stxStack.back true ctx s
    if !sStructured.hasError then sStructured
    else
      -- Fallback for advanced Lean 4 syntax-DSL forms (`syntax:max ...`, `notation (name := ...) ...`)
      let sFb := sStructured.restore iniSz iniPos iniBytes
      let sFb := tokenFn ctx sFb
      let sFb := skipBalancedCmdTailLoop ctx sFb 0 256
      sFb.mkNode SyntaxKindF.headerKind iniSz
  else if word == (s% "macro") then
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let sStructured :=
      (tokenFn ctx s).bindState fun s =>
      (optionalFn (seqFn (symbolFn (s% ":")) (orelseFn numLitFn identFn)) ctx s).bindState fun s =>
      (skipParenCommandOptsLoop ctx s 4).bindState fun s =>
        let itemsSz := s.stackSize
        (parseNotationItemsLoop 64 ctx s).bindState fun s =>
        (s.mkNode SyntaxKindF.nullKind itemsSz).bindState fun s =>
        (orelseFn (symbolFn (s% "=>")) (symbolFn (s% "↦")) ctx s).bindState fun s =>
        (withPrecFn 0 termFn ctx s).bindState fun s =>
          let s := match visTag? with
            | some vSym => s.pushSyntax (Syntax.mkSimpleAtomF vSym)
            | none => s
          s.mkNode SyntaxKindF.macroDecl iniSz
    if !sStructured.hasError then sStructured
    else
      -- Fallback for advanced Lean 4 `macro:arg x:stx:max ",*" : stx => ...` DSL forms!
      let sFb := sStructured.restore iniSz iniPos iniBytes
      let sFb := tokenFn ctx sFb
      let sFb := skipBalancedCmdTailLoop ctx sFb 0 256
      sFb.mkNode SyntaxKindF.headerKind iniSz
  else if word == (s% "macro_rules") then
    let iniSz := s.stackSize
    let iniPos := s.pos
    let iniBytes := s.remBytes
    let sStructured :=
      (tokenFn ctx s).bindState fun s =>
      (skipParenCommandOptsLoop ctx s 4).bindState fun s =>
      (many1MatchAltFn (termStep parseFuel) ctx s).bindState fun s =>
        s.mkNode SyntaxKindF.macroDecl iniSz
    if !sStructured.hasError then sStructured
    else
      let sFb := sStructured.restore iniSz iniPos iniBytes
      let sFb := tokenFn ctx sFb
      let sFb := skipBalancedCmdTailLoop ctx sFb 0 256
      sFb.mkNode SyntaxKindF.headerKind iniSz
  else if word == (s% "add_decl_doc") then
    let iniSz := s.stackSize
    ((tokenFn ctx s).bindState fun s => identFn ctx s).mkNode SyntaxKindF.headerKind iniSz
  else if word == (s% "library_note") then
    let iniSz := s.stackSize
    ((tokenFn ctx s).bindState fun s => tokenFn ctx s).mkNode SyntaxKindF.headerKind iniSz
  else if word == (s% "deprecated_module") || word == (s% "initialize_simps_projections") ||
          word == (s% "initialize_simps_projections?") || word == (s% "recommended_spelling") ||
          word == (s% "extend_docs") || word == (s% "to_dual_for") ||
          word == (s% "to_dual_name_hint") || word == (s% "to_dual_insert_cast") ||
          word == (s% "to_additive_do_translate") || word == (s% "to_additive_dont_translate") ||
          word == (s% "to_additive_relevant_arg") || word == (s% "to_additive_reorder") ||
          word == (s% "to_additive_change_numeral") || word == (s% "grind_pattern") ||
          word == (s% "unif_hint") || word == (s% "simproc_decl") || word == (s% "dsimproc_decl") ||
          word == (s% "simproc") || word == (s% "dsimproc") || word == (s% "register_simp_attr") ||
          word == (s% "register_option") || word == (s% "register_linter_set") ||
          word == (s% "declare_syntax_cat") || word == (s% "declare_aesop_rule_sets") ||
          word == (s% "declare_command_config_elab") || word == (s% "declare_config_elab") ||
          word == (s% "declare_simp_like_tactic") || word == (s% "initialize") ||
          word == (s% "builtin_initialize") || word == (s% "elab") || word == (s% "elab_rules") ||
          word == (s% "run_cmd") || word == (s% "notation3") || word == (s% "copy_metadata") ||
          word == (s% "mk_iff_of_inductive_prop") || word == (s% "builtin_syntax") ||
          word == (s% "builtin_macro") || word == (s% "builtin_macro_rules") ||
          word == (s% "builtin_elab") || word == (s% "builtin_elab_rules") ||
          word == (s% "builtin_simproc") || word == (s% "builtin_dsimproc") ||
          word == (s% "builtin_simproc_decl") || word == (s% "builtin_dsimproc_decl") ||
          word == (s% "register_builtin_option") || word == (s% "register_error_explanation") ||
          word == (s% "register_tactic_extension") || word == (s% "register_label_attr") ||
          word == (s% "register_try?_tactic") || word == (s% "register_grind_attr") ||
          word == (s% "derive_handler") || word == (s% "gen_injective_theorems") ||
          word == (s% "gen_injective_theorems%") then
    let iniSz := s.stackSize
    let s := tokenFn ctx s
    let s := skipBalancedCmdTailLoop ctx s 0 512
    s.mkNode SyntaxKindF.headerKind iniSz
  else
    s.mkUnexpectedError (s% "unexpected identifier at top level")

/-- Legacy signature preserved for `Ix/Frontend/Circuit/Schedule.lean`. -/
def commandWordFn (word : Sym) (ctx : IxParserContext) (s : ParserState) : ParserState :=
  commandWordFnWith (fun _ st => st.mkUnexpectedError (s% "nested command unsupported")) none word ctx s

/-- Extract optional `local` or `scoped` visibility atom from a `modifiersKind` node. -/
def extractModVisibility (modStx : Stx) : Option Sym :=
  let rec go : Stx → Option Sym
    | .scons (.atom _ v) rest =>
      if Sym.beq v (s% "local") then some (s% "local")
      else if Sym.beq v (s% "scoped") then some (s% "scoped")
      else go rest
    | .scons _ rest => go rest
    | _ => none
  match modStx with
  | .node _ _ args => go args
  | _ => none

/-- Check whether a word starts a modifier (`public`, `meta`, `nonrec`, `local`, `scoped`). -/
@[inline] def isModWord (w : Sym) : Bool :=
  Sym.beq w (s% "public") || Sym.beq w (s% "meta") || Sym.beq w (s% "nonrec") ||
  Sym.beq w (s% "local") || Sym.beq w (s% "scoped")

/-- Parse a single top-level command, structurally recursive on `fuel : Nat` (for `mutual`/`in`). -/
def commandStep : Nat → ParserFn
  | 0 => fun _ s => s.mkUnexpectedError (s% "parser fuel exhausted in command")
  | fuel + 1 => fun ctx s =>
    let cmdRec := commandStep fuel
    bindPeek ctx s fun tok? s =>
      match tok? with
      | none => s.mkEOIError [(s% "command")]
      | some (.atom _ kw) =>
        let nonDeclRes :=
          match kw with
          | .cons b0 _ =>
            if Nat.beq b0 100 then
              -- `deriving` vs `def`
              if Sym.beq kw (s% "deriving") then commandNonDeclFn cmdRec kw ctx s else none
            else if Nat.beq b0 116 || Nat.beq b0 97 || Nat.beq b0 99 ||
                    Nat.beq b0 108 || Nat.beq b0 112 || Nat.beq b0 64 then none
            else commandNonDeclFn cmdRec kw ctx s
          | .nil => none
        match nonDeclRes with
        | some s' => s'
        | none =>
          -- Declaration or modified command (`@[...]`, `private`, `protected`, `noncomputable`, etc.)
          (declModifiersFn ctx s).bindState fun s =>
            if s.hasError then s else
            let modNode := s.stxStack.back
            let visTag? := extractModVisibility modNode
            bindPeek ctx s fun declTok? s =>
              match declTok? with
              | some (.atom _ dkw) =>
                match dkw with
                | .cons b0 rest =>
                  if Nat.beq b0 100 && Sym.beq rest (s% "ef") then parseValueDecl SyntaxKindF.defDecl ctx s
                  else if Nat.beq b0 116 && Sym.beq rest (s% "heorem") then parseValueDecl SyntaxKindF.theoremDecl ctx s
                  else if Nat.beq b0 115 then
                    if Sym.beq rest (s% "tructure") then parseStructureOrClassDecl SyntaxKindF.structureDecl ctx s
                    else if Sym.beq rest (s% "ection") then
                      -- `@[expose] public section` / `noncomputable section` / `public section`!
                      let s := s.popSyntax -- drop modifiers; emit standard 2-child `sectionDecl`
                      let iniSz := s.stackSize
                      (symbolFn (s% "section") ctx s).bindState fun s =>
                      (optionalFn sameLineIdentFn ctx s).bindState fun s =>
                        s.mkNode SyntaxKindF.sectionDecl iniSz
                    else s.mkUnexpectedError (s% "unexpected keyword at top level")
                  else if Nat.beq b0 105 then
                    if Sym.beq rest (s% "nductive") then parseInductiveDecl ctx s
                    else if Sym.beq rest (s% "nstance") then parseInstanceDecl ctx s
                    else if Sym.beq rest (s% "mport") then
                      -- `public import [all]`, `meta import`, `private import`!
                      parseImportCmdBody ctx s.popSyntax
                    else s.mkUnexpectedError (s% "unexpected keyword at top level")
                  else if Nat.beq b0 97 then
                    if Sym.beq rest (s% "bbrev") then parseValueDecl SyntaxKindF.abbrevDecl ctx s
                    else if Sym.beq rest (s% "xiom") then parseAxiomDecl ctx s
                    else s.mkUnexpectedError (s% "unexpected keyword at top level")
                  else if Nat.beq b0 108 && Sym.beq rest (s% "emma") then parseValueDecl SyntaxKindF.theoremDecl ctx s
                  else if Nat.beq b0 111 then
                    if Sym.beq rest (s% "paque") then parseValueDecl SyntaxKindF.opaqueDecl ctx s
                    else if Sym.beq rest (s% "pen") then parseOpenCmdBody cmdRec ctx s.popSyntax
                    else s.mkUnexpectedError (s% "unexpected keyword at top level")
                  else if Nat.beq b0 99 && Sym.beq rest (s% "lass") then parseStructureOrClassDecl SyntaxKindF.classDecl ctx s
                  else if Nat.beq b0 109 && Sym.beq rest (s% "utual") then
                    let s := s.popSyntax
                    let iniSz := s.stackSize
                    (symbolFn (s% "mutual") ctx s).bindState fun s =>
                    (many1MutualCmdFn cmdRec ctx s).bindState fun s =>
                    (symbolFn (s% "end") ctx s).bindState fun s =>
                      s.mkNode SyntaxKindF.mutualDecl iniSz
                  else if Nat.beq b0 100 && Sym.beq rest (s% "eriving") then
                    match commandNonDeclFn cmdRec dkw ctx s.popSyntax with
                    | some s' => s'
                    | none => s.mkUnexpectedError (s% "unexpected keyword at top level")
                  else s.mkUnexpectedError (s% "unexpected keyword at top level")
                | .nil => s.mkUnexpectedError (s% "unexpected keyword at top level")
              | some (.ident _ _ (.str .anon word)) =>
                if Sym.beq word (s% "example") then
                  parseExampleDecl ctx s
                else if Sym.beq word (s% "irreducible_def") then
                  parseValueDecl SyntaxKindF.defDecl ctx s
                else
                  -- `@[deprecated ...] alias ...`, `local attribute ...`, `scoped notation ...`, `local infixl ...`, etc.
                  commandWordFnWith cmdRec visTag? word ctx s.popSyntax
              | _ => s.mkUnexpectedError (s% "expected declaration keyword after modifiers")
      | some (.ident _ _ (.str .anon word)) =>
        if isModWord word then
          -- `public import ...`, `public section`, `meta import`, `local notation`, `scoped[Ns] attribute`, `nonrec theorem`, etc.!
          (declModifiersFn ctx s).bindState fun s =>
            if s.hasError then s else
            let modNode := s.stxStack.back
            let visTag? := extractModVisibility modNode
            bindPeek ctx s fun declTok? s =>
              match declTok? with
              | some (.atom _ dkw) =>
                if Sym.beq dkw (s% "import") then parseImportCmdBody ctx s.popSyntax
                else if Sym.beq dkw (s% "section") then
                  let s := s.popSyntax
                  let iniSz := s.stackSize
                  (symbolFn (s% "section") ctx s).bindState fun s =>
                  (optionalFn sameLineIdentFn ctx s).bindState fun s =>
                    s.mkNode SyntaxKindF.sectionDecl iniSz
                else if Sym.beq dkw (s% "def") then parseValueDecl SyntaxKindF.defDecl ctx s
                else if Sym.beq dkw (s% "theorem") || Sym.beq dkw (s% "lemma") then parseValueDecl SyntaxKindF.theoremDecl ctx s
                else if Sym.beq dkw (s% "abbrev") then parseValueDecl SyntaxKindF.abbrevDecl ctx s
                else if Sym.beq dkw (s% "opaque") then parseValueDecl SyntaxKindF.opaqueDecl ctx s
                else if Sym.beq dkw (s% "axiom") then parseAxiomDecl ctx s
                else if Sym.beq dkw (s% "instance") then parseInstanceDecl ctx s
                else if Sym.beq dkw (s% "inductive") then parseInductiveDecl ctx s
                else if Sym.beq dkw (s% "structure") then parseStructureOrClassDecl SyntaxKindF.structureDecl ctx s
                else if Sym.beq dkw (s% "class") then parseStructureOrClassDecl SyntaxKindF.classDecl ctx s
                else if Sym.beq dkw (s% "open") then parseOpenCmdBody cmdRec ctx s.popSyntax
                else if Sym.beq dkw (s% "mutual") then
                  let s := s.popSyntax
                  let iniSz := s.stackSize
                  (symbolFn (s% "mutual") ctx s).bindState fun s =>
                  (many1MutualCmdFn cmdRec ctx s).bindState fun s =>
                  (symbolFn (s% "end") ctx s).bindState fun s =>
                    s.mkNode SyntaxKindF.mutualDecl iniSz
                else if Sym.beq dkw (s% "deriving") then
                  match commandNonDeclFn cmdRec dkw ctx s.popSyntax with
                  | some s' => s'
                  | none => s.mkUnexpectedError (s% "unexpected keyword at top level")
                else s.mkUnexpectedError (s% "expected declaration keyword after modifiers")
              | some (.ident _ _ (.str .anon w2)) =>
                if Sym.beq w2 (s% "example") then parseExampleDecl ctx s
                else if Sym.beq w2 (s% "irreducible_def") then parseValueDecl SyntaxKindF.defDecl ctx s
                else commandWordFnWith cmdRec visTag? w2 ctx s.popSyntax
              | _ => s.mkUnexpectedError (s% "expected declaration keyword after modifiers")
        else if Sym.beq word (s% "example") then
          let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.modifiersKind .snil)
          parseExampleDecl ctx s
        else if Sym.beq word (s% "irreducible_def") then
          let s := s.pushSyntax (Syntax.mkNodeF SyntaxKindF.modifiersKind .snil)
          parseValueDecl SyntaxKindF.defDecl ctx s
        else
          commandWordFnWith cmdRec none word ctx s
      | _ =>
        s.mkUnexpectedError (s% "expected top-level command")

def commandFn : ParserFn := commandStep parseFuel

/-! ## Module Parser & Dynamic Operator / Notation / Macro Registration -/

/-- Decode an optional `: prec` node into a `Nat` precedence. -/
def decodeOptPrec (optNode : Stx) (defaultPrec : Nat := 65) : Nat :=
  if Syntax.getNumArgs optNode < 2 then defaultPrec
  else
    let pNode := Syntax.getArg optNode 1
    if Syntax.isOfKindF pNode SyntaxKindF.numLit then
      (parseNatLiteralSym (Syntax.getAtomSym (Syntax.getArg pNode 0))).getD defaultPrec
    else
      let idSym := FName.toSym (Syntax.getIdF pNode)
      if Sym.beq idSym (s% "max") then maxPrec
      else if Sym.beq idSym (s% "arg") then argPrec
      else if Sym.beq idSym (s% "lead") then leadPrec
      else if Sym.beq idSym (s% "min") then 0
      else defaultPrec

/-- Monomorphic helpers for notation/macro decoding (zero `List.map`/`filterMap`/`filter` closures). -/
def mapNotationSyms : List Sym → List NotationItem
  | [] => []
  | s :: rest => .sym s :: mapNotationSyms rest

def collectNotationSyms : List NotationItem → List Sym
  | [] => []
  | .sym s :: rest => s :: collectNotationSyms rest
  | .var .. :: rest => collectNotationSyms rest

def collectNotationVarAntiquots : List NotationItem → List Stx
  | [] => []
  | .var vId _ :: rest =>
    Syntax.mkNodeListF SyntaxKindF.antiquotTerm [Syntax.mkSimpleAtomF (s% "$"), Syntax.mkSimpleIdentF vId] ::
      collectNotationVarAntiquots rest
  | .sym _ :: rest => collectNotationVarAntiquots rest

def collectMacroRules : List Stx → List MacroRule
  | [] => []
  | altStx :: rest =>
    if Syntax.isOfKindF altStx SyntaxKindF.matchAlt then
      let pats := Syntax.getArgs (Syntax.getArg altStx 1)
      let pat0 := Syntax.listGetD pats.toList 0 .missing
      let rhs  := Syntax.getArg altStx 3
      { pat := pat0, rhs } :: collectMacroRules rest
    else
      collectMacroRules rest

def stripSpaceBytes : Sym → Sym
  | .nil => .nil
  | .cons b bs => if isSpaceByte b then stripSpaceBytes bs else .cons b (stripSpaceBytes bs)

/-- Decode a `SyntaxKindF.notationDecl` or `SyntaxKindF.macroDecl` into `(Option NotationRule, List MacroRule)`. -/
def decodeNotationOrMacroDecl (cmd : Stx) : Option NotationRule × List MacroRule :=
  let k := Syntax.getKindF cmd
  let args := Syntax.getArgs cmd
  let kwStr := tokenText (Syntax.listGetD args.toList 0 .missing)
  if (k == SyntaxKindF.notationDecl && (kwStr == (s% "notation") || kwStr == (s% "syntax"))) ||
     (k == SyntaxKindF.macroDecl && kwStr == (s% "macro")) then
    let prec := decodeOptPrec (Syntax.listGetD args.toList 1 .missing) 65
    let itemsNode := Syntax.listGetD args.toList 2 .missing
    let rhsStx := Syntax.listGetD args.toList 4 .missing
    let rawItems := (Syntax.getArgs itemsNode).toList
    let rec buildItems : List Stx → Nat → List NotationItem
      | [], _ => []
      | it :: rest, idx =>
        let defaultVarPrec := if rest.isEmpty then prec else 0
        if Syntax.isOfKindF it SyntaxKindF.strLit then
          let strVal := Syntax.getAtomSym (Syntax.getArg it 0)
          let splitSyms := mapNotationSyms (splitNotationLiteral strVal)
          splitSyms ++ buildItems rest (idx + 1)
        else if Syntax.isOfKindF it SyntaxKindF.nullKind then
          let vId := Syntax.getIdF (Syntax.getArg it 0)
          let pNode := Syntax.getArg it 1
          let vPrec :=
            if Syntax.isOfKindF pNode SyntaxKindF.numLit then
              (parseNatLiteralSym (Syntax.getAtomSym (Syntax.getArg pNode 0))).getD defaultVarPrec
            else defaultVarPrec
          .var vId vPrec :: buildItems rest (idx + 1)
        else
          let id := Syntax.getIdF it
          let vId :=
            if kwStr == (s% "syntax") && (id == FName.simple (s% "term") || id == FName.simple (s% "ident")) then
              FName.mkNat (FName.simple (s% "_arg")) idx
            else id
          .var vId defaultVarPrec :: buildItems rest (idx + 1)
    let items := buildItems rawItems 0
    let syms := collectNotationSyms items
    let ruleName := FName.mkStr2 (s% "_notation") (Sym.intercalate (s% "_") syms)
    let nRule : NotationRule := { ruleName, prec, items, rhs := rhsStx }
    if kwStr == (s% "syntax") || Syntax.isMissing rhsStx then
      (some nRule, [])
    else
      let varAntiquots := collectNotationVarAntiquots items
      let patStx := Syntax.mkNodeListF SyntaxKindF.macroCall
        (Syntax.mkSimpleIdentF ruleName :: varAntiquots)
      (some nRule, [{ pat := patStx, rhs := rhsStx }])
  else if k == SyntaxKindF.macroDecl && kwStr == (s% "macro_rules") then
    let altsNode := Syntax.listGetD args.toList 1 .missing
    (none, collectMacroRules (Syntax.getArgs altsNode).toList)
  else
    (none, [])

/-- Collect non-identifier tokens from `NotationItem`s for `registerScopedNotation`. -/
def collectNonIdentNotationToks : List NotationItem → List Sym
  | [] => []
  | .sym s :: rest =>
    match s with
    | .cons b _ => if isAsciiIdFirstByte b then collectNonIdentNotationToks rest else s :: collectNonIdentNotationToks rest
    | .nil => collectNonIdentNotationToks rest
  | .var .. :: rest => collectNonIdentNotationToks rest

/-- Extract optional trailing visibility tag (`local` / `scoped`) from a `notationDecl`/`macroDecl`. -/
def extractNotationVisFromCmd (args : Array Stx) : NotationVisibility :=
  match args.back? with
  | some (.atom _ sym) =>
    if Sym.beq sym (s% "local") then .localVis
    else if Sym.beq sym (s% "scoped") then .scopedVis none
    else .globalVis
  | _ => .globalVis

/-- Activate scoped notation buckets for all namespaces listed in an `open scoped Ns1 Ns2` command. -/
def activateOpenScopedList (env : IxParserEnv) : List Stx → IxParserEnv
  | [] => env
  | idStx :: rest =>
    let ns := Syntax.getIdF idStx
    activateOpenScopedList (openScopedNamespace env ns) rest

/-- Update `IxParserEnv` (including pure rollback-safe scoped `NotationTable` push/pop on
    `section`/`namespace`/`end` and `open scoped` activation!) when a command is parsed. -/
def updateParserEnvFromCommand (env : IxParserEnv) (cmd : Stx) : IxParserEnv :=
  let k := Syntax.getKindF cmd
  if k == SyntaxKindF.namespaceDecl then
    let ns := Syntax.getIdF (Syntax.getArg cmd 1)
    pushNotationScope env true ns
  else if k == SyntaxKindF.sectionDecl then
    let secId := match Syntax.getOptional? (Syntax.getArg cmd 1) with
      | some idStx => Syntax.getIdF idStx
      | none => .anon
    pushNotationScope env false secId
  else if k == SyntaxKindF.endDecl then
    popNotationScope env
  else if k == SyntaxKindF.openDecl then
    let args := Syntax.getArgs cmd
    match args.back? with
    | some (.atom _ sym) =>
      if Sym.beq sym (s% "scoped") then
        let nssNode := Syntax.getArg cmd 1
        activateOpenScopedList env (Syntax.getArgs nssNode).toList
      else env
    | _ => env
  else if k == SyntaxKindF.notationDecl || k == SyntaxKindF.macroDecl then
    let args := Syntax.getArgs cmd
    let vis := extractNotationVisFromCmd args
    let kwStr := tokenText (Syntax.listGetD args.toList 0 .missing)
    if kwStr == (s% "infixl") || kwStr == (s% "infixr") || kwStr == (s% "infix") ||
       kwStr == (s% "prefix") || kwStr == (s% "postfix") then
      let fixity : FixityKind :=
        if kwStr == (s% "infixr") then .infixr
        else if kwStr == (s% "infix") then .infixn
        else if kwStr == (s% "prefix") then .prefixOp
        else if kwStr == (s% "postfix") then .postfixOp
        else .infixl
      let prec := decodeOptPrec (Syntax.listGetD args.toList 1 .missing) 65
      let rawSym := match args[2]? with
        | some strNode =>
          match Syntax.getArg strNode 0 with
          | .atom _ s => stripSpaceBytes s
          | _ => .nil
        | none => .nil
      let target := match args[4]? with
        | some stx =>
          let id := Syntax.getIdF stx
          if FName.isAnonymous id then none else some id
        | none => none
      if rawSym.isEmpty then env
      else registerScopedOperator env vis
        { symbol := rawSym, kind := SyntaxKindF.appTerm, fixity, prec, targetFn := target }
    else
      match (decodeNotationOrMacroDecl cmd).1 with
      | some nRule =>
        registerScopedNotation env vis nRule (collectNonIdentNotationToks nRule.items)
      | none => env
  else
    env

/-- True if `cmd` updates `IxParserEnv` (notation/macro/scope/open-scoped commands). -/
@[inline] def cmdUpdatesParserEnv (cmd : Stx) : Bool :=
  let k := Syntax.getKindF cmd
  k == SyntaxKindF.notationDecl || k == SyntaxKindF.macroDecl ||
  k == SyntaxKindF.namespaceDecl || k == SyntaxKindF.sectionDecl ||
  k == SyntaxKindF.endDecl || k == SyntaxKindF.openDecl

/-- Circuit-clean module parser loop returning `Option (Stx × IxParserEnv)` without
    pulling `ParserError.toString` / `lineCol` / `Nat.toDigitsCore` into the circuit closure. -/
def parseModuleLoopRaw (inputCtx : InputContext) (env : IxParserEnv) (s : ParserState)
    (revCmds : List Stx) : Nat → Option (Stx × IxParserEnv)
  | 0 => none
  | fuel + 1 =>
    let ctx : IxParserContext := { inputCtx, env, prec := 0 }
    if atEOI ctx s then
      some (Syntax.mkNodeListF SyntaxKindF.moduleKind revCmds.reverse, env)
    else
      let iniSz := s.stackSize
      let s' := commandFn ctx s
      match s'.errorMsg with
      | some _ => none
      | none =>
        let cmd := match s'.stxStack.rev with | x :: _ => x | [] => .missing
        let sClean := s'.shrinkStack iniSz
        if cmdUpdatesParserEnv cmd then
          parseModuleLoopRaw inputCtx (updateParserEnvFromCommand env cmd) sClean (cmd :: revCmds) fuel
        else
          parseModuleLoopRaw inputCtx env sClean (cmd :: revCmds) fuel

/-- Circuit-clean entry point parsing a UTF-8 `Sym` (`ByteList`) without error formatting overhead. -/
def parseModuleBytesRaw (bytes : Sym) (env : IxParserEnv := defaultParserEnv) :
    Option (Stx × IxParserEnv) :=
  let inputCtx := InputContext.mkInputContextFromBytes bytes
  parseModuleLoopRaw inputCtx env (ParserState.init inputCtx.bytes) [] parseFuel

/-- Loop parsing top-level commands until EOI, accumulating `revCmds : List Stx` in $O(1)$
    per command (avoiding $O(N^2)$ `Array.push` / `List.concat` in the kernel) and updating
    `IxParserEnv` when notation/scope commands occur. -/
def parseModuleLoop (inputCtx : InputContext) (env : IxParserEnv) (s : ParserState)
    (revCmds : List Stx) : Nat → Except String (Stx × IxParserEnv)
  | 0 => .error "parser fuel exhausted in module loop"
  | fuel + 1 =>
    s.bindState fun s =>
      let ctx : IxParserContext := { inputCtx, env, prec := 0 }
      if atEOI ctx s then
        .ok (Syntax.mkNodeListF SyntaxKindF.moduleKind revCmds.reverse, env)
      else
        let iniSz := s.stackSize
        (commandFn ctx s).bindState fun s' =>
          match s'.errorMsg with
          | some err => .error (ParserError.toString inputCtx err)
          | none =>
            let cmd := match s'.stxStack.rev with | x :: _ => x | [] => .missing
            let sClean := s'.shrinkStack iniSz
            if cmdUpdatesParserEnv cmd then
              (updateParserEnvFromCommand env cmd).bindParserEnv fun env' =>
                parseModuleLoop inputCtx env' sClean (cmd :: revCmds) fuel
            else
              parseModuleLoop inputCtx env sClean (cmd :: revCmds) fuel

/-- Parse a complete `.ix` / `.lean` UTF-8 `Sym` into a `SyntaxKindF.moduleKind` AST
    and the resulting `IxParserEnv`. -/
def parseModuleBytesWithEnv (bytes : Sym) (env : IxParserEnv := defaultParserEnv) :
    Except String (Stx × IxParserEnv) :=
  let inputCtx := InputContext.mkInputContextFromBytes bytes
  parseModuleLoop inputCtx env (ParserState.init inputCtx.bytes) [] parseFuel

/-- Parse a complete `.ix` / `.lean` source string into a `SyntaxKindF.moduleKind` AST
    and the resulting `IxParserEnv`. 100% pure and deterministic (zero `IO`). -/
def parseModuleWithEnv (input : String) (_fileName : String := "<input>")
    (env : IxParserEnv := defaultParserEnv) : Except String (Stx × IxParserEnv) :=
  parseModuleBytesWithEnv (Sym.ofString input) env

/-- Parse a complete `.ix` / `.lean` source string into an `Stx` tree. -/
def parseModule (input : String) (fileName : String := "<input>")
    (env : IxParserEnv := defaultParserEnv) : Except String Stx :=
  match parseModuleWithEnv input fileName env with
  | .ok (stx, _) => .ok stx
  | .error e => .error e

/-- Substring check on raw UTF-8 `String` for banned `set_option` directives. -/
def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Check that source text does not enable `autoImplicit` or `relaxedAutoImplicit`
    (Pollack Defense 1: hard-ban). -/
def checkNoBannedAutoImplicitOption (src : String) : Except String Unit := do
  -- Normalize whitespace runs so `set_option   autoImplicit   true` is caught.
  let norm := String.intercalate " " (src.splitOn "\n" |>.flatMap (fun l =>
    l.splitOn "\r" |>.flatMap (fun l2 =>
      l2.splitOn "\t" |>.flatMap (fun l3 =>
        l3.splitOn " " |>.filter (!·.isEmpty)))))
  if containsSubstr norm "set_option autoImplicit true" then
    throw "Pollack Defense 1: `set_option autoImplicit true` is hard-banned"
  if containsSubstr norm "set_option relaxedAutoImplicit true" then
    throw "Pollack Defense 1: `set_option relaxedAutoImplicit true` is hard-banned"
  if containsSubstr norm "set_option autoImplicit 1" ||
     containsSubstr norm "set_option relaxedAutoImplicit 1" then
    throw "Pollack Defense 1: enabling autoImplicit/relaxedAutoImplicit is hard-banned"
  pure ()

/-- Strict Pollack-safe parser entrypoint: enforces `Sym.validateUtf8SourceSafe`
    (RFC 3629 UTF-8 + bidi/invisible/control ban) and rejects `set_option autoImplicit true` /
    `set_option relaxedAutoImplicit true` before parsing against `env`. -/
def parseModuleBytesStrict (bytes : Sym) (env : IxParserEnv := defaultParserEnv) :
    Except String (Stx × IxParserEnv) := do
  unless Sym.validateUtf8SourceSafe bytes do
    throw "Pollack Defense 2: invalid UTF-8 or banned bidi/invisible/control character in source"
  checkNoBannedAutoImplicitOption (Sym.toString bytes)
  parseModuleBytesWithEnv bytes env

end Ix.Frontend.Parser
