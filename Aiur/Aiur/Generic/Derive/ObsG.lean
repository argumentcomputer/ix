import Aiur.Generic.Derive.ObsExt
import Aiur.Generic.Derive.Elab
import Aiur.Generic.Refinement.ObsG
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

/-! # Deriving path lemmas for oracle-parameterized observed derivations

Mirrors `Aiur.Generic.Derive.ObsExt` for the oracle-parameterized semantics
(`Aiur.Generic.SourceSemantics.ObsFnG`). For every supported function `f`, this deriver emits:

* `«f».PathG` and `«f».obsG` (and, when a function retains negative facts after the call equation,
  `«f».PathXG` and `«f».obsxG`),
* `«f».SegG<i>` and `«f».segG<i>` (and `SegXG<i>`/`segXG<i>`) for segmented `let`-bound matches,
* `«f».lookupG` for single-parameter generic functions, avoiding name clashes with `ObsExt`'s
  `«f».lookup` when both coexist in `Target.obs F` and share `W` and `Names.*`.

Each `PathG` and `SegG` is polymorphic in `{α : Type}`, `(isOracle : String → Bool)`, and
`(O : String → List (SourceValue F) → Heap F → SourceValue F → Heap F → List α → Prop)`.
Every call records an `ObsFnG W isOracle O ... cs_i lg_i` field, and every path carries both
`calls = ...` and `log = ...`. Each `«f».obsG` takes `(hno : isOracle symbol = false)` and
`(ev : ObsFnG W isOracle O ... calls log)` and enters the body through `ObsFnG.function_inv`. -/

namespace Aiur.Generic.Derive.ObsG

open Aiur.Generic
open Aiur.Generic.SourceSemantics (instanceName constructorName)
open Aiur (BinOp)
open Aiur.Generic.Derive.ObsExt
  (T Piece renderPieces Seg renderSegs M St Path Ctor Req Env
   fresh binder assign addFact isDead useLemma resolveT modifyPath request segmentable
   instName ctorName constField constCompound patInv negArm
   rename requestMismatch generous clearInverted bullet armToken patShape placeTag blockDups
   sanitize uniqueName combine strHash tableArms skipIf)

abbrev NameTable := ObsExt.NameTable
abbrev Failure := ObsExt.Failure
abbrev Derived := ObsExt.Derived
abbrev Run := ObsExt.Run

/-- The group of a function: its name's first component. -/
def group (name : String) : String := ObsExt.group name

/-- Opens the path lemmas' namespace (`Target.obs F`), sharing `W` and `Names.*` with `ObsExt`. -/
def openText (F : Type) [Target F] : String := ObsExt.openText F

/-- Closes the path lemmas' namespace (`Target.obs F`). -/
def closeText (F : Type) [Target F] : String := ObsExt.closeText F

/-- Reads the program's table of names (`Target.obsNames`), verifying its declared hash. -/
def nameTable (F : Type) [Target F] : Except String NameTable := ObsExt.nameTable F

/-- The rendered path lemmas of a derivation run. -/
def text (F : Type) [Target F] (run : Run) : String := run.text F

/-- Functions inverted without segmenting `let`-bound matches. -/
def unsegmented : List String := []

/-- Structural recursion bound for the traversal, strictly above the 20000-step work budget. -/
def defaultFuel : Nat := 2000000

/-- Renders a right-nested concatenation of log-segment variables, or `[]` when empty. -/
def renderLogs : List String → String
  | [] => "[]"
  | [l] => l
  | l :: rest => s!"({l} ++ {renderLogs rest})"

private def oracleParamBinders : String :=
  "{α : Type} (isOracle : String → Bool)\n" ++
  "    (O : String → List (SourceValue F) → Heap F → SourceValue F → Heap F → List α → Prop)"

private def oracleImplicitBinders : String :=
  "{α : Type} {isOracle : String → Bool}\n" ++
  "    {O : String → List (SourceValue F) → Heap F → SourceValue F → Heap F → List α → Prop}"

section
variable {F : Type} [Field F] [DecidableEq F] [Target F]

/-- The leaf: records the `calls = ...` and `log = ...` equations, then closes with the path
constructor of `ind`. -/
def leaf (sc ind : String) (segs : List Seg) (logs : List String) : M F (List String) := do
  let hcName ← fresh (sc ++ "/leaf") "hc"
  let hlogName ← fresh (sc ++ "/leaf") "hlog"
  let s ← get
  if s.ctors.size ≥ s.maxPaths then throw "too many paths"
  if s.path.facts.size > 150 then throw "too many facts on a path"
  let p := s.path
  let lemmas := ["List.append_assoc", "List.cons_append", "List.nil_append", "List.append_nil",
    "instanceName_plain_none", "instanceName_plain_some"] ++ p.lemmas.toList
  let callsT := renderSegs p.subst segs
  let logsT := renderLogs logs
  let kept := p.facts.filter fun (_, _, _, subj) => match subj with
    | some v => match v.resolve p.subst with | .v _ => true | _ => false
    | none => true
  let kept := kept.map fun (n, f, pr, subj) => match f with
    | [.s "(", .t a, .s " : SourceValue F) = ", .t b] =>
        if p.stored && a.resolve p.subst == b.resolve p.subst then (n, f, "rfl", subj)
        else (n, f, pr, subj)
    | _ => (n, f, pr, subj)
  let logPrf := "(by first | rfl | simp only [List.append_assoc, List.nil_append, List.append_nil])"
  let facts := (kept.push (hcName, [.s s!"calls = {callsT}"],
    s!"(by first | rfl | simp only [{", ".intercalate lemmas.eraseDups}])", none)).push
    (hlogName, [.s s!"log = {logsT}"], logPrf, none)
  let p := { p with facts := facts }
  let binders := p.binders.toList.filter fun (n, _) => (p.subst.lookup n).isNone
  let base := sanitize ("_".intercalate p.tokens.toList)
  let name := uniqueName (s.ctors.map (·.name)) base
  let fields := (p.facts.toList.map fun (n, f, _, _) => s!"({n} : {renderPieces p.subst f})")
    ++ (p.late.toList.map fun (n, f, _) => s!"({n} : {renderPieces p.subst f})")
  let bs := binders.map fun (n, t) => s!"({n} : {t})"
  let text := s!"  | {name}" ++
    (if bs.isEmpty then "" else "\n      " ++ " ".intercalate bs) ++
    String.join (fields.map ("\n      " ++ ·))
  let unit := s.unit
  let shown := binders.foldl (fun acc (n, _) => acc.insert s!"{unit}/0/{n}") s.shown
  let shown := p.facts.foldl (fun acc (n, _, _, _) => acc.insert s!"{unit}/0/{n}") shown
  let shown := p.late.foldl (fun acc (n, _, _) => acc.insert s!"{unit}/1/{n}") shown
  let dup := ((binders.map (·.1) ++ p.facts.toList.map (·.1) ++ p.late.toList.map (·.1)).foldl
    (fun (acc : Std.HashSet String × Option String) n =>
      if acc.1.contains n then (acc.1, if acc.2.isSome then acc.2 else some n)
      else (acc.1.insert n, acc.2))
    (∅, none)).2
  let fatal := match s.fatal, dup with
    | some m, _ => some m
    | none, some n => some s!"constructor `{name}` of `{ind}` would have two fields named `{n}`"
    | none, none => none
  modify fun s => { s with ctors := s.ctors.push { name, text }, shown := shown, fatal := fatal }
  let norm := if p.stored then
      let hs := p.hyps.toList
      [s!"try simp only [Value.type, List.map_cons, List.map_nil] at {" ".intercalate hs} ⊢"]
    else []
  let holes := String.join (binders.map fun _ => " _")
  let proofs := String.join (p.facts.toList.map fun (_, _, pr, _) => " " ++ pr) ++
    String.join (p.late.toList.map fun (_, _, pr) => " " ++ pr)
  return norm ++ [s!"exact {ind}.{name}{holes}{proofs}"]

/-! ## Inversion -/

abbrev K (F : Type) [DecidableEq F] := List Seg → List String → M F (List String)

mutual
  /-- Invert `ObsExprG` derivation `d` of `e` (input heap `hin`; destinations `dv`, `dh`), then
  continue with the call segments and log segments. -/
  def inv : Nat → String → Expr F → String → Env → T → T → T → K F → M F (List String)
    | 0, _, _, _, _, _, _, _, _ => throw "too large"
    | fuel + 1, sc0, e, d, env, hin, dv, dh, k =>
        invIn fuel (blockDups e) sc0 e d env hin dv dh k

  /-- `inv` inside a block with shared statement tags `dups` and block place `sc0`. -/
  def invIn : Nat → List String → String → Expr F → String → Env → T → T → T → K F →
      M F (List String)
    | 0, _, _, _, _, _, _, _, _, _ => throw "too large"
    | fuel + 1, dups, sc0, e, d, env, hin, dv, dh, k => do
        let s ← get
        if s.work ≥ 20000 then throw "too large"
        set { s with work := s.work + 1 }
        let sc := sc0 ++ "/" ++ placeTag dups e
        let fresh := fresh sc
        let binder := binder sc
        let assign := assign sc
        match e with
        | .var n =>
            let some t := env.lookup n | throw s!"unbound variable {n}"
            let s ← get
            if s.lookups + env.length > s.maxLookups then throw "too costly (variable lookups)"
            set { s with lookups := s.lookups + env.length }
            let l ← fresh "l"
            assign dv t
            assign dh hin
            return [s!"obtain ⟨{l}, rfl, rfl, rfl⟩ := {d}.var_inv", s!"cases {l}"] ++ (← k [] [])
        | .literal c =>
            assign dv (.field (field c))
            assign dh hin
            return [s!"obtain ⟨rfl, rfl, rfl, rfl⟩ := {d}.literal_inv"] ++ (← k [] [])
        | .global n (some t) =>
            match ← (try some <$> constField n t catch _ => pure none) with
            | some (c, l) =>
                assign dv (.field c)
                assign dh hin
                return [s!"obtain ⟨rfl, rfl, rfl, rfl⟩ := {d}.global_literal_inv {l}"] ++
                  (← k [] [])
            | none =>
                let (u, l) ← constCompound n t
                assign dv u
                assign dh hin
                return [s!"obtain ⟨rfl, rfl, rfl, rfl⟩ := {d}.global_value_inv {l}"] ++
                  (← k [] [])
        | .tuple es | .array es =>
            let vs ← fresh "vs"; let a ← fresh "a"
            let items ← es.mapM fun _ => binder "v" "SourceValue F"
            assign dv (.tuple (items.map .v))
            let lem := match e with | .tuple _ => "tuple_inv" | _ => "array_inv"
            return [s!"obtain ⟨{vs}, {a}, rfl⟩ := {d}.{lem}"] ++
              (← invArgs fuel sc 0 es a env hin items dh k)
        | .construct name targs ctor es =>
            let (lit, lem) ← instName name targs
            let vs ← fresh "vs"; let a ← fresh "a"; let hr ← fresh "hres"
            let items ← es.mapM fun _ => binder "v" "SourceValue F"
            assign dv (.ctor lit ctor (items.map .v))
            return [s!"obtain ⟨{vs}, {a}, {hr}⟩ := {d}.construct_inv", s!"rw [{lem}] at {hr}",
              s!"subst {hr}"] ++ (← invArgs fuel sc 0 es a env hin items dh k)
        | .constructAs _ t ctor es =>
            let (lit, lem) ← ctorName t
            let vs ← fresh "vs"; let a ← fresh "a"; let hr ← fresh "hres"
            let items ← es.mapM fun _ => binder "v" "SourceValue F"
            assign dv (.ctor lit ctor (items.map .v))
            return [s!"obtain ⟨{vs}, {a}, {hr}⟩ := {d}.constructAs_inv", s!"rw [{lem}] at {hr}",
              s!"subst {hr}"] ++ (← invArgs fuel sc 0 es a env hin items dh k)
        | .store x =>
            let v ← binder "v" "SourceValue F"; let m ← binder "m" "Heap F"; let d' ← fresh "d"
            let hm ← fresh "hm"
            assign dv (.ptr (.v v) (.v m))
            match ← resolveT dh with
            | .v n => addFact hm [.s s!"{n} = ", .t (.snoc (.v m) (.v v))] hm
            | _ => throw "store destination is not a variable"
            modifyPath fun p => { p with stored := true }
            return [s!"obtain ⟨{v}, {m}, {d'}, rfl, {hm}⟩ := {d}.store_inv"] ++
              (← inv fuel sc x d' env hin (.v v) (.v m) k)
        | .load x =>
            let p ← binder "p" "SourceValue F"; let d' ← fresh "d"; let ld ← fresh "ld"
            let rest ← inv fuel sc x d' env hin (.v p) dh fun segs logs => do
              addFact ld [.s "loadValue ", .t dh, .s " ", .t (.v p), .s " = .ok ", .t dv] ld
              k segs logs
            return [s!"obtain ⟨{p}, {d'}, {ld}⟩ := {d}.load_inv"] ++ rest
        | .call name targs es =>
            let (lit, lem) ← instName name targs
            useLemma lem
            let vs ← fresh "vs"; let m ← binder "m" "Heap F"; let c1 ← fresh "c"
            let c2 ← binder "cs" "List (Call F)"; let l1 ← fresh "l"
            let l2 ← binder "lg" "List α"; let a ← fresh "a"; let ev ← fresh "ev"
            let items ← es.mapM fun _ => binder "v" "SourceValue F"
            let rest ← invArgs fuel (sc0 ++ "/call") 0 es a env hin items (.v m) fun s1 ls1 => do
              let argPieces : List Piece :=
                ((items.map fun i => [Piece.t (.v i)]).intersperse [Piece.s ", "]).flatten
              addFact ev ([.s s!"ObsFnG W isOracle O {lit} ["] ++ argPieces ++
                [.s "] ", .t (.v m), .s " ", .t dv, .s " ", .t dh, .s s!" {c2} {l2}"]) ev
              k (s1 ++ [.call lit (items.map .v) (.v m), .sub c2]) (ls1 ++ [l2])
            return [s!"obtain ⟨{vs}, {m}, {c1}, {c2}, {l1}, {l2}, {a}, {ev}, rfl, rfl⟩ := {d}.call_inv",
              s!"rw [{lem}] at {ev}"] ++ rest
        | .binary op l r =>
            let x ← binder "x" "SourceValue F"; let y ← binder "y" "SourceValue F"
            let m ← binder "m" "Heap F"
            let c1 ← fresh "c"; let c2 ← fresh "c"; let l1 ← fresh "l"; let l2 ← fresh "l"
            let dl ← fresh "d"; let dr ← fresh "d"; let o ← fresh "op"
            let opName := match op with
              | .add => ".add" | .sub => ".sub" | .mul => ".mul" | .div => ".div"
            let rest ← inv fuel (sc ++ "/l") l dl env hin (.v x) (.v m) fun s1 ls1 =>
              inv fuel (sc ++ "/r") r dr env (.v m) (.v y) dh fun s2 ls2 => do
                addFact o [.s s!"evalBinOp {opName} (", .t (.v x), .s " : SourceValue F) (",
                  .t (.v y), .s " : SourceValue F) = .ok ", .t dv] o
                k (s1 ++ s2) (ls1 ++ ls2)
            return [s!"obtain ⟨{x}, {y}, {m}, {c1}, {c2}, {l1}, {l2}, {dl}, {dr}, {o}, rfl, rfl⟩ := {d}.binary_inv"] ++
              rest
        | .builtin op es =>
            let vs ← fresh "vs"; let a ← fresh "a"; let ap ← fresh "ap"
            let items ← es.mapM fun _ => binder "v" "SourceValue F"
            let rest ← invArgs fuel sc 0 es a env hin items dh fun segs logs => do
              match op, items with
              | .ascribe _, [x] =>
                  let eq ← fresh "eq"
                  assign dv (.v x)
                  return [s!"have {eq} := Builtin.ascribe_inv {ap}", s!"subst {eq}"] ++
                    (← k segs logs)
              | .debug _, _ =>
                  let eq ← fresh "eq"
                  assign dv (.tuple [])
                  return [s!"have {eq} := Builtin.debug_inv {ap}", s!"subst {eq}"] ++
                    (← k segs logs)
              | .assertEq _, [x, y] =>
                  let eq ← fresh "heq"
                  addFact eq [.s "(", .t (.v x), .s " : SourceValue F) = ", .t (.v y)] eq
                  assign dv (.tuple [])
                  return [s!"obtain ⟨{eq}, rfl⟩ := Builtin.assertEq_inv {ap}"] ++
                    (← k segs logs)
              | _, _ => throw "builtin arity"
            return [s!"obtain ⟨{vs}, {a}, {ap}⟩ := {d}.builtin_inv"] ++ rest
        | .index x i | .project x i =>
            let p ← binder "p" "SourceValue F"; let d' ← fresh "d"; let pr ← fresh "pr"
            let lem := match e with | .index _ _ => "index_inv" | _ => "project_inv"
            let rest ← inv fuel sc x d' env hin (.v p) dh fun segs logs => do
              addFact pr [.s "projectValue (", .t (.v p), .s s!" : SourceValue F) {i} = .ok ",
                .t dv] pr
              k segs logs
            return [s!"obtain ⟨{p}, {d'}, {pr}⟩ := {d}.{lem}"] ++ rest
        | .slice x a b =>
            let p ← binder "p" "SourceValue F"; let d' ← fresh "d"; let pr ← fresh "sl"
            let bs := match b with | some n => s!"(some {n})" | none => "none"
            let rest ← inv fuel sc x d' env hin (.v p) dh fun segs logs => do
              addFact pr [.s "sliceValue (", .t (.v p), .s s!" : SourceValue F) {a} {bs} = .ok ",
                .t dv] pr
              k segs logs
            return [s!"obtain ⟨{p}, {d'}, {pr}⟩ := {d}.slice_inv"] ++ rest
        | .member x f =>
            let p ← binder "p" "SourceValue F"; let d' ← fresh "d"; let pr ← fresh "mb"
            let rest ← inv fuel sc x d' env hin (.v p) dh fun segs logs => do
              addFact pr [.s s!"memberValue [] {fieldRef f} (", .t (.v p),
                .s " : SourceValue F) = .ok ", .t dv] pr
              k segs logs
            return [s!"obtain ⟨{p}, {d'}, {pr}⟩ := {d}.member_inv"] ++ rest
        | .neg x =>
            let p ← binder "p" "SourceValue F"; let d' ← fresh "d"; let pr ← fresh "ng"
            let rest ← inv fuel sc x d' env hin (.v p) dh fun segs logs => do
              addFact pr [.s "evalNeg (", .t (.v p), .s " : SourceValue F) = .ok ", .t dv] pr
              k segs logs
            return [s!"obtain ⟨{p}, {d'}, {pr}⟩ := {d}.neg_inv"] ++ rest
        | .repeat x n =>
            let p ← binder "v" "SourceValue F"; let d' ← fresh "d"
            assign dv (.rep n (.v p))
            return [s!"obtain ⟨{p}, {d'}, rfl⟩ := {d}.repeat_inv"] ++
              (← inv fuel sc x d' env hin (.v p) dh k)
        | .update paths es =>
            let vs ← fresh "vs"; let a ← fresh "a"; let up ← fresh "up"
            let items ← es.mapM fun _ => binder "v" "SourceValue F"
            let ps := list (paths.map fun p => list (p.map updateStep))
            let rest ← invArgs fuel sc 0 es a env hin items dh fun segs logs => do
              addFact up ([.s s!"Update.value [] {ps} ["] ++
                ((items.map (fun i => [Piece.t (.v i)])).intersperse [.s ", "]).flatten ++
                [.s "] = .ok ", .t dv]) up
              k segs logs
            return [s!"obtain ⟨{vs}, {a}, {up}⟩ := {d}.update_inv"] ++ rest
        | .hint t key _ =>
            unless ObsExt.closed t do throw "generic hint"
            let x ← binder "x" "SourceValue F"; let c ← binder "k" "Constant F"
            let d' ← fresh "d"; let tp ← fresh "ty"
            assign dv (.app "Constant.toValue" [.v c])
            let rest ← inv fuel sc key d' env hin (.v x) dh fun segs logs => do
              addFact tp [.s s!"W.typed (Generic.Ty.toCore (Generic.Ty.subst [] {ty t})) ",
                .t (.v c), .s " = true"] tp
              k segs logs
            return [s!"obtain ⟨{x}, {c}, {d'}, {tp}, rfl⟩ := {d}.hint_inv"] ++ rest
        | .letValue pat x b =>
            if ← segmentable x then
              return ← letSegment fuel dups sc0 sc e pat x b d env hin dv dh k
            let v ← binder "v" "SourceValue F"; let m ← binder "m" "Heap F"
            let bs ← fresh "bs"; let c1 ← fresh "c"; let c2 ← fresh "c"
            let l1 ← fresh "l"; let l2 ← fresh "l"
            let dx ← fresh "d"; let mt ← fresh "mt"; let db ← fresh "d"
            let rest ← inv fuel sc x dx env hin (.v v) (.v m) fun s1 ls1 => do
              let (pl, binds) ← patInv (sc ++ "/pat") (.v v) pat mt (.v m)
              if ← isDead then return pl
              return pl ++ (← invIn fuel dups sc0 b db (binds ++ env) (.v m) dv dh fun s2 ls2 =>
                k (s1 ++ s2) (ls1 ++ ls2))
            return [s!"obtain ⟨{v}, {m}, {bs}, {c1}, {c2}, {l1}, {l2}, {dx}, {mt}, {db}, rfl, rfl⟩ := {d}.letValue_inv"] ++
              rest
        | .matchValue x arms =>
            let v ← binder "v" "SourceValue F"; let m ← binder "m" "Heap F"
            let bs ← fresh "bs"; let body ← fresh "body"
            let c1 ← fresh "c"; let c2 ← fresh "c"; let l1 ← fresh "l"; let l2 ← fresh "l"
            let dx ← fresh "d"; let sel ← fresh "sel"; let db ← fresh "d"
            let rest ← inv fuel (sc ++ "/on") x dx env hin (.v v) (.v m) fun s1 ls1 =>
              invArms fuel dups sc0 sc arms (arms.length > 1) (arms.length ≥ tableArms) sel db env
                (.v v) (.v m) dv dh fun s2 ls2 => k (s1 ++ s2) (ls1 ++ ls2)
            return [s!"obtain ⟨{v}, {m}, {bs}, {body}, {c1}, {c2}, {l1}, {l2}, {dx}, {sel}, {db}, rfl, rfl⟩ := {d}.matchValue_inv"] ++
              rest
        | .global _ none => throw "unannotated global"
        | .record _ _ => throw "record expression"
        | .control _ _ => throw "control"

  /-- Inverts `let pat = x; b` where `x` is a multi-arm match using a standalone `SegG`/`segG`
  inductive and theorem. -/
  def letSegment : Nat → List String → String → String → Expr F → Pattern F → Expr F → Expr F →
      String → Env → T → T → T → K F → M F (List String)
    | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => throw "too large"
    | fuel + 1, dups, sc0, sc, e, pat, x, b, d, env, hin, dv, dh, k => do
        let fresh := fresh sc
        let binder := binder sc
        let s ← get
        let some body := s.body | throw "segment without a body"
        let some pos := body.find? e | throw "segment position"
        let pos := pos ++ [0]
        let names := env.map (·.1)
        let segName ← match s.segs.find? (·.1 == pos) with
          | some (_, n, _) => pure n
          | none => genSegment fuel sc pos names x
        let v ← binder "v" "SourceValue F"; let m ← binder "m" "Heap F"
        let bs ← fresh "bs"; let c1 ← binder "cs" "List (Call F)"; let c2 ← fresh "c"
        let l1 ← binder "lg" "List α"; let l2 ← fresh "l"
        let dx ← fresh "d"; let mt ← fresh "mt"; let db ← fresh "d"; let sg ← fresh "sg"
        addFact sg ([.s s!"«{s.fname}».{segName} isOracle O"] ++
          (env.map fun (_, t) => [Piece.s " ", .t t]).flatten ++
          [.s " ", .t hin, .s " ", .t (.v v), .s " ", .t (.v m), .s s!" {c1} {l1}"]) sg
        let (pl, binds) ← patInv (sc ++ "/pat") (.v v) pat mt (.v m)
        let rest ← if ← isDead then pure pl else
          pure (pl ++ (← invIn fuel dups sc0 b db (binds ++ env) (.v m) dv dh fun s2 ls2 =>
            k ([Seg.sub c1] ++ s2) (l1 :: ls2)))
        return [s!"obtain ⟨{v}, {m}, {bs}, {c1}, {c2}, {l1}, {l2}, {dx}, {mt}, {db}, rfl, rfl⟩ := {d}.letValue_inv",
          s!"have {sg} := «{s.fname}».{segName.decapitalize} {dx}", s!"clear {dx}"] ++ rest

  /-- Generates the segment inductive and theorem at `pos` over local environment `names`. -/
  def genSegment : Nat → String → List Nat → List String → Expr F → M F String
    | 0, _, _, _, _ => throw "too large"
    | fuel + 1, sc, pos, names, x => do
        let s0 ← get
        let segName ← request sc "Seg" (toString (s0.segs.size + 1)) 2
        let saved ← get
        let es := names.zipIdx.map fun (n, i) => s!"e{i}_{sanitize n}"
        set { saved with path := {}, ctors := #[], params := es ++ ["h", "r", "h'", "calls", "log"], inSeg := true, unit := saved.segs.size + 1 }
        let script ← inv fuel (sc ++ "/seg") x "d0" (names.zip (es.map T.v))
          (.v "h") (.v "r") (.v "h'") (leaf (sc ++ "/seg") s!"«{saved.fname}».{segName}")
        let st ← get
        let lean := saved.leanName
        let ebind := if es.isEmpty then "" else s!"({" ".intercalate es} : SourceValue F) "
        let eimpl := if es.isEmpty then "" else s!"\{{" ".intercalate es} : SourceValue F} "
        let eargs := String.join (es.map (" " ++ ·))
        let locals := list ((names.zip es).map fun (n, e) => s!"({q n}, {e})")
        let ind := s!"/-- The oracle-parameterized `let`-bound match of `{saved.fname}` at `{pos}`. -/\n" ++
          s!"inductive «{saved.fname}».{segName} {oracleParamBinders}\n" ++
          s!"    {ebind}(h : Heap F) (r : SourceValue F) (h' : Heap F)\n" ++
          "    (calls : List (Call F)) (log : List α) : Prop where\n" ++
          "\n".intercalate (st.ctors.toList.map (·.text)) ++ "\n"
        let thm := s!"/-- **Every `ObsExprG` derivation of the `let`-bound match of `{saved.fname}` at `{pos}` takes one of its paths.** -/\n" ++
          s!"theorem «{saved.fname}».{segName.decapitalize} {oracleImplicitBinders}\n" ++
          s!"    {eimpl}\{h h' : Heap F} \{r : SourceValue F}\n" ++
          s!"    \{calls : List (Call F)} \{log : List α}\n" ++
          s!"    (d0 : ObsExprG W isOracle O [] {locals} (Expr.sub {lean}.body {list (pos.map toString)}) h r h' calls log) :\n" ++
          s!"    «{saved.fname}».{segName} isOracle O{eargs} h r h' calls log := by\n" ++
          s!"  simp only [Expr.sub, Expr.childAt, Expr.children, {lean}, List.map_cons, List.map_nil] at d0\n" ++
          "\n".intercalate ((clearInverted script).map ("  " ++ ·)) ++ "\n"
        let segs := saved.segs.push (pos, segName, ind ++ "\n" ++ thm)
        set { saved with counter := st.counter, names := st.names, abbrevs := st.abbrevs, work := st.work, lookups := st.lookups, segs := segs, lateUsed := st.lateUsed, trace := st.trace, ords := st.ords, shown := st.shown, fatal := st.fatal }
        return segName

  /-- Inverts an `ObsArgsG` derivation `a` element by element. -/
  def invArgs : Nat → String → Nat → List (Expr F) → String → Env → T → List String → T → K F →
      M F (List String)
    | 0, _, _, _, _, _, _, _, _, _ => throw "too large"
    | fuel + 1, sc, i, es, a, env, hin, items, dh, k =>
        match es, items with
        | [], [] => do
            assign (sc ++ "/end") dh hin
            return [s!"obtain ⟨rfl, rfl, rfl, rfl⟩ := {a}.nil_inv"] ++ (← k [] [])
        | e :: es, it :: its => do
            let me := s!"{sc}/{i}"
            let fresh := fresh me
            let binder := binder me
            let vs ← fresh "vs"; let m ← binder "m" "Heap F"
            let c1 ← fresh "c"; let c2 ← fresh "c"; let l1 ← fresh "l"; let l2 ← fresh "l"
            let dh' ← fresh "d"; let a' ← fresh "a"
            return [s!"obtain ⟨{it}, {vs}, {m}, {c1}, {c2}, {l1}, {l2}, rfl, {dh'}, {a'}, rfl, rfl⟩ := {a}.cons_inv"] ++
              (← inv fuel me e dh' env hin (.v it) (.v m) fun s1 ls1 =>
                invArgs fuel sc (i + 1) es a' env (.v m) its dh fun s2 ls2 =>
                  k (s1 ++ s2) (ls1 ++ ls2))
        | _, _ => throw "argument arity"

  /-- Inverts the arms of a `matchValue` derivation in order. -/
  def invArms : Nat → List String → String → String → List (Pattern F × Expr F) → Bool → Bool →
      String → String → Env → T → T → T → T → K F → M F (List String)
    | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => throw "too large"
    | fuel + 1, dups, sc0, sc, arms, multi, table, sel, db, env, V, heap, dv, dh, k =>
        match arms with
        | [] => return [s!"exact (selectArm_nil_inv {sel}).elim"]
        | (p, b) :: rest => do
            let arm := sc ++ "/arm " ++ patShape p
            let fresh := fresh arm
            let mt ← fresh "mt"; let nm ← fresh "nm"; let sel' ← fresh "sel"
            let saved := (← get).path
            if multi then modifyPath fun q => { q with
              tokens := q.tokens.push (armToken p),
              ctx := combine q.ctx (strHash (patShape p)),
              ctxs := q.ctxs ++ "/" ++ armToken p }
            let (pl, binds) ← patInv (arm ++ "/pat") V p mt heap
            if table && !(← isDead) then
              let s ← get
              let Vr := V.resolve s.path.subst
              if (match Vr with | .v n => s.params.contains n | _ => false) then
                modifyPath fun q => { q with facts := q.facts.filter fun (_, _, _, subj) =>
                  match subj with | some u => u.resolve q.subst != Vr | none => true }
            let pos ← if ← isDead then pure [] else
              if multi then inv fuel arm b db (binds ++ env) heap dv dh k
              else invIn fuel dups sc0 b db (binds ++ env) heap dv dh k
            modify fun s => { s with path := saved }
            let (nl, dead) ← negArm arm V p nm
            let negRest ← if dead then pure [] else
              invArms fuel dups sc0 sc rest multi table sel' db env V heap dv dh k
            modify fun s => { s with path := saved }
            return [s!"rcases selectArm_cons_inv {sel} with ⟨{mt}, rfl⟩ | ⟨{nm}, {sel'}⟩"] ++
              bullet (pl ++ pos) ++ bullet (nl ++ negRest)
end

/-! ## One function -/

/-- Derives either `«f».PathG` / `«f».obsG` (`x = false`) or the extended `«f».PathXG` /
`«f».obsxG` (`x = true`) for one function. -/
def functionPass (table : NameTable) (src : Aiur.Generic.Source F) (f : Function F) (index : Nat)
    (x : Bool) (maxChars : Nat := if generous F f.name then 4000000 else 400000) :
    Except Failure (String × Array (String × String × String) × Array (String × String × String) × Nat × Bool) := do
  if f.typeParams.length > 1 then throw (.skip "several type parameters")
  if f.name.startsWith "$" then throw (.skip "internal function")
  if ControlLower.hasControl f.body then throw (.skip "control")
  let sfx := if x then "XG" else "G"
  let obsSfx := if x then "xG" else "G"
  let tp := f.typeParams.head?
  let ps := f.params.map fun (n, _) => "x_" ++ n
  let params := ps ++ ["h", "r", "h'", "calls", "log"]
  let env : Env := (f.params.map (·.1)).zip (ps.map .v)
  let leanName := functionConst F f.name
  let source := Target.source F
  let program := Target.program F
  let body : M F (List String) :=
    inv defaultFuel "" f.body "d0" env (.v "h") (.v "r") (.v "h'")
      (leaf "" s!"«{f.name}».Path{sfx}")
  let maxLookups := if generous F f.name then 40000 else 3000
  let init : St F := { counter := 1, params, src := some src, typeParam := tp, maxLookups, fname := f.name, leanName, body := some f.body, segment := !unsegmented.contains f.name, late := x, suffix := sfx }
  let (tbind, targ, tibind, symbol, lookupThm, lookupDecl) := match tp with
    | none => ("", "", "", q f.name, s!"{leanName}.lookup", "")
    | some tp =>
        (s!"(t_{tp} : Generic.Ty) ", s!" t_{tp}", s!"\{t_{tp} : Generic.Ty} ",
         s!"(Instance.mk {q f.name} [t_{tp}]).symbol", s!"(«{f.name}».lookupG t_{tp})",
         if x then "" else
         s!"/-- The program resolves `{f.name}` at each instance to its closure. -/\n" ++
         s!"theorem «{f.name}».lookupG (t_{tp} : Generic.Ty) :\n" ++
         s!"    {source}.program.sourceFunction? (Instance.mk {q f.name} [t_{tp}]).symbol =\n" ++
         s!"      some \{ types := [({q tp}, t_{tp})],\n" ++
         s!"             params := {leanName}.params.map fun (p, pt) => (p, (pt.subst [({q tp}, t_{tp})]).toCore),\n" ++
         s!"             body := {leanName}.body } :=\n" ++
         s!"  Program.sourceFunction?_of_mem_one (f := {leanName}) {program}.functionNames_nodup\n" ++
         s!"    (List.getElem_mem (l := {program}.functions) (n := {index}) (by decide +kernel)) rfl t_{tp}\n\n")
  let pbind := if ps.isEmpty then "" else s!"({" ".intercalate ps} : SourceValue F) "
  let pargs := if ps.isEmpty then "" else " " ++ " ".intercalate ps
  let ibind := if ps.isEmpty then "" else s!"\{{" ".intercalate ps} : SourceValue F} "
  let render (script : List String) (st : St F) : String :=
    let ind := s!"/-- The oracle-parameterized evaluation paths of `{f.name}`: one constructor per combination of selected arms" ++
      (if x then ", with the facts of the arms not taken." else ".") ++ " -/\n" ++
      s!"inductive «{f.name}».Path{sfx} {oracleParamBinders}\n" ++
      s!"    {tbind}{pbind}(h : Heap F) (r : SourceValue F) (h' : Heap F)\n" ++
      "    (calls : List (Call F)) (log : List α) : Prop where\n" ++
      "\n".intercalate (st.ctors.toList.map (·.text)) ++ "\n"
    let thm := s!"/-- **Every non-oracle `ObsFnG` derivation of `{f.name}` takes one of its paths.** -/\n" ++
      s!"theorem «{f.name}».obs{obsSfx} {oracleImplicitBinders}\n" ++
      s!"    {tibind}{ibind}\{h h' : Heap F} \{r : SourceValue F}\n" ++
      s!"    \{calls : List (Call F)} \{log : List α}\n" ++
      s!"    (hno : isOracle {symbol} = false)\n" ++
      s!"    (ev : ObsFnG W isOracle O {symbol} {list ps} h r h' calls log) :\n" ++
      s!"    «{f.name}».Path{sfx} isOracle O{targ}{pargs} h r h' calls log := by\n" ++
      s!"  have d0 := ObsFnG.function_inv (s := {source}) {lookupThm}\n" ++
      s!"    (by simp [{leanName}, ControlLower.hasControl]) hno ev\n" ++
      s!"  simp only [{leanName}] at d0\n" ++
      "\n".intercalate ((clearInverted script).map ("  " ++ ·)) ++ "\n"
    let segTexts := String.join (st.segs.toList.map fun (_, _, t) => t ++ "\n")
    lookupDecl ++ segTexts ++ ind ++ "\n" ++ thm
  let stop (m : String) : Failure :=
    .names s!"{f.name}{if x then " (extended lemma)" else ""}: {m}"
  let (script, st) ← skipIf (body.run init)
  if let some m := st.fatal then throw (stop m)
  let text := render script st
  if text.length > maxChars then throw (.skip s!"too large: {text.length / 1000} KB")
  let out := (text, st.names, st.abbrevs, st.ctors.size, st.lateUsed)
  if x && !st.lateUsed then return out
  match rename (table.getD f.name ∅) st with
  | .error m => throw (stop m)
  | .ok none => return out
  | .ok (some names) =>
      let (script2, st2) ← match body.run { init with assigned := some names } with
        | .ok r => pure r
        | .error e => throw (stop s!"the second pass failed: {e}")
      if let some m := st2.fatal then throw (stop m)
      if let some m := requestMismatch st names st2 then throw (stop m)
      return (render script2 st2, st2.names, st2.abbrevs, st2.ctors.size, st2.lateUsed)

/-- Derives `«f».PathG` and `«f».obsG` for one function, followed by `«f».PathXG` and `«f».obsxG`
when the function retains negative facts after the call equation. -/
def function (table : NameTable) (src : Aiur.Generic.Source F) (f : Function F) (index : Nat) :
    Except Failure (String × Array (String × String × String) × Array (String × String × String) × Nat) := do
  let (text, names, abbrevs, n, _) ← functionPass table src f index false
  match functionPass table src f index true with
  | .ok (textX, namesX, abbrevsX, _, true) =>
      return (text ++ "\n" ++ textX, names ++ namesX, abbrevs ++ abbrevsX, n)
  | .error (.names m) => throw (.names m)
  | _ => return (text, names, abbrevs, n)

/-- **Derives the selected functions** of a program in order. -/
def run (table : NameTable) (src : Aiur.Generic.Source F) (select : String → Bool) : Run := Id.run do
  let mut out : Run := {}
  for (f, i) in src.program.functions.zipIdx do
    unless select f.name do continue
    match function table src f i with
    | .ok (text, names, abbrevs, paths) =>
        out := { out with
          derived := out.derived.push { name := f.name, text, names, abbrevs, paths } }
    | .error (.skip e) => out := { out with skipped := out.skipped.push (f.name, e) }
    | .error (.names m) => out := { out with failures := out.failures.push m }
  return out

end

/-! ## Elaboration smoke check -/

section Smoke

set_option Elab.async false

private abbrev SmokeField.F := ZMod 5

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def SmokeProg.demo : Function SmokeField.F where
  name := "Smoke::demo"
  params := [("x", .field)]
  result := .field
  body :=
    .letValue (.bind "y")
      (.matchValue (.var "x")
        [(.literal 0, .call "Smoke::oracleA" none [.var "x"]),
         (.wildcard, .binary .add (.var "x") (.literal 1))])
      (.letValue (.bind "p") (.store (.var "y"))
        (.letValue (.bind "z") (.load (.var "p"))
          (.call "Smoke::oracleB" none [.var "z"])))

private def SmokeProg.pair : Function SmokeField.F where
  name := "Smoke::pair"
  params := [("p", .tuple [.field, .field])]
  result := .field
  body :=
    .matchValue (.var "p")
      [(.tuple [.literal 0, .bind "a"], .var "a"),
       (.wildcard, .literal 2)]

private def SmokeProg.idG : Function SmokeField.F where
  name := "Smoke::idG"
  typeParams := ["T"]
  params := [("v", .param "T")]
  result := .param "T"
  body := .var "v"

private abbrev SmokeProg.functions : List (Function SmokeField.F) :=
  [SmokeProg.demo, SmokeProg.pair, SmokeProg.idG]

private def SmokeProg.program : Program SmokeField.F where
  functions := SmokeProg.functions

private def SmokeProg.source : Aiur.Generic.Source SmokeField.F where
  program := SmokeProg.program
  tables := { functions := [], enums := [], tables := [], maps := [] }
  tablesChecked := rfl

private theorem SmokeProg.functionNames_nodup :
    (SmokeProg.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem SmokeProg.demo.lookup :
    SmokeProg.source.program.sourceFunction? "Smoke::demo" =
      some { types := [],
             params := SmokeProg.demo.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := SmokeProg.demo.body } :=
  Program.sourceFunction?_of_mem (f := SmokeProg.demo) SmokeProg.functionNames_nodup
    (List.getElem_mem (l := SmokeProg.program.functions) (n := 0) (by decide +kernel))
    (head_ne_of_bytes (by decide +kernel)) rfl

private theorem SmokeProg.pair.lookup :
    SmokeProg.source.program.sourceFunction? "Smoke::pair" =
      some { types := [],
             params := SmokeProg.pair.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := SmokeProg.pair.body } :=
  Program.sourceFunction?_of_mem (f := SmokeProg.pair) SmokeProg.functionNames_nodup
    (List.getElem_mem (l := SmokeProg.program.functions) (n := 1) (by decide +kernel))
    (head_ne_of_bytes (by decide +kernel)) rfl

@[instance_reducible]
private def smokeTarget : Target SmokeField.F where
  toNat x := x.val
  fieldNamespace := "Aiur.Generic.Derive.ObsG.SmokeField"
  program := "Aiur.Generic.Derive.ObsG.SmokeProg"
  source := "Aiur.Generic.Derive.ObsG.SmokeProg.source"
  functionName s := (s.splitOn "::").getLast!
  mirrors := "Aiur.Generic.Derive.ObsG.SmokeMirrors"
  obs := "Aiur.Generic.Derive.ObsG.SmokeObs"

open Lean Elab Command in
run_cmd do
  let _ : Target SmokeField.F := smokeTarget
  let r := ObsG.run ∅ SmokeProg.source (fun _ => true)
  let rExt := ObsExt.run ∅ SmokeProg.source (fun _ => true)
  unless r.failures.isEmpty && r.skipped.isEmpty && r.derived.size == 3 do
    throwError "ObsG smoke check failed to derive functions: {r.report} / {r.failures}"
  let shared := rExt.sharedText SmokeField.F
  let bodyExt := rExt.text SmokeField.F
  let body := ObsG.text SmokeField.F r
  unless (body.splitOn "ObsFn ").length == 1 do
    throwError "ObsG smoke check unexpectedly emitted `ObsFn`"
  unless (body.splitOn "ObsFnG W isOracle O").length > 2 do
    throwError "ObsG smoke check missing expected `ObsFnG W isOracle O` fields"
  unless (body.splitOn "SegG").length > 1 && (body.splitOn "PathXG").length > 1 &&
      (body.splitOn "lookupG").length > 1 do
    throwError "ObsG smoke check missing expected `SegG`, `PathXG`, or `lookupG` declarations"
  let saved ← get
  let err? : Option String ← try
    modify fun s => { s with messages := {} }
    elabText "ObsG smoke shared" shared
    elabText "ObsG smoke ext" bodyExt
    elabText "ObsG smoke body" body
    let msgs := (← get).messages
    if msgs.hasErrors || !msgs.toList.isEmpty then
      let rendered ← msgs.toList.mapM (·.data.toString)
      pure (some ("\n".intercalate rendered))
    else
      pure none
  finally
    set saved
  if let some err := err? then
    throwError "ObsG smoke elaboration produced diagnostics:\n{err}"

end Smoke

end Aiur.Generic.Derive.ObsG
