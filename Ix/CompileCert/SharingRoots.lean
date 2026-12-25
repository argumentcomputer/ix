import Ix.CompileCert.ExpressionRead
import Ix.CompileCert.WireTables
import IxCK.Ixon.Verify.WireCheck
import Batteries.Data.List.Basic

/-! # Unshared constant assembly preserves the reading of every root

K16 subset search is retired; `Ix.CompileM.buildConstantWithSharing` validates
`Ixon.WireCheck.validInfo` and emits `{ info, sharing := #[], refs, univs }`.
This module keeps the complete root-reading, write-back, and codec-roundtrip
proof interface used by `Ix.CompileCert.*` and `Ix.Cert.*` standalone. -/

namespace Ix.CompileCert.SharingRoots

open Ix.Kernel (Mode LevelParam)
open Ix.Kernel.Reader

/-- Substitute every `.share` leaf using `σ`. -/
def substShares (σ : Nat → Ixon.Expr) : Ixon.Expr → Ixon.Expr
  | .share i => σ i.toNat
  | .prj t f v => .prj t f (substShares σ v)
  | .app f a => .app (substShares σ f) (substShares σ a)
  | .lam t b => .lam (substShares σ t) (substShares σ b)
  | .all t b => .all (substShares σ t) (substShares σ b)
  | .letE nonDep mode t v b => .letE nonDep mode (substShares σ t) (substShares σ v) (substShares σ b)
  | e => e

/-- Every `.share` index in an expression satisfies `P`. -/
def SharesIn (P : Nat → Prop) : Ixon.Expr → Prop
  | .share i => P i.toNat
  | .prj _ _ v => SharesIn P v
  | .app f a => SharesIn P f ∧ SharesIn P a
  | .lam t b => SharesIn P t ∧ SharesIn P b
  | .all t b => SharesIn P t ∧ SharesIn P b
  | .letE _ _ t v b => SharesIn P t ∧ SharesIn P v ∧ SharesIn P b
  | _ => True

/-- A shared encoding unfolds to the original ordered roots. -/
def SharingMeaning (sources sharing roots : Array Ixon.Expr) : Prop :=
  ∃ substitution : Nat → Ixon.Expr,
    (∀ index, index < sharing.size → substitution index = substShares substitution sharing[index]! ∧
      SharesIn (fun slot => slot < index) sharing[index]!) ∧
    (∀ root ∈ roots, SharesIn (fun slot => slot < sharing.size) root) ∧
    roots.map (substShares substitution) = sources

/-- Invert a successful `Except.bind`. -/
theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- Loop invariant for `forIn` over a list in `Except`. -/
theorem forIn_except_inv {α β ε : Type} (P : List α → β → Prop)
    (f : α → β → Except ε (ForInStep β))
    (step : ∀ a l b r, P (a :: l) b → f a b = .ok r → ∃ b', r = .yield b' ∧ P l b') :
    ∀ (l : List α) (b r : β), P l b → forIn l b f = .ok r → P [] r
  | [], b, r, hb, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hb
  | a :: l, b, r, hb, h => by
    simp only [List.forIn_cons] at h
    cases hf : f a b with
    | error e => simp [hf, bind, Except.bind] at h
    | ok s =>
      obtain ⟨b', rfl, hb'⟩ := step a l b s hb hf
      simp only [hf, bind, Except.bind] at h
      exact forIn_except_inv P f step l b' r hb' h

/-- A successful `takeRoot` splits off the head of the cursor. -/
theorem takeRoot_eq_ok {rs : List Ixon.Expr} {e : Ixon.Expr} {rest : List Ixon.Expr}
    (h : Ix.CompileM.takeRoot rs = .ok (e, rest)) : rs = e :: rest := by
  cases rs with
  | nil => simp [Ix.CompileM.takeRoot] at h
  | cons x xs =>
    simp only [Ix.CompileM.takeRoot, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- A successful `takeRoots k` splits off the first `k` roots of the cursor. -/
theorem takeRoots_eq_ok : ∀ {k : Nat} {rs es rest : List Ixon.Expr},
    Ix.CompileM.takeRoots k rs = .ok (es, rest) → es.length = k ∧ rs = es ++ rest
  | 0, rs, es, rest, h => by
    simp only [Ix.CompileM.takeRoots, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | k + 1, rs, es, rest, h => by
    simp only [Ix.CompileM.takeRoots] at h
    obtain ⟨⟨e, r1⟩, h1, hrest⟩ := except_bind_eq_ok h
    obtain ⟨⟨es', r2⟩, h2, hret⟩ := except_bind_eq_ok hrest
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl⟩ := hret
    obtain ⟨hl, rfl⟩ := takeRoots_eq_ok h2
    rw [takeRoot_eq_ok h1]
    simp [hl]

/-- Non-expression fields required by a mutual member's wire format. -/
def MutConstHeaderWF : Ixon.MutConst → Prop
  | .defn _ => True
  | .indc value => value.ctors.size < UInt64.size
  | .recr value => value.rules.size < UInt64.size

/-- Payload wire fields independent of the roots. -/
def ConstantInfoHeaderWF : Ixon.ConstantInfo → Prop
  | .defn _ | .axio _ | .quot _ => True
  | .recr value => value.rules.size < UInt64.size
  | .cPrj value => value.block.hash.size = 64
  | .rPrj value => value.block.hash.size = 64
  | .iPrj value => value.block.hash.size = 64
  | .dPrj value => value.block.hash.size = 64
  | .muts values => values.size < UInt64.size ∧ ∀ value ∈ values, MutConstHeaderWF value

/-- Verification condition carried from a production declaration driver to the
serialized main block it returns. -/
def BlockResultCodecWF (result : Ix.CompileM.BlockResult) : Prop :=
  result.block.wireWF ∧ Ixon.deConstant result.blockBytes = .ok result.block

theorem BlockResult.mk'_codecWF (block : Ixon.Constant)
    (blockMeta : Ixon.ConstantMeta := .empty)
    (projections : Array (Ix.Name × Ixon.Constant × Ixon.ConstantMeta) := #[])
    (hblock : block.wireWF) :
    BlockResultCodecWF (Ix.CompileM.BlockResult.mk' block blockMeta projections) := by
  refine ⟨hblock, ?_⟩
  change Ixon.deConstant (Ixon.serConstant block) = .ok block
  exact Ixon.Verify.deConstant_serConstant block hblock

theorem constantInfoRootExprs_eq_roots (info : Ixon.ConstantInfo) :
    Ix.CompileM.constantInfoRootExprs info = Ix.CompileM.constantInfoRoots info := by
  have hm : Ix.CompileM.mutConstRootExprs = Ix.CompileM.mutConstRoots := by
    funext m; cases m <;> rfl
  cases info <;> simp [Ix.CompileM.constantInfoRootExprs, Ix.CompileM.constantInfoRoots, hm]

/-- Syntactic subterm relation on `Ixon.Expr`. -/
inductive Subterm : Ixon.Expr → Ixon.Expr → Prop where
  | refl (e : Ixon.Expr) : Subterm e e
  | prj {t f v c} : Subterm c v → Subterm c (.prj t f v)
  | appL {f a c} : Subterm c f → Subterm c (.app f a)
  | appR {f a c} : Subterm c a → Subterm c (.app f a)
  | lamL {t b c} : Subterm c t → Subterm c (.lam t b)
  | lamR {t b c} : Subterm c b → Subterm c (.lam t b)
  | allL {t b c} : Subterm c t → Subterm c (.all t b)
  | allR {t b c} : Subterm c b → Subterm c (.all t b)
  | letT {nd m t v b c} : Subterm c t → Subterm c (.letE nd m t v b)
  | letV {nd m t v b c} : Subterm c v → Subterm c (.letE nd m t v b)
  | letB {nd m t v b c} : Subterm c b → Subterm c (.letE nd m t v b)

/-- `c` is a syntactic subterm of at least one expression in `roots`. -/
def SubtermIn (roots : List Ixon.Expr) (c : Ixon.Expr) : Prop :=
  ∃ r ∈ roots, Subterm c r

variable {md : Mode}

/-! ## The certified reader against a sharing substitution -/

/-- Every converted sharing entry is the reading of its expansion. -/
def TableMeaning (context : ECx md) (substitution : Nat → Ixon.Expr) (table : Array (ReadM (CExpr md))) :
    Prop :=
  ∀ index, index < table.size → table[index]? = some (convExpr context #[] (substitution index))

/-- The certified expression reader agrees with share substitution, errors
included, whenever every referenced table slot has its interpretation. -/
theorem convExpr_subst (context : ECx md) (substitution : Nat → Ixon.Expr)
    (table : Array (ReadM (CExpr md))) (meaning : TableMeaning context substitution table)
    (source : Ixon.Expr) (bounded : SharesIn (fun index => index < table.size) source) :
    convExpr context table source = convExpr context #[] (substShares substitution source) := by
  induction source with
  | share index => simp only [convExpr, substShares, meaning index.toNat bounded]
  | prj _ _ _ ih => simp only [convExpr, substShares, ih bounded]
  | app _ _ ihf iha | lam _ _ ihf iha | all _ _ ihf iha =>
    simp only [convExpr, substShares, ihf bounded.1, iha bounded.2]
  | letE _ _ _ _ _ iht ihv ihb =>
    simp only [convExpr, substShares, iht bounded.1, ihv bounded.2.1, ihb bounded.2.2]
  | _ => rfl

theorem table_empty (context : ECx md) (substitution : Nat → Ixon.Expr) :
    TableMeaning context substitution #[] := by
  intro index bound
  simp at bound

theorem table_push (context : ECx md) (substitution : Nat → Ixon.Expr)
    (table : Array (ReadM (CExpr md))) (meaning : TableMeaning context substitution table)
    (source : Ixon.Expr) (bounded : SharesIn (fun index => index < table.size) source)
    (equation : substitution table.size = substShares substitution source) :
    TableMeaning context substitution (table.push (convExpr context table source)) := by
  have read : convExpr context table source = convExpr context #[] (substitution table.size) := by
    rw [convExpr_subst context substitution table meaning source bounded, equation]
  intro index bound
  by_cases old : index < table.size
  · rw [Array.getElem?_push_lt old]
    have prior := meaning index old
    rw [Array.getElem?_eq_getElem old] at prior
    exact prior
  · have last : index = table.size := by simp only [Array.size_push] at bound; omega
    subst index
    rw [Array.getElem?_push_size, read]

/-- The reader's conversion of a sharing table, entry by entry. -/
def buildTable (context : ECx md) (sources : List Ixon.Expr) (initial : Array (ReadM (CExpr md))) :
    Array (ReadM (CExpr md)) :=
  sources.foldl (fun table source => table.push (convExpr context table source)) initial

theorem buildTable_meaning (context : ECx md) (substitution : Nat → Ixon.Expr)
    (sources : List Ixon.Expr) (initial : Array (ReadM (CExpr md)))
    (meaning : TableMeaning context substitution initial)
    (entries : ∀ index, index < sources.length →
      substitution (initial.size + index) = substShares substitution sources[index]! ∧
      SharesIn (fun slot => slot < initial.size + index) sources[index]!) :
    (buildTable context sources initial).size = initial.size + sources.length ∧
      TableMeaning context substitution (buildTable context sources initial) := by
  induction sources generalizing initial with
  | nil => exact ⟨by simp [buildTable], meaning⟩
  | cons source rest ih =>
    have first := entries 0 (by simp)
    simp only [Nat.add_zero, List.getElem!_cons_zero] at first
    have next := table_push context substitution initial meaning source first.2 first.1
    have tail := ih (initial.push (convExpr context initial source)) next (by
      intro index bound
      have row := entries (index + 1) (by simp only [List.length_cons]; omega)
      simpa only [Array.size_push, List.getElem!_cons_succ, Nat.add_assoc, Nat.add_comm 1 index] using row)
    refine ⟨?_, tail.2⟩
    change (buildTable context rest (initial.push (convExpr context initial source))).size = _
    rw [tail.1]
    simp only [Array.size_push, List.length_cons]
    omega

/-- The expression context `MemberReader.mk'` reads a record's members in. -/
def expressionContext (context : Ctx md) (source : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) : ECx md :=
  ⟨context, source, source.univs.map (convUniv param), self⟩

theorem memberReader_eq (context : Ctx md) (source : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) :
    MemberReader.mk' context source param self =
      ⟨expressionContext context source param self,
        buildTable (expressionContext context source param self) source.sharing.toList #[]⟩ := by
  simp [MemberReader.mk', expressionContext, buildTable, Array.forIn_pure_yield_eq_foldl, Array.mkEmpty]

theorem memberReader_table (context : Ctx md) (source : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) (substitution : Nat → Ixon.Expr)
    (entries : ∀ index, index < source.sharing.size →
      substitution index = substShares substitution source.sharing[index]! ∧
      SharesIn (fun slot => slot < index) source.sharing[index]!) :
    (MemberReader.mk' context source param self).tbl.size = source.sharing.size ∧
      TableMeaning (expressionContext context source param self) substitution
        (MemberReader.mk' context source param self).tbl := by
  rw [memberReader_eq]
  have built := buildTable_meaning (expressionContext context source param self) substitution
    source.sharing.toList #[] (table_empty _ _) (by
      intro index bound
      simpa [getElem!_def] using entries index (by simpa using bound))
  simpa using built

theorem memberReader_subst (context : Ctx md) (source : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) (substitution : Nat → Ixon.Expr)
    (entries : ∀ index, index < source.sharing.size →
      substitution index = substShares substitution source.sharing[index]! ∧
      SharesIn (fun slot => slot < index) source.sharing[index]!)
    (root : Ixon.Expr) (bounded : SharesIn (fun slot => slot < source.sharing.size) root) :
    (MemberReader.mk' context source param self).read root =
      convExpr (expressionContext context source param self) #[] (substShares substitution root) := by
  have table := memberReader_table context source param self substitution entries
  exact convExpr_subst (expressionContext context source param self) substitution
    (MemberReader.mk' context source param self).tbl table.2 root (by simpa only [table.1] using bounded)

/-- **The actual member reader reads a sharing encoding as the unfolded
ordered roots**, errors included. -/
theorem meaning_read (context : Ctx md) (source : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) (originals roots : Array Ixon.Expr)
    (meaning : SharingMeaning originals source.sharing roots) :
    roots.map (MemberReader.mk' context source param self).read =
      originals.map (convExpr (expressionContext context source param self) #[]) := by
  obtain ⟨substitution, entries, bounded, same⟩ := meaning
  rw [← same, Array.map_map]
  apply Array.ext (by simp)
  intro index beforeBound afterBound
  simp only [Array.size_map] at beforeBound afterBound
  simp only [Array.getElem_map, Function.comp_apply]
  exact memberReader_subst context source param self substitution entries roots[index]
    (bounded _ (Array.getElem_mem beforeBound))

/-- Reading depends on a record only through its reference and universe
tables. -/
theorem convExpr_same_tables (context : Ctx md) (before after : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) (refs : before.refs = after.refs)
    (univs : before.univs = after.univs) (table : Array (ReadM (CExpr md))) (source : Ixon.Expr) :
    convExpr (expressionContext context before param self) table source =
      convExpr (expressionContext context after param self) table source := by
  have level : (expressionContext context before param self).level =
      (expressionContext context after param self).level := by
    funext index
    simp only [ECx.level, expressionContext, univs]
  have levels : (expressionContext context before param self).levels =
      (expressionContext context after param self).levels := by
    funext indices
    unfold ECx.levels
    rw [level]
  have key : (expressionContext context before param self).keyAt =
      (expressionContext context after param self).keyAt := by
    funext index
    simp only [ECx.keyAt, expressionContext, refs]
  have blob : (expressionContext context before param self).blobAt =
      (expressionContext context after param self).blobAt := by
    funext index
    simp only [ECx.blobAt, expressionContext, refs]
  have nat : (expressionContext context before param self).natAt =
      (expressionContext context after param self).natAt := by
    funext index
    unfold ECx.natAt
    rw [blob]
  induction source
  all_goals simp only [convExpr, *]
  all_goals rfl

theorem memberReader_empty (context : Ctx md) (source : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) (empty : source.sharing = #[]) (root : Ixon.Expr) :
    (MemberReader.mk' context source param self).read root =
      convExpr (expressionContext context source param self) #[] root := by
  rw [memberReader_eq]
  simp only [MemberReader.read, empty, Array.toList_empty, buildTable, List.foldl_nil]

/-- **Sharing preserves every root's reading**: the shared record's reader
reads the shared roots as the unshared record's reader, over the same
tables, reads the original roots, errors included. -/
theorem meaning_read_before (context : Ctx md) (before after : Ixon.Constant) (param : Nat → LevelParam)
    (self : Nat → Option (ReadM (CName md))) (refs : before.refs = after.refs)
    (univs : before.univs = after.univs) (empty : before.sharing = #[]) (originals roots : Array Ixon.Expr)
    (meaning : SharingMeaning originals after.sharing roots) :
    roots.map (MemberReader.mk' context after param self).read =
      originals.map (MemberReader.mk' context before param self).read := by
  rw [meaning_read context after param self originals roots meaning]
  apply Array.ext (by simp)
  intro index leftBound rightBound
  simp only [Array.size_map] at leftBound rightBound
  simp only [Array.getElem_map]
  rw [memberReader_empty context before param self empty]
  exact (convExpr_same_tables context before after param self refs univs #[] originals[index]).symm

/-- The compiler's in-flight reader is the actual member reader of an
unshared record over the block's tables. -/
theorem unshared_read (context : Ctx md) (param : Nat → LevelParam) (self : Nat → Option (ReadM (CName md)))
    (state : Ix.CompileM.BlockState) (info : Ixon.ConstantInfo) (root : Ixon.Expr) :
    (MemberReader.mk' (ExpressionRead.withBlockBlobs context state)
      { info, sharing := #[], refs := state.refs, univs := state.univs } param self).read root =
      (ExpressionRead.blockReader context param self state).read root := by
  unfold ExpressionRead.blockReader
  rw [memberReader_empty _ _ _ _ rfl, memberReader_empty _ _ _ _ rfl]
  exact convExpr_same_tables (ExpressionRead.withBlockBlobs context state)
    { info, sharing := #[], refs := state.refs, univs := state.univs } (ExpressionRead.tablesRecord state)
    param self rfl rfl #[] root

/-! ## Root write-back -/

section WriteBack

open Ix.CompileM

/-- A payload with every root replaced by one placeholder: what a root
write-back keeps. -/
def erase (info : Ixon.ConstantInfo) : Ixon.ConstantInfo := mapRoots (fun _ => .sort 0) info

/-- A mutual member with every root replaced by the placeholder. -/
def eraseMut (member : Ixon.MutConst) : Ixon.MutConst := mapMutConstRoots (fun _ => .sort 0) member

theorem zip_ctors (ctors : List Ixon.Constructor) (types : List Ixon.Expr) (count : types.length = ctors.length) :
    ((ctors.zip types).map fun (c, t) => { c with typ := t }).map (·.typ) = types ∧
      ((ctors.zip types).map fun (c, t) => { c with typ := t }).map
        (fun c => { c with typ := Ixon.Expr.sort 0 }) = ctors.map (fun c => { c with typ := Ixon.Expr.sort 0 }) := by
  induction ctors generalizing types with
  | nil => cases types <;> simp_all
  | cons ctor rest ih =>
    cases types with
    | nil => simp at count
    | cons type types =>
      have tail := ih types (by simpa using count)
      simp only [List.zip_cons_cons, List.map_cons, tail.1, tail.2, and_self]

theorem zip_rules (rules : List Ixon.RecursorRule) (rhss : List Ixon.Expr) (count : rhss.length = rules.length) :
    ((rules.zip rhss).map fun (r, e) => { r with rhs := e }).map (·.rhs) = rhss ∧
      ((rules.zip rhss).map fun (r, e) => { r with rhs := e }).map
        (fun r => { r with rhs := Ixon.Expr.sort 0 }) = rules.map (fun r => { r with rhs := Ixon.Expr.sort 0 }) := by
  induction rules generalizing rhss with
  | nil => cases rhss <;> simp_all
  | cons rule rest ih =>
    cases rhss with
    | nil => simp at count
    | cons rhs rhss =>
      have tail := ih rhss (by simpa using count)
      simp only [List.zip_cons_cons, List.map_cons, tail.1, tail.2, and_self]

/-- A successful member write-back takes exactly its roots off the cursor,
in order, and keeps everything but the roots. -/
theorem withMutConstRoots_inv {m m' : Ixon.MutConst} {rs rest : List Ixon.Expr}
    (h : withMutConstRoots m rs = .ok (m', rest)) :
    rs = mutConstRoots m' ++ rest ∧ eraseMut m' = eraseMut m := by
  cases m with
  | defn d =>
    simp only [withMutConstRoots] at h
    cases h1 : takeRoot rs with
    | error err => simp [h1, bind, Except.bind] at h
    | ok p =>
      obtain ⟨typ, r1⟩ := p
      cases h2 : takeRoot r1 with
      | error err => simp [h1, h2, bind, Except.bind] at h
      | ok q =>
        obtain ⟨value, r2⟩ := q
        simp [h1, h2, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain rfl := takeRoot_eq_ok h1
        obtain rfl := takeRoot_eq_ok h2
        exact ⟨rfl, rfl⟩
  | indc i =>
    simp only [withMutConstRoots] at h
    cases h1 : takeRoot rs with
    | error err => simp [h1, bind, Except.bind] at h
    | ok p =>
      obtain ⟨typ, r1⟩ := p
      cases h2 : takeRoots i.ctors.size r1 with
      | error err => simp [h1, h2, bind, Except.bind] at h
      | ok q =>
        obtain ⟨tys, r2⟩ := q
        simp [h1, h2, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain rfl := takeRoot_eq_ok h1
        obtain ⟨count, rfl⟩ := takeRoots_eq_ok h2
        have zipped := zip_ctors i.ctors.toList tys (by simpa using count)
        refine ⟨?_, ?_⟩
        · simp only [mutConstRoots, zipped.1, List.cons_append]
        · simp only [eraseMut, mapMutConstRoots, Ixon.MutConst.indc.injEq]
          congr 1
          apply Array.ext'
          simp only [Array.toList_map, zipped.2]
  | recr r =>
    simp only [withMutConstRoots] at h
    cases h1 : takeRoot rs with
    | error err => simp [h1, bind, Except.bind] at h
    | ok p =>
      obtain ⟨typ, r1⟩ := p
      cases h2 : takeRoots r.rules.size r1 with
      | error err => simp [h1, h2, bind, Except.bind] at h
      | ok q =>
        obtain ⟨rhss, r2⟩ := q
        simp [h1, h2, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain rfl := takeRoot_eq_ok h1
        obtain ⟨count, rfl⟩ := takeRoots_eq_ok h2
        have zipped := zip_rules r.rules.toList rhss (by simpa using count)
        refine ⟨?_, ?_⟩
        · simp only [mutConstRoots, zipped.1, List.cons_append]
        · simp only [eraseMut, mapMutConstRoots, Ixon.MutConst.recr.injEq]
          congr 1
          apply Array.ext'
          simp only [Array.toList_map, zipped.2]

/-- **A successful root write-back replaces exactly the roots**, in order,
and keeps everything else, for every payload kind. -/
theorem withRoots_inv {info info' : Ixon.ConstantInfo} {roots : Array Ixon.Expr}
    (h : withRoots info roots = .ok info') : constantInfoRoots info' = roots ∧ erase info' = erase info := by
  simp only [withRoots] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  cases info with
  | defn d =>
    obtain ⟨⟨m, rest⟩, hw, h⟩ := except_bind_eq_ok h
    have inv := withMutConstRoots_inv hw
    cases m with
    | defn d' =>
      simp only [bind, Except.bind, pure, Except.pure] at h
      have tail := h
      split at tail
      · rename_i empty
        cases Except.ok.inj tail
        simp only [List.isEmpty_iff] at empty
        subst empty
        refine ⟨?_, ?_⟩
        · apply Array.ext'
          simp [constantInfoRoots, inv.1]
        · have same := inv.2
          simp only [eraseMut, mapMutConstRoots, Ixon.MutConst.defn.injEq] at same
          simp only [erase, mapRoots, same]
      · cases tail
    | _ => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | recr r =>
    obtain ⟨⟨m, rest⟩, hw, h⟩ := except_bind_eq_ok h
    have inv := withMutConstRoots_inv hw
    cases m with
    | recr r' =>
      simp only [bind, Except.bind, pure, Except.pure] at h
      have tail := h
      split at tail
      · rename_i empty
        cases Except.ok.inj tail
        simp only [List.isEmpty_iff] at empty
        subst empty
        refine ⟨?_, ?_⟩
        · apply Array.ext'
          simp [constantInfoRoots, inv.1]
        · have same := inv.2
          simp only [eraseMut, mapMutConstRoots, Ixon.MutConst.recr.injEq] at same
          simp only [erase, mapRoots, same]
      · cases tail
    | _ => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | axio a =>
    obtain ⟨⟨typ, rest⟩, hw, h⟩ := except_bind_eq_ok h
    have taken := takeRoot_eq_ok hw
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i empty
      cases Except.ok.inj h
      simp only [List.isEmpty_iff] at empty
      subst empty
      refine ⟨?_, rfl⟩
      apply Array.ext'
      simp [constantInfoRoots, taken]
    · cases h
  | quot q =>
    obtain ⟨⟨typ, rest⟩, hw, h⟩ := except_bind_eq_ok h
    have taken := takeRoot_eq_ok hw
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i empty
      cases Except.ok.inj h
      simp only [List.isEmpty_iff] at empty
      subst empty
      refine ⟨?_, rfl⟩
      apply Array.ext'
      simp [constantInfoRoots, taken]
    · cases h
  | cPrj p | rPrj p | iPrj p | dPrj p =>
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i empty
      cases Except.ok.inj h
      simp only [List.isEmpty_iff, Array.toList_eq_nil_iff] at empty
      exact ⟨by simp [constantInfoRoots, empty], rfl⟩
    · cases h
  | muts ms =>
    dsimp only at h
    rw [← Array.forIn_toList] at h
    obtain ⟨s, hs, h⟩ := except_bind_eq_ok h
    have loop := forIn_except_inv
      (fun (pending : List Ixon.MutConst) (b : Array Ixon.MutConst × List Ixon.Expr) =>
        ∃ done, ms.toList = done ++ pending ∧ b.1.toList.map eraseMut = done.map eraseMut ∧
          roots.toList = b.1.toList.flatMap mutConstRoots ++ b.2) _
      (by
        intro member pending b r inv step
        obtain ⟨⟨m', rest⟩, hw, step⟩ := except_bind_eq_ok step
        simp only [pure, Except.pure, Except.ok.injEq] at step
        obtain ⟨done, split, erased, cursor⟩ := inv
        have one := withMutConstRoots_inv hw
        refine ⟨_, step.symm, done ++ [member], by simp [split], ?_, ?_⟩
        · simp [erased, one.2]
        · simp only [Array.toList_push, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.append_assoc]
          rw [cursor, one.1])
      ms.toList (#[], roots.toList) s ⟨[], by simp, by simp, by simp⟩ hs
    obtain ⟨done, split, erased, cursor⟩ := loop
    simp only [List.append_nil] at split
    subst split
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i empty
      cases Except.ok.inj h
      simp only [List.isEmpty_iff] at empty
      rw [empty, List.append_nil] at cursor
      refine ⟨?_, ?_⟩
      · apply Array.ext'
        simp [constantInfoRoots, cursor]
      · simp only [erase, mapRoots, Ixon.ConstantInfo.muts.injEq]
        apply Array.ext'
        have same : s.1.toList.map (mapMutConstRoots fun _ => .sort 0) =
            ms.toList.map (mapMutConstRoots fun _ => .sort 0) := erased
        simpa using same
    · cases h

end WriteBack

/-! ## The lightweight bottom-up DAG sharing builder -/

section DagSharing

private theorem expr_eq_of_beq : ∀ {a b : Ixon.Expr}, (a == b) = true → a = b := by
  intro a
  induction a with
  | sort x => intro b h; cases b with | sort y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | var x => intro b h; cases b with | var y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | ref x1 x2 =>
    intro b h; cases b with
    | ref y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
    | _ => cases h
  | recur x1 x2 =>
    intro b h; cases b with
    | recur y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
    | _ => cases h
  | prj x1 x2 x3 ih =>
    intro b h; cases b with
    | prj y1 y2 y3 =>
      have h' : ((x1 == y1) && ((x2 == y2) && (x3 == y3))) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [beq_iff_eq.mp h'.1, beq_iff_eq.mp h'.2.1, ih h'.2.2]
    | _ => cases h
  | str x => intro b h; cases b with | str y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | nat x => intro b h; cases b with | nat y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | app x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | app y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | lam x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | lam y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | all x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | all y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | letE x1 x2 x3 x4 x5 ih1 ih2 ih3 =>
    intro b h; cases b with
    | letE y1 y2 y3 y4 y5 =>
      have h' : ((x1 == y1) && ((x2 == y2) && ((x3 == y3) && ((x4 == y4) && (x5 == y5))))) = true := h
      simp only [Bool.and_eq_true] at h'
      rcases h' with ⟨e1, e2, e3, e4, e5⟩
      rw [beq_iff_eq.mp e1, beq_iff_eq.mp e2, ih1 e3, ih2 e4, ih3 e5]
    | _ => cases h
  | share x => intro b h; cases b with | share y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h

private theorem sharesIn_mono {P Q : Nat → Prop} (h : ∀ n, P n → Q n) {e : Ixon.Expr} :
    SharesIn P e → SharesIn Q e := by
  induction e with
  | share i => exact fun hs => h i.toNat hs
  | prj _ _ _ ih => exact fun hs => ih hs
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | all _ _ ih1 ih2 =>
    exact fun hs => ⟨ih1 hs.1, ih2 hs.2⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    exact fun hs => ⟨ih1 hs.1, ih2 hs.2.1, ih3 hs.2.2⟩
  | sort _ | var _ | ref _ _ | recur _ _ | str _ | nat _ => exact fun _ => trivial

private theorem substShares_congr {P : Nat → Prop} {σ₁ σ₂ : Nat → Ixon.Expr}
    (h : ∀ n, P n → σ₁ n = σ₂ n) {e : Ixon.Expr} :
    SharesIn P e → substShares σ₁ e = substShares σ₂ e := by
  induction e with
  | share i => exact fun hs => h i.toNat hs
  | prj _ _ _ ih => exact fun hs => congrArg _ (ih hs)
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | all _ _ ih1 ih2 =>
    intro hs; simp only [substShares, ih1 hs.1, ih2 hs.2]
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro hs; simp only [substShares, ih1 hs.1, ih2 hs.2.1, ih3 hs.2.2]
  | sort _ | var _ | ref _ _ | recur _ _ | str _ | nat _ => exact fun _ => rfl

private theorem nat_toUInt64_toNat_of_lt {n : Nat} (h : n < UInt64.size) :
    n.toUInt64.toNat = n := by
  simpa [Nat.toUInt64, UInt64.toNat_ofNat] using Nat.mod_eq_of_lt h

/-- Well-formedness and semantic invariant for a sharing table `nodes` under valuation `σ`. -/
private def DagInv (P : Ixon.Expr → Prop) (nodes : Array Ixon.Expr) (σ : Nat → Ixon.Expr) : Prop :=
  ∀ i, i < nodes.size →
    σ i = substShares σ nodes[i]! ∧
    SharesIn (fun slot => slot < i) nodes[i]! ∧
    P (σ i)

private theorem dagInv_push {P : Ixon.Expr → Prop} {nodes : Array Ixon.Expr} {σ : Nat → Ixon.Expr}
    {node : Ixon.Expr} (hinv : DagInv P nodes σ) (hsh : SharesIn (· < nodes.size) node)
    (hP : P (substShares σ node)) :
    let σ' : Nat → Ixon.Expr := fun i => if i = nodes.size then substShares σ node else σ i
    DagInv P (nodes.push node) σ' ∧
    (∀ i, i < nodes.size → σ' i = σ i) ∧
    σ' nodes.size = substShares σ node := by
  intro σ'
  have hagree : ∀ i, i < nodes.size → σ' i = σ i := fun i hi => by
    simp only [σ', Nat.ne_of_lt hi, ↓reduceIte]
  refine ⟨fun i hi => ?_, hagree, by simp [σ']⟩
  by_cases hlt : i < nodes.size
  · obtain ⟨heq, hsi, hp⟩ := hinv i hlt
    have hget : (nodes.push node)[i]! = nodes[i]! := by
      simp [getElem!_def, Array.getElem?_push_lt hlt, hlt]
    rw [hget, hagree i hlt]
    refine ⟨?_, hsi, hp⟩
    rw [heq]
    exact (substShares_congr (fun k hk => hagree k (Nat.lt_trans hk hlt)) hsi).symm
  · have hiEq : i = nodes.size := by simp only [Array.size_push] at hi; omega
    subst hiEq
    have hget : (nodes.push node)[nodes.size]! = node := by simp
    rw [hget]
    refine ⟨?_, hsh, by simpa [σ'] using hP⟩
    simp only [σ', ↓reduceIte]
    exact (substShares_congr hagree hsh).symm

private theorem dagPush_spec {P : Ixon.Expr → Prop} {node : Ixon.Expr} {st : Ix.CompileM.DagState}
    {σ : Nat → Ixon.Expr} (hinv : DagInv P st.nodes σ) (hsh : SharesIn (· < st.nodes.size) node)
    (hP : P (substShares σ node)) :
    let r := Ix.CompileM.dagPush node st
    ∃ σ', DagInv P r.2.nodes σ' ∧
      (∀ i, i < st.nodes.size → σ' i = σ i) ∧
      st.nodes.size ≤ r.2.nodes.size ∧
      SharesIn (· < r.2.nodes.size) r.1 ∧
      substShares σ' r.1 = substShares σ node := by
  have hpushCase : ∀ (st0 : Ix.CompileM.DagState) (hinv0 : DagInv P st0.nodes σ)
      (hsh0 : SharesIn (· < st0.nodes.size) node) (hP0 : P (substShares σ node)),
      let res := if st0.nodes.size < UInt64.size then
          let n := st0.nodes.size
          (Ixon.Expr.share n.toUInt64, { nodes := st0.nodes.push node, index := st0.index.insert node n })
        else (node, st0)
      ∃ σ', DagInv P res.2.nodes σ' ∧
        (∀ i, i < st0.nodes.size → σ' i = σ i) ∧
        st0.nodes.size ≤ res.2.nodes.size ∧
        SharesIn (· < res.2.nodes.size) res.1 ∧
        substShares σ' res.1 = substShares σ node := by
    intro st0 hinv0 hsh0 hP0
    by_cases hlt : st0.nodes.size < UInt64.size
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hinv', hagree, _⟩ := dagInv_push hinv0 hsh0 hP0
      refine ⟨_, hinv', hagree, by simp, ?_, ?_⟩
      · simp [SharesIn, nat_toUInt64_toNat_of_lt hlt]
      · simp [substShares, nat_toUInt64_toNat_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      exact ⟨σ, hinv0, fun _ _ => rfl, Nat.le_refl _, hsh0, rfl⟩
  dsimp only [Ix.CompileM.dagPush]
  cases st.index[node]? with
  | none => exact hpushCase st hinv hsh hP
  | some idx =>
    dsimp only
    split
    · rename_i hbounds
      split
      · rename_i hbeq
        have hnodeEq : st.nodes[idx]! = node := by
          have := expr_eq_of_beq hbeq
          simpa [getElem!_def, hbounds.1] using this
        refine ⟨σ, hinv, fun _ _ => rfl, Nat.le_refl _, ?_, ?_⟩
        · simp [SharesIn, nat_toUInt64_toNat_of_lt hbounds.2, hbounds.1]
        · simp only [substShares, nat_toUInt64_toNat_of_lt hbounds.2]
          rw [(hinv idx hbounds.1).1, hnodeEq]
      · exact hpushCase st hinv hsh hP
    · exact hpushCase st hinv hsh hP

private theorem option_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : Option.bind x f = some y) :
    ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem dagIntern_spec {P : Ixon.Expr → Prop} :
    ∀ {e : Ixon.Expr} {st st' : Ix.CompileM.DagState} {res : Ixon.Expr} {σ : Nat → Ixon.Expr},
      DagInv P st.nodes σ →
      (∀ c, Subterm c e → P c) →
      Ix.CompileM.dagIntern e st = some (res, st') →
      ∃ σ', DagInv P st'.nodes σ' ∧
        (∀ i, i < st.nodes.size → σ' i = σ i) ∧
        st.nodes.size ≤ st'.nodes.size ∧
        SharesIn (· < st'.nodes.size) res ∧
        substShares σ' res = e := by
  intro e
  induction e with
  | share _ => intro _ _ _ _ _ _ h; cases h
  | sort _ | var _ | ref _ _ | recur _ _ | str _ | nat _ =>
    intro st st' res σ hinv _ h
    simp only [Ix.CompileM.dagIntern, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨σ, hinv, fun _ _ => rfl, Nat.le_refl _, trivial, rfl⟩
  | prj t f v ihv =>
    intro st st' res σ hinv hP h
    simp only [Ix.CompileM.dagIntern, bind] at h
    obtain ⟨⟨v', st1⟩, hv, hpush⟩ := option_bind_eq_some h
    have hpushEq := Option.some.inj hpush
    obtain ⟨rfl, rfl⟩ : (Ix.CompileM.dagPush (.prj t f v') st1).1 = res ∧
        (Ix.CompileM.dagPush (.prj t f v') st1).2 = st' :=
      ⟨congrArg Prod.fst hpushEq, congrArg Prod.snd hpushEq⟩
    obtain ⟨σ1, hinv1, hagr1, hle1, hsh1, heq1⟩ :=
      ihv hinv (fun c hc => hP c (.prj hc)) hv
    have hPnode : P (substShares σ1 (.prj t f v')) := by
      simpa [substShares, heq1] using hP _ (.refl _)
    obtain ⟨σ2, hinv2, hagr2, hle2, hsh2, heq2⟩ :=
      dagPush_spec (node := .prj t f v') hinv1 hsh1 hPnode
    refine ⟨σ2, hinv2, fun i hi => (hagr2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hagr1 i hi),
      Nat.le_trans hle1 hle2, hsh2, ?_⟩
    simpa [substShares, heq1] using heq2
  | app f a ihf iha =>
    intro st st' res σ hinv hP h
    simp only [Ix.CompileM.dagIntern, bind] at h
    obtain ⟨⟨f', st1⟩, hf, h⟩ := option_bind_eq_some h
    obtain ⟨⟨a', st2⟩, ha, hpush⟩ := option_bind_eq_some h
    have hpushEq := Option.some.inj hpush
    obtain ⟨rfl, rfl⟩ : (Ix.CompileM.dagPush (.app f' a') st2).1 = res ∧
        (Ix.CompileM.dagPush (.app f' a') st2).2 = st' :=
      ⟨congrArg Prod.fst hpushEq, congrArg Prod.snd hpushEq⟩
    obtain ⟨σ1, hinv1, hagr1, hle1, hsh1, heq1⟩ :=
      ihf hinv (fun c hc => hP c (.appL hc)) hf
    obtain ⟨σ2, hinv2, hagr2, hle2, hsh2, heq2⟩ :=
      iha hinv1 (fun c hc => hP c (.appR hc)) ha
    have hsh1' : SharesIn (· < st2.nodes.size) f' := sharesIn_mono (fun _ h => Nat.lt_of_lt_of_le h hle2) hsh1
    have heq1' : substShares σ2 f' = f := (substShares_congr hagr2 hsh1).trans heq1
    have hPnode : P (substShares σ2 (.app f' a')) := by
      simpa [substShares, heq1', heq2] using hP _ (.refl _)
    obtain ⟨σ3, hinv3, hagr3, hle3, hsh3, heq3⟩ :=
      dagPush_spec (node := .app f' a') hinv2 ⟨hsh1', hsh2⟩ hPnode
    refine ⟨σ3, hinv3, fun i hi =>
        (hagr3 i (Nat.lt_of_lt_of_le hi (Nat.le_trans hle1 hle2))).trans
          ((hagr2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hagr1 i hi)),
      Nat.le_trans (Nat.le_trans hle1 hle2) hle3, hsh3, ?_⟩
    simpa [substShares, heq1', heq2] using heq3
  | lam t b iht ihb =>
    intro st st' res σ hinv hP h
    simp only [Ix.CompileM.dagIntern, bind] at h
    obtain ⟨⟨t', st1⟩, ht, h⟩ := option_bind_eq_some h
    obtain ⟨⟨b', st2⟩, hb, hpush⟩ := option_bind_eq_some h
    have hpushEq := Option.some.inj hpush
    obtain ⟨rfl, rfl⟩ : (Ix.CompileM.dagPush (.lam t' b') st2).1 = res ∧
        (Ix.CompileM.dagPush (.lam t' b') st2).2 = st' :=
      ⟨congrArg Prod.fst hpushEq, congrArg Prod.snd hpushEq⟩
    obtain ⟨σ1, hinv1, hagr1, hle1, hsh1, heq1⟩ :=
      iht hinv (fun c hc => hP c (.lamL hc)) ht
    obtain ⟨σ2, hinv2, hagr2, hle2, hsh2, heq2⟩ :=
      ihb hinv1 (fun c hc => hP c (.lamR hc)) hb
    have hsh1' : SharesIn (· < st2.nodes.size) t' := sharesIn_mono (fun _ h => Nat.lt_of_lt_of_le h hle2) hsh1
    have heq1' : substShares σ2 t' = t := (substShares_congr hagr2 hsh1).trans heq1
    have hPnode : P (substShares σ2 (.lam t' b')) := by
      simpa [substShares, heq1', heq2] using hP _ (.refl _)
    obtain ⟨σ3, hinv3, hagr3, hle3, hsh3, heq3⟩ :=
      dagPush_spec (node := .lam t' b') hinv2 ⟨hsh1', hsh2⟩ hPnode
    refine ⟨σ3, hinv3, fun i hi =>
        (hagr3 i (Nat.lt_of_lt_of_le hi (Nat.le_trans hle1 hle2))).trans
          ((hagr2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hagr1 i hi)),
      Nat.le_trans (Nat.le_trans hle1 hle2) hle3, hsh3, ?_⟩
    simpa [substShares, heq1', heq2] using heq3
  | all t b iht ihb =>
    intro st st' res σ hinv hP h
    simp only [Ix.CompileM.dagIntern, bind] at h
    obtain ⟨⟨t', st1⟩, ht, h⟩ := option_bind_eq_some h
    obtain ⟨⟨b', st2⟩, hb, hpush⟩ := option_bind_eq_some h
    have hpushEq := Option.some.inj hpush
    obtain ⟨rfl, rfl⟩ : (Ix.CompileM.dagPush (.all t' b') st2).1 = res ∧
        (Ix.CompileM.dagPush (.all t' b') st2).2 = st' :=
      ⟨congrArg Prod.fst hpushEq, congrArg Prod.snd hpushEq⟩
    obtain ⟨σ1, hinv1, hagr1, hle1, hsh1, heq1⟩ :=
      iht hinv (fun c hc => hP c (.allL hc)) ht
    obtain ⟨σ2, hinv2, hagr2, hle2, hsh2, heq2⟩ :=
      ihb hinv1 (fun c hc => hP c (.allR hc)) hb
    have hsh1' : SharesIn (· < st2.nodes.size) t' := sharesIn_mono (fun _ h => Nat.lt_of_lt_of_le h hle2) hsh1
    have heq1' : substShares σ2 t' = t := (substShares_congr hagr2 hsh1).trans heq1
    have hPnode : P (substShares σ2 (.all t' b')) := by
      simpa [substShares, heq1', heq2] using hP _ (.refl _)
    obtain ⟨σ3, hinv3, hagr3, hle3, hsh3, heq3⟩ :=
      dagPush_spec (node := .all t' b') hinv2 ⟨hsh1', hsh2⟩ hPnode
    refine ⟨σ3, hinv3, fun i hi =>
        (hagr3 i (Nat.lt_of_lt_of_le hi (Nat.le_trans hle1 hle2))).trans
          ((hagr2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hagr1 i hi)),
      Nat.le_trans (Nat.le_trans hle1 hle2) hle3, hsh3, ?_⟩
    simpa [substShares, heq1', heq2] using heq3
  | letE nd m t v b iht ihv ihb =>
    intro st st' res σ hinv hP h
    simp only [Ix.CompileM.dagIntern, bind] at h
    obtain ⟨⟨t', st1⟩, ht, h⟩ := option_bind_eq_some h
    obtain ⟨⟨v', st2⟩, hv, h⟩ := option_bind_eq_some h
    obtain ⟨⟨b', st3⟩, hb, hpush⟩ := option_bind_eq_some h
    have hpushEq := Option.some.inj hpush
    obtain ⟨rfl, rfl⟩ : (Ix.CompileM.dagPush (.letE nd m t' v' b') st3).1 = res ∧
        (Ix.CompileM.dagPush (.letE nd m t' v' b') st3).2 = st' :=
      ⟨congrArg Prod.fst hpushEq, congrArg Prod.snd hpushEq⟩
    obtain ⟨σ1, hinv1, hagr1, hle1, hsh1, heq1⟩ :=
      iht hinv (fun c hc => hP c (.letT hc)) ht
    obtain ⟨σ2, hinv2, hagr2, hle2, hsh2, heq2⟩ :=
      ihv hinv1 (fun c hc => hP c (.letV hc)) hv
    obtain ⟨σ3, hinv3, hagr3, hle3, hsh3, heq3⟩ :=
      ihb hinv2 (fun c hc => hP c (.letB hc)) hb
    have hsh1' : SharesIn (· < st3.nodes.size) t' :=
      sharesIn_mono (fun _ h => Nat.lt_of_lt_of_le h (Nat.le_trans hle2 hle3)) hsh1
    have hsh2' : SharesIn (· < st3.nodes.size) v' :=
      sharesIn_mono (fun _ h => Nat.lt_of_lt_of_le h hle3) hsh2
    have heq1' : substShares σ3 t' = t :=
      (substShares_congr (fun i hi => (hagr3 i (Nat.lt_of_lt_of_le hi hle2)).trans (hagr2 i hi)) hsh1).trans heq1
    have heq2' : substShares σ3 v' = v := (substShares_congr hagr3 hsh2).trans heq2
    have hPnode : P (substShares σ3 (.letE nd m t' v' b')) := by
      simpa [substShares, heq1', heq2', heq3] using hP _ (.refl _)
    obtain ⟨σ4, hinv4, hagr4, hle4, hsh4, heq4⟩ :=
      dagPush_spec (node := .letE nd m t' v' b') hinv3 ⟨hsh1', hsh2', hsh3⟩ hPnode
    refine ⟨σ4, hinv4, fun i hi =>
        (hagr4 i (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_trans hle1 hle2) hle3))).trans
          ((hagr3 i (Nat.lt_of_lt_of_le hi (Nat.le_trans hle1 hle2))).trans
            ((hagr2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hagr1 i hi))),
      Nat.le_trans (Nat.le_trans (Nat.le_trans hle1 hle2) hle3) hle4, hsh4, ?_⟩
    simpa [substShares, heq1', heq2', heq3] using heq4

private theorem dagInternRootsList_spec {P : Ixon.Expr → Prop} :
    ∀ {rs rs' : List Ixon.Expr} {st st' : Ix.CompileM.DagState} {σ : Nat → Ixon.Expr},
      DagInv P st.nodes σ →
      (∀ r ∈ rs, ∀ c, Subterm c r → P c) →
      Ix.CompileM.dagInternRootsList rs st = some (rs', st') →
      ∃ σ', DagInv P st'.nodes σ' ∧
        (∀ i, i < st.nodes.size → σ' i = σ i) ∧
        st.nodes.size ≤ st'.nodes.size ∧
        (∀ r' ∈ rs', SharesIn (· < st'.nodes.size) r') ∧
        rs'.map (substShares σ') = rs
  | [], _, st, st', σ, hinv, _, h => by
    simp only [Ix.CompileM.dagInternRootsList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨σ, hinv, fun _ _ => rfl, Nat.le_refl _, (fun _ hm => nomatch hm), rfl⟩
  | e :: rest, _, st, st', σ, hinv, hP, h => by
    simp only [Ix.CompileM.dagInternRootsList, bind] at h
    obtain ⟨⟨e', st1⟩, he, h⟩ := option_bind_eq_some h
    obtain ⟨⟨rest', st2⟩, hrest, hret⟩ := option_bind_eq_some h
    cases hret
    obtain ⟨σ1, hinv1, hagr1, hle1, hsh1, heq1⟩ :=
      dagIntern_spec hinv (hP e List.mem_cons_self) he
    obtain ⟨σ2, hinv2, hagr2, hle2, hsh2, heq2⟩ :=
      dagInternRootsList_spec hinv1 (fun r hr => hP r (List.mem_cons_of_mem _ hr)) hrest
    refine ⟨σ2, hinv2, fun i hi => (hagr2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hagr1 i hi),
      Nat.le_trans hle1 hle2, ?_, ?_⟩
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact sharesIn_mono (fun _ h => Nat.lt_of_lt_of_le h hle2) hsh1
      · exact hsh2 r' hr'
    · simp only [List.map_cons, heq2, (substShares_congr hagr2 hsh1).trans heq1]

private theorem remapExpr_spec {remap : Array Ixon.Expr} {σ_sh σ_dag : Nat → Ixon.Expr} {bound : Nat}
    (hrm : ∀ k, k < remap.size → SharesIn (· < bound) remap[k]! ∧ substShares σ_sh remap[k]! = σ_dag k)
    {e : Ixon.Expr} :
    SharesIn (· < remap.size) e →
      SharesIn (· < bound) (Ix.CompileM.remapExpr remap e) ∧
      substShares σ_sh (Ix.CompileM.remapExpr remap e) = substShares σ_dag e := by
  induction e with
  | share i =>
    intro hs
    have hk : i.toNat < remap.size := hs
    have hget : remap.getD i.toNat (.share i) = remap[i.toNat]! := by
      simp [Array.getD, hk]
    simpa [Ix.CompileM.remapExpr, substShares, hget] using hrm i.toNat hk
  | prj _ _ _ ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih hs
    exact ⟨h1, congrArg _ h2⟩
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | all _ _ ih1 ih2 =>
    intro hs
    obtain ⟨h1, h2⟩ := ih1 hs.1
    obtain ⟨h3, h4⟩ := ih2 hs.2
    exact ⟨⟨h1, h3⟩, by simp [Ix.CompileM.remapExpr, substShares, h2, h4]⟩
  | letE _ _ _ _ _ ih1 ih2 ih3 =>
    intro hs
    obtain ⟨h1, h2⟩ := ih1 hs.1
    obtain ⟨h3, h4⟩ := ih2 hs.2.1
    obtain ⟨h5, h6⟩ := ih3 hs.2.2
    exact ⟨⟨h1, h3, h5⟩, by simp [Ix.CompileM.remapExpr, substShares, h2, h4, h6]⟩
  | sort _ | var _ | ref _ _ | recur _ _ | str _ | nat _ =>
    exact fun _ => ⟨trivial, rfl⟩

private def CompactInv (P : Ixon.Expr → Prop) (σ_dag : Nat → Ixon.Expr) (i : Nat)
    (sh rm : Array Ixon.Expr) (σ_sh : Nat → Ixon.Expr) : Prop :=
  rm.size = i ∧
  DagInv P sh σ_sh ∧
  ∀ k, k < i → SharesIn (· < sh.size) rm[k]! ∧ substShares σ_sh rm[k]! = σ_dag k

private theorem dagCompactStep_spec {P : Ixon.Expr → Prop} {nodes : Array Ixon.Expr}
    {uses : Array Nat} {σ_dag : Nat → Ixon.Expr} {i : Nat} {acc : Array Ixon.Expr × Array Ixon.Expr}
    {σ_sh : Nat → Ixon.Expr} (hi : i < nodes.size)
    (hnodes : DagInv P nodes σ_dag)
    (hinv : CompactInv P σ_dag i acc.1 acc.2 σ_sh) :
    let acc' := Ix.CompileM.dagCompactStep uses (nodes.getD i default) acc i
    ∃ σ_sh', CompactInv P σ_dag (i + 1) acc'.1 acc'.2 σ_sh' := by
  obtain ⟨hsz, hdag, hrm⟩ := hinv
  have hget : nodes.getD i default = nodes[i]! := by simp [Array.getD, hi]
  obtain ⟨hval, hsh, hP⟩ := hnodes i hi
  have hrm' : ∀ k, k < acc.2.size → SharesIn (· < acc.1.size) acc.2[k]! ∧ substShares σ_sh acc.2[k]! = σ_dag k := by
    rw [hsz]; exact hrm
  obtain ⟨hsh', hsub'⟩ := remapExpr_spec hrm' (by rw [hsz]; exact hsh)
  have heval' : substShares σ_sh (Ix.CompileM.remapExpr acc.2 nodes[i]!) = σ_dag i :=
    hsub'.trans hval.symm
  dsimp only [Ix.CompileM.dagCompactStep]
  rw [hget]
  split
  · rename_i hcond
    have hlt64 : acc.1.size < UInt64.size := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
    obtain ⟨hdag', hagr, _⟩ := dagInv_push hdag hsh' (heval' ▸ hP)
    refine ⟨_, by simp [hsz], hdag', fun k hk => ?_⟩
    by_cases hlt : k < i
    · have hgetK : (acc.2.push (Ixon.Expr.share acc.1.size.toUInt64))[k]! = acc.2[k]! := by
        simp [getElem!_def, Array.getElem?_push_lt (hsz ▸ hlt), hsz ▸ hlt]
      rw [hgetK]
      obtain ⟨hk1, hk2⟩ := hrm k hlt
      exact ⟨sharesIn_mono (fun _ h => by simp only [Array.size_push]; omega) hk1,
        (substShares_congr hagr hk1).trans hk2⟩
    · have hkEq : k = i := by omega
      rw [hkEq]
      have hgetK : (acc.2.push (Ixon.Expr.share acc.1.size.toUInt64))[i]! = Ixon.Expr.share acc.1.size.toUInt64 := by
        simp [← hsz]
      rw [hgetK]
      refine ⟨?_, ?_⟩
      · simp [SharesIn, nat_toUInt64_toNat_of_lt hlt64]
      · simp [substShares, nat_toUInt64_toNat_of_lt hlt64, heval']
  · refine ⟨σ_sh, by simp [hsz], hdag, fun k hk => ?_⟩
    by_cases hlt : k < i
    · have hgetK : (acc.2.push (Ix.CompileM.remapExpr acc.2 nodes[i]!))[k]! = acc.2[k]! := by
        simp [getElem!_def, Array.getElem?_push_lt (hsz ▸ hlt), hsz ▸ hlt]
      rw [hgetK]
      exact hrm k hlt
    · have hkEq : k = i := by omega
      rw [hkEq]
      have hgetK : (acc.2.push (Ix.CompileM.remapExpr acc.2 nodes[i]!))[i]! =
          Ix.CompileM.remapExpr acc.2 nodes[i]! := by
        simp [← hsz]
      rw [hgetK]
      exact ⟨hsh', heval'⟩

private theorem dagCompactLoop_spec {P : Ixon.Expr → Prop} {nodes : Array Ixon.Expr}
    {uses : Array Nat} {σ_dag : Nat → Ixon.Expr} (hnodes : DagInv P nodes σ_dag) :
    ∀ {rem i : Nat} {acc : Array Ixon.Expr × Array Ixon.Expr} {σ_sh : Nat → Ixon.Expr},
      i + rem ≤ nodes.size →
      CompactInv P σ_dag i acc.1 acc.2 σ_sh →
      let out := Ix.CompileM.dagCompactLoop nodes uses i rem acc
      ∃ σ_sh', CompactInv P σ_dag (i + rem) out.1 out.2 σ_sh'
  | 0, _, _, σ_sh, _, hinv => ⟨σ_sh, hinv⟩
  | rem + 1, i, acc, σ_sh, hle, hinv => by
    obtain ⟨σ1, hinv1⟩ := dagCompactStep_spec (uses := uses) (by omega) hnodes hinv
    have hnext := dagCompactLoop_spec (uses := uses) hnodes (rem := rem) (i := i + 1) (by omega) hinv1
    simpa [Ix.CompileM.dagCompactLoop, Nat.add_assoc, Nat.add_comm 1 rem] using hnext

private theorem dagShareRoots_meaning {roots sh shRoots : Array Ixon.Expr}
    (h : Ix.CompileM.dagShareRoots roots = some (sh, shRoots)) :
    ∃ σ : Nat → Ixon.Expr,
      (∀ index, index < sh.size →
        σ index = substShares σ sh[index]! ∧
        SharesIn (fun slot => slot < index) sh[index]! ∧
        SubtermIn roots.toList (σ index)) ∧
      (∀ r ∈ shRoots, SharesIn (fun slot => slot < sh.size) r) ∧
      shRoots.map (substShares σ) = roots := by
  unfold Ix.CompileM.dagShareRoots at h
  simp only [bind] at h
  obtain ⟨⟨dagRootsList, st⟩, hintern, hret⟩ := option_bind_eq_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at hret
  obtain ⟨rfl, rfl⟩ := hret
  have hEmptyInv : DagInv (SubtermIn roots.toList) (#[] : Array Ixon.Expr) (fun _ => default) :=
    fun i hi => by simp at hi
  obtain ⟨σ_dag, hdag, _, _, hdagSh, hdagMap⟩ :=
    dagInternRootsList_spec hEmptyInv (fun r hr c hc => ⟨r, hr, hc⟩) hintern
  have hInitCompact : CompactInv (SubtermIn roots.toList) σ_dag 0 #[] #[] (fun _ => default) :=
    ⟨rfl, fun i hi => by simp at hi, fun k hk => by omega⟩
  let uses := dagRootsList.toArray.foldl (fun u e => Ix.CompileM.addChildUses e u)
    (st.nodes.foldl (fun u e => Ix.CompileM.addChildUses e u) (Array.replicate st.nodes.size 0))
  obtain ⟨σ_sh, hrmSz, hshInv, hrmSpec⟩ :=
    dagCompactLoop_spec (uses := uses) hdag (rem := st.nodes.size) (i := 0) (acc := (#[], #[]))
      (by omega) hInitCompact
  simp only [Nat.zero_add] at hrmSz hrmSpec
  have hrmSpec' : ∀ k, k < (Ix.CompileM.dagCompactLoop st.nodes uses 0 st.nodes.size (#[], #[])).2.size →
      SharesIn (· < (Ix.CompileM.dagCompactLoop st.nodes uses 0 st.nodes.size (#[], #[])).1.size)
        (Ix.CompileM.dagCompactLoop st.nodes uses 0 st.nodes.size (#[], #[])).2[k]! ∧
      substShares σ_sh (Ix.CompileM.dagCompactLoop st.nodes uses 0 st.nodes.size (#[], #[])).2[k]! = σ_dag k := by
    rw [hrmSz]; exact hrmSpec
  refine ⟨σ_sh, hshInv, ?_, ?_⟩
  · intro r hr
    obtain ⟨d, hd, rfl⟩ := Array.mem_map.mp hr
    exact (remapExpr_spec hrmSpec' (by rw [hrmSz]; exact hdagSh d (List.mem_toArray.mp hd))).1
  · apply Array.ext'
    simp only [Array.toList_map, List.map_map]
    rw [← hdagMap]
    apply List.map_congr_left
    intro d hd
    exact (remapExpr_spec hrmSpec' (by rw [hrmSz]; exact hdagSh d hd)).2

end DagSharing

/-- Master specification of `Ix.CompileM.buildConstantWithSharing`: wire
well-formedness, metadata preservation, and exact `SharingMeaning` with subterm
provenance for every entry in `out.sharing`. -/
theorem buildConstantWithSharing_meaning {limits : Ix.CompileM.Limits}
    {info : Ixon.ConstantInfo} {refs : Array Address} {univs : Array Ixon.Univ}
    {out : Ixon.Constant}
    (h : Ix.CompileM.buildConstantWithSharing limits info refs univs = .ok out) :
    out.info.wireWF ∧ out.sharing.size < UInt64.size ∧
    (∀ e ∈ out.sharing, e.wireWF) ∧
    out.refs = refs ∧ out.univs = univs ∧ out.binders = #[] ∧
    erase out.info = erase info ∧
    ∃ σ : Nat → Ixon.Expr,
      (∀ index, index < out.sharing.size →
        σ index = substShares σ out.sharing[index]! ∧
        SharesIn (fun slot => slot < index) out.sharing[index]! ∧
        SubtermIn (Ix.CompileM.constantInfoRootExprs info).toList (σ index)) ∧
      (∀ root ∈ Ix.CompileM.constantInfoRootExprs out.info,
        SharesIn (fun slot => slot < out.sharing.size) root) ∧
      (Ix.CompileM.constantInfoRootExprs out.info).map (substShares σ) =
        Ix.CompileM.constantInfoRootExprs info := by
  unfold Ix.CompileM.buildConstantWithSharing at h
  dsimp only at h
  cases hd : Ix.CompileM.dagShareRoots (Ix.CompileM.constantInfoRootExprs info) with
  | none => rw [hd] at h; cases h
  | some p =>
    obtain ⟨sharing, shRoots⟩ := p
    rw [hd] at h
    obtain ⟨info', hwr, h⟩ := except_bind_eq_ok h
    split at h
    · rename_i hwfCond
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at hwfCond
      obtain ⟨⟨hinfoWF, hshSz⟩, hshWF⟩ := hwfCond
      have hwr' : Ix.CompileM.withRoots info shRoots = .ok info' := by
        unfold Ix.CompileM.withRootExprs at hwr
        cases hw : Ix.CompileM.withRoots info shRoots with
        | error e => rw [hw] at hwr; cases hwr
        | ok v => rw [hw] at hwr; cases hwr; rfl
      obtain ⟨hrootsEq, herased⟩ := withRoots_inv hwr'
      have hrootsEq' : Ix.CompileM.constantInfoRootExprs info' = shRoots := by
        rw [constantInfoRootExprs_eq_roots, hrootsEq]
      obtain ⟨σ, hentries, hbounded, hsame⟩ := dagShareRoots_meaning hd
      refine ⟨(Ixon.Verify.WireCheck.validInfo_iff info').mp hinfoWF, hshSz,
        fun e he => (Ixon.Verify.WireCheck.validExpr_iff e).mp (hshWF e he),
        rfl, rfl, rfl, herased, σ, hentries, ?_, ?_⟩
      · intro r hr; rw [hrootsEq'] at hr; exact hbounded r hr
      · rw [hrootsEq']; exact hsame
    · cases h

theorem buildConstantWithSharing_wireWF_headers {limits : Ix.CompileM.Limits}
    {info : Ixon.ConstantInfo} {state : Ix.CompileM.BlockState}
    {block : Ixon.Constant} (_hinfo : ConstantInfoHeaderWF info)
    (htables : Ix.CompileCert.WireTables.BlockWireTablesWF state)
    (h : Ix.CompileM.buildConstantWithSharing limits info state.refs state.univs = .ok block) :
    block.wireWF := by
  obtain ⟨hwf, hsz, hall, hrefs, hunivs, hbind, -⟩ := buildConstantWithSharing_meaning h
  refine ⟨hwf, hsz, hall, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrefs]; exact htables.refsCount
  · rw [hrefs]; exact htables.refs
  · rw [hunivs]; exact htables.univsCount
  · rw [hunivs]; exact htables.univs
  · rw [hbind]; exact Ixon.bindersWireWF_empty

/-- **The lightweight DAG sharing builder preserves every root's reading** identically. -/
theorem build_roots (limits : Ix.CompileM.Limits) (info : Ixon.ConstantInfo) (refs : Array Address)
    (univs : Array Ixon.Univ) (out : Ixon.Constant)
    (ran : Ix.CompileM.buildConstantWithSharing limits info refs univs = .ok out) :
    erase out.info = erase info ∧ out.refs = refs ∧ out.univs = univs ∧
      ∀ (context : Ctx md) (param : Nat → LevelParam) (self : Nat → Option (ReadM (CName md))),
        (Ix.CompileM.constantInfoRootExprs out.info).map (MemberReader.mk' context out param self).read =
          (Ix.CompileM.constantInfoRootExprs info).map
            (MemberReader.mk' context { info, sharing := #[], refs, univs } param self).read := by
  obtain ⟨_, _, _, hrefs, hunivs, _, erased, σ, entries, bounded, same⟩ :=
    buildConstantWithSharing_meaning ran
  refine ⟨erased, hrefs, hunivs, fun context param self => ?_⟩
  exact meaning_read_before context { info, sharing := #[], refs, univs } out param self
    hrefs.symm hunivs.symm rfl (Ix.CompileM.constantInfoRootExprs info)
    (Ix.CompileM.constantInfoRootExprs out.info)
    ⟨σ, fun i hi => let ⟨a, b, _⟩ := entries i hi; ⟨a, b⟩, bounded, same⟩

/-! ## Relations stated root by root -/

/-- Each root reads as a term related to its source, in order. -/
def RootsRead (reader : MemberReader md) (related : Ix.Expr → CExpr md → Prop)
    (sources : List Ix.Expr) (roots : List Ixon.Expr) : Prop :=
  List.Forall₂ (fun source root => ∃ target, related source target ∧ reader.read root = .ok target) sources roots

/-- A root-by-root relation transfers to roots that read the same. -/
theorem RootsRead.transfer {before after : MemberReader md} {related : Ix.Expr → CExpr md → Prop}
    {sources : List Ix.Expr} {roots roots' : List Ixon.Expr}
    (same : roots'.map after.read = roots.map before.read) (holds : RootsRead before related sources roots) :
    RootsRead after related sources roots' := by
  induction holds generalizing roots' with
  | nil =>
    cases roots' with
    | nil => exact .nil
    | cons _ _ => simp at same
  | cons head _ ih =>
    cases roots' with
    | nil => simp at same
    | cons root' rest' =>
      simp only [List.map_cons, List.cons.injEq] at same
      obtain ⟨target, rel, read⟩ := head
      exact .cons ⟨target, rel, same.1.trans read⟩ (ih same.2)

/-- **A member reader reads through the record's tables alone**: the readers
of two records with the same sharing, reference and universe tables read
every expression the same, errors included. The records may differ in their
binder-data section, which the reader does not read. -/
theorem memberReader_read_same_tables (context : Ctx md) (before after : Ixon.Constant)
    (param : Nat → LevelParam) (self : Nat → Option (ReadM (CName md)))
    (sharing : before.sharing = after.sharing) (refs : before.refs = after.refs)
    (univs : before.univs = after.univs) :
    (MemberReader.mk' context before param self).read = (MemberReader.mk' context after param self).read := by
  have conv : convExpr (expressionContext context before param self) =
      convExpr (expressionContext context after param self) := by
    funext table source
    exact convExpr_same_tables context before after param self refs univs table source
  have table : buildTable (expressionContext context before param self) before.sharing.toList #[] =
      buildTable (expressionContext context after param self) after.sharing.toList #[] := by
    unfold buildTable
    rw [conv, sharing]
  rw [memberReader_eq, memberReader_eq]
  funext root
  show convExpr _ _ root = convExpr _ _ root
  rw [conv, table]

/-- A root-by-root relation read by one record's member reader holds for the
reader of a record with the same tables (`memberReader_read_same_tables`): the
compiler's built record, and the same record with its binder-data section. -/
theorem RootsRead.same_tables {context : Ctx md} {param : Nat → LevelParam}
    {self : Nat → Option (ReadM (CName md))} {before after : Ixon.Constant}
    {related : Ix.Expr → CExpr md → Prop} {sources : List Ix.Expr} {roots : List Ixon.Expr}
    (holds : RootsRead (MemberReader.mk' context before param self) related sources roots)
    (sharing : before.sharing = after.sharing) (refs : before.refs = after.refs)
    (univs : before.univs = after.univs) :
    RootsRead (MemberReader.mk' context after param self) related sources roots :=
  RootsRead.transfer
    (by rw [memberReader_read_same_tables context before after param self sharing refs univs]) holds

/-- A root-by-root relation survives every extension of the in-flight
reader. -/
theorem RootsRead.grow {context : Ctx md} {param : Nat → LevelParam} {self : Nat → Option (ReadM (CName md))}
    {before after : Ix.CompileM.BlockState} {related : Ix.Expr → CExpr md → Prop}
    {sources : List Ix.Expr} {roots : List Ixon.Expr}
    (growth : ExpressionRead.Extends (ExpressionRead.blockReader context param self before).ecx
      (ExpressionRead.blockReader context param self after).ecx)
    (holds : RootsRead (ExpressionRead.blockReader context param self before) related sources roots) :
    RootsRead (ExpressionRead.blockReader context param self after) related sources roots := by
  induction holds with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨target, rel, read⟩ := head
    refine .cons ⟨target, rel, ?_⟩ ih
    apply ExpressionRead.convExpr_preserves growth ?_ _ target read
    intro index value found
    rw [ExpressionRead.blockReader_tbl] at found
    simp at found

theorem RootsRead.append {reader : MemberReader md} {related : Ix.Expr → CExpr md → Prop}
    {sources sources' : List Ix.Expr} {roots roots' : List Ixon.Expr}
    (first : RootsRead reader related sources roots) (second : RootsRead reader related sources' roots') :
    RootsRead reader related (sources ++ sources') (roots ++ roots') :=
  by
    induction first with
    | nil => exact second
    | cons head _ ih => exact .cons head ih

/-- **The emitted record reads its roots as the compiler's in-flight reader
read the payload's roots**: a successful build over the block's tables
keeps the payload but its roots, and transfers every root-by-root relation
to the built constant's actual member reader (with the block's blobs
overlaid on the context's, as the compiler's reader has them). -/
theorem build_read (context : Ctx md) (param : Nat → LevelParam) (self : Nat → Option (ReadM (CName md)))
    (state : Ix.CompileM.BlockState) (limits : Ix.CompileM.Limits) (info : Ixon.ConstantInfo)
    (out : Ixon.Constant)
    (ran : Ix.CompileM.buildConstantWithSharing limits info state.refs state.univs = .ok out)
    {related : Ix.Expr → CExpr md → Prop} {sources : List Ix.Expr}
    (holds : RootsRead (ExpressionRead.blockReader context param self state) related sources
      (Ix.CompileM.constantInfoRootExprs info).toList) :
    erase out.info = erase info ∧
      RootsRead (MemberReader.mk' (ExpressionRead.withBlockBlobs context state) out param self) related sources
        (Ix.CompileM.constantInfoRootExprs out.info).toList := by
  obtain ⟨erased, _, _, reads⟩ := build_roots limits info state.refs state.univs out ran
  refine ⟨erased, RootsRead.transfer ?_ holds⟩
  have same := congrArg Array.toList (reads (ExpressionRead.withBlockBlobs context state) param self)
  simp only [Array.toList_map] at same
  rw [same]
  apply List.map_congr_left
  intro root _
  exact unshared_read context param self state info root

end Ix.CompileCert.SharingRoots
