import Aiur.Optimized.PhysicalSemantics
import Aiur.Optimized.PolynomialIdentity
import Aiur.Optimized.AffineEquation
import Aiur.Optimized.LinearNormalization
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

namespace Aiur.Optimized.Propagation

variable {F : Type} [Field F] [DecidableEq F]

/-- Inputs and unknown call results remain witnesses. Provided outputs and ROM
payloads may instead contain expressions. -/
def fixed (chip : Circuit.Chip F) : List Witness :=
  chip.inputs.flatMap WireValue.words ++ chip.sends.flatMap (fun send => send.result.words)

def rewrite (chip : Circuit.Chip F) (column : Witness → Witness)
    (replace : Witness → Polynomial F) : Circuit.Chip F :=
  -- Substitution may duplicate affine expressions exponentially. Collect their
  -- coefficients before the next elimination, including under nonlinear nodes.
  let expr := fun p : Polynomial F => (p.subst replace).simplify.normalizeLinear.simplify
  { chip with
    inputs := chip.inputs.map (WireValue.map column)
    output := chip.output.map expr
    constraints := chip.constraints.filterMap fun p =>
      let p := expr p
      if p == .const 0 then none else some p
    sends := chip.sends.map fun send => { send with
      args := send.args.map (WireValue.map expr)
      result := send.result.map column
      enable := expr send.enable }
    memory := chip.memory.map fun lookup => { lookup with
      address := expr lookup.address, value := lookup.value.map expr, enable := expr lookup.enable } }

theorem rewrite_valid (chip : Circuit.Chip F) (column : Witness → Witness)
    (replace : Witness → Polynomial F) (rom : WireROM F) (a : Witness → F) :
    (rewrite chip column replace).ValidAssignment rom a ↔
      chip.ValidAssignment rom (fun id => (replace id).denote a) := by
  have constraints : Circuit.Satisfies (rewrite chip column replace).constraints a ↔
      Circuit.Satisfies chip.constraints (fun id => (replace id).denote a) := by
    constructor
    · intro valid p member
      let result := (Polynomial.subst replace p).simplify.normalizeLinear.simplify
      have equal : result.denote a = p.denote (fun id => (replace id).denote a) := by
        simp [result]
      by_cases zero : (result == .const 0) = true
      · rw [← equal, (Polynomial.beq_eq _ _).mp zero]
        rfl
      · have found : result ∈ (rewrite chip column replace).constraints :=
          List.mem_filterMap.mpr ⟨p, member, by simp [zero, result]⟩
        exact equal ▸ valid result found
    · intro valid p member
      obtain ⟨old, oldMember, emitted⟩ := List.mem_filterMap.mp member
      dsimp only at emitted
      split at emitted
      · contradiction
      · cases emitted
        simpa only [Polynomial.denote_normalizeLinear, Polynomial.denote_simplify,
          Polynomial.denote_subst] using valid old oldMember
  unfold Circuit.Chip.ValidAssignment
  rw [constraints]
  simp only [rewrite, List.forall_mem_map, Circuit.MemoryLookup.Valid,
    Polynomial.denote_normalizeLinear, Polynomial.denote_simplify, Polynomial.denote_subst,
    WireValue.map_map, Function.comp_def]

theorem rewrite_claims (chip : Circuit.Chip F) (column : Witness → Witness)
    (replace : Witness → Polynomial F)
    (fixed : ∀ id ∈ fixed chip, replace id = .var (column id)) (a : Witness → F) :
    (rewrite chip column replace).conclusion a = chip.conclusion (fun id => (replace id).denote a) ∧
      (rewrite chip column replace).requirements a = chip.requirements (fun id => (replace id).denote a) := by
  have input (wire : WireValue Witness) (member : wire ∈ chip.inputs) :
      wire.map (a ∘ column) = wire.map (fun id => (replace id).denote a) := by
    apply WireValue.map_congr
    intro id present
    rw [fixed id (List.mem_append_left _ (List.mem_flatMap.mpr ⟨wire, member, present⟩))]
    rfl
  constructor
  · simp only [rewrite, Circuit.Chip.conclusion, List.map_map, WireValue.map_map,
      Function.comp_def, Polynomial.denote_normalizeLinear, Polynomial.denote_simplify, Polynomial.denote_subst]
    congr 1
    exact List.map_congr_left input
  · simp only [rewrite, Circuit.Chip.requirements, List.filterMap_map]
    apply List.filterMap_congr
    · rfl
    · intro send member
      simp only [Function.comp_def, Polynomial.denote_normalizeLinear, Polynomial.denote_simplify, Polynomial.denote_subst]
      split
      · congr 1
        have result : send.result.map (a ∘ column) = send.result.map (fun id => (replace id).denote a) := by
          apply WireValue.map_congr
          intro id present
          rw [fixed id (List.mem_append_right _ (List.mem_flatMap.mpr ⟨send, member, present⟩))]
          rfl
        simp only [Circuit.Send.message, List.map_map, WireValue.map_map, Function.comp_def,
          Polynomial.denote_normalizeLinear, Polynomial.denote_simplify, Polynomial.denote_subst]
        exact congrArg (Circuit.Message.mk send.channel _) result
      · rfl

structure Candidate (F : Type) where
  id : Witness
  value : Polynomial F

/-- Only actual unconditional equations authorize substitution. In particular,
a guarded equality is not a definition of its value outside the branch. -/
def Candidate.Certificate (chip : Circuit.Chip F) (candidate : Candidate F) : Prop :=
  candidate.id ∉ fixed chip ∧ candidate.id ∉ candidate.value.vars ∧ candidate.value.degree ≤ 1 ∧
    ∃ equation ∈ chip.constraints,
      Polynomial.Identical equation (.sub (.var candidate.id) candidate.value) ∨
      Polynomial.Identical equation (.sub candidate.value (.var candidate.id)) ∨
      Polynomial.solution? equation candidate.id = some candidate.value

instance (chip : Circuit.Chip F) (candidate : Candidate F) : Decidable (candidate.Certificate chip) := by
  unfold Candidate.Certificate
  infer_instance

def Candidate.replace (candidate : Candidate F) (id : Witness) : Polynomial F :=
  if id = candidate.id then candidate.value else .var id

theorem Candidate.equivalent {chip : Circuit.Chip F} {candidate : Candidate F}
    (checked : candidate.Certificate chip) :
    chip.Equivalent (rewrite chip (fun i => i) candidate.replace) := by
  have fixed : ∀ i ∈ fixed chip, candidate.replace i = .var i := by
    intro i member
    have different : i ≠ candidate.id := by rintro rfl; exact checked.1 member
    simp [Candidate.replace, different]
  constructor
  · intro rom a valid
    obtain ⟨polynomial, member, justified⟩ := checked.2.2.2
    have equation : Circuit.ArithExpr.denote a polynomial = 0 := valid.1 polynomial member
    have equal : a candidate.id = candidate.value.denote a := by
      rcases justified with same | same | solved
      · rw [same.denote] at equation
        exact sub_eq_zero.mp equation
      · rw [same.denote] at equation
        exact (sub_eq_zero.mp equation).symm
      · exact Polynomial.solution?_sound solved a equation
    have unchanged : (fun i => (candidate.replace i).denote a) = a := by
      funext i
      by_cases h : i = candidate.id <;> simp [Candidate.replace, h, equal, Scalar.Circuit.ArithExpr.denote]
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [rewrite_valid, unchanged]; exact valid
    · rw [(rewrite_claims chip (fun i => i) candidate.replace fixed a).1, unchanged]
    · rw [(rewrite_claims chip (fun i => i) candidate.replace fixed a).2, unchanged]
  · intro rom a valid
    exact ⟨_, (rewrite_valid chip (fun i => i) candidate.replace rom a).mp valid,
      (rewrite_claims chip (fun i => i) candidate.replace fixed a).1.symm,
      List.Perm.of_eq (rewrite_claims chip (fun i => i) candidate.replace fixed a).2.symm⟩

/-- Retain the equation found by the untrusted search so validation does not
repeat an existential search through the entire constraint list. -/
structure Proposal (F : Type) where
  candidate : Candidate F
  equationIndex : Nat

def proposal? (chip : Circuit.Chip F) : Option (Proposal F) := Id.run do
  let fixedIds := (fixed chip).foldl (fun set id => set.insert id) (∅ : Std.HashSet Witness)
  let allowed := fun id value =>
    if !fixedIds.contains id && !(Polynomial.vars value).contains id && value.degree ≤ 1
      then some (Candidate.mk id value) else none
  for (equation, index) in chip.constraints.zipIdx do
    let found := match equation with
      | .sub (.var id) value => (allowed id value).orElse fun _ =>
          match value with | .var other => allowed other (.var id) | _ => none
      | .sub value (.var id) => allowed id value
      | .var id => allowed id (.const 0)
      | _ => none
    if let some candidate := found then return some ⟨candidate, index⟩
    for id in (Polynomial.vars equation).eraseDups do
      if fixedIds.contains id then continue
      -- Failure here is structural, not a zero coefficient for this variable:
      -- `isolate_isSome_eq` shows that trying other variables cannot help.
      let some (coefficient, rest) := Polynomial.isolate id equation | break
      if coefficient ≠ 0 then
        let value := Polynomial.simplify (.mul (.const (-coefficient⁻¹)) rest)
        if let some candidate := allowed id value then return some ⟨candidate, index⟩
  return none

def candidate? (chip : Circuit.Chip F) : Option (Candidate F) :=
  (proposal? chip).map (·.candidate)

/-- The index is only advice: bounds, the actual equation, fixed columns,
occurrence and degree are checked before recovering the original certificate. -/
def Proposal.check (proposal : Proposal F) (chip : Circuit.Chip F) :
    Option {candidate : Candidate F // candidate.Certificate chip} :=
  let candidate := proposal.candidate
  match selected : chip.constraints[proposal.equationIndex]? with
  | none => none
  | some equation =>
      if checked : candidate.id ∉ fixed chip ∧ candidate.id ∉ candidate.value.vars ∧
          candidate.value.degree ≤ 1 ∧
          (Polynomial.Identical equation (.sub (.var candidate.id) candidate.value) ∨
           Polynomial.Identical equation (.sub candidate.value (.var candidate.id)) ∨
           Polynomial.solution? equation candidate.id = some candidate.value) then
        some ⟨candidate, checked.1, checked.2.1, checked.2.2.1,
          equation, List.mem_of_getElem? selected, checked.2.2.2⟩
      else none

structure Checked (source : Circuit.Chip F) where
  chip : Circuit.Chip F
  equivalent : source.Equivalent chip
  name_eq : chip.name = source.name
  inputTypes : chip.inputs.map WireValue.type = source.inputs.map WireValue.type
  outputType : chip.output.type = source.output.type

def Checked.identity (chip : Circuit.Chip F) : Checked chip :=
  ⟨chip, .refl chip, rfl, rfl, rfl⟩

/-- The fuel is an optimization budget, not an evaluation bound. Exhausting it
retains a proved equivalent chip; each successful step removes a variable. -/
def propagate (source : Circuit.Chip F) : Nat → (current : Checked source) → Checked source
  | 0, current => current
  | fuel + 1, current =>
    match (proposal? current.chip).bind (fun proposal => proposal.check current.chip) with
    | none => current
    | some ⟨candidate, checked⟩ =>
        propagate source fuel {
          chip := rewrite current.chip id candidate.replace
          equivalent := current.equivalent.trans (Candidate.equivalent checked)
          name_eq := current.name_eq
          inputTypes := by simpa [rewrite, List.map_map, Function.comp_def] using current.inputTypes
          outputType := current.outputType }

def compact (chip : Circuit.Chip F) (columns : List Witness) : Circuit.Chip F :=
  { rewrite chip columns.idxOf (fun id => .var (columns.idxOf id)) with numVars := columns.length }

theorem compact_equivalent (chip : Circuit.Chip F) (columns : List Witness)
    (inverse : ∀ id ∈ chip.variables, columns[columns.idxOf id]? = some id) :
    chip.Equivalent (compact chip columns) := by
  let replace : Witness → Polynomial F := fun id => Polynomial.var (columns.idxOf id)
  have claims := rewrite_claims chip columns.idxOf replace (fun _ _ => rfl)
  constructor
  · intro rom a valid
    let b : Witness → F := fun column => a (columns[column]?.getD 0)
    have agree : ∀ id ∈ chip.variables, (replace id).denote b = a id := by
      intro id member
      simp [replace, Scalar.Circuit.ArithExpr.denote, b, inverse id member]
    have same := chip.agree agree rom
    refine ⟨b, (rewrite_valid chip columns.idxOf replace rom b).mpr (same.1.mpr valid), ?_, ?_⟩
    · exact (claims b).1.trans same.2.1
    · exact List.Perm.of_eq ((claims b).2.trans same.2.2)
  · intro rom a valid
    exact ⟨_, (rewrite_valid chip columns.idxOf replace rom a).mp valid,
      (claims a).1.symm, List.Perm.of_eq (claims a).2.symm⟩

/-- Renumber surviving columns densely after propagation, including columns
made irrelevant by constant-folded equations. -/
theorem rewrite_of_soundSub (chip : Circuit.Chip F)
    (sub : Witness → Polynomial F)
    (hfixed : ∀ id ∈ fixed chip, sub id = .var id)
    (hsound : ∀ a, Circuit.Satisfies chip.constraints a → ∀ id, (sub id).denote a = a id) :
    chip.Equivalent (rewrite chip id sub) := by
  constructor
  · intro rom a valid
    have same : (fun i => (sub i).denote a) = a := funext (hsound a valid.1)
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [rewrite_valid, same]; exact valid
    · rw [(rewrite_claims chip id sub hfixed a).1, same]
    · rw [(rewrite_claims chip id sub hfixed a).2, same]
  · intro rom a valid
    exact ⟨_, (rewrite_valid chip id sub rom a).mp valid,
      (rewrite_claims chip id sub hfixed a).1.symm,
      List.Perm.of_eq (rewrite_claims chip id sub hfixed a).2.symm⟩

private def mapSub (m : Std.HashMap Witness (Polynomial F)) (id : Witness) : Polynomial F :=
  match m[id]? with
  | some p => p
  | none => .var id

private structure SoundSub (chip : Circuit.Chip F) where
  map : Std.HashMap Witness (Polynomial F)
  hfixed : ∀ id ∈ fixed chip, mapSub map id = .var id
  hsound : ∀ a, Circuit.Satisfies chip.constraints a → ∀ id, (mapSub map id).denote a = a id

private def SoundSub.empty (chip : Circuit.Chip F) : SoundSub chip where
  map := {}
  hfixed := fun _ _ => by simp [mapSub]
  hsound := fun _ _ _ => by simp [mapSub, Scalar.Circuit.ArithExpr.denote]

private def SoundSub.insert {chip : Circuit.Chip F} (sub : SoundSub chip)
    (id : Witness) (val : Polynomial F)
    (hunpinned : id ∉ fixed chip)
    (hval : ∀ a, Circuit.Satisfies chip.constraints a → val.denote a = a id) :
    SoundSub chip where
  map := sub.map.insert id val
  hfixed := by
    intro x hx
    have hne : id ≠ x := fun h => hunpinned (h ▸ hx)
    have hbeq : (id == x) = false := beq_false_of_ne hne
    simp only [mapSub, Std.HashMap.getElem?_insert, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact sub.hfixed x hx
  hsound := by
    intro a hcons x
    by_cases h : id = x
    · subst h
      simp only [mapSub, Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte]
      exact hval a hcons
    · have hbeq : (id == x) = false := beq_false_of_ne h
      simp only [mapSub, Std.HashMap.getElem?_insert, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact sub.hsound a hcons x

private def extractFromVars (chip : Circuit.Chip F)
    (fixedSet : Std.HashSet Witness)
    (hfixedSet : ∀ id, fixedSet.contains id = false → id ∉ fixed chip)
    (elimMap : Std.HashMap Witness (Polynomial F))
    (p : Polynomial F) :
    List Witness →
    Option { cand : Candidate F // cand.id ∉ fixed chip ∧ cand.id ∉ cand.value.vars ∧
      cand.value.degree ≤ 1 ∧ ∀ a, p.denote a = 0 → cand.value.denote a = a cand.id }
  | [] => none
  | id :: rest =>
      if hfix : fixedSet.contains id = false then
        if elimMap.contains id then extractFromVars chip fixedSet hfixedSet elimMap p rest
        else
          match hiso : p.isolate id with
          | none => none
          | some (coeff, rem) =>
              if hnz : coeff ≠ 0 then
                let value := Polynomial.simplify (.mul (.const (-coeff⁻¹)) rem)
                if hocc : id ∉ Polynomial.vars value ∧ value.degree ≤ 1 then
                  some ⟨⟨id, value⟩, hfixedSet id hfix, hocc.1, hocc.2, fun a hp => by
                    have hsol : p.solution? id = some value := by
                      simp [Polynomial.solution?, hiso, hnz, value]
                    exact (Polynomial.solution?_sound hsol a hp).symm⟩
                else extractFromVars chip fixedSet hfixedSet elimMap p rest
              else extractFromVars chip fixedSet hfixedSet elimMap p rest
      else extractFromVars chip fixedSet hfixedSet elimMap p rest

private def extractLinear (chip : Circuit.Chip F)
    (fixedSet : Std.HashSet Witness)
    (hfixedSet : ∀ id, fixedSet.contains id = false → id ∉ fixed chip)
    (elimMap : Std.HashMap Witness (Polynomial F))
    (p : Polynomial F) :
    Option { cand : Candidate F // cand.id ∉ fixed chip ∧ cand.id ∉ Polynomial.vars cand.value ∧
      cand.value.degree ≤ 1 ∧ ∀ a, p.denote a = 0 → cand.value.denote a = a cand.id } :=
  let fast : Option { cand : Candidate F // cand.id ∉ fixed chip ∧ cand.id ∉ Polynomial.vars cand.value ∧
      cand.value.degree ≤ 1 ∧ ∀ a, p.denote a = 0 → cand.value.denote a = a cand.id } :=
    match p with
    | .sub (.var id) value =>
        if h1 : fixedSet.contains id = false ∧ elimMap.contains id = false ∧
            id ∉ Polynomial.vars value ∧ value.degree ≤ 1 then
          some ⟨⟨id, value⟩, hfixedSet id h1.1, h1.2.2.1, h1.2.2.2, fun a h0 => by
            simp only [Scalar.Circuit.ArithExpr.denote] at h0
            exact (sub_eq_zero.mp h0).symm⟩
        else
          match value with
          | .var other =>
              if h2 : fixedSet.contains other = false ∧ elimMap.contains other = false ∧
                  other ∉ Polynomial.vars (.var id : Polynomial F) ∧
                  (.var id : Polynomial F).degree ≤ 1 then
                some ⟨⟨other, .var id⟩, hfixedSet other h2.1, h2.2.2.1, h2.2.2.2, fun a h0 => by
                  simp only [Scalar.Circuit.ArithExpr.denote] at h0 ⊢
                  exact sub_eq_zero.mp h0⟩
              else none
          | _ => none
    | .sub value (.var id) =>
        if h1 : fixedSet.contains id = false ∧ elimMap.contains id = false ∧
            id ∉ Polynomial.vars value ∧ value.degree ≤ 1 then
          some ⟨⟨id, value⟩, hfixedSet id h1.1, h1.2.2.1, h1.2.2.2, fun a h0 => by
            simp only [Scalar.Circuit.ArithExpr.denote] at h0
            exact sub_eq_zero.mp h0⟩
        else none
    | .var id =>
        if h1 : fixedSet.contains id = false ∧ elimMap.contains id = false ∧
            id ∉ Polynomial.vars (.const (0 : F)) ∧ (.const (0 : F) : Polynomial F).degree ≤ 1 then
          some ⟨⟨id, .const 0⟩, hfixedSet id h1.1, h1.2.2.1, h1.2.2.2, fun a h0 => by
            simp only [Scalar.Circuit.ArithExpr.denote] at h0 ⊢
            exact h0.symm⟩
        else none
    | _ => none
  match fast with
  | some r => some r
  | none => extractFromVars chip fixedSet hfixedSet elimMap p (Polynomial.vars p)

private structure SoundEntry (chip : Circuit.Chip F) where
  id : Witness
  val : Polynomial F
  unpinned : id ∉ fixed chip
  sound : ∀ a, Circuit.Satisfies chip.constraints a → val.denote a = a id

private def collectRoundAux (chip : Circuit.Chip F)
    (fixedSet : Std.HashSet Witness)
    (hfixedSet : ∀ id, fixedSet.contains id = false → id ∉ fixed chip) :
    List { eq : Polynomial F // eq ∈ chip.constraints } →
    SoundSub chip → List (SoundEntry chip) →
    SoundSub chip × List (SoundEntry chip)
  | [], sub, entries => (sub, entries)
  | eq :: rest, sub, entries =>
      let needSub := !sub.map.isEmpty && (Polynomial.vars eq.val).any (sub.map.contains ·)
      let p := if needSub then
        (eq.val.subst (mapSub sub.map)).simplify.normalizeLinear.simplify
      else eq.val
      have hp : ∀ a, Circuit.Satisfies chip.constraints a → p.denote a = 0 := by
        intro a hcons
        have h0 : eq.val.denote a = 0 := hcons eq.val eq.property
        by_cases hcond : needSub = true
        · rw [show p = (eq.val.subst (mapSub sub.map)).simplify.normalizeLinear.simplify from
            if_pos hcond]
          simp only [Polynomial.denote_normalizeLinear, Polynomial.denote_simplify,
            Polynomial.denote_subst]
          have hsame : (fun i => (mapSub sub.map i).denote a) = a := funext (sub.hsound a hcons)
          rw [hsame]; exact h0
        · rw [show p = eq.val from if_neg hcond]
          exact h0
      match extractLinear chip fixedSet hfixedSet sub.map p with
      | none => collectRoundAux chip fixedSet hfixedSet rest sub entries
      | some ⟨cand, hunp, _, _, hcand⟩ =>
          have hval : ∀ a, Circuit.Satisfies chip.constraints a → cand.value.denote a = a cand.id :=
            fun a hcons => hcand a (hp a hcons)
          collectRoundAux chip fixedSet hfixedSet rest
            (sub.insert cand.id cand.value hunp hval)
            (⟨cand.id, cand.value, hunp, hval⟩ :: entries)

private def resolveEntries (chip : Circuit.Chip F) :
    List (SoundEntry chip) → SoundSub chip → SoundSub chip
  | [], acc => acc
  | e :: rest, acc =>
      let needSub := !acc.map.isEmpty && (Polynomial.vars e.val).any (acc.map.contains ·)
      let val' := if needSub then
        (e.val.subst (mapSub acc.map)).simplify.normalizeLinear.simplify
      else e.val
      if val'.degree ≤ 1 && !((Polynomial.vars val').contains e.id) then
        have hval' : ∀ a, Circuit.Satisfies chip.constraints a → val'.denote a = a e.id := by
          intro a hcons
          by_cases hcond : needSub = true
          · rw [show val' = (e.val.subst (mapSub acc.map)).simplify.normalizeLinear.simplify from
              if_pos hcond]
            simp only [Polynomial.denote_normalizeLinear, Polynomial.denote_simplify,
              Polynomial.denote_subst]
            have hsame : (fun i => (mapSub acc.map i).denote a) = a := funext (acc.hsound a hcons)
            rw [hsame]; exact e.sound a hcons
          · rw [show val' = e.val from if_neg hcond]
            exact e.sound a hcons
        resolveEntries chip rest (acc.insert e.id val' e.unpinned hval')
      else
        resolveEntries chip rest (acc.insert e.id e.val e.unpinned e.sound)

/-- Certified batched affine propagation: collects all eliminable linear
definitions across `current.chip.constraints` in one pass, resolves transitive
chains in reverse order, and performs a single `rewrite` per round. -/
def propagateBatch (source : Circuit.Chip F) : Nat → (current : Checked source) → Checked source
  | 0, current => current
  | fuel + 1, current =>
      let fixedSet := Std.HashSet.ofList (fixed current.chip)
      have hfixedSet : ∀ id, fixedSet.contains id = false → id ∉ fixed current.chip := by
        intro id hfix hmem
        have h1 := hfix
        simp only [fixedSet, Std.HashSet.contains_ofList] at h1
        exact Bool.noConfusion ((List.contains_iff_mem.mpr hmem).symm.trans h1)
      let (_, entries) := collectRoundAux current.chip fixedSet hfixedSet
        current.chip.constraints.attach (SoundSub.empty current.chip) []
      if entries.isEmpty then current
      else
        let resolved := resolveEntries current.chip entries (SoundSub.empty current.chip)
        let next : Checked source := {
          chip := rewrite current.chip id (mapSub resolved.map)
          equivalent := current.equivalent.trans
            (rewrite_of_soundSub current.chip (mapSub resolved.map) resolved.hfixed resolved.hsound)
          name_eq := current.name_eq
          inputTypes := by simpa [rewrite, List.map_map, Function.comp_def] using current.inputTypes
          outputType := current.outputType }
        propagateBatch source fuel next

private def fastDedup (xs : List Witness) : List Witness :=
  (xs.foldl (fun (seen, acc) x =>
    if seen.contains x then (seen, acc)
    else (seen.insert x, x :: acc)) (({} : Std.HashSet Witness), [])).2

private theorem mem_fastDedup_foldl (xs : List Witness) (seen : Std.HashSet Witness)
    (acc : List Witness) (hinv : ∀ z, z ∈ acc ↔ seen.contains z = true) (y : Witness) :
    y ∈ (xs.foldl (fun (seen, acc) x =>
      if seen.contains x then (seen, acc)
      else (seen.insert x, x :: acc)) (seen, acc)).2 ↔
      y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing seen acc with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl_cons, List.mem_cons]
      by_cases hcont : seen.contains x = true
      · rw [if_pos hcont, ih seen acc hinv]
        have hx : x ∈ acc := (hinv x).mpr hcont
        constructor
        · rintro (ha | hr)
          · exact Or.inl ha
          · exact Or.inr (Or.inr hr)
        · rintro (ha | rfl | hr)
          · exact Or.inl ha
          · exact Or.inl hx
          · exact Or.inr hr
      · rw [if_neg hcont]
        have hinv' : ∀ z, z ∈ x :: acc ↔ (seen.insert x).contains z = true := by
          intro z
          simp only [List.mem_cons, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
            hinv z]
          tauto
        rw [ih (seen.insert x) (x :: acc) hinv']
        simp only [List.mem_cons]
        tauto

private theorem mem_fastDedup_iff (xs : List Witness) (y : Witness) :
    y ∈ fastDedup xs ↔ y ∈ xs := by
  unfold fastDedup
  have h := mem_fastDedup_foldl xs {} [] (by intro z; simp) y
  simpa using h

def compactWith (chip : Circuit.Chip F) (columns : List Witness) (colOf : Witness → Witness) :
    Circuit.Chip F :=
  { rewrite chip colOf (fun id => .var (colOf id)) with numVars := columns.length }

theorem compactWith_equivalent (chip : Circuit.Chip F) (columns : List Witness)
    (colOf : Witness → Witness)
    (inverse : ∀ id ∈ chip.variables, columns[colOf id]? = some id) :
    chip.Equivalent (compactWith chip columns colOf) := by
  let replace : Witness → Polynomial F := fun id => Polynomial.var (colOf id)
  have claims := rewrite_claims chip colOf replace (fun _ _ => rfl)
  constructor
  · intro rom a valid
    let b : Witness → F := fun column => a (columns[column]?.getD 0)
    have agree : ∀ id ∈ chip.variables, (replace id).denote b = a id := by
      intro id member
      simp [replace, Scalar.Circuit.ArithExpr.denote, b, inverse id member]
    have same := chip.agree agree rom
    refine ⟨b, (rewrite_valid chip colOf replace rom b).mpr (same.1.mpr valid), ?_, ?_⟩
    · exact (claims b).1.trans same.2.1
    · exact List.Perm.of_eq ((claims b).2.trans same.2.2)
  · intro rom a valid
    exact ⟨_, (rewrite_valid chip colOf replace rom a).mp valid,
      (claims a).1.symm, List.Perm.of_eq (claims a).2.symm⟩

/-- Certified batched propagation and `O(V + |occ|)` dense column compaction,
returning both the certified chip and the surviving column list for trace replay. -/
def runWithColumns (source : Circuit.Chip F) : Except String (Checked source × List Witness) := do
  let current := propagateBatch source source.numVars (.identity source)
  let used := current.chip.variables
  let uniqueUsed := fastDedup used
  let usedSet := Std.HashSet.ofList uniqueUsed
  let (colsRev, colArr) := (List.range current.chip.numVars).foldl
    (fun (acc : List Witness × Array Witness) id =>
      if usedSet.contains id then
        (id :: acc.1, acc.2.set! id acc.1.length)
      else acc)
    ([], Array.replicate current.chip.numVars current.chip.numVars)
  let columns := colsRev.reverse
  let colsArr := columns.toArray
  let colFn : Witness → Witness := fun id => colArr[id]?.getD columns.length
  if hcheck : uniqueUsed.all (fun id => colsArr[colFn id]? == some id) then
    have inverse : ∀ id ∈ current.chip.variables, columns[colFn id]? = some id := by
      intro id hmem
      have hu : id ∈ uniqueUsed := (mem_fastDedup_iff used id).mpr hmem
      have hok := List.all_eq_true.mp hcheck id hu
      have hget : colsArr[colFn id]? = some id := by simpa only [beq_iff_eq] using hok
      simpa only [colsArr, List.getElem?_toArray] using hget
    return ({
      chip := compactWith current.chip columns colFn
      equivalent := current.equivalent.trans (compactWith_equivalent _ _ colFn inverse)
      name_eq := current.name_eq
      inputTypes := by
        simpa [compactWith, rewrite, List.map_map, Function.comp_def] using current.inputTypes
      outputType := current.outputType }, columns)
  else throw s!"invalid column compaction in {source.name}"

def run (source : Circuit.Chip F) : Except String (Checked source) :=
  (runWithColumns source).map Prod.fst

end Aiur.Optimized.Propagation
