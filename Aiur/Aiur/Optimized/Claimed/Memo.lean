import Aiur.Optimized.Depth.StructuralEndToEnd
import Aiur.Generic.CallsClaimed

set_option autoImplicit false

/-!
# Every call of the memo graph's evaluation is a claim the graph reads

`Prepared.view_sound` reads each node of a memo graph over the physical circuits at every source
claim that translates to it, and evaluates the claim by well-founded induction over the calls
between views. Every call that evaluation makes is the claim some view reads, with arguments and
result decoded from it. `Circuit.CallOk` records that: the least call relation closed under a call
step whose call satisfies a predicate, here `Prepared.ViewClaim`.

A view `(i, f)` of a function `f` is at a row of the graph (`Prepared.reads_row`): a fixed-table
claim of the physical circuits is a fixed-table claim before deduplication and type erasure, and
no function is a table. One node and one channel read one claim (`Prepared.Reads.unique`), so the
argument lists the views of `f` read are at most as many as the graph's rows
(`Prepared.viewClaim_table`).
-/

namespace Aiur.Circuit

variable {F : Type} [Field F] [DecidableEq F]

/-- **ROM evaluation with every call constrained**: the least call relation closed under a call
step whose call, the root included, satisfies `ok`. -/
def CallOk (program : Program F) (rom : WireROM F) (ok : Aiur.CallRelation F) :
    Aiur.CallRelation F :=
  fun name args result => ∀ R : Aiur.CallRelation F,
    (∀ n xs r, ok n xs r → CallStep program rom R n xs r → R n xs r) → R name args result

variable {program : Program F} {rom : WireROM F}

theorem CallStep.mapCalls {calls other : Aiur.CallRelation F} {name : String}
    {args : List (Value F)} {result : Value F} (step : CallStep program rom calls name args result)
    (transfer : ∀ n xs r, calls n xs r → other n xs r) :
    CallStep program rom other name args result :=
  let ⟨locals, body, prepared, evaluated⟩ := step
  ⟨locals, body, prepared, evaluated.mapCalls transfer⟩

theorem CallOk.intro {ok : Aiur.CallRelation F} {name : String} {args : List (Value F)}
    {result : Value F} (holds : ok name args result)
    (step : CallStep program rom (CallOk program rom ok) name args result) :
    CallOk program rom ok name args result :=
  fun R closed => closed _ _ _ holds (step.mapCalls fun _ _ _ h => h R closed)

/-- Forgetting the constraint gives a ROM evaluation. -/
theorem CallOk.toROMEvalCall {ok : Aiur.CallRelation F} {name : String} {args : List (Value F)}
    {result : Value F} (evaluated : CallOk program rom ok name args result) :
    ROMEvalCall (rom.decode program.enums) program name args result :=
  evaluated (ROMEvalCall (rom.decode program.enums) program)
    fun _ _ _ _ ⟨_, _, prepared, body⟩ => .intro prepared body.toEvalExpr

end Aiur.Circuit

namespace Aiur.Optimized.Physical

open Circuit

variable {F : Type} [Field F] [DecidableEq F]
variable {program : Program F} {artifact : Artifact F} {rom : WireROM F} {message : Message F}

/-- **A claim the graph reads**: a call whose arguments and result decode a claim that some view
of the graph reads on the callee's channel. -/
def Prepared.ViewClaim (program : Program F) (prepared : Prepared artifact)
    (graph : MemoDerivation prepared.system rom message) : Aiur.CallRelation F :=
  fun name args result => ∃ view claim, prepared.Reads graph view claim ∧ claim.channel = name ∧
    DecodesValues program.enums claim.args args ∧ claim.result.decode program.enums = some result

/-- `Prepared.view_sound`, with every call of the evaluation a claim the graph reads. -/
theorem Prepared.view_sound_claimed {entries : List String} {config : Config}
    (compiled : compile program entries config = .ok artifact) (prepared : Prepared artifact)
    {rom : WidthROM F} (valid : rom.Valid) {message : Message F}
    (graph : MemoDerivation prepared.system (Erasure.rawROM rom) message)
    (founded : WellFounded fun callee caller => prepared.Calls program
      ((Erasure.typedROM artifact.system rom).decode program.enums) graph caller callee)
    (view : Fin graph.size × String) (claim : Message F) (reads : prepared.Reads graph view claim)
    (args : List (Value F)) (arguments : DecodesValues program.enums claim.args args)
    (trusted : ∀ value ∈ args,
      ((Erasure.typedROM artifact.system rom).decode program.enums).Provenance value) :
    ∃ result, claim.result.decode program.enums = some result ∧
      CallOk program (Erasure.typedROM artifact.system rom) (prepared.ViewClaim program graph)
        claim.channel args result ∧
      ((Erasure.typedROM artifact.system rom).decode program.enums).Provenance result := by
  have romValid : (Erasure.typedROM artifact.system rom).Valid := rom.toWireROM_valid valid _ _
  induction view using founded.induction generalizing claim args with
  | h view ih =>
      obtain ⟨rule, rfl, translated, signed⟩ :=
        prepared.rule_view (graph.node view.1) claim reads.2.1 reads.2.2
      obtain ⟨result, decoded, step, resultTrusted⟩ :=
        compile_structural_sound compiled _ romValid rule
          (CallOk program (Erasure.typedROM artifact.system rom) (prepared.ViewClaim program graph))
          args arguments trusted (by
            intro premise member values premiseArguments premiseTrusted allowed
            obtain ⟨j, bounded, same⟩ := List.mem_iff_getElem.mp member
            have inside : j < (graph.node view.1).premises.length := by
              rw [← translated, List.length_map]
              exact bounded
            have next : prepared.Reads graph (graph.target view.1 ⟨j, inside⟩, premise.channel)
                premise := by
              refine ⟨rfl, signed premise member, ?_⟩
              rw [graph.target_claim view.1 ⟨j, inside⟩]
              have item := List.getElem_of_eq translated.symm inside
              rw [List.getElem_map, same] at item
              exact item.symm
            cases found : program.findFunction? rule.conclusion.channel with
            | none =>
                rw [premises_of_no_function compiled rule found] at member
                cases member
            | some function =>
                obtain ⟨value, decoded, evaluated, _⟩ := ih _
                  ⟨rule.conclusion, premise, args, values, function, reads, next, ⟨_, rfl⟩,
                    arguments, trusted, premiseArguments, premiseTrusted, reads.1 ▸ found,
                    allowed function found⟩
                  premise next values premiseArguments premiseTrusted
                exact ⟨value, decoded, evaluated⟩)
          (fun _ _ _ evaluated trusted =>
            evaluated.toROMEvalCall.provenance (WireROM.decode_valid romValid) trusted)
      exact ⟨result, decoded,
        CallOk.intro ⟨view, rule.conclusion, reads, rfl, arguments, decoded⟩ step, resultTrusted⟩

/-- A fixed-table claim of the physical circuits, read at a source claim, is a fixed-table claim
of the circuits before deduplication and type erasure. -/
theorem Prepared.mapClaim_translate (prepared : Prepared artifact) {claim : Message F}
    (member : prepared.system.MapClaim (prepared.translate claim)) :
    artifact.unmerged.MapClaim claim := by
  have erasedMember : (Erasure.system artifact.system).MapClaim
      (Erasure.message artifact.system (claim.rename (Dedup.rename artifact.representatives))) :=
    (prepared.merged.certificate.static_iff
      (Erasure.message artifact.system (claim.rename (Dedup.rename artifact.representatives)))).mp
      member
  have typedMember : artifact.system.MapClaim
      (Erasure.message artifact.system (claim.rename (Dedup.rename artifact.representatives))) := by
    simpa only [System.MapClaim, Erasure.system_mapClaims] using erasedMember
  have absent := table_separated artifact _ typedMember
  rw [Erasure.message_channel] at absent
  have fixed : Erasure.message artifact.system (claim.rename (Dedup.rename artifact.representatives)) =
      claim.rename (Dedup.rename artifact.representatives) := by
    simp [Erasure.message, Erasure.dynamic, absent]
  rw [fixed] at typedMember
  exact (artifact.deduplication.static_iff claim).mp typedMember

/-- A view of a function is at a row of the graph. -/
theorem Prepared.reads_row {entries : List String} {config : Config}
    (compiled : compile program entries config = .ok artifact) (prepared : Prepared artifact)
    {graph : MemoDerivation prepared.system rom message} {i : Fin graph.size} {name : String}
    {claim : Message F} (reads : prepared.Reads graph (i, name) claim)
    (function : (program.findFunction? name).isSome) : (graph.node i).isNode = true := by
  cases node : graph.node i with
  | node => rfl
  | table physical member =>
      have same : prepared.translate claim = (graph.node i).conclusion := reads.2.2
      rw [node] at same
      change prepared.translate claim = physical at same
      rw [← same] at member
      obtain ⟨_, _, _, _, absent, _⟩ := compile_map_spec compiled (prepared.mapClaim_translate member)
      have channel : claim.channel = name := reads.1
      rw [channel] at absent
      simp [absent] at function

/-- **The argument lists the views of a function read are at most as many as the graph's
rows.** -/
theorem Prepared.viewClaim_table {entries : List String} {config : Config}
    (compiled : compile program entries config = .ok artifact) (prepared : Prepared artifact)
    (graph : MemoDerivation prepared.system rom message) (name : String)
    (function : (program.findFunction? name).isSome) :
    ∃ table : List (List (Value F)), table.length ≤ graph.rows.card ∧
      ∀ args result, prepared.ViewClaim program graph name args result → args ∈ table := by
  classical
  let pick : Fin graph.size → Option (List (Value F)) := fun i =>
    if known : ∃ args claim, prepared.Reads graph (i, name) claim ∧
        DecodesValues program.enums claim.args args then some known.choose else none
  refine ⟨graph.rows.toList.filterMap pick, ?_, ?_⟩
  · exact (List.length_filterMap_le _ _).trans (by simp)
  · rintro args result ⟨⟨i, channel⟩, claim, reads, named, arguments, -⟩
    have same : channel = name := reads.1.symm.trans named
    subst same
    have row : i ∈ graph.rows := by
      simpa [MemoDerivation.rows] using prepared.reads_row compiled reads function
    have known : ∃ args claim, prepared.Reads graph (i, channel) claim ∧
        DecodesValues program.enums claim.args args := ⟨args, claim, reads, arguments⟩
    refine List.mem_filterMap.mpr ⟨i, Finset.mem_toList.mpr row, ?_⟩
    simp only [pick, dif_pos known]
    obtain ⟨other, otherReads, otherArguments⟩ := known.choose_spec
    rw [otherReads.unique reads] at otherArguments
    rw [otherArguments.unique arguments]

/-- `Prepared.structural_memo_sound`, ending at the ROM evaluation of the entry claim: every call
of that evaluation is a claim the erased graph reads, and the erased graph has at most as many rows
as the depth graph. -/
theorem Prepared.structural_memo_claimed {program : Program F} {entries : List String}
    {config : Config} {artifact : Artifact F}
    (compiled : compile program entries config = .ok artifact) (prepared : Prepared artifact)
    {cfg : Depth.Config} (certified : Depth.Structural.certify cfg prepared.system = true)
    {measures : Depth.Structural.Plan}
    (checked : Depth.Structural.check cfg program prepared.representative measures = true)
    (bits : cfg.bits ≤ 24)
    {rom : WidthROM F} (valid : rom.Valid) {claim : Message F} (entry : claim.channel ∈ entries)
    (signed : Erasure.Signed artifact.system claim) (free : claim.PublicArguments program.enums)
    {root : Message F} (rooted : Depth.erase cfg root = Erasure.message artifact.system claim)
    (outside : root.channel ∉ cfg.names)
    (graph : MemoDerivation (Depth.system cfg prepared.system) (Erasure.rawROM rom) root)
    {N : Nat} (card : graph.rows.card ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    {args : List (Value F)} {result : Value F}
    (arguments : DecodesValues program.enums claim.args args)
    (decoded : claim.result.decode program.enums = some result) :
    ∃ erased : MemoDerivation prepared.system (Erasure.rawROM rom) (Depth.erase cfg root),
      erased.rows.card ≤ graph.rows.card ∧
      CallOk program (Erasure.typedROM artifact.system rom) (prepared.ViewClaim program erased)
        claim.channel args result := by
  have stages := compile_stages compiled
  have selected : claim.channel ∈ artifact.entries := by simpa only [stages.2.2.1] using entry
  have romValid : (Erasure.typedROM artifact.system rom).Valid := rom.toWireROM_valid valid _ _
  obtain ⟨erased, origin, count, rows, edges⟩ :=
    Depth.Structural.erase_graph certified graph outside
  have founded := prepared.calls_wellFounded (program := program) certified checked bits
    (WireROM.decode_valid (decls := program.enums) romValid) graph erased origin count rows edges
    card characteristic
  have reads := prepared.reads_entry selected signed rooted erased
  have trusted : ∀ value ∈ args,
      ((Erasure.typedROM artifact.system rom).decode program.enums).Provenance value := by
    intro value member
    have typeMember : value.type ∈ claim.args.map WireValue.type := by
      rw [← arguments.types]
      exact List.mem_map.mpr ⟨value, member, rfl⟩
    obtain ⟨wire, wireMember, same⟩ := List.mem_map.mp typeMember
    exact .of_pointerFree value
      (Value.pointerFree_of_type (same ▸ free wire wireMember) (arguments.wellFormed value member))
  obtain ⟨result', decoded', evaluated, _⟩ :=
    prepared.view_sound_claimed compiled valid erased founded _ claim reads args arguments trusted
  have same : result' = result := Option.some.inj (decoded'.symm.trans decoded)
  exact ⟨erased, count, same ▸ evaluated⟩

end Aiur.Optimized.Physical
