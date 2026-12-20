import IxCCAiur.IxVM.FamilyInstallation

/-! # From an installed family member to its authenticated block

The source block is recovered from the actual checker run, even for
dependencies that were not seeds. Recursor conversion uses the record
selected by the loaded block’s reverse index.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace IxCCAiur.IxVM.FamilyInstallation

open Ix.Kernel Wire WireLift IxonWire ClaimVerify Soundness VerifySemantics MutualMemberSemantics

open private IxCCAiur.IxVM.VerifySemantics.mem_listReverseDecl
  IxCCAiur.IxVM.VerifySemantics.mem_listRevPrependDeclNone
  IxCCAiur.IxVM.VerifySemantics.convertMutsIndBlockWithRecs_fst
  from IxCCAiur.IxVM.VerifySemantics
open private IxCCAiur.IxVM.MutualMemberSemantics.convertMutsDefnBlock_typed
  from IxCCAiur.IxVM.MutualMemberSemantics

variable {rt : WRoleTable} {st : LoadedEnv} {d : Declaration .anon} {p : VerifyParams}

def Converted (rt : WRoleTable) (st : LoadedEnv) (d : Declaration .anon) : Prop :=
  ∃ addr lc ms, constTrieLookup st.consts addr = some lc ∧ lc.c.info = .muts ms ∧
    convertMutsIndBlock rt blake3PureWords st none addr lc.c ms = some d

private theorem carried {xs : List (Declaration .anon)} {acc : List DeclRec}
    {addr : DigestWords} {c : WConstant} {ms : List WMutConst}
    {nP : Nat} {block : List Info} {pre : Bool}
    (conv : convertMutsDefnBlock rt blake3PureWords st addr c ms = some (xs, pre))
    (mem : Declaration.indDecl block nP ∈ (listRevPrependDeclNone xs acc).map Prod.fst) :
    Declaration.indDecl block nP ∈ acc.map Prod.fst := by
  obtain ⟨entry, hit, eq⟩ := List.mem_map.mp mem
  rcases IxCCAiur.IxVM.VerifySemantics.mem_listRevPrependDeclNone hit with member | old
  · rw [eq] at member
    obtain ⟨i, lt, h⟩ := List.getElem_of_mem member
    obtain ⟨_, _, _, _, _, _, _, _, _, _, shape⟩ :=
      IxCCAiur.IxVM.MutualMemberSemantics.convertMutsDefnBlock_typed conv i _
        ((List.getElem?_eq_getElem lt).trans (congrArg some h))
    rcases shape with ⟨_, _, _, bad⟩ | ⟨_, bad⟩ | ⟨_, _, bad⟩ <;> cases bad
  exact List.mem_map.mpr ⟨_, old, eq⟩

private theorem buildOrigin {nP : Nat} {block : List Info}
    {ds : List DeclRec} {pre' : Bool} (target : Declaration.indDecl block nP ∈ ds.map Prod.fst) :
    ∀ (order : List DigestWords) (em : AddrNatTrie) (acc : List DeclRec) (pre skip : Bool),
      buildDeclsFromLoaded.buildList rt blake3PureWords st em acc pre skip order = some (ds, pre') →
      Declaration.indDecl block nP ∈ acc.map Prod.fst ∨ Converted rt st (.indDecl block nP)
  | [], _, _, _, _, build => by
    unfold buildDeclsFromLoaded.buildList at build
    cases build
    obtain ⟨entry, hit, eq⟩ := List.mem_map.mp target
    exact .inl (List.mem_map.mpr ⟨entry,
      IxCCAiur.IxVM.VerifySemantics.mem_listReverseDecl.mp hit, eq⟩)
  | addr :: rest, em, acc, pre, skip, build => by
    unfold buildDeclsFromLoaded.buildList at build
    split at build
    · exact buildOrigin target rest _ _ _ _ build
    split at build
    · cases build
    rename_i lc loaded
    dsimp only at build
    cases info : lc.c.info with
    | defn _ | axio _ | quot _ =>
      rw [info] at build
      dsimp only at build
      split at build
      · cases build
      rename_i pair read
      rcases buildOrigin target rest _ _ _ _ build with mem | known
      · rw [List.map_cons] at mem
        rcases List.mem_cons.mp mem with impossible | old
        · obtain ⟨d₀, flag⟩ := pair
          change Declaration.indDecl block nP = d₀ at impossible
          subst d₀
          cases wSingletonToDeclPre_decl_name read
        exact .inl old
      exact .inr known
    | recr _ | cPrj _ _ _ | dPrj _ _ | iPrj _ _ | rPrj _ _ =>
      rw [info] at build
      repeat first
        | contradiction
        | exact buildOrigin target rest _ _ _ _ build
        | dsimp only at build
        | split at build
    | muts ms =>
      rw [info] at build
      dsimp only at build
      split at build
      · exact buildOrigin target rest _ _ _ _ build
      have add : ∀ {trie entry},
          convertMutsIndBlockWithRecs rt blake3PureWords st trie addr lc.c ms = some entry →
          (Declaration.indDecl block nP ∈ (entry :: acc).map Prod.fst ∨
            Converted rt st (.indDecl block nP)) →
          Declaration.indDecl block nP ∈ acc.map Prod.fst ∨ Converted rt st (.indDecl block nP) := by
        intro trie entry conv mem
        rcases mem with mem | known
        · rw [List.map_cons] at mem
          rcases List.mem_cons.mp mem with eq | old
          · rw [eq]
            exact .inr ⟨addr, lc, ms, loaded, info,
              IxCCAiur.IxVM.VerifySemantics.convertMutsIndBlockWithRecs_fst conv⟩
          exact .inl old
        exact .inr known
      cases ind : mutsHasIndc ms with
      | true =>
        rw [ind] at build
        dsimp only at build
        split at build
        · cases build
        split at build
        · split at build
          · exact buildOrigin target rest _ _ _ _ build
          cases build
        cases conv : convertMutsIndBlockWithRecs rt blake3PureWords st none addr lc.c ms with
        | some entry =>
          rw [conv] at build
          exact add conv (buildOrigin target rest _ _ _ _ build)
        | none =>
          rw [conv] at build
          dsimp only at build
          cases plan : planDeclsFinalLoop false
              { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } (listReverseDecl acc) with
          | none => rw [plan] at build; cases build
          | some planned =>
            rw [plan] at build
            dsimp only at build
            cases pass : convertMutsIndBlockWithRecs rt blake3PureWords st (some planned.trie)
                addr lc.c ms with
            | none => rw [pass] at build; cases build
            | some entry =>
              rw [pass] at build
              exact add pass (buildOrigin target rest _ _ _ _ build)
      | false =>
        rw [ind] at build
        dsimp only at build
        split at build
        · split at build
          · exact buildOrigin target rest _ _ _ _ build
          cases build
        split at build
        · cases build
        rename_i pair conv
        obtain ⟨xs, flag⟩ := pair
        exact (buildOrigin target rest _ _ _ _ build).imp_left (carried conv)

theorem built {ds ev pre nP} {block : List Info}
    (build : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, pre))
    (target : Declaration.indDecl block nP ∈ ds.map Prod.fst) :
    Converted rt st (.indDecl block nP) := by
  unfold buildDeclsFromLoaded at build
  dsimp only at build
  split at build
  · cases build
  rename_i ds₀ pre₀ run
  have same : ds = ds₀ := by
    split at build
    · cases build; rfl
    split at build
    · cases build
    split at build
    · cases build; rfl
    cases build
  subst ds
  exact (buildOrigin target _ _ _ _ _ run).resolve_left nofun

private theorem prepared {seeds ds ev pre} {s : Store} {validator payload}
    (run : prepareCheckStore s validator payload = some (.selfContained rt st seeds ds ev pre)) :
    buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, pre) := by
  unfold prepareCheckStore at run
  repeat first
    | contradiction
    | (cases run <;> assumption)
    | dsimp only at run
    | split at run

theorem lookup (V : Type) [SetTheory V] {env : StoreEnv} {k : Key .anon} {ci : Info}
    (run : CheckRun p rt st env)
    (found : env.find? k = some ci) (family : IsFamily ci)
    (ordinary : reservedBasisNames.contains k = false) (named : k.isAux = false) :
    ∃ block nP, Converted rt st (.indDecl block nP) ∧ ∃ raw ∈ block, From raw ci := by
  obtain ⟨_, _, _, _, _, ds, _, _, _, prepare, check, _⟩ := run
  have eq := Semantics.Env.find?_name found
  obtain ⟨entry, inside, block, nP, shape, source⟩ := ofRun V check ci
    (List.mem_of_find?_eq_some found) family (eq ▸ ordinary) (eq ▸ named)
  exact ⟨block, nP, built (prepared prepare) (List.mem_map.mpr ⟨entry, inside, shape⟩), source⟩

#guard_kernel_axioms lookup [propext, Classical.choice, Quot.sound]

end IxCCAiur.IxVM.FamilyInstallation
