import IxCC.Src.Proof.Lazify
import IxCC.Src.Relevance.Proof.Sound
import IxCC.Recheck.Proof.RunFir
import IxCC.Recheck.Proof.StructuredFront

/-! # End-to-End Front-End Semantic Refinement (`IxCC.Recheck.Proof.FrontSound`, `S2-1` / S6)

Closes open item S6: semantic refinement across `Recheck.front` (`P → f.src`) and its direct
composition with `Recheck.front_fir` / `Recheck.front_fir_structured_*` (`P → f.fir`), relating
the compiled `Fir` program back to the pre-front input program `P`:

```text
P ─TableRefines→ { P with table } ─Relevance.install→ installed ─Lazify.run→ f.src ─runFir→ f.fir
```

Strictly production `IxCC.*` imports ONLY (zero `IxCCGrounding`, `IxCCCorrect`, or `IxCK` proof
imports), preserving the `check-build-graph` and `check-trusted-externs` import boundaries.

## Main Definitions & Theorems

1. **Front-end decomposition and `AllRel` preservation (`ofCert_allRel`)**:
   - `front_decomp`, `front_roots_eq`, `front_size_eq`, `front_known_eq`, `runFir_roots_eq`.
   - `AllRelTerms P`: every declaration's type, definition value, and recursor rule RHS has
     default `.rel` tags on `.app` and `.letE` (as built by `Src.Ingress`).
   - `ofCert_allRel`: `AllRelTerms P` guarantees `Src.Program.AllRel { P with table }` after
     `Src.Table.ofCert`.
2. **Table refinement interface (`TableRefines`)**:
   - `TableRefines P P_tbl`: abstract semantic agreement for `Table.ofCert` (forward
     termination preservation with equal `readback` and erasure observation).
   - `tableRefines_refl`, `tableRefines_of_run_eq` (grounded bridge hook when `Src.run` agrees
     on values across `Table.ofCert`).
3. **Front-end semantic refinement (`P → src`)**:
   - `front_forward_or_installed_stuck` (unconditional dichotomy),
   - `front_forward_of_tableRefines` (lifts terminating `Src.run P` across `Table.ofCert`,
     `Relevance.install`, and `Lazify.run` to `Src.run src`),
   - `front_backward_of_terminates` (agrees on `readback`, `readbackAll`, and `srcObs` when
     both `P` and `src` terminate),
   - `front_refines_src` (`Sem.Behaviour.Refines` from `P` to `src`).
4. **End-to-end `Recheck.runFir` refinement back to pre-front input `P` (`P ↔ f.fir`)**:
   - `runFir_forward_from_input` (structured first-order via `front_fir_structured_forward_vr`,
     retaining `Fir.Proof.VR`), `runFir_forward_from_input_nat` (`Nat` inputs via `front_fir`),
   - `runFir_backward_to_input` (structured first-order), `runFir_backward_to_input_nat`
     (`Nat` inputs),
   - `runFir_refines_input` (`Sem.Behaviour.Refines` directly from `P` to `f.fir`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.Recheck

open IxCC.Sem (Result Behaviour ClockMono Obs behaviour)
open IxCC.Lam.Erase.Proof (CheckedProgram)

/-! ## Section 1: Decomposition of `Recheck.front` and Structural Preservation -/

/-- Full decomposition of `Recheck.front`: exposes the validated `table` (`Src.Table.ofCert`),
the post-install program `installed` (`Src.Relevance.install`), both relevance checks
(`Relevance.check`, `Relevance.checkCanonical`), and `src = Src.Lazify.run installed ch.keys`. -/
theorem front_decomp {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (h : front cfg P c = .ok (src, ch)) :
    ∃ (table : Src.Table) (installed : Src.Program),
      Src.Table.ofCert cfg.table P c.table = .ok table ∧
      Src.Relevance.install { P with table } c.relevance = .ok installed ∧
      Src.Relevance.check installed c.relevance = .ok ch ∧
      Src.Relevance.checkCanonical installed c.relevance ch = [] ∧
      src = Src.Lazify.run installed ch.keys := by
  unfold front at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hm : checkMidCert c.mid with
  | error e => simp [hm] at h
  | ok u =>
    simp only [hm] at h
    cases htab : Src.Table.ofCert cfg.table P c.table with
    | error e => simp [htab] at h
    | ok table =>
      simp only [htab] at h
      have hkeys : checkRelevanceKeys P c.relevance = .ok () := by
        cases hk : checkRelevanceKeys P c.relevance with
        | error e => simp [hk] at h
        | ok u => cases u; rfl
      simp only [hkeys] at h
      cases hann : Src.Recheck.annotation { P with table } c.relevance with
      | error err =>
        rw [hann] at h
        cases err <;> cases h
      | ok res =>
        rw [hann] at h
        cases h
        unfold Src.Recheck.annotation at hann
        cases hinst : Src.Relevance.install { P with table } c.relevance with
        | error e => simp [hinst] at hann
        | ok installed =>
          simp only [hinst] at hann
          cases hchk : Src.Relevance.check installed c.relevance with
          | error errs => rw [hchk] at hann; cases hann
          | ok chk =>
            rw [hchk] at hann
            dsimp only at hann
            split at hann
            · cases hann
            · rename_i hne
              cases hann
              refine ⟨table, installed, rfl, hinst, hchk, ?_, rfl⟩
              simpa using hne

/-- `Recheck.front` preserves `roots`, `size`, and `known`. -/
theorem front_meta_eq {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (h : front cfg P c = .ok (src, ch)) :
    src.roots = P.roots ∧ src.size = P.size ∧ src.known = P.known := by
  obtain ⟨table, installed, -, hinst, -, -, rfl⟩ := front_decomp h
  have hrel := Src.Relevance.Proof.install_relEq hinst
  have hlaz := Src.Lazify.run_modeLazifies installed ch.keys
  exact ⟨hlaz.roots.symm.trans hrel.roots.symm,
    hlaz.size.symm.trans hrel.size.symm,
    hlaz.known.symm.trans hrel.known.symm⟩

theorem front_roots_eq {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (h : front cfg P c = .ok (src, ch)) :
    src.roots = P.roots :=
  (front_meta_eq h).1

theorem front_size_eq {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (h : front cfg P c = .ok (src, ch)) :
    src.size = P.size :=
  (front_meta_eq h).2.1

theorem front_known_eq {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (h : front cfg P c = .ok (src, ch)) :
    src.known = P.known :=
  (front_meta_eq h).2.2

theorem runFir_roots_eq {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f) :
    f.src.roots = P.roots :=
  front_roots_eq (runFir_spec h).1

/-! ## Section 2: Unannotated (`AllRel`) Preservation Across `Src.Table.ofCert` -/

/-- Every declaration term of `P` (every declaration's type, every definition's value, and
every recursor rule's RHS) carries default `.rel` tags on `.app` and `.letE` nodes. This holds
by construction for every program produced by `Src.Ingress`. -/
structure AllRelTerms (P : Src.Program) : Prop where
  types : ∀ c d, P.decl? c = some d → Src.Term.AllRel d.type
  defns : ∀ c kind safety lvls ty v,
    P.decl? c = some (.defn kind safety lvls ty v) → Src.Term.AllRel v
  rules : ∀ r safe k lvls np nmot nmin ni ind rules ty,
    P.decl? r = some (.recr safe k lvls np nmot nmin ni ind rules ty) →
    ∀ rule ∈ rules, Src.Term.AllRel rule.rhs

private theorem pis_allRel : ∀ {t : Src.Term},
    Src.Term.AllRel t →
    (∀ bd ∈ t.pis.1, Src.Term.AllRel bd.2) ∧ Src.Term.AllRel t.pis.2
  | .pi _ d body, h => by
    obtain ⟨hd, hbody⟩ := h
    obtain ⟨hrest, hres⟩ := pis_allRel hbody
    refine ⟨fun bd hmem => ?_, hres⟩
    simp only [Src.Term.pis, List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact hd
    · exact hrest bd hmem'
  | .var _, h | .sort _, h | .const _ _, h | .app _ _ _ _, h | .lam _ _ _, h
  | .letE _ _ _ _ _ _, h | .proj _ _ _, h | .natLit _, h | .strLit _, h =>
    ⟨fun _ hm => (nomatch hm), h⟩

private theorem spine_go_allRel : ∀ {t : Src.Term} {acc : List Src.Term.Arg},
    Src.Term.AllRel t → (∀ a ∈ acc, Src.Term.AllRel a.1) →
    Src.Term.AllRel (Src.Term.spine.go t acc).1 ∧
      ∀ a ∈ (Src.Term.spine.go t acc).2, Src.Term.AllRel a.1
  | .app f a _ _, acc, h, hacc => by
    obtain ⟨-, hf, ha⟩ := h
    simp only [Src.Term.spine.go]
    refine spine_go_allRel hf fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact ha
    · exact hacc x hx'
  | .var _, _, h, hacc | .sort _, _, h, hacc | .const _ _, _, h, hacc | .lam _ _ _, _, h, hacc
  | .pi _ _ _, _, h, hacc | .letE _ _ _ _ _ _, _, h, hacc | .proj _ _ _, _, h, hacc
  | .natLit _, _, h, hacc | .strLit _, _, h, hacc =>
    ⟨h, hacc⟩

private theorem eqApp?_allRel {P : Src.Program} {t ty lhs rhs : Src.Term}
    (ht : Src.Term.AllRel t) (heq : Src.Table.eqApp? P t = some (ty, lhs, rhs)) :
    Src.Term.AllRel rhs := by
  have hsp := (spine_go_allRel (acc := []) ht (fun _ hm => nomatch hm)).2
  unfold Src.Table.eqApp? at heq
  change (match Src.Term.spine.go t [] with
    | (.const c [_], [(ty, _), (lhs, _), (rhs, _)]) =>
      if some c == P.known.eq then some (ty, lhs, rhs) else none
    | _ => none) = some (ty, lhs, rhs) at heq
  generalize Src.Term.spine.go t [] = sp at hsp heq
  rcases sp with ⟨hd, args⟩
  cases hd with
  | const c us =>
    cases us with
    | cons u usNil =>
      cases usNil with
      | nil =>
        cases args with
        | cons a1 rest1 =>
          cases rest1 with
          | cons a2 rest2 =>
            cases rest2 with
            | cons a3 rest3 =>
              cases rest3 with
              | nil =>
                dsimp only at heq
                split at heq
                · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                  obtain ⟨-, -, rfl⟩ := heq
                  exact hsp a3 (by simp)
                · cases heq
              | cons _ _ => cases heq
            | nil => cases heq
          | nil => cases heq
        | nil => cases heq
      | cons _ _ => cases heq
    | nil => cases heq
  | _ => cases heq

private theorem peelPis_allRel : ∀ (k : Nat) {t : Src.Term} {bs : List (Src.Binder × Src.Term)}
    {body : Src.Term},
    Src.Term.AllRel t → Src.Table.peelPis k t = some (bs, body) →
    (∀ bd ∈ bs, Src.Term.AllRel bd.2) ∧ Src.Term.AllRel body
  | 0, _, bs, body, ht, h => by
    simp only [Src.Table.peelPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ hm => (nomatch hm), ht⟩
  | k + 1, t, bs, body, ht, h => by
    cases t with
    | pi b d cod =>
      unfold Src.Table.peelPis at h
      simp only [bind, Option.bind, pure] at h
      cases hp : Src.Table.peelPis k cod with
      | none => rw [hp] at h; cases h
      | some pr =>
        rcases pr with ⟨bs', body'⟩
        rw [hp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hbs', hbody'⟩ := peelPis_allRel k ht.2 hp
        refine ⟨fun bd hmem => ?_, hbody'⟩
        rcases List.mem_cons.1 hmem with rfl | hmem'
        · exact ht.1
        · exact hbs' bd hmem'
    | _ => simp [Src.Table.peelPis] at h

private theorem foldr_lam_allRel {f : Src.Binder × Src.Term → Src.Binder} :
    ∀ {bs : List (Src.Binder × Src.Term)} {rhs : Src.Term},
      (∀ bd ∈ bs, Src.Term.AllRel bd.2) → Src.Term.AllRel rhs →
      Src.Term.AllRel (bs.foldr (fun bd acc => .lam (f bd) bd.2 acc) rhs)
  | [], _, _, hrhs => hrhs
  | bd :: rest, rhs, hbs, hrhs => by
    simp only [List.foldr_cons, Src.Term.AllRel]
    exact ⟨hbs bd List.mem_cons_self,
      foldr_lam_allRel (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hrhs⟩

private theorem equationBody_allRel {P : Src.Program} {tf vf rhs body : Src.Term}
    {fBinders binders : List (Src.Binder × Src.Term)}
    (hrhs : Src.Term.AllRel rhs)
    (hfB : ∀ bd ∈ fBinders, Src.Term.AllRel bd.2)
    (hB : ∀ bd ∈ binders, Src.Term.AllRel bd.2)
    (h : Src.Table.equationBody P tf vf rhs fBinders binders = .ok body) :
    Src.Term.AllRel body := by
  unfold Src.Table.equationBody at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact foldr_lam_allRel (f := fun _ => {}) hB hrhs
  · split at h
    · cases hpl : Src.Table.peelLams binders.length vf with
      | none => simp [hpl] at h
      | some pr =>
        simp only [hpl] at h
        split at h
        · split at h
          · simp only [Except.ok.injEq] at h
            subst h
            exact foldr_lam_allRel (f := fun bd => { bd.1 with rel := .rel, propWhen := .never })
              hfB hrhs
          · cases h
        · cases h
    · cases h

private theorem checkEqn_allRel {P : Src.Program} (hall : AllRelTerms P)
    {c thm thm' : Src.CId} {body : Src.Term}
    (h : Src.Table.checkEqn P c thm' = .ok (.eqn thm body)) :
    Src.Term.AllRel body := by
  unfold Src.Table.checkEqn at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hsd : Src.Table.safeDefn? P c with
  | none => simp [hsd] at h
  | some sdef =>
    rcases sdef with ⟨n, tf, vf⟩
    simp only [hsd] at h
    have htfAll : Src.Term.AllRel tf := by
      unfold Src.Table.safeDefn? at hsd
      cases hd : P.decl? c with
      | none => rw [hd] at hsd; cases hsd
      | some d =>
        rw [hd] at hsd
        cases d with
        | defn k sf lv ty v =>
          cases k with
          | defn =>
            cases sf with
            | safe =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hsd
              obtain ⟨-, rfl, -⟩ := hsd
              exact hall.types c _ hd
            | _ => cases hsd
          | _ => cases hsd
        | _ => cases hsd
    cases hthm : P.decl? thm' with
    | none => simp [hthm] at h
    | some dthm =>
      rw [hthm] at h
      cases dthm with
      | defn k sf n' tθ vθ =>
        cases k with
        | thm =>
          cases sf with
          | safe =>
            have htθAll : Src.Term.AllRel tθ := hall.types thm' _ hthm
            dsimp only at h
            split at h
            · cases h
            · split at h
              · cases hax : Src.Table.checkAxiomClosure P thm' with
                | error _ => rw [hax] at h; cases h
                | ok _ =>
                  rw [hax] at h
                  dsimp only at h
                  split at h
                  · obtain ⟨hB, hbodyAll⟩ := pis_allRel htθAll
                    cases heq : Src.Table.eqApp? P tθ.pis.2 with
                    | none => rw [heq] at h; cases h
                    | some triple =>
                      rcases triple with ⟨b, lhs, rhs⟩
                      rw [heq] at h
                      dsimp only at h
                      have hrhsAll : Src.Term.AllRel rhs := eqApp?_allRel hbodyAll heq
                      split at h
                      · split at h
                        · cases h
                        · split at h
                          · cases h
                          · cases hpp : Src.Table.peelPis tθ.pis.1.length tf with
                            | none => rw [hpp] at h; cases h
                            | some fp =>
                              rcases fp with ⟨fBinders, fBody⟩
                              rw [hpp] at h
                              dsimp only at h
                              have hfB := (peelPis_allRel tθ.pis.1.length htfAll hpp).1
                              split at h
                              · split at h
                                · cases heb : Src.Table.equationBody P tf vf rhs fBinders tθ.pis.1 with
                                  | error _ => rw [heb] at h; cases h
                                  | ok eqb =>
                                    rw [heb] at h
                                    dsimp only at h
                                    simp only [Except.ok.injEq, Src.Resolve.eqn.injEq] at h
                                    obtain ⟨-, rfl⟩ := h
                                    exact equationBody_allRel hrhsAll hfB hB heb
                                · cases h
                              · cases h
                      · cases h
                  · cases h
              · cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h

private theorem checkCsimp_ne_eqn {P : Src.Program} {c g thm' thm : Src.CId} {b : Src.Term}
    (h : Src.Table.checkCsimp P c g thm' = .ok (.eqn thm b)) : False := by
  unfold Src.Table.checkCsimp at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat (first | cases h | split at h)

private theorem checkCase_ne_eqn {P : Src.Program} {c thm : Src.CId} {b : Src.Term}
    (h : Src.Table.checkCase P c = .ok (.eqn thm b)) : False := by
  unfold Src.Table.checkCase at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat (first | cases h | split at h)

/-- **Unannotated preservation across `Src.Table.ofCert`**: if every declaration term of `P`
satisfies `Src.Term.AllRel` (`AllRelTerms P`), then `{ P with table }` produced by
`Src.Table.ofCert` satisfies `Src.Program.AllRel`. -/
theorem ofCert_allRel {cfg : Src.Table.Config} {P : Src.Program} {tc : Src.Table.TableCert}
    {table : Src.Table} (hall : AllRelTerms P)
    (hcert : Src.Table.ofCert cfg P tc = .ok table) :
    Src.Program.AllRel { P with table } where
  defns c kind safety lvls ty v hd := hall.defns c kind safety lvls ty v hd
  rules r safe k lvls np nmot nmin ni ind rules ty hd :=
    hall.rules r safe k lvls np nmot nmin ni ind rules ty hd
  eqns c thm b hres := by
    have hprops := (Src.Table.ofCert_ok_props hcert).2.2.1
    obtain ⟨e, -, he⟩ := hprops c (.eqn thm b) hres
    cases e with
    | eqn thm' => exact checkEqn_allRel hall he
    | prim op =>
      unfold Src.Table.entryOf at he
      simp only [bind, Except.bind, pure, Except.pure] at he
      cases hck : Src.Table.checkPrim P c op cfg.prims <;> simp [hck] at he
    | word w op thm' =>
      unfold Src.Table.entryOf at he
      simp only [bind, Except.bind, pure, Except.pure] at he
      cases hck : Src.Table.checkWord cfg P c w op thm' <;> simp [hck] at he
    | array op thm' =>
      unfold Src.Table.entryOf at he
      simp only [bind, Except.bind, pure, Except.pure] at he
      cases hck : Src.Table.checkArrayEntry Src.Table.ArrayPins.fixed P c op thm' <;> simp [hck] at he
    | limb op thm' =>
      unfold Src.Table.entryOf at he
      simp only [bind, Except.bind, pure, Except.pure] at he
      cases hck : Src.Table.checkLimb cfg P cfg.limbPins c op thm' <;> simp [hck] at he
    | csimp g thm' => exact False.elim (checkCsimp_ne_eqn he)
    | case => exact False.elim (checkCase_ne_eqn he)

/-! ## Section 3: Erasure Observation Compatibility Across `Table`, `install`, and `Lazify` -/

/-- Source observation through erasure for an arbitrary source program `P` under a checked
relevance annotation `ch`. Coincides by definition with `FrontFir.srcObs` when `P = f.src`
and `ch = f.checked`. -/
def srcInputObs (P : Src.Program) (ch : Src.Relevance.Checked) (v : Src.Value) : Option Obs :=
  (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram P ch) v).bind Lam.Erase.Proof.obsV

/-! ### Native array lowering is a property of the unfolding table

`Lam.Erase.eraseVal` lowers `Array.mk` values natively exactly when the unfolding table holds an
`.array` entry (`Lam.Erase.Input.hasArray`, which reads every node of `table.resolve`, reachable
or not). `Relevance.install` and `Lazify.run` only rewrite runtime terms (`setTerm`), so they keep
that flag; replacing the table altogether can change it. -/

/-- An `.array` resolution. -/
private def arrB : Src.Resolve → Bool
  | .array .. => true
  | _ => false

/-- Some node of the trie, reachable or not, holds an `.array` resolution. -/
private def anyArr : Src.NatMap Src.Resolve → Bool
  | .leaf => false
  | .node v z o => v.any arrB || anyArr z || anyArr o

private theorem entriesAux_any_arr (F : Nat × Src.Resolve → Bool) (hF : ∀ k r, F (k, r) = arrB r) :
    ∀ (m : Src.NatMap Src.Resolve) (k w : Nat) (acc : List (Nat × Src.Resolve)),
      (Src.NatMap.entriesAux m k w acc).any F = (anyArr m || acc.any F)
  | .leaf, _, _, acc => by simp [Src.NatMap.entriesAux, anyArr]
  | .node v z o, k, w, acc => by
    have hz := entriesAux_any_arr F hF z k (2 * w) (Src.NatMap.entriesAux o (k + w) (2 * w) acc)
    have ho := entriesAux_any_arr F hF o (k + w) (2 * w) acc
    cases v with
    | none =>
      simp only [Src.NatMap.entriesAux]
      rw [hz, ho]
      simp [anyArr, Bool.or_assoc]
    | some x =>
      simp only [Src.NatMap.entriesAux, List.any_cons]
      rw [hz, ho, hF]
      simp [anyArr, Bool.or_assoc]

private theorem hasArray_ofProgram (p : Src.Program) (ch : Src.Relevance.Checked) :
    (Lam.Erase.Input.ofProgram p ch).hasArray = anyArr p.table.resolve := by
  unfold Lam.Erase.Input.hasArray Src.NatMap.toList
  rw [entriesAux_any_arr _ (fun _ r => by cases r <;> rfl)]
  simp [Lam.Erase.Input.ofProgram]

private theorem anyArr_setF : ∀ (fuel : Nat) (m : Src.NatMap Src.Resolve) (k : Nat)
    (x : Option Src.Resolve), k < fuel → x.any arrB = (m.get? k).any arrB →
      anyArr (Src.NatMap.setF fuel m k x) = anyArr m
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, .leaf, k, x, hk, hx => by
    have hx0 : x.any arrB = false := by simpa [Src.NatMap.get?] using hx
    unfold Src.NatMap.setF
    simp only [Src.NatMap.parts]
    by_cases hk0 : k = 0
    · subst hk0; simp [anyArr, hx0]
    · have hk0' : (k == 0) = false := by simpa using hk0
      have hih := anyArr_setF fuel .leaf (k / 2) x (by omega) (by simpa [Src.NatMap.get?] using hx0)
      by_cases he : k % 2 = 0
      · have he' : (k % 2 == 0) = true := by simpa using he
        simp only [hk0', he', Bool.false_eq_true, ↓reduceIte, anyArr, hih]
        rfl
      · have he' : (k % 2 == 0) = false := by simpa using he
        simp only [hk0', he', Bool.false_eq_true, ↓reduceIte, anyArr, hih]
        rfl
  | fuel + 1, .node v z o, k, x, hk, hx => by
    unfold Src.NatMap.setF
    simp only [Src.NatMap.parts]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Src.NatMap.get?, BEq.rfl, ↓reduceIte] at hx
      simp [anyArr, hx]
    · have hk0' : (k == 0) = false := by simpa using hk0
      by_cases he : k % 2 = 0
      · have he' : (k % 2 == 0) = true := by simpa using he
        simp only [Src.NatMap.get?, hk0', he', Bool.false_eq_true, ↓reduceIte] at hx
        simp only [hk0', he', Bool.false_eq_true, ↓reduceIte, anyArr,
          anyArr_setF fuel z (k / 2) x (by omega) hx]
      · have he' : (k % 2 == 0) = false := by simpa using he
        simp only [Src.NatMap.get?, hk0', he', Bool.false_eq_true, ↓reduceIte] at hx
        simp only [hk0', he', Bool.false_eq_true, ↓reduceIte, anyArr,
          anyArr_setF fuel o (k / 2) x (by omega) hx]

private theorem anyArr_setTerm (p : Src.Program) (key : Src.TermKey) (t : Src.Term) :
    anyArr (p.setTerm key t).table.resolve = anyArr p.table.resolve := by
  unfold Src.Program.setTerm
  split
  · split
    · split <;> rfl
    · rfl
  · split
    · next thm b h =>
      exact anyArr_setF _ _ _ _ (Nat.lt_succ_self _) (by
        simp only [Src.Table.resolveOf] at h
        simp [h, arrB])
    · rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl

private theorem anyArr_installNodes :
    ∀ (p : Src.Program) (nodes : List (Src.TermKey × List Src.Relevance.Tag)) {p' : Src.Program},
      Src.Relevance.installNodes p nodes = .ok p' → anyArr p'.table.resolve = anyArr p.table.resolve
  | p, [], p', h => by
    simp only [Src.Relevance.installNodes, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | p, (key, tags) :: rest, p', h => by
    unfold Src.Relevance.installNodes at h
    cases ht : p.termOf key with
    | none => simp [ht, throw, MonadExcept.throw] at h
    | some t =>
      simp only [ht, bind, Except.bind] at h
      cases hi : Src.Relevance.installTerm t tags 0 with
      | error _ => rw [hi] at h; cases h
      | ok res =>
        rcases res with ⟨t', left, _⟩
        rw [hi] at h
        by_cases hempty : left.isEmpty = true
        · simp only [hempty, ↓reduceIte] at h
          exact (anyArr_installNodes (p.setTerm key t') rest h).trans (anyArr_setTerm p key t')
        · simp [hempty, throw, MonadExcept.throw] at h

private theorem hasArray_install {p p' : Src.Program} {ann : Src.Relevance.Ann}
    (h : Src.Relevance.install p ann = .ok p') (ch : Src.Relevance.Checked) :
    (Lam.Erase.Input.ofProgram p ch).hasArray = (Lam.Erase.Input.ofProgram p' ch).hasArray := by
  rw [hasArray_ofProgram, hasArray_ofProgram]
  exact (anyArr_installNodes p ann.nodes h).symm

private theorem anyArr_lazifyStep (p : Src.Program) (key : Src.TermKey) :
    anyArr (Src.Lazify.step p key).table.resolve = anyArr p.table.resolve := by
  unfold Src.Lazify.step
  split
  · split
    · split
      · exact anyArr_setTerm _ _ _
      · rfl
    · rfl
  · split
    · exact anyArr_setTerm _ _ _
    · rfl

private theorem anyArr_lazifyRun (p : Src.Program) :
    ∀ keys : List Src.TermKey, anyArr (Src.Lazify.run p keys).table.resolve = anyArr p.table.resolve
  | [] => rfl
  | key :: keys => (anyArr_lazifyRun (Src.Lazify.step p key) keys).trans (anyArr_lazifyStep p key)

private theorem hasArray_lazifyRun (p : Src.Program) (keys : List Src.TermKey)
    (ch : Src.Relevance.Checked) :
    (Lam.Erase.Input.ofProgram p ch).hasArray =
      (Lam.Erase.Input.ofProgram (Src.Lazify.run p keys) ch).hasArray := by
  rw [hasArray_ofProgram, hasArray_ofProgram, anyArr_lazifyRun]

/-- Two `Lam.Erase.Input` values agree on every field read by `Lam.Erase.eraseVal`. -/
private structure EraseInputAgree (I₁ I₂ : Lam.Erase.Input) : Prop where
  ctors : I₁.ctors = I₂.ctors
  known : I₁.known = I₂.known
  noUnbox : I₁.noUnbox = I₂.noUnbox
  hasArray : I₁.hasArray = I₂.hasArray
  /-- The same constants resolve to `Array.mk` (what `Lam.Erase.Input.arrayPinsOkB` reads of the
  table, and so how an E9 string literal erases). -/
  arrMk : ∀ c k, I₁.resolve.get? c = some (.array .mk k) ↔
    I₂.resolve.get? c = some (.array .mk k)
  lvls : ∀ c, I₁.lvls c = I₂.lvls c
  decl_type_eq : ∀ c,
    (match I₁.decl? c with
      | some (.quot .ctor ..) => true
      | _ => false) =
    (match I₂.decl? c with
      | some (.quot .ctor ..) => true
      | _ => false)
  decl_ctor : ∀ c sf lv ind cidx np nf ty,
    I₁.decl? c = some (.ctor sf lv ind cidx np nf ty) ↔
    I₂.decl? c = some (.ctor sf lv ind cidx np nf ty)
  decl_induct : ∀ c sf lv np ni ty cs,
    I₁.decl? c = some (.induct sf lv np ni ty cs) ↔
    I₂.decl? c = some (.induct sf lv np ni ty cs)

private theorem eraseInputAgree_of_same_consts (p q : Src.Program) (ch : Src.Relevance.Checked)
    (hconsts : p.consts = q.consts) (hknown : p.known = q.known)
    (hArr : (Lam.Erase.Input.ofProgram p ch).hasArray = (Lam.Erase.Input.ofProgram q ch).hasArray)
    (hArrMk : ∀ c k, p.table.resolve.get? c = some (.array .mk k) ↔
      q.table.resolve.get? c = some (.array .mk k)) :
    EraseInputAgree (Lam.Erase.Input.ofProgram p ch) (Lam.Erase.Input.ofProgram q ch) where
  ctors := rfl
  known := hknown
  noUnbox := rfl
  hasArray := hArr
  arrMk := hArrMk
  lvls c := by simp [Lam.Erase.Input.lvls, Lam.Erase.Input.decl?, Lam.Erase.Input.ofProgram, hconsts]
  decl_type_eq c := by simp [Lam.Erase.Input.decl?, Lam.Erase.Input.ofProgram, hconsts]
  decl_ctor c sf lv ind cidx np nf ty := by
    simp [Lam.Erase.Input.decl?, Lam.Erase.Input.ofProgram, hconsts]
  decl_induct c sf lv np ni ty cs := by
    simp [Lam.Erase.Input.decl?, Lam.Erase.Input.ofProgram, hconsts]

private theorem eraseInputAgree_of_modeLazifies {p q : Src.Program} (hPQ : Src.Program.ModeLazifies p q)
    (ch : Src.Relevance.Checked)
    (hArr : (Lam.Erase.Input.ofProgram p ch).hasArray = (Lam.Erase.Input.ofProgram q ch).hasArray) :
    EraseInputAgree (Lam.Erase.Input.ofProgram p ch) (Lam.Erase.Input.ofProgram q ch) where
  ctors := rfl
  known := hPQ.known
  noUnbox := rfl
  hasArray := hArr
  arrMk c k := by
    change p.table.resolveOf c = _ ↔ q.table.resolveOf c = _
    have hr := hPQ.resolve c
    revert hr
    generalize p.table.resolveOf c = a
    generalize q.table.resolveOf c = b
    intro hr
    cases hr with
    | refl => exact Iff.rfl
    | eqn => simp
  lvls c := by
    have hd := hPQ.decl? c
    simp only [Lam.Erase.Input.lvls, Lam.Erase.Input.decl?, Lam.Erase.Input.ofProgram]
    change ((p.decl? c).map Src.Decl.lvls).getD 0 = ((q.decl? c).map Src.Decl.lvls).getD 0
    cases hp : p.decl? c with
    | none =>
      cases hq : q.decl? c with
      | none => rfl
      | some _ => simp only [hp, hq] at hd
    | some d =>
      cases hq : q.decl? c with
      | none => simp only [hp, hq] at hd
      | some d' => simp only [hp, hq] at hd; cases hd <;> rfl
  decl_type_eq c := by
    have hd := hPQ.decl? c
    change (match p.decl? c with | some (.quot .ctor ..) => true | _ => false) =
      (match q.decl? c with | some (.quot .ctor ..) => true | _ => false)
    cases hp : p.decl? c with
    | none =>
      cases hq : q.decl? c with
      | none => rfl
      | some _ => simp only [hp, hq] at hd
    | some d =>
      cases hq : q.decl? c with
      | none => simp only [hp, hq] at hd
      | some d' => simp only [hp, hq] at hd; cases hd <;> rfl
  decl_ctor c sf lv ind cidx np nf ty := by
    have hd := hPQ.decl? c
    change p.decl? c = some (.ctor sf lv ind cidx np nf ty) ↔
      q.decl? c = some (.ctor sf lv ind cidx np nf ty)
    cases hp : p.decl? c with
    | none =>
      cases hq : q.decl? c with
      | none => rfl
      | some _ => simp only [hp, hq] at hd
    | some d =>
      cases hq : q.decl? c with
      | none => simp only [hp, hq] at hd
      | some d' => simp only [hp, hq] at hd; cases hd <;> simp
  decl_induct c sf lv np ni ty cs := by
    have hd := hPQ.decl? c
    change p.decl? c = some (.induct sf lv np ni ty cs) ↔
      q.decl? c = some (.induct sf lv np ni ty cs)
    cases hp : p.decl? c with
    | none =>
      cases hq : q.decl? c with
      | none => rfl
      | some _ => simp only [hp, hq] at hd
    | some d =>
      cases hq : q.decl? c with
      | none => simp only [hp, hq] at hd
      | some d' => simp only [hp, hq] at hd; cases hd <;> simp

private theorem eraseInputAgree_of_relRefines {p q : Src.Program} (hPQ : Src.Program.RelRefines p q)
    (ch : Src.Relevance.Checked)
    (hArr : (Lam.Erase.Input.ofProgram p ch).hasArray = (Lam.Erase.Input.ofProgram q ch).hasArray) :
    EraseInputAgree (Lam.Erase.Input.ofProgram p ch) (Lam.Erase.Input.ofProgram q ch) where
  ctors := rfl
  known := hPQ.known
  noUnbox := rfl
  hasArray := hArr
  arrMk c k := by
    change p.table.resolveOf c = _ ↔ q.table.resolveOf c = _
    have hr := hPQ.resolve c
    revert hr
    generalize p.table.resolveOf c = a
    generalize q.table.resolveOf c = b
    intro hr
    cases hr with
    | refl => exact Iff.rfl
    | eqn => simp
  lvls c := by
    have hd := hPQ.decl? c
    simp only [Lam.Erase.Input.lvls, Lam.Erase.Input.decl?, Lam.Erase.Input.ofProgram]
    change ((p.decl? c).map Src.Decl.lvls).getD 0 = ((q.decl? c).map Src.Decl.lvls).getD 0
    cases hp : p.decl? c with
    | none =>
      cases hq : q.decl? c with
      | none => rfl
      | some _ => simp only [hp, hq] at hd
    | some d =>
      cases hq : q.decl? c with
      | none => simp only [hp, hq] at hd
      | some d' => simp only [hp, hq] at hd; cases hd <;> rfl
  decl_type_eq c := by
    have hd := hPQ.decl? c
    change (match p.decl? c with | some (.quot .ctor ..) => true | _ => false) =
      (match q.decl? c with | some (.quot .ctor ..) => true | _ => false)
    cases hp : p.decl? c with
    | none =>
      cases hq : q.decl? c with
      | none => rfl
      | some _ => simp only [hp, hq] at hd
    | some d =>
      cases hq : q.decl? c with
      | none => simp only [hp, hq] at hd
      | some d' => simp only [hp, hq] at hd; cases hd <;> rfl
  decl_ctor c sf lv ind cidx np nf ty := by
    have hd := hPQ.decl? c
    change p.decl? c = some (.ctor sf lv ind cidx np nf ty) ↔
      q.decl? c = some (.ctor sf lv ind cidx np nf ty)
    cases hp : p.decl? c with
    | none =>
      cases hq : q.decl? c with
      | none => rfl
      | some _ => simp only [hp, hq] at hd
    | some d =>
      cases hq : q.decl? c with
      | none => simp only [hp, hq] at hd
      | some d' => simp only [hp, hq] at hd; cases hd <;> simp
  decl_induct c sf lv np ni ty cs := by
    have hd := hPQ.decl? c
    change p.decl? c = some (.induct sf lv np ni ty cs) ↔
      q.decl? c = some (.induct sf lv np ni ty cs)
    cases hp : p.decl? c with
    | none =>
      cases hq : q.decl? c with
      | none => rfl
      | some _ => simp only [hp, hq] at hd
    | some d =>
      cases hq : q.decl? c with
      | none => simp only [hp, hq] at hd
      | some d' => simp only [hp, hq] at hd; cases hd <;> simp

private theorem eraseInputAgree_kept {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (k : Src.CId) (q : Src.Profile) (i : Nat) : I₁.kept k q i = I₂.kept k q i := by
  simp [Lam.Erase.Input.kept, Lam.Erase.Input.fields?, h.ctors]

private theorem eraseInputAgree_ctorKey {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (c : Src.CId) : I₁.ctorKey c = I₂.ctorKey c := by
  simp [Lam.Erase.Input.ctorKey, Lam.Erase.Input.alias, Lam.Erase.Input.fieldless,
    Lam.Erase.Input.fields?, h.known, h.ctors]

private theorem eraseInputAgree_ctorsOf {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (t : Src.CId) : I₁.ctorsOf t = I₂.ctorsOf t := by
  unfold Lam.Erase.Input.ctorsOf
  cases h1 : I₁.decl? t with
  | none =>
    cases h2 : I₂.decl? t with
    | none => rfl
    | some d2 =>
      cases d2 with
      | induct sf lv np ni ty cs =>
        have h1' := (h.decl_induct t sf lv np ni ty cs).2 h2
        rw [h1] at h1'; cases h1'
      | _ => rfl
  | some d1 =>
    cases d1 with
    | induct sf lv np ni ty cs =>
      rw [(h.decl_induct t sf lv np ni ty cs).1 h1]
    | _ =>
      cases h2 : I₂.decl? t with
      | none => rfl
      | some d2 =>
        cases d2 with
        | induct sf lv np ni ty cs =>
          have h1' := (h.decl_induct t sf lv np ni ty cs).2 h2
          rw [h1] at h1'; cases h1'
        | _ => rfl

private theorem eraseInputAgree_isArrayInd {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (t : Src.CId) : I₁.isArrayInd t = I₂.isArrayInd t := by
  unfold Lam.Erase.Input.isArrayInd
  rw [h.hasArray, h.known, eraseInputAgree_ctorsOf h t]

private theorem eraseInputAgree_unbox? {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (t : Src.CId) (prof : Src.Profile) : I₁.unbox? t prof = I₂.unbox? t prof := by
  unfold Lam.Erase.Input.unbox?
  simp only [bind, Option.bind, pure, h.noUnbox, eraseInputAgree_isArrayInd h t]
  split
  · rfl
  · cases h1 : I₁.decl? t with
    | none =>
      cases h2 : I₂.decl? t with
      | none => rfl
      | some d2 =>
        cases d2 with
        | induct sf lv np ni ty cs =>
          have h1' := (h.decl_induct t sf lv np ni ty cs).2 h2
          rw [h1] at h1'; cases h1'
        | _ => rfl
    | some d1 =>
      cases d1 with
      | induct sf lv np ni ty cs =>
        rw [(h.decl_induct t sf lv np ni ty cs).1 h1]
        dsimp only
        rw [eraseInputAgree_ctorsOf h t]
        cases I₂.ctorsOf t with
        | cons k rest =>
          cases rest with
          | nil =>
            dsimp only
            simp only [Lam.Erase.Input.fields?, h.ctors]
            cases I₂.ctors.get? k with
            | none => rfl
            | some crel =>
              simp only [Option.map_some]
              split
              · split
                · rfl
                · rename_i j _ _
                  cases hc1 : I₁.decl? k with
                  | none =>
                    cases hc2 : I₂.decl? k with
                    | none => rfl
                    | some dk2 =>
                      cases dk2 with
                      | ctor sf' lv' ind' cidx' np' nf' ty' =>
                        have hc1' := (h.decl_ctor k sf' lv' ind' cidx' np' nf' ty').2 hc2
                        rw [hc1] at hc1'; cases hc1'
                      | _ => rfl
                  | some dk1 =>
                    cases dk1 with
                    | ctor sf' lv' ind' cidx' np' nf' ty' =>
                      rw [(h.decl_ctor k sf' lv' ind' cidx' np' nf' ty').1 hc1]
                    | _ =>
                      cases hc2 : I₂.decl? k with
                      | none => rfl
                      | some dk2 =>
                        cases dk2 with
                        | ctor sf' lv' ind' cidx' np' nf' ty' =>
                          have hc1' := (h.decl_ctor k sf' lv' ind' cidx' np' nf' ty').2 hc2
                          rw [hc1] at hc1'; cases hc1'
                        | _ => rfl
              · rfl
          | cons _ _ => rfl
        | nil => rfl
      | _ =>
        cases h2 : I₂.decl? t with
        | none => rfl
        | some d2 =>
          cases d2 with
          | induct sf lv np ni ty cs =>
            have h1' := (h.decl_induct t sf lv np ni ty cs).2 h2
            rw [h1] at h1'; cases h1'
          | _ => rfl

private theorem eraseInputAgree_symm {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂) :
    EraseInputAgree I₂ I₁ where
  ctors := h.ctors.symm
  known := h.known.symm
  noUnbox := h.noUnbox.symm
  hasArray := h.hasArray.symm
  arrMk c k := (h.arrMk c k).symm
  lvls c := (h.lvls c).symm
  decl_type_eq c := (h.decl_type_eq c).symm
  decl_ctor c sf lv ind cidx np nf ty := (h.decl_ctor c sf lv ind cidx np nf ty).symm
  decl_induct c sf lv np ni ty cs := (h.decl_induct c sf lv np ni ty cs).symm

private theorem eraseInputAgree_alias {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (c : Src.CId) : I₁.alias c = I₂.alias c := by
  simpa [Lam.Erase.Input.ctorKey] using eraseInputAgree_ctorKey h c

private theorem unboxesAt0B_of_agree {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    {c : Src.CId} {nf : Nat} (h1 : I₁.unboxesAt0B c nf = true) : I₂.unboxesAt0B c nf = true := by
  unfold Lam.Erase.Input.unboxesAt0B at h1 ⊢
  split at h1
  · rename_i heq
    rw [(h.decl_ctor _ _ _ _ _ _ _ _).1 heq]
    dsimp only
    rw [← eraseInputAgree_unbox? h]
    exact h1
  · cases h1

private theorem eraseInputAgree_unboxesAt0B {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (c : Src.CId) (nf : Nat) : I₁.unboxesAt0B c nf = I₂.unboxesAt0B c nf :=
  Bool.eq_iff_iff.mpr
    ⟨unboxesAt0B_of_agree h, unboxesAt0B_of_agree (eraseInputAgree_symm h)⟩

private theorem arrayPinsOkB_of_agree {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (h1 : I₁.arrayPinsOkB = true) : I₂.arrayPinsOkB = true := by
  unfold Lam.Erase.Input.arrayPinsOkB at h1 ⊢
  rw [← h.known]
  split at h1
  · split at h1
    · rename_i e1 e2 e3 e4 e5
      rw [(h.decl_ctor _ _ _ _ _ _ _ _).1 e1, (h.decl_ctor _ _ _ _ _ _ _ _).1 e2,
        (h.decl_ctor _ _ _ _ _ _ _ _).1 e3, (h.decl_ctor _ _ _ _ _ _ _ _).1 e4,
        (h.decl_ctor _ _ _ _ _ _ _ _).1 e5]
      try dsimp only
      simp only [← eraseInputAgree_ctorsOf h, ← eraseInputAgree_unbox? h,
        ← eraseInputAgree_kept h, ← eraseInputAgree_alias h, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      have hres := h1.2
      split at hres
      · rename_i er
        rw [(h.arrMk _ _).1 er]
      · cases hres
    · cases h1
  · cases h1

private theorem eraseInputAgree_strArrB {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂) :
    I₁.strArrB = I₂.strArrB := by
  have hp : I₁.arrayPinsOkB = I₂.arrayPinsOkB := Bool.eq_iff_iff.mpr
    ⟨arrayPinsOkB_of_agree h, arrayPinsOkB_of_agree (eraseInputAgree_symm h)⟩
  simp only [Lam.Erase.Input.strArrB, Lam.Erase.Input.wordUnboxAtB, h.hasArray, h.known, hp,
    eraseInputAgree_unboxesAt0B h]
/-- `Lam.Erase.eraseValWith` on a constructor value, by the constructor's declaration. -/
private theorem eraseValWith_con (I : Lam.Erase.Input) (str : String → Option Lam.Val)
    (c : Src.CId) (ls : Src.Levels) (ps : List Src.Slot) (fs : List Src.Value) :
    Lam.Erase.eraseValWith I str (.con c ls ps fs) =
      match I.decl? c with
      | some (.quot .ctor ..) => Lam.Erase.eraseNthWith I str 0 fs
      | some (.ctor _ _ ind _ _ _ _) =>
        match I.unbox? ind (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) with
        | some j => Lam.Erase.eraseNthWith I str j fs
        | none =>
          if I.hasArray && I.known.arrayMk == some c then
            match fs with
            | [] => none
            | [_] =>
              if ls == [0] then
                match I.known.listNil, I.known.listCons with
                | some cNil, some cCons =>
                  (Lam.Erase.eraseNthWith I str 0 fs).bind fun l' =>
                    (Lam.Val.asList (.src cNil) (.src cCons) l').map (.con .arr)
                | _, _ => none
              else none
            | _ :: _ :: _ => none
          else (Lam.Erase.eraseKeptWith I str c
              (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) 0 fs).map (.con (I.ctorKey c))
      | _ => none := by
  cases fs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest' => rfl

mutual

private theorem eraseValWith_agree {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (str : String → Option Lam.Val) :
    ∀ v : Src.Value, Lam.Erase.eraseValWith I₁ str v = Lam.Erase.eraseValWith I₂ str v
  | .lit _ => rfl
  | .str _ => rfl
  | .irr .. => rfl
  | .clo .. => rfl
  | .pap .. => rfl
  | .con c ls ps fs => by
    rw [eraseValWith_con, eraseValWith_con, h.lvls c]
    cases h1 : I₁.decl? c with
    | none =>
      cases h2 : I₂.decl? c with
      | none => rfl
      | some d2 =>
        cases d2 with
        | ctor sf lv ind cidx np nf ty =>
          have := (h.decl_ctor c sf lv ind cidx np nf ty).2 h2
          rw [h1] at this; cases this
        | quot k lv ty =>
          cases k with
          | ctor =>
            have hq := h.decl_type_eq c
            rw [h1, h2] at hq; cases hq
          | _ => rfl
        | _ => rfl
    | some d1 =>
      cases d1 with
      | ctor sf lv ind cidx np nf ty =>
        rw [(h.decl_ctor c sf lv ind cidx np nf ty).1 h1]
        dsimp only
        rw [eraseInputAgree_unbox? h ind]
        cases I₂.unbox? ind _ with
        | some j => exact eraseNthWith_agree h str j fs
        | none =>
          have hN := eraseNthWith_agree h str 0 fs
          dsimp only
          rw [h.hasArray, h.known]
          split
          · rcases fs with _ | ⟨x, _ | ⟨y, rest⟩⟩
            · rfl
            · dsimp only
              rw [hN]
            · rfl
          · rw [eraseKeptWith_agree h str c _ 0 fs, eraseInputAgree_ctorKey h c]
      | quot k lv ty =>
        cases k with
        | ctor =>
          have hq := h.decl_type_eq c
          rw [h1] at hq
          cases h2 : I₂.decl? c with
          | none => rw [h2] at hq; cases hq
          | some d2 =>
            rw [h2] at hq
            cases d2 with
            | quot k2 _ _ =>
              cases k2 with
              | ctor => exact eraseNthWith_agree h str 0 fs
              | _ => cases hq
            | _ => cases hq
        | _ =>
          cases h2 : I₂.decl? c with
          | none => rfl
          | some d2 =>
            cases d2 with
            | ctor sf lv ind cidx np nf ty =>
              have := (h.decl_ctor c sf lv ind cidx np nf ty).2 h2
              rw [h1] at this; cases this
            | quot k2 _ _ =>
              cases k2 with
              | ctor =>
                have hq := h.decl_type_eq c
                rw [h1, h2] at hq; cases hq
              | _ => rfl
            | _ => rfl
      | _ =>
        cases h2 : I₂.decl? c with
        | none => rfl
        | some d2 =>
          cases d2 with
          | ctor sf lv ind cidx np nf ty =>
            have := (h.decl_ctor c sf lv ind cidx np nf ty).2 h2
            rw [h1] at this; cases this
          | quot k2 _ _ =>
            cases k2 with
            | ctor =>
              have hq := h.decl_type_eq c
              rw [h1, h2] at hq; cases hq
            | _ => rfl
          | _ => rfl

private theorem eraseKeptWith_agree {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (str : String → Option Lam.Val) (c : Src.CId) (q : Src.Profile) :
    ∀ (i : Nat) (fs : List Src.Value),
      Lam.Erase.eraseKeptWith I₁ str c q i fs = Lam.Erase.eraseKeptWith I₂ str c q i fs
  | _, [] => rfl
  | i, v :: vs => by
    rw [Lam.Erase.eraseKeptWith, Lam.Erase.eraseKeptWith, eraseKeptWith_agree h str c q (i + 1) vs,
      eraseInputAgree_kept h c q i, eraseValWith_agree h str v]

private theorem eraseNthWith_agree {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (str : String → Option Lam.Val) :
    ∀ (j : Nat) (fs : List Src.Value),
      Lam.Erase.eraseNthWith I₁ str j fs = Lam.Erase.eraseNthWith I₂ str j fs
  | _, [] => rfl
  | 0, v :: _ => eraseValWith_agree h str v
  | j + 1, _ :: vs => eraseNthWith_agree h str j vs

end

/-- Agreeing erasure inputs erase each string literal alike (`Lam.Erase.Input.strImage`). -/
private theorem eraseInputAgree_strImage {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (s : String) : I₁.strImage s = I₂.strImage s := by
  simp only [Lam.Erase.Input.strImage, Lam.Erase.Input.pinProg, h.known,
    eraseInputAgree_strArrB h, eraseValWith_agree h]

private theorem eraseVal_agree {I₁ I₂ : Lam.Erase.Input} (h : EraseInputAgree I₁ I₂)
    (v : Src.Value) : Lam.Erase.eraseVal I₁ v = Lam.Erase.eraseVal I₂ v := by
  have hs : I₁.strImage = I₂.strImage := funext (eraseInputAgree_strImage h)
  show Lam.Erase.eraseValWith I₁ I₁.strImage v = Lam.Erase.eraseValWith I₂ I₂.strImage v
  rw [hs]
  exact eraseValWith_agree h _ v

/-- Replacing `P.table` by a table with the same native-array flag (`hasArray`: whether the
table holds an `.array` entry, which decides how `Array.mk` values erase) and the same `Array.mk`
resolutions (which, with the pins, decide how an E9 string literal erases) leaves
`Lam.Erase.eraseVal` completely unchanged. -/
theorem eraseVal_ofTable (P : Src.Program) (t : Src.Table) (ch : Src.Relevance.Checked)
    (hArr : (Lam.Erase.Input.ofProgram { P with table := t } ch).hasArray =
      (Lam.Erase.Input.ofProgram P ch).hasArray)
    (hArrMk : ∀ c k, t.resolve.get? c = some (.array .mk k) ↔
      P.table.resolve.get? c = some (.array .mk k))
    (v : Src.Value) :
    Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram { P with table := t } ch) v =
      Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram P ch) v :=
  eraseVal_agree (eraseInputAgree_of_same_consts { P with table := t } P ch rfl rfl hArr hArrMk) v

mutual

/-- `ValModeEq` across a monotone mode lazification that keeps the native-array flag preserves
`Lam.Erase.eraseVal` identically. -/
theorem eraseVal_modeLazifies {p q : Src.Program} (hPQ : Src.Program.ModeLazifies p q)
    (ch : Src.Relevance.Checked)
    (hArr : (Lam.Erase.Input.ofProgram p ch).hasArray = (Lam.Erase.Input.ofProgram q ch).hasArray) :
    ∀ {v v' : Src.Value}, Src.ValModeEq p q v v' →
      Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram p ch) v =
        Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram q ch) v'
  | _, _, .lit _ => by rw [Lam.Erase.eraseVal_eq_lit, Lam.Erase.eraseVal_eq_lit]
  | _, _, .str s => by
    rw [Lam.Erase.eraseVal_eq_str, Lam.Erase.eraseVal_eq_str]
    exact eraseInputAgree_strImage (eraseInputAgree_of_modeLazifies hPQ ch hArr) s
  | _, _, .irr .. => by rw [Lam.Erase.eraseVal_eq_irr, Lam.Erase.eraseVal_eq_irr]
  | _, _, .clo .. => by rw [Lam.Erase.eraseVal_eq_clo, Lam.Erase.eraseVal_eq_clo]
  | _, _, .pap .. => by rw [Lam.Erase.eraseVal_eq_pap, Lam.Erase.eraseVal_eq_pap]
  | _, _, .con c ls _ hfs => by
    rw [eraseVal_agree (eraseInputAgree_of_modeLazifies hPQ ch hArr)]
    rw [Lam.Erase.Proof.eraseVal_con, Lam.Erase.Proof.eraseVal_con]
    cases (Lam.Erase.Input.ofProgram q ch).decl? c with
    | none => rfl
    | some d =>
      cases d with
      | quot k _ _ =>
        cases k with
        | ctor => exact eraseNth_modeLazifies hPQ ch hArr 0 hfs
        | _ => rfl
      | ctor _ _ ind _ _ _ _ =>
        dsimp only
        cases (Lam.Erase.Input.ofProgram q ch).unbox? ind _ with
        | some j => exact eraseNth_modeLazifies hPQ ch hArr j hfs
        | none =>
          have hN := eraseNth_modeLazifies hPQ ch hArr 0 hfs
          dsimp only
          split
          · cases hfs with
            | nil => rfl
            | cons _ hrest =>
              cases hrest with
              | nil =>
                dsimp only
                rw [hN]
              | cons _ _ => rfl
          · rw [eraseKept_modeLazifies hPQ ch hArr c _ 0 hfs]
      | _ => rfl

private theorem eraseKept_modeLazifies {p q : Src.Program} (hPQ : Src.Program.ModeLazifies p q)
    (ch : Src.Relevance.Checked)
    (hArr : (Lam.Erase.Input.ofProgram p ch).hasArray = (Lam.Erase.Input.ofProgram q ch).hasArray)
    (c : Src.CId) (prof : Src.Profile) :
    ∀ (i : Nat) {fs fs' : List Src.Value}, Src.ValsModeEq p q fs fs' →
      Lam.Erase.eraseKept (Lam.Erase.Input.ofProgram q ch) c prof i fs =
        Lam.Erase.eraseKept (Lam.Erase.Input.ofProgram q ch) c prof i fs'
  | _, _, _, .nil => rfl
  | i, _, _, .cons hv hrest => by
    rw [Lam.Erase.eraseKept_eq_cons, Lam.Erase.eraseKept_eq_cons,
      eraseKept_modeLazifies hPQ ch hArr c prof (i + 1) hrest]
    have hval : Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram q ch) _ =
        Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram q ch) _ :=
      (eraseVal_agree (eraseInputAgree_of_modeLazifies hPQ ch hArr) _).symm.trans
        (eraseVal_modeLazifies hPQ ch hArr hv)
    rw [hval]

private theorem eraseNth_modeLazifies {p q : Src.Program} (hPQ : Src.Program.ModeLazifies p q)
    (ch : Src.Relevance.Checked)
    (hArr : (Lam.Erase.Input.ofProgram p ch).hasArray = (Lam.Erase.Input.ofProgram q ch).hasArray) :
    ∀ (j : Nat) {fs fs' : List Src.Value}, Src.ValsModeEq p q fs fs' →
      Lam.Erase.eraseNth (Lam.Erase.Input.ofProgram q ch) j fs =
        Lam.Erase.eraseNth (Lam.Erase.Input.ofProgram q ch) j fs'
  | _, _, _, .nil => rfl
  | 0, _, _, .cons hv _ => by
    rw [Lam.Erase.eraseNth_eq_zero, Lam.Erase.eraseNth_eq_zero]
    exact (eraseVal_agree (eraseInputAgree_of_modeLazifies hPQ ch hArr) _).symm.trans
      (eraseVal_modeLazifies hPQ ch hArr hv)
  | j + 1, _, _, .cons _ hrest => by
    rw [Lam.Erase.eraseNth_eq_succ, Lam.Erase.eraseNth_eq_succ]
    exact eraseNth_modeLazifies hPQ ch hArr j hrest

end

/-- Observing a natively lowered array reads the `List` spine off the observation of the
erased list. -/
private theorem obsV_arr_spine (nilC consC : Src.CId) (e : Option Lam.Val) :
    (e.bind fun l => (Lam.Val.asList (.src nilC) (.src consC) l).map (Lam.Val.con Key.CtorKey.arr)).bind
        Lam.Erase.Proof.obsV =
      (e.bind Lam.Erase.Proof.obsV).bind
        fun ol => (Lam.Erase.Proof.obsAsList nilC consC ol).map Obs.arr := by
  cases e with
  | none => rfl
  | some l =>
    simp only [Option.bind_some]
    have hs := Lam.Erase.Proof.asList_bind_obsList nilC consC l
    cases ha : Lam.Val.asList (.src nilC) (.src consC) l with
    | none =>
      rw [ha, Option.bind_none] at hs
      cases ho : Lam.Erase.Proof.obsV l with
      | none => rfl
      | some ol => rw [ho, Option.bind_some] at hs; simp [← hs]
    | some xs =>
      rw [ha, Option.bind_some] at hs
      rw [Option.map_some, Option.bind_some]
      simp only [Lam.Erase.Proof.obsV]
      rw [hs]
      cases Lam.Erase.Proof.obsV l <;> rfl

mutual

/-- **Erasure observation pullback under `ValIrrSim`**: any defined first-order erasure
observation `some o` on the post-install value `v'` pulls back verbatim to the pre-install
value `v`. -/
theorem srcInputObs_pullback_valIrrSim {p q : Src.Program} (hPQ : Src.Program.RelRefines p q)
    (ch : Src.Relevance.Checked)
    (hArr : (Lam.Erase.Input.ofProgram p ch).hasArray = (Lam.Erase.Input.ofProgram q ch).hasArray) :
    ∀ {v v' : Src.Value} {o : Obs},
      Src.ValIrrSim p q v v' →
      srcInputObs q ch v' = some o →
      srcInputObs p ch v = some o
  | _, _, _, .irr_right .., h => by simp [srcInputObs, Lam.Erase.eraseVal_eq_irr, Lam.Erase.Proof.obsV] at h
  | _, _, _, .lit n, h => h
  | _, _, _, .str s, h => by
    unfold srcInputObs at h ⊢
    rw [eraseVal_agree (eraseInputAgree_of_relRefines hPQ ch hArr)]
    exact h
  | _, _, _, .clo .., h => by simp [srcInputObs, Lam.Erase.eraseVal_eq_clo] at h
  | _, _, _, .pap .., h => by simp [srcInputObs, Lam.Erase.eraseVal_eq_pap] at h
  | .con c ls _ fs, .con _ _ _ fs', _, .con _ _ _ hfs, h => by
    unfold srcInputObs at h ⊢
    rw [eraseVal_agree (eraseInputAgree_of_relRefines hPQ ch hArr)]
    rw [Lam.Erase.Proof.eraseVal_con] at h ⊢
    cases hdecl : (Lam.Erase.Input.ofProgram q ch).decl? c with
    | none => rw [hdecl] at h; simp at h
    | some d =>
      rw [hdecl] at h
      cases d with
      | quot k _ _ =>
        cases k with
        | ctor => exact eraseNth_obs_pullback_valIrrSim hPQ ch hArr 0 hfs h
        | _ => simp at h
      | ctor _ _ ind _ _ _ _ =>
        dsimp only at h ⊢
        cases hub : (Lam.Erase.Input.ofProgram q ch).unbox? ind
            ((Src.profileOf ls).normalize ((Lam.Erase.Input.ofProgram q ch).lvls c)) with
        | some j =>
          rw [hub] at h
          exact eraseNth_obs_pullback_valIrrSim hPQ ch hArr j hfs h
        | none =>
          rw [hub] at h
          by_cases hc : ((Lam.Erase.Input.ofProgram q ch).hasArray &&
              (Lam.Erase.Input.ofProgram q ch).known.arrayMk == some c) = true
          · simp only [hc, ↓reduceIte] at h ⊢
            rcases hfs with _ | @⟨x, x', _, _, hx, hrest⟩
            · simp at h
            · rcases hrest with _ | ⟨_, _⟩
              · dsimp only at h ⊢
                split at h
                · next hls =>
                  simp only [hls, ↓reduceIte]
                  split at h
                  · next =>
                    rw [obsV_arr_spine] at h ⊢
                    cases hq : (Lam.Erase.eraseNth (Lam.Erase.Input.ofProgram q ch) 0 [x']).bind
                        Lam.Erase.Proof.obsV with
                    | none => rw [hq] at h; simp at h
                    | some ol =>
                      rw [hq] at h
                      rw [eraseNth_obs_pullback_valIrrSim hPQ ch hArr 0 (.cons hx .nil) hq]
                      exact h
                  · simp at h
                · simp at h
              · simp at h
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hek : Lam.Erase.eraseKept (Lam.Erase.Input.ofProgram q ch) c
              ((Src.profileOf ls).normalize ((Lam.Erase.Input.ofProgram q ch).lvls c)) 0 fs' with
          | none => rw [hek] at h; simp at h
          | some ws' =>
            rw [hek] at h
            simp only [Option.map_some, Option.bind_some, Lam.Erase.Input.ctorKey,
              Lam.Erase.Proof.obsV, Option.map_eq_some_iff] at h
            obtain ⟨os, hos, rfl⟩ := h
            obtain ⟨ws, hws, hobsWs⟩ := eraseKept_obs_pullback_valIrrSim hPQ ch hArr c _ 0 hfs hek hos
            rw [hws]
            simp [Lam.Erase.Input.ctorKey, Lam.Erase.Proof.obsV, hobsWs]
      | _ => simp at h

private theorem eraseKept_obs_pullback_valIrrSim {p q : Src.Program}
    (hPQ : Src.Program.RelRefines p q) (ch : Src.Relevance.Checked)
    (hArr : (Lam.Erase.Input.ofProgram p ch).hasArray = (Lam.Erase.Input.ofProgram q ch).hasArray)
    (c : Src.CId) (prof : Src.Profile) :
    ∀ (i : Nat) {fs fs' : List Src.Value} {ws' : List Lam.Val} {os : List Obs},
      Src.ValsIrrSim p q fs fs' →
      Lam.Erase.eraseKept (Lam.Erase.Input.ofProgram q ch) c prof i fs' = some ws' →
      Lam.Erase.Proof.obsList ws' = some os →
      ∃ ws, Lam.Erase.eraseKept (Lam.Erase.Input.ofProgram q ch) c prof i fs = some ws ∧
        Lam.Erase.Proof.obsList ws = some os
  | _, _, _, ws', os, .nil, h, hos => by
    rw [Lam.Erase.eraseKept_eq_nil] at h ⊢
    exact ⟨ws', h, hos⟩
  | i, v :: vs, v' :: vs', ws', os, .cons hv hrest, h, hos => by
    rw [Lam.Erase.eraseKept_eq_cons] at h ⊢
    simp only [bind, Option.bind, pure] at h ⊢
    cases htail : Lam.Erase.eraseKept (Lam.Erase.Input.ofProgram q ch) c prof (i + 1) vs' with
    | none => rw [htail] at h; cases h
    | some rest' =>
      rw [htail] at h
      by_cases hk : (Lam.Erase.Input.ofProgram q ch).kept c prof i = true
      · simp only [hk, ↓reduceIte] at h ⊢
        cases hfv' : Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram q ch) v' with
        | none => rw [hfv'] at h; cases h
        | some w' =>
          rw [hfv'] at h
          simp only [Option.some.injEq] at h
          subst h
          rw [Lam.Erase.Proof.obsList] at hos
          cases ho0 : Lam.Erase.Proof.obsV w' with
          | none => rw [ho0] at hos; cases hos
          | some o0 =>
            cases hos' : Lam.Erase.Proof.obsList rest' with
            | none => rw [ho0, hos'] at hos; cases hos
            | some os' =>
              rw [ho0, hos', Option.some.injEq] at hos
              subst hos
              have hvObs' : srcInputObs q ch v' = some o0 := by
                simp [srcInputObs, hfv', ho0]
              have hvObs : srcInputObs p ch v = some o0 :=
                srcInputObs_pullback_valIrrSim hPQ ch hArr hv hvObs'
              unfold srcInputObs at hvObs
              rw [eraseVal_agree (eraseInputAgree_of_relRefines hPQ ch hArr)] at hvObs
              cases hfv : Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram q ch) v with
              | none => rw [hfv] at hvObs; cases hvObs
              | some w =>
                rw [hfv, Option.bind_some] at hvObs
                obtain ⟨rest, hrestEq, hrestObs⟩ :=
                  eraseKept_obs_pullback_valIrrSim hPQ ch hArr c prof (i + 1) hrest htail hos'
                rw [hrestEq]
                exact ⟨w :: rest, rfl, by rw [Lam.Erase.Proof.obsList, hvObs, hrestObs]⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
        subst h
        obtain ⟨rest, hrestEq, hrestObs⟩ :=
          eraseKept_obs_pullback_valIrrSim hPQ ch hArr c prof (i + 1) hrest htail hos
        rw [hrestEq]
        exact ⟨rest, rfl, hrestObs⟩

private theorem eraseNth_obs_pullback_valIrrSim {p q : Src.Program}
    (hPQ : Src.Program.RelRefines p q) (ch : Src.Relevance.Checked)
    (hArr : (Lam.Erase.Input.ofProgram p ch).hasArray = (Lam.Erase.Input.ofProgram q ch).hasArray) :
    ∀ (j : Nat) {fs fs' : List Src.Value} {o : Obs},
      Src.ValsIrrSim p q fs fs' →
      (Lam.Erase.eraseNth (Lam.Erase.Input.ofProgram q ch) j fs').bind Lam.Erase.Proof.obsV = some o →
      (Lam.Erase.eraseNth (Lam.Erase.Input.ofProgram q ch) j fs).bind Lam.Erase.Proof.obsV = some o
  | _, _, _, _, .nil, h => by simp [Lam.Erase.eraseNth_eq_nil] at h
  | 0, _, _, _, .cons hv _, h => by
    rw [Lam.Erase.eraseNth_eq_zero] at h ⊢
    have hp := srcInputObs_pullback_valIrrSim hPQ ch hArr hv h
    unfold srcInputObs at hp
    rwa [eraseVal_agree (eraseInputAgree_of_relRefines hPQ ch hArr)] at hp
  | j + 1, _, _, _, .cons _ hrest, h => by
    rw [Lam.Erase.eraseNth_eq_succ] at h ⊢
    exact eraseNth_obs_pullback_valIrrSim hPQ ch hArr j hrest h

end

/-! ## Section 4: `TableRefines` Interface & `Recheck.front` Refinement (`P → f.src`) -/

/-- **Table refinement (`TableRefines P P_tbl`)**: semantic agreement between pre-front input `P`
and the table-equipped program `P_tbl` (in particular `{ P with table }` produced by
`Src.Table.ofCert`). Every terminating `Src.run P` is matched by a terminating `Src.run P_tbl`
preserving every `readback` (including `readbackAll`) and every erasure observation
(`srcInputObs`). -/
structure TableRefines (P P_tbl : Src.Program) : Prop where
  forward : ∀ (root : Src.CId) (args : List Src.Value) (k : Nat) (v : Src.Value),
    Src.run P k root args = .ok v →
    ∃ k' v', Src.run P_tbl k' root args = .ok v' ∧
      (∀ keep, Src.readback P keep v = Src.readback P_tbl keep v') ∧
      (∀ ch, srcInputObs P ch v = srcInputObs P_tbl ch v')

/-- Reflexivity of `TableRefines` when `P_tbl = P`. -/
theorem tableRefines_refl (P : Src.Program) : TableRefines P P where
  forward _ _ k v h := ⟨k, v, h, fun _ => rfl, fun _ => rfl⟩

mutual

/-- Replacing `P.table` leaves `Src.readback` completely unchanged. -/
theorem readback_ofTable (P : Src.Program) (table : Src.Table)
    (keep : Src.CId → Src.Levels → Nat → Bool) :
    ∀ v : Src.Value, Src.readback P keep v = Src.readback { P with table } keep v
  | .lit _ => rfl
  | .str _ => rfl
  | .clo .. => rfl
  | .pap .. => rfl
  | .irr .. => rfl
  | .con c ls _ fs => by
    simp only [Src.readback, readbackFields_ofTable P table keep c ls 0 fs]
    rfl

private theorem readbackFields_ofTable (P : Src.Program) (table : Src.Table)
    (keep : Src.CId → Src.Levels → Nat → Bool) (c : Src.CId) (ls : Src.Levels) :
    ∀ (i : Nat) (fs : List Src.Value),
      Src.readbackFields P keep c ls i fs = Src.readbackFields { P with table } keep c ls i fs
  | _, [] => rfl
  | i, v :: vs => by
    simp only [Src.readbackFields, readback_ofTable P table keep v,
      readbackFields_ofTable P table keep c ls (i + 1) vs]

end

/-- **Grounded bridge hook for `Table.ofCert`**: whenever `{ P with table }` simulates every
terminating `Src.run P` with the exact same `Src.Value`, and `table` has the same native-array
flag as `P.table` (`hasArray`, which decides how `Array.mk` values erase) and the same `Array.mk`
resolutions (which, with the pins, decide how an E9 string literal erases),
`TableRefines P { P with table }` holds automatically (`readback` ignores `table`, and
`srcInputObs` reads it only through those two). -/
theorem tableRefines_of_run_eq {P : Src.Program} {table : Src.Table}
    (hrun : ∀ (root : Src.CId) (args : List Src.Value) (k : Nat) (v : Src.Value),
      Src.run P k root args = .ok v →
      ∃ k', Src.run { P with table } k' root args = .ok v)
    (hArr : ∀ ch, (Lam.Erase.Input.ofProgram { P with table } ch).hasArray =
      (Lam.Erase.Input.ofProgram P ch).hasArray)
    (hArrMk : ∀ c k, table.resolve.get? c = some (.array .mk k) ↔
      P.table.resolve.get? c = some (.array .mk k)) :
    TableRefines P { P with table } where
  forward root args k v h := by
    obtain ⟨k', hk'⟩ := hrun root args k v h
    refine ⟨k', v, hk', fun keep => readback_ofTable P table keep v, fun ch => ?_⟩
    simp only [srcInputObs, eraseVal_ofTable P table ch (hArr ch) hArrMk]

/-- Non-stuckness of the post-install program on `(root, args)`. -/
def InstalledNotStuck (cfg : Config) (P : Src.Program) (c : Cert)
    (root : Src.CId) (args : List Src.Value) : Prop :=
  ∀ table installed,
    Src.Table.ofCert cfg.table P c.table = .ok table →
    Src.Relevance.install { P with table } c.relevance = .ok installed →
    ∀ k', Src.run installed k' root args ≠ .stuck

/-- Table refinement hypothesis scoped to the table validated by `Recheck.front`. -/
def FrontTableRefines (cfg : Config) (P : Src.Program) (c : Cert) : Prop :=
  ∀ table, Src.Table.ofCert cfg.table P c.table = .ok table →
    TableRefines P { P with table }

/-- Observation pullback relation on `Option Obs`: any defined first-order observation `some o`
on the compiled side implies the exact same `some o` on the source side. -/
def ObsPullback (oSrc oTgt : Option Obs) : Prop :=
  ∀ o, oTgt = some o → oSrc = some o

theorem ObsPullback.refl (o : Option Obs) : ObsPullback o o := fun _ h => h

theorem ObsPullback.trans {a b c : Option Obs} (h₁ : ObsPullback a b) (h₂ : ObsPullback b c) :
    ObsPullback a c := fun o ho => h₁ o (h₂ o ho)

/-- Value relation across `Recheck.front` (`P → src`): every defined `readback` (including
`readbackAll`) and every defined erasure observation (`srcInputObs`) on `v'` pulls back
verbatim to `v`. -/
structure FrontValRel (P src : Src.Program) (ch : Src.Relevance.Checked)
    (v v' : Src.Value) : Prop where
  readback : ∀ keep o, Src.readback src keep v' = some o → Src.readback P keep v = some o
  obs : ObsPullback (srcInputObs P ch v) (srcInputObs src ch v')

theorem FrontValRel.readbackAll {P src : Src.Program} {ch : Src.Relevance.Checked}
    {v v' : Src.Value} (h : FrontValRel P src ch v v') {o : Obs}
    (hrb : Src.readbackAll src v' = some o) : Src.readbackAll P v = some o :=
  h.readback (fun _ _ _ => true) o hrb

/-- **Unconditional front-end forward dichotomy (`front_forward_or_installed_stuck`)**:
under `AllRelTerms P` and `FrontTableRefines cfg P c`, any terminating `Src.run P k root args = .ok v`
either produces a terminating `Src.run src k' root args = .ok v'` satisfying `FrontValRel P src ch v v'`,
or the post-install intermediate program gets stuck on `(root, args)`. -/
theorem front_forward_or_installed_stuck {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (hfr : front cfg P c = .ok (src, ch))
    (hall : AllRelTerms P) (hTbl : FrontTableRefines cfg P c)
    {k : Nat} {root : Src.CId} {args : List Src.Value} {v : Src.Value}
    (hrun : Src.run P k root args = .ok v) :
    (∃ k' v', Src.run src k' root args = .ok v' ∧ FrontValRel P src ch v v') ∨
    (∃ table installed k',
      Src.Table.ofCert cfg.table P c.table = .ok table ∧
      Src.Relevance.install { P with table } c.relevance = .ok installed ∧
      Src.run installed k' root args = .stuck) := by
  obtain ⟨table, installed, hcert, hinst, -, -, rfl⟩ := front_decomp hfr
  have hallTbl : Src.Program.AllRel { P with table } := ofCert_allRel hall hcert
  have hrelPQ : Src.Program.RelRefines { P with table } installed :=
    Src.Relevance.Proof.install_relRefines hallTbl hinst
  have hlazPQ : Src.Program.ModeLazifies installed (Src.Lazify.run installed ch.keys) :=
    Src.Lazify.run_modeLazifies installed ch.keys
  obtain ⟨kT, vT, hrunT, hrbT, hobsT⟩ := (hTbl table hcert).forward root args k v hrun
  rcases Src.Relevance.Proof.install_preserves_run_or_stuck hallTbl hinst hrunT with
    ⟨kI, vI, hrunI, hsimI⟩ | ⟨kI, hstI⟩
  · obtain ⟨kS, vS, hrunS, hsimS⟩ := Src.Lazify.run_lazify_forward installed ch.keys hrunI
    refine .inl ⟨kS, vS, hrunS, ?_, ?_⟩
    · intro keep o hrbS
      have hrbI : Src.readback installed keep vI = some o :=
        (hsimS.readback_eq hlazPQ keep).trans hrbS
      have hrbTbl : Src.readback { P with table } keep vT = some o :=
        hsimI.readback_pullback hrelPQ keep hrbI
      exact (hrbT keep).trans hrbTbl
    · intro o hobsS
      have hobsI : srcInputObs installed ch vI = some o := by
        unfold srcInputObs at hobsS ⊢
        rw [eraseVal_modeLazifies hlazPQ ch (hasArray_lazifyRun installed ch.keys ch) hsimS]
        exact hobsS
      have hobsTbl : srcInputObs { P with table } ch vT = some o :=
        srcInputObs_pullback_valIrrSim hrelPQ ch (hasArray_install hinst ch) hsimI hobsI
      exact (hobsT ch).trans hobsTbl
  · exact .inr ⟨table, installed, kI, hcert, hinst, hstI⟩

/-- **Front-end forward semantic preservation (`front_forward_of_tableRefines`, S6)**:
composes `TableRefines` + `Relevance.install` (`install_preserves_run`) + `Lazify.run`
(`run_lazify_forward`) to lift any terminating `Src.run P` directly to `Src.run src` with
matching `readback`, `readbackAll`, and `srcInputObs` observations. -/
theorem front_forward_of_tableRefines {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (hfr : front cfg P c = .ok (src, ch))
    (hall : AllRelTerms P) (hTbl : FrontTableRefines cfg P c)
    {k : Nat} {root : Src.CId} {args : List Src.Value} {v : Src.Value}
    (hns : InstalledNotStuck cfg P c root args)
    (hrun : Src.run P k root args = .ok v) :
    ∃ k' v', Src.run src k' root args = .ok v' ∧ FrontValRel P src ch v v' := by
  rcases front_forward_or_installed_stuck hfr hall hTbl hrun with
    ⟨k', v', hrun', hrel⟩ | ⟨table, installed, kI, hcert, hinst, hstI⟩
  · exact ⟨k', v', hrun', hrel⟩
  · exact absurd hstI (hns table installed hcert hinst kI)

/-- **Front-end backward agreement on terminating runs (`front_backward_of_terminates`, S6)**:
if `P` terminates with `v` and `src` terminates with `v'` on `(root, args)`, then every defined
`readback` (including `readbackAll`) and every defined erasure observation (`srcInputObs`) on
`v'` holds identically on `v`. -/
theorem front_backward_of_terminates {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (hfr : front cfg P c = .ok (src, ch))
    (hall : AllRelTerms P) (hTbl : FrontTableRefines cfg P c)
    {k k' : Nat} {root : Src.CId} {args : List Src.Value} {v v' : Src.Value}
    (hns : InstalledNotStuck cfg P c root args)
    (hrun : Src.run P k root args = .ok v) (hrun' : Src.run src k' root args = .ok v') :
    FrontValRel P src ch v v' := by
  obtain ⟨k'', v'', hrun'', hrel⟩ := front_forward_of_tableRefines hfr hall hTbl hns hrun
  have hvEq : v'' = v' := src_run_unique hrun' hrun''
  rwa [hvEq] at hrel

/-- **Behaviour-level front-end refinement (`front_refines_src`, S6)**:
on every input where either `P` terminates (with `InstalledNotStuck`) or `P` gets stuck, the
checked source `src` produced by `Recheck.front` refines `P` under `FrontValRel P src ch`. -/
theorem front_refines_src {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (hfr : front cfg P c = .ok (src, ch))
    (hall : AllRelTerms P) (hTbl : FrontTableRefines cfg P c)
    {root : Src.CId} {args : List Src.Value}
    (htos : ((∃ k v, Src.run P k root args = .ok v) ∧ InstalledNotStuck cfg P c root args) ∨
            (∃ k, Src.run P k root args = .stuck)) :
    Behaviour.Refines (FrontValRel P src ch)
      (behaviour fun k => Src.run P k root args)
      (behaviour fun k => Src.run src k root args) := by
  rcases htos with ⟨⟨k₀, v₀, hok⟩, hns⟩ | ⟨k₀, hst⟩
  · obtain ⟨k', v', hok', hrel⟩ := front_forward_of_tableRefines hfr hall hTbl hns hok
    rw [(Sem.behaviour_eq_terminates_iff (Src.run_mono P root args)).2 ⟨k₀, hok⟩,
        (Sem.behaviour_eq_terminates_iff (Src.run_mono src root args)).2 ⟨k', hok'⟩]
    exact .terminates hrel
  · rw [(Sem.behaviour_eq_stuck_iff (Src.run_mono P root args)).2 ⟨k₀, hst⟩]
    exact .stuck

/-- **Observable behaviour-level front-end refinement (`front_refines_src_obs`, S6)**:
behaviour refinement from `P` to `src` under `ObsPullback` on erasure observations. -/
theorem front_refines_src_obs {cfg : Config} {P src : Src.Program} {c : Cert}
    {ch : Src.Relevance.Checked} (hfr : front cfg P c = .ok (src, ch))
    (hall : AllRelTerms P) (hTbl : FrontTableRefines cfg P c)
    {root : Src.CId} {args : List Src.Value}
    (htos : ((∃ k v, Src.run P k root args = .ok v) ∧ InstalledNotStuck cfg P c root args) ∨
            (∃ k, Src.run P k root args = .stuck)) :
    Behaviour.Refines ObsPullback
      (behaviour fun k => (Src.run P k root args).map (srcInputObs P ch))
      (behaviour fun k => (Src.run src k root args).map (srcInputObs src ch)) := by
  have hmonoP : ClockMono (fun k => (Src.run P k root args).map (srcInputObs P ch)) :=
    ClockMono.bind (Src.run_mono P root args) fun _ => ClockMono.const _
  have hmonoS : ClockMono (fun k => (Src.run src k root args).map (srcInputObs src ch)) :=
    ClockMono.bind (Src.run_mono src root args) fun _ => ClockMono.const _
  rcases htos with ⟨⟨k₀, v₀, hok⟩, hns⟩ | ⟨k₀, hst⟩
  · obtain ⟨k', v', hok', hrel⟩ := front_forward_of_tableRefines hfr hall hTbl hns hok
    rw [(Sem.behaviour_eq_terminates_iff hmonoP (value := srcInputObs P ch v₀)).2
          ⟨k₀, by simp [Result.map, Result.bind, hok]⟩,
        (Sem.behaviour_eq_terminates_iff hmonoS (value := srcInputObs src ch v')).2
          ⟨k', by simp [Result.map, Result.bind, hok']⟩]
    exact .terminates hrel.obs
  · rw [(Sem.behaviour_eq_stuck_iff hmonoP).2 ⟨k₀, by simp [Result.map, Result.bind, hst]⟩]
    exact .stuck

/-! ## Section 5: End-to-End `Recheck.runFir` Refinement Back to Pre-Front Input `P` -/

private theorem fir_lang_ne_resource (F : Fir.Program) (i : Nat × List Nat) (k : Nat)
    (fl : Sem.Resource) : Sem.Lang.run F i k ≠ .resource fl := by
  rw [Fir.lang_run]
  unfold Fir.firRun
  cases hexp : F.exports[i.1]? with
  | none => simp
  | some g =>
    dsimp only
    cases hfun : F.fun? g with
    | none => simp
    | some fd =>
      dsimp only
      unfold Sem.entryRun
      by_cases heq : i.2.length = fd.params.length
      · simp only [heq, ↓reduceIte]
        exact fir_run_ne_resource F k g (Fir.litArgs i.2) fl
      · simp only [heq, ↓reduceIte]
        by_cases hlt : i.2.length < fd.params.length
        · simp only [hlt, ↓reduceIte]
          by_cases hnil : i.2 = []
          · simp [hnil]
          · simp only [hnil, ↓reduceIte]
            cases k <;> simp [Sem.later]
        · simp only [hlt, ↓reduceIte]
          cases hcall : Fir.run F k g (Fir.litArgs (i.2.take fd.params.length)) with
          | ok _ | timeout | trap | stuck => simp [Result.bind]
          | resource fl' =>
            exact False.elim (fir_run_ne_resource F k g _ fl' hcall)

/-- **End-to-end structured forward simulation from pre-front input `P` to `f.fir`
(`runFir_forward_from_input`)**: composes `front_forward_of_tableRefines` with
`Recheck.front_fir_structured_forward_vr`, retaining `Fir.Proof.VR f.anf vAnf w`,
`f.fir.ctors = f.anf.ctors`, and observation pullback to `P`. -/
theorem runFir_forward_from_input {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    (hall : AllRelTerms P) (hTbl : FrontTableRefines cfg P c)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hP : P.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    (hns : InstalledNotStuck cfg P c root srcArgs)
    {kP : Nat} {vP : Src.Value} (hRunP : Src.run P kP root srcArgs = .ok vP) :
    ∃ kFir vAnf w, Fir.run f.fir kFir g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      f.fir.ctors = f.anf.ctors ∧
      ObsPullback (srcInputObs P f.checked vP) (Fir.obsV w) := by
  have hfr := (runFir_spec h).1
  have hsrc : f.src.roots[idx]? = some (addr, root) := by rwa [front_roots_eq hfr]
  obtain ⟨kSrc, vSrc, hRunSrc, hFrontRel⟩ :=
    front_forward_of_tableRefines hfr hall hTbl hns hRunP
  obtain ⟨kFir, vAnf, w, hFirOk, hvr, hObsEq, hCtors⟩ :=
    front_fir_structured_forward_vr h hsrc hexp hargs hexact hRunSrc
  refine ⟨kFir, vAnf, w, hFirOk, hvr, hCtors, fun o ho => ?_⟩
  exact hFrontRel.obs o (hObsEq.trans ho)

/-- **End-to-end `Nat`-input forward simulation from pre-front input `P` to `f.fir`
(`runFir_forward_from_input_nat`)**: composes `front_forward_of_tableRefines` with
`Recheck.front_fir`. -/
theorem runFir_forward_from_input_nat {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    (hall : AllRelTerms P) (hTbl : FrontTableRefines cfg P c)
    {idx : Nat} {ns : List Nat} {addr : Ixon.Address} {root : Src.CId}
    (hcov : f.Covered c (idx, ns))
    (hP : P.roots[idx]? = some (addr, root))
    (hns : InstalledNotStuck cfg P c root (ns.map .lit))
    {kP : Nat} {vP : Src.Value} (hRunP : Src.run P kP root (ns.map .lit) = .ok vP) :
    ∃ kFir w, Sem.Lang.run f.fir (idx, ns) kFir = .ok w ∧
      ObsPullback (srcInputObs P f.checked vP) (Fir.obsV w) := by
  have hfr := (runFir_spec h).1
  have hsrc : f.src.roots[idx]? = some (addr, root) := by rwa [front_roots_eq hfr]
  obtain ⟨kSrc, vSrc, hRunSrc, hFrontRel⟩ :=
    front_forward_of_tableRefines hfr hall hTbl hns hRunP
  have href := front_fir h (idx, ns) hcov
  have hSrcLang : Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns) kSrc =
      .ok (Lam.Erase.Input.ofProgram f.src f.checked, vSrc) := by
    show (match f.src.roots[idx]? with
      | some (_, c) => (Src.run f.src kSrc c (ns.map .lit)).map fun v =>
          (Lam.Erase.Input.ofProgram f.src f.checked, v)
      | none => .stuck) = _
    rw [hsrc]
    dsimp only
    rw [hRunSrc]
    rfl
  have hbehSrc : Sem.Lang.behaviour (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns) =
      .terminates (Lam.Erase.Input.ofProgram f.src f.checked, vSrc) :=
    (Sem.behaviour_eq_terminates_iff
      (Sem.Lang.mono (⟨f.src, f.checked⟩ : CheckedProgram) (idx, ns))).2 ⟨kSrc, hSrcLang⟩
  rw [hbehSrc] at href
  generalize hbf : Sem.Lang.behaviour f.fir (idx, ns) = bf at href
  cases href with
  | terminates hObsEq =>
    obtain ⟨kFir, hFirOk⟩ :=
      (Sem.behaviour_eq_terminates_iff (Sem.Lang.mono f.fir (idx, ns))).1 hbf
    exact ⟨kFir, _, hFirOk, fun o ho => hFrontRel.obs o (hObsEq.trans ho)⟩
  | resource fl =>
    obtain ⟨kFir, hFirRes⟩ :=
      (Sem.behaviour_eq_resource_iff (Sem.Lang.mono f.fir (idx, ns))).1 hbf
    exact False.elim (fir_lang_ne_resource f.fir (idx, ns) kFir fl hFirRes)

/-- **End-to-end structured backward verification from `f.fir` back to pre-front input `P`
(`runFir_backward_to_input`)**: combining `Recheck.runFir`, terminating `Src.run P`,
`InstalledNotStuck`, and a terminating `Fir.run f.fir` returning `w` proves that any defined
first-order observation `Fir.obsV w = some o` agrees with `srcInputObs P f.checked vP = some o`. -/
theorem runFir_backward_to_input {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    (hall : AllRelTerms P) (hTbl : FrontTableRefines cfg P c)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hP : P.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (hns : InstalledNotStuck cfg P c root srcArgs)
    {kP : Nat} {vP : Src.Value} (hRunP : Src.run P kP root srcArgs = .ok vP)
    {kFir : Nat} {w : Fir.Val} (hFir : Fir.run f.fir kFir g firArgs = .ok w) :
    ObsPullback (srcInputObs P f.checked vP) (Fir.obsV w) := by
  have hfr := (runFir_spec h).1
  have hsrc : f.src.roots[idx]? = some (addr, root) := by rwa [front_roots_eq hfr]
  obtain ⟨kSrc, vSrc, hRunSrc, hFrontRel⟩ :=
    front_forward_of_tableRefines hfr hall hTbl hns hRunP
  have hObsEq : f.srcObs vSrc = Fir.obsV w :=
    verify_of_fir_run_obs h hsrc hexp hargs hcov hRunSrc hFir
  exact fun o ho => hFrontRel.obs o (hObsEq.trans ho)

/-- **End-to-end `Nat`-input backward verification from `f.fir` back to pre-front input `P`
(`runFir_backward_to_input_nat`)** via `Recheck.front_fir`. -/
theorem runFir_backward_to_input_nat {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    (hall : AllRelTerms P) (hTbl : FrontTableRefines cfg P c)
    {idx : Nat} {ns : List Nat} {addr : Ixon.Address} {root : Src.CId}
    (hcov : f.Covered c (idx, ns))
    (hP : P.roots[idx]? = some (addr, root))
    (hns : InstalledNotStuck cfg P c root (ns.map .lit))
    {kP : Nat} {vP : Src.Value} (hRunP : Src.run P kP root (ns.map .lit) = .ok vP)
    {kFir : Nat} {w : Fir.Val} (hFir : Sem.Lang.run f.fir (idx, ns) kFir = .ok w) :
    ObsPullback (srcInputObs P f.checked vP) (Fir.obsV w) := by
  obtain ⟨kFir', w', hFir', hPull⟩ :=
    runFir_forward_from_input_nat h hall hTbl hcov hP hns hRunP
  have hwEq : w' = w := by
    have heq := (Sem.Lang.mono f.fir (idx, ns)).eq_of_ne_timeout (k := kFir') (k' := kFir)
      (by rw [hFir']; simp) (by rw [hFir]; simp)
    rw [hFir', hFir] at heq
    exact Result.ok.inj heq
  rwa [hwEq] at hPull

/-- **End-to-end behaviour refinement (`runFir_refines_input`, S6)**:
relates `f.fir` directly back to the pre-front input program `P` on any covered `Nat` input
where either `P` terminates (with `InstalledNotStuck`) or `P` gets stuck. -/
theorem runFir_refines_input {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    (hall : AllRelTerms P) (hTbl : FrontTableRefines cfg P c)
    {idx : Nat} {ns : List Nat} {addr : Ixon.Address} {root : Src.CId}
    (hcov : f.Covered c (idx, ns))
    (hP : P.roots[idx]? = some (addr, root))
    (htos : ((∃ k v, Src.run P k root (ns.map .lit) = .ok v) ∧
              InstalledNotStuck cfg P c root (ns.map .lit)) ∨
            (∃ k, Src.run P k root (ns.map .lit) = .stuck)) :
    Behaviour.Refines ObsPullback
      (behaviour fun k => (Src.run P k root (ns.map .lit)).map (srcInputObs P f.checked))
      (behaviour fun k => (Sem.Lang.run f.fir (idx, ns) k).map Fir.obsV) := by
  have hmonoP : ClockMono (fun k => (Src.run P k root (ns.map .lit)).map (srcInputObs P f.checked)) :=
    ClockMono.bind (Src.run_mono P root (ns.map .lit)) fun _ => ClockMono.const _
  have hmonoF : ClockMono (fun k => (Sem.Lang.run f.fir (idx, ns) k).map Fir.obsV) :=
    ClockMono.bind (Sem.Lang.mono f.fir (idx, ns)) fun _ => ClockMono.const _
  rcases htos with ⟨⟨kP, vP, hRunP⟩, hns⟩ | ⟨kP, hStuck⟩
  · obtain ⟨kFir, w, hFirOk, hPull⟩ :=
      runFir_forward_from_input_nat h hall hTbl hcov hP hns hRunP
    rw [(Sem.behaviour_eq_terminates_iff hmonoP (value := srcInputObs P f.checked vP)).2
          ⟨kP, by simp [Result.map, Result.bind, hRunP]⟩,
        (Sem.behaviour_eq_terminates_iff hmonoF (value := Fir.obsV w)).2
          ⟨kFir, by simp [Result.map, Result.bind, hFirOk]⟩]
    exact .terminates hPull
  · rw [(Sem.behaviour_eq_stuck_iff hmonoP).2 ⟨kP, by simp [Result.map, Result.bind, hStuck]⟩]
    exact .stuck

/-! ## Section 5b: Decidable `AllRelTerms` & Discharging `FrontTableRefines` from Checked Front Tables -/

/-- Decidable check mirroring `Src.Term.AllRel`: every `.app` and `.letE` node carries `.rel`. -/
def allRelTermB : Src.Term → Bool
  | .var _ | .sort _ | .const .. | .natLit _ | .strLit _ => true
  | .app f a _ r => (match r with | .rel => true | _ => false) && allRelTermB f && allRelTermB a
  | .lam _ d t | .pi _ d t => allRelTermB d && allRelTermB t
  | .letE _ _ r ty v b =>
    (match r with | .rel => true | _ => false) && allRelTermB ty && allRelTermB v && allRelTermB b
  | .proj _ _ e => allRelTermB e

theorem allRelTerm_of_check {t : Src.Term} (h : allRelTermB t = true) : Src.Term.AllRel t := by
  induction t with
  | var _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app f a _ r ihf iha =>
    cases r with
    | proof | type => simp [allRelTermB] at h
    | rel =>
      simp only [allRelTermB, Bool.true_and, Bool.and_eq_true] at h
      exact ⟨rfl, ihf h.1, iha h.2⟩
  | lam _ d t ihd iht =>
    simp only [allRelTermB, Bool.and_eq_true] at h
    exact ⟨ihd h.1, iht h.2⟩
  | pi _ d t ihd iht =>
    simp only [allRelTermB, Bool.and_eq_true] at h
    exact ⟨ihd h.1, iht h.2⟩
  | letE _ _ r ty v b ihty ihv ihb =>
    cases r with
    | proof | type => simp [allRelTermB] at h
    | rel =>
      simp only [allRelTermB, Bool.true_and, Bool.and_eq_true] at h
      exact ⟨rfl, ihty h.1.1, ihv h.1.2, ihb h.2⟩
  | proj _ _ e ihe =>
    exact ihe h

/-- Decidable check that a declaration's type, value (for definitions), and recursor rule RHSs
all satisfy `Src.Term.AllRel`. -/
def allRelDeclB : Src.Decl → Bool
  | .defn _ _ _ ty v => allRelTermB ty && allRelTermB v
  | .recr _ _ _ _ _ _ _ _ rules ty => allRelTermB ty && rules.all fun rule => allRelTermB rule.rhs
  | d => allRelTermB d.type

/-- Decidable check discharging `AllRelTerms P`. -/
def allRelTermsB (P : Src.Program) : Bool :=
  P.consts.toList.all fun (_, e) => allRelDeclB e.decl

theorem allRelTerms_of_check {P : Src.Program} (h : allRelTermsB P = true) :
    AllRelTerms P := by
  have hall : ∀ c d, P.decl? c = some d → allRelDeclB d = true := by
    intro c d hd
    unfold Src.Program.decl? Src.Program.entry? at hd
    cases hg : P.consts.get? c with
    | none => rw [hg] at hd; cases hd
    | some e =>
      rw [hg] at hd
      simp only [Option.map_some, Option.some.injEq] at hd
      subst hd
      exact List.all_eq_true.mp h (c, e) (Src.Table.natMap_mem_toList_of_get? hg)
  refine ⟨fun c d hd => ?_, fun c k sf lv ty v hd => ?_, fun r sf k lv np nm nm' ni ind rules ty hd rule hr => ?_⟩
  · have hdecl := hall c d hd
    cases d with
    | defn _ _ _ ty v =>
      simp only [allRelDeclB, Bool.and_eq_true] at hdecl
      exact allRelTerm_of_check hdecl.1
    | recr _ _ _ _ _ _ _ _ rules ty =>
      simp only [allRelDeclB, Bool.and_eq_true] at hdecl
      exact allRelTerm_of_check hdecl.1
    | induct _ _ _ _ _ _ => exact allRelTerm_of_check hdecl
    | ctor _ _ _ _ _ _ _ => exact allRelTerm_of_check hdecl
    | quot _ _ => exact allRelTerm_of_check hdecl
    | axio _ _ => exact allRelTerm_of_check hdecl
  · have hdecl := hall c _ hd
    simp only [allRelDeclB, Bool.and_eq_true] at hdecl
    exact allRelTerm_of_check hdecl.2
  · have hdecl := hall r _ hd
    simp only [allRelDeclB, Bool.and_eq_true, List.all_eq_true] at hdecl
    exact allRelTerm_of_check (hdecl.2 rule hr)

/-! ### Table-independence of `Src.Table.ofCert` and `Recheck.front` / `Recheck.runFir` -/

private theorem stripWrappers_withTable (p : Src.Program) (t0 : Src.Table) :
    ∀ (t : Src.Term), Src.Table.stripWrappers { p with table := t0 } t = Src.Table.stripWrappers p t
  | .var _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a m r => by
    simp only [Src.Table.stripWrappers, stripWrappers_withTable p t0 f, stripWrappers_withTable p t0 a]
    rfl
  | .lam b d body => by
    simp only [Src.Table.stripWrappers, stripWrappers_withTable p t0 d, stripWrappers_withTable p t0 body]
  | .pi b d cod => by
    simp only [Src.Table.stripWrappers, stripWrappers_withTable p t0 d, stripWrappers_withTable p t0 cod]
  | .letE nd m r ty v body => by
    simp only [Src.Table.stripWrappers, stripWrappers_withTable p t0 ty,
      stripWrappers_withTable p t0 v, stripWrappers_withTable p t0 body]
  | .proj s i e => by
    simp only [Src.Table.stripWrappers, stripWrappers_withTable p t0 e]

private theorem domainEqv_withTable (p : Src.Program) (t0 : Src.Table) (a b : Src.Term) :
    Src.Table.domainEqv { p with table := t0 } a b = Src.Table.domainEqv p a b := by
  simp only [Src.Table.domainEqv, stripWrappers_withTable]

private theorem equationBody_withTable (p : Src.Program) (t0 : Src.Table)
    (tf vf rhs : Src.Term) (fBinders binders : List (Src.Binder × Src.Term)) :
    Src.Table.equationBody { p with table := t0 } tf vf rhs fBinders binders =
      Src.Table.equationBody p tf vf rhs fBinders binders := by
  unfold Src.Table.equationBody
  simp only [domainEqv_withTable]

private theorem checkAxiomWalk_withTable (p : Src.Program) (t0 : Src.Table) :
    ∀ (fuel : Nat) (todo seen : List Src.CId),
      Src.Table.checkAxiomWalk { p with table := t0 } fuel todo seen =
        Src.Table.checkAxiomWalk p fuel todo seen
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, c :: todo, seen => by
    unfold Src.Table.checkAxiomWalk
    by_cases hs : seen.contains c
    · simp only [hs, ↓reduceIte]
      exact checkAxiomWalk_withTable p t0 fuel todo seen
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      change (match p.decl? c with
        | none => false
        | some d =>
          if !Src.Table.declAxiomOk { p with table := t0 } c d then false
          else
            match Src.Table.collectTermsConsts (Src.Table.declTerms d) Src.Table.maxBodyNodes
                (Src.Table.declExtraConsts d) with
            | none => false
            | some (_, refs) =>
              let newRefs := refs.filter (fun r => !seen.contains r && !todo.contains r)
              Src.Table.checkAxiomWalk { p with table := t0 } fuel (newRefs ++ todo) (c :: seen)) = _
      cases hd : p.decl? c with
      | none => rfl
      | some d =>
        have hok : Src.Table.declAxiomOk { p with table := t0 } c d = Src.Table.declAxiomOk p c d := by
          cases d <;> rfl
        simp only [hok]
        by_cases hdo : (!Src.Table.declAxiomOk p c d) = true
        · simp [hdo]
        · simp only [hdo, Bool.false_eq_true, ↓reduceIte]
          cases hcol : Src.Table.collectTermsConsts (Src.Table.declTerms d) Src.Table.maxBodyNodes
              (Src.Table.declExtraConsts d) with
          | none => rfl
          | some pair => exact checkAxiomWalk_withTable p t0 fuel _ (c :: seen)

private theorem checkAxiomClosure_withTable (p : Src.Program) (t0 : Src.Table) (thm : Src.CId) :
    Src.Table.checkAxiomClosure { p with table := t0 } thm = Src.Table.checkAxiomClosure p thm := by
  unfold Src.Table.checkAxiomClosure
  rw [checkAxiomWalk_withTable]
  rfl

private theorem relevantArgMaskGo_withTable (p : Src.Program) (t0 : Src.Table) :
    ∀ (depth : Nat) (propDepths : List Nat) (t : Src.Term),
      Src.Table.relevantArgMaskGo { p with table := t0 } depth propDepths t =
        Src.Table.relevantArgMaskGo p depth propDepths t
  | depth, propDepths, .pi b dom cod => by
    simp only [Src.Table.relevantArgMaskGo]
    rw [relevantArgMaskGo_withTable p t0 (depth + 1) _ cod]
    rfl
  | _, _, .var _ | _, _, .sort _ | _, _, .const .. | _, _, .app ..
  | _, _, .lam .. | _, _, .letE .. | _, _, .proj .. | _, _, .natLit _ | _, _, .strLit _ => rfl

private theorem relevantArgMask_withTable (p : Src.Program) (t0 : Src.Table) (c : Src.CId) :
    Src.Table.relevantArgMask { p with table := t0 } c = Src.Table.relevantArgMask p c := by
  unfold Src.Table.relevantArgMask
  change (match p.decl? c with
    | some d => Src.Table.relevantArgMaskGo { p with table := t0 } 0 [] d.type
    | none => []) = _
  cases p.decl? c with
  | none => rfl
  | some d => exact relevantArgMaskGo_withTable p t0 0 [] d.type

private theorem isTrivialCall_withTable (p : Src.Program) (t0 : Src.Table) (depth nParams : Nat)
    (c : Src.CId) (args : List (Src.Term × Src.Mode × Src.Rel)) :
    Src.Table.isTrivialCall { p with table := t0 } depth nParams c args =
      Src.Table.isTrivialCall p depth nParams c args := by
  unfold Src.Table.isTrivialCall
  rw [relevantArgMask_withTable]

private theorem uncondCalls_withTable (p : Src.Program) (t0 : Src.Table) (nParams : Nat) :
    ∀ (fuel depth : Nat) (t : Src.Term),
      Src.Table.uncondCalls { p with table := t0 } nParams fuel depth t =
        Src.Table.uncondCalls p nParams fuel depth t
  | 0, _, _ => rfl
  | fuel + 1, depth, t => by
    have ih : ∀ d u,
        Src.Table.uncondCalls { p with table := t0 } nParams fuel d u =
          Src.Table.uncondCalls p nParams fuel d u :=
      uncondCalls_withTable p t0 nParams fuel
    cases t with
    | var _ | sort _ | natLit _ | strLit _ => rfl
    | pi _ _ _ => rfl
    | lam _ _ _ => rfl
    | const _ _ => rfl
    | proj _ _ e =>
      simp only [Src.Table.uncondCalls, ih]
    | letE _ lm r _ val body =>
      simp only [Src.Table.uncondCalls, ih]
    | app f a m r =>
      unfold Src.Table.uncondCalls
      simp only [ih, isTrivialCall_withTable, relevantArgMask_withTable]
      rfl

private theorem eqnSuccs_withTable (p : Src.Program) (t0 : Src.Table)
    (resolve : Src.NatMap Src.Resolve) (cur : Src.CId) :
    Src.Table.eqnSuccs { p with table := t0 } resolve cur =
      Src.Table.eqnSuccs p resolve cur := by
  unfold Src.Table.eqnSuccs
  simp only [uncondCalls_withTable]
  rfl

private theorem eqnAcyclicDfs_withTable (p : Src.Program) (t0 : Src.Table)
    (resolve : Src.NatMap Src.Resolve) (start : Src.CId) :
    ∀ (fuel : Nat) (todo : List Src.CId) (seen : Src.NatSet),
      Src.Table.eqnAcyclicDfs { p with table := t0 } resolve start fuel todo seen =
        Src.Table.eqnAcyclicDfs p resolve start fuel todo seen
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, cur :: rest, seen => by
    unfold Src.Table.eqnAcyclicDfs
    simp only [eqnSuccs_withTable, eqnAcyclicDfs_withTable p t0 resolve start fuel]

private theorem eqnAcyclic_withTable (p : Src.Program) (t0 : Src.Table)
    (resolve : Src.NatMap Src.Resolve) (start : Src.CId) :
    Src.Table.eqnAcyclic { p with table := t0 } resolve start =
      Src.Table.eqnAcyclic p resolve start := by
  unfold Src.Table.eqnAcyclic
  exact eqnAcyclicDfs_withTable p t0 resolve start (p.size * 2 + 16) [start] .leaf

private theorem eqnTargetsAcyclic_withTable (p : Src.Program) (t0 : Src.Table)
    (resolve : Src.NatMap Src.Resolve) :
    ∀ xs : List (Src.CId × Src.Resolve),
      Src.Table.eqnTargetsAcyclic { p with table := t0 } resolve xs =
        Src.Table.eqnTargetsAcyclic p resolve xs
  | [] => rfl
  | (f, .eqn thm b) :: rest => by
    unfold Src.Table.eqnTargetsAcyclic
    rw [eqnAcyclic_withTable, eqnTargetsAcyclic_withTable p t0 resolve rest]
  | (f, .prim _) :: rest | (f, .word ..) :: rest | (f, .array ..) :: rest
  | (f, .limb ..) :: rest | (f, .csimp ..) :: rest | (f, .case _) :: rest => by
    unfold Src.Table.eqnTargetsAcyclic
    exact eqnTargetsAcyclic_withTable p t0 resolve rest

private theorem checkEqn_withTable (p : Src.Program) (t0 : Src.Table) (f thm : Src.CId) :
    Src.Table.checkEqn { p with table := t0 } f thm = Src.Table.checkEqn p f thm := by
  unfold Src.Table.checkEqn
  simp only [checkAxiomClosure_withTable, uncondCalls_withTable, domainEqv_withTable,
    equationBody_withTable]
  rfl

private theorem checkCsimp_withTable (p : Src.Program) (t0 : Src.Table) (f g thm : Src.CId) :
    Src.Table.checkCsimp { p with table := t0 } f g thm = Src.Table.checkCsimp p f g thm := by
  unfold Src.Table.checkCsimp
  simp only [checkAxiomClosure_withTable]
  rfl

private theorem checkStatementWord_withTable (p : Src.Program) (t0 : Src.Table)
    (f : Src.CId) (op : Src.WordOp) (thm : Src.CId) :
    Src.Table.checkStatementWord { p with table := t0 } f op thm =
      Src.Table.checkStatementWord p f op thm := by
  unfold Src.Table.checkStatementWord
  simp only [checkAxiomClosure_withTable]
  rfl

private theorem checkWord_withTable (cfg : Src.Table.Config) (p : Src.Program) (t0 : Src.Table)
    (f : Src.CId) (w : Src.Width) (op : Src.WordOp) (thm : Src.CId) :
    Src.Table.checkWord cfg { p with table := t0 } f w op thm =
      Src.Table.checkWord cfg p f w op thm := by
  unfold Src.Table.checkWord
  simp only [checkAxiomClosure_withTable, checkStatementWord_withTable]
  rfl

private theorem checkLimb_withTable (cfg : Src.Table.Config) (p : Src.Program) (t0 : Src.Table)
    (pins : Src.Pinned.LimbPins) (f : Src.CId) (op : Src.LimbOp) (thm : Src.CId) :
    Src.Table.checkLimb cfg { p with table := t0 } pins f op thm =
      Src.Table.checkLimb cfg p pins f op thm := by
  unfold Src.Table.checkLimb
  simp only [checkAxiomClosure_withTable]
  rfl

private theorem checkArrayEntry_withTable (pins : Src.Table.ArrayPins) (p : Src.Program)
    (t0 : Src.Table) (f : Src.CId) (op : Src.ArrayOp) (thm : Src.CId) :
    Src.Table.checkArrayEntry pins { p with table := t0 } f op thm =
      Src.Table.checkArrayEntry pins p f op thm := by
  unfold Src.Table.checkArrayEntry Src.Table.checkArrayOp
  simp only [checkAxiomClosure_withTable]
  rfl

private theorem entryOf_withTable (cfg : Src.Table.Config) (p : Src.Program) (t0 : Src.Table)
    (f : Src.CId) (e : Src.Table.Entry) :
    Src.Table.entryOf cfg { p with table := t0 } f e = Src.Table.entryOf cfg p f e := by
  cases e with
  | prim op => rfl
  | word w op thm =>
    simp only [Src.Table.entryOf, checkWord_withTable]
  | array op thm =>
    simp only [Src.Table.entryOf, checkArrayEntry_withTable]
  | limb op thm =>
    simp only [Src.Table.entryOf, checkLimb_withTable]
  | csimp g thm => exact checkCsimp_withTable p t0 f g thm
  | eqn thm => exact checkEqn_withTable p t0 f thm
  | case => rfl

private theorem resolveOfCert_withTable (cfg : Src.Table.Config) (p : Src.Program) (t0 : Src.Table) :
    ∀ (xs : List (Src.CId × Src.Table.Entry)) (m : Src.NatMap Src.Resolve),
      Src.Table.resolveOfCert cfg { p with table := t0 } xs m =
        Src.Table.resolveOfCert cfg p xs m
  | [], _ => rfl
  | (f, e) :: rest, m => by
    unfold Src.Table.resolveOfCert
    rw [entryOf_withTable]
    cases Src.Table.entryOf cfg p f e with
    | error _ => rfl
    | ok r => exact resolveOfCert_withTable cfg p t0 rest (m.insert f r)

private theorem csimpTargetsOk_withTable (p : Src.Program) (t0 : Src.Table)
    (resolve : Src.NatMap Src.Resolve) :
    ∀ xs : List (Src.CId × Src.Resolve),
      Src.Table.csimpTargetsOk { p with table := t0 } resolve xs =
        Src.Table.csimpTargetsOk p resolve xs
  | [] => rfl
  | (f, .csimp g us thm) :: rest => by
    unfold Src.Table.csimpTargetsOk
    rw [csimpTargetsOk_withTable p t0 resolve rest]
    rfl
  | (f, .prim _) :: rest | (f, .word ..) :: rest | (f, .array ..) :: rest
  | (f, .limb ..) :: rest | (f, .eqn ..) :: rest | (f, .case _) :: rest => by
    unfold Src.Table.csimpTargetsOk
    exact csimpTargetsOk_withTable p t0 resolve rest

private theorem recKindOfCert_withTable (p : Src.Program) (t0 : Src.Table) :
    ∀ (rs : List Src.CId) (m : Src.NatMap Src.RecKind),
      Src.Table.recKindOfCert { p with table := t0 } rs m = Src.Table.recKindOfCert p rs m
  | [], _ => rfl
  | r :: rest, m => by
    unfold Src.Table.recKindOfCert
    have hder : Src.Table.deriveRecKind { p with table := t0 } r = Src.Table.deriveRecKind p r := rfl
    rw [hder]
    cases Src.Table.deriveRecKind p r with
    | none => rfl
    | some k => exact recKindOfCert_withTable p t0 rest (m.insert r k)

private theorem columnOfCert_congr {α β : Type}
    {chk₁ chk₂ : Src.CId → α → Except String Unit} (hchk : ∀ c x, chk₁ c x = chk₂ c x)
    (val : α → β) :
    ∀ (xs : List (Src.CId × α)) (m : Src.NatMap β),
      Src.Table.columnOfCert chk₁ val xs m = Src.Table.columnOfCert chk₂ val xs m
  | [], _ => rfl
  | (c, x) :: rest, m => by
    unfold Src.Table.columnOfCert
    rw [hchk c x]
    cases chk₂ c x with
    | error _ => rfl
    | ok _ => exact columnOfCert_congr hchk val rest (m.insert c (val x))

private theorem lazyResolveOk_withTable (p : Src.Program) (t0 : Src.Table)
    (resolve : Src.NatMap Src.Resolve) :
    ∀ xs : List (Src.CId × Nat),
      Src.Table.lazyResolveOk { p with table := t0 } resolve xs =
        Src.Table.lazyResolveOk p resolve xs
  | [] => rfl
  | (f, a) :: rest => by
    unfold Src.Table.lazyResolveOk
    rw [lazyResolveOk_withTable p t0 resolve rest]
    rfl

private theorem pinnedLazyRequiredLoop_withTable (p : Src.Program) (t0 : Src.Table)
    (lazy : Src.NatMap Nat) :
    ∀ n : Nat,
      Src.Table.pinnedLazyRequiredLoop { p with table := t0 } lazy n =
        Src.Table.pinnedLazyRequiredLoop p lazy n
  | 0 => rfl
  | k + 1 => by
    unfold Src.Table.pinnedLazyRequiredLoop
    change (match p.decl? k with
      | some (.defn .defn .safe _ _ _) =>
        let a := Src.Pinned.addrNat (p.addr k)
        match Src.Pinned.lazyPins.find? (fun (pair : Nat × Nat) => pair.1 == a) with
        | some (_, arity) =>
          if lazy.get? k == some arity then
            Src.Table.pinnedLazyRequiredLoop { p with table := t0 } lazy k
          else
            match Src.Table.checkLazy { p with table := t0 } k arity with
            | .ok () =>
              .error s!"table entry of constant {k}: lazy: required pinned lazy row (arity {arity}) is missing"
            | .error _ =>
              Src.Table.pinnedLazyRequiredLoop { p with table := t0 } lazy k
        | none => Src.Table.pinnedLazyRequiredLoop { p with table := t0 } lazy k
      | _ => Src.Table.pinnedLazyRequiredLoop { p with table := t0 } lazy k) = _
    have hcl : ∀ arity, Src.Table.checkLazy { p with table := t0 } k arity = Src.Table.checkLazy p k arity :=
      fun _ => rfl
    simp only [hcl, pinnedLazyRequiredLoop_withTable p t0 lazy k]
    rfl

/-- **`Src.Table.ofCert` ignores `P.table`**: rebuilding the unfolding table from a certificate
depends only on declarations, pins, and `byStatement`, never on any pre-existing `P.table`. -/
theorem ofCert_withTable (cfg : Src.Table.Config) (P : Src.Program) (t0 : Src.Table)
    (tc : Src.Table.TableCert) :
    Src.Table.ofCert cfg { P with table := t0 } tc = Src.Table.ofCert cfg P tc := by
  unfold Src.Table.ofCert
  have hkn : Src.Pinned.knownOk { P with table := t0 } = Src.Pinned.knownOk P := rfl
  have hpin : ∀ lazy, Src.Table.pinnedLazyRequired { P with table := t0 } lazy =
      Src.Table.pinnedLazyRequired P lazy :=
    fun lazy => pinnedLazyRequiredLoop_withTable P t0 lazy P.size
  have hcolLazy : ∀ xs m,
      Src.Table.columnOfCert (Src.Table.checkLazy { P with table := t0 }) id xs m =
        Src.Table.columnOfCert (Src.Table.checkLazy P) id xs m :=
    columnOfCert_congr (fun _ _ => rfl) id
  have hcolInl : ∀ xs m,
      Src.Table.columnOfCert (fun f (_ : Unit) => Src.Table.checkInline { P with table := t0 } f cfg.inlineCap) id xs m =
        Src.Table.columnOfCert (fun f (_ : Unit) => Src.Table.checkInline P f cfg.inlineCap) id xs m :=
    columnOfCert_congr (fun _ _ => rfl) id
  have hcolOp : ∀ xs m,
      Src.Table.columnOfCert (Src.Table.validateOpaque { P with table := t0 }) id xs m =
        Src.Table.columnOfCert (Src.Table.validateOpaque P) id xs m :=
    columnOfCert_congr (fun _ _ => rfl) id
  have hcolGuess : ∀ xs m,
      Src.Table.columnOfCert (Src.Table.Guess.validateGuess { P with table := t0 }) id xs m =
        Src.Table.columnOfCert (Src.Table.Guess.validateGuess P) id xs m :=
    columnOfCert_congr (fun f g => Src.Table.Guess.validateGuess_with_table P t0 f g) id
  simp only [hkn, resolveOfCert_withTable, csimpTargetsOk_withTable,
    eqnTargetsAcyclic_withTable, recKindOfCert_withTable, hcolLazy, lazyResolveOk_withTable,
    hpin, hcolInl, hcolOp, hcolGuess]

/-- `Recheck.front` ignores `P.table`. -/
theorem front_withTable (cfg : Config) (P : Src.Program) (t0 : Src.Table) (c : Cert) :
    front cfg { P with table := t0 } c = front cfg P c := by
  unfold front
  have hkeys : checkRelevanceKeys { P with table := t0 } c.relevance =
      checkRelevanceKeys P c.relevance := rfl
  simp only [ofCert_withTable, hkeys]

/-- `Recheck.runFir` ignores `P.table`. -/
theorem runFir_withTable (cfg : Config) (P : Src.Program) (t0 : Src.Table) (c : Cert) :
    runFir cfg { P with table := t0 } c = runFir cfg P c := by
  unfold runFir
  rw [front_withTable]

/-- `AllRelTerms` ignores `P.table`. -/
theorem allRelTerms_withTable {P : Src.Program} (t0 : Src.Table) (hall : AllRelTerms P) :
    AllRelTerms { P with table := t0 } where
  types := hall.types
  defns := hall.defns
  rules := hall.rules

/-- `InstalledNotStuck` ignores `P.table`. -/
theorem installedNotStuck_withTable {cfg : Config} {P : Src.Program} {c : Cert}
    {root : Src.CId} {args : List Src.Value} (t0 : Src.Table)
    (hns : InstalledNotStuck cfg P c root args) :
    InstalledNotStuck cfg { P with table := t0 } c root args := by
  intro table installed hcert hinst
  rw [ofCert_withTable] at hcert
  exact hns table installed hcert hinst

/-- **Unconditional discharge of `FrontTableRefines` on the checked front table**:
whenever `Src.Table.ofCert cfg.table P c.table = .ok table`, equipping `P` with that exact
checked front table satisfies `FrontTableRefines cfg { P with table } c` via `tableRefines_refl`. -/
theorem frontTableRefines_of_ofCert {cfg : Config} {P : Src.Program} {c : Cert}
    {table : Src.Table} (htab : Src.Table.ofCert cfg.table P c.table = .ok table) :
    FrontTableRefines cfg { P with table } c := by
  intro table' htab'
  rw [ofCert_withTable] at htab'
  rw [htab] at htab'
  cases htab'
  exact tableRefines_refl { P with table }

/-- Extract the unique checked front table `table` directly from `Recheck.runFir cfg P c = .ok f`,
simultaneously discharging `FrontTableRefines cfg { P with table } c` and
`Recheck.runFir cfg { P with table } c = .ok f`. -/
theorem runFir_checkedTable {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (hf : runFir cfg P c = .ok f) :
    ∃ table,
      Src.Table.ofCert cfg.table P c.table = .ok table ∧
      FrontTableRefines cfg { P with table } c ∧
      runFir cfg { P with table } c = .ok f := by
  obtain ⟨table, _, htab, _, _, _, _⟩ := front_decomp (runFir_spec hf).1
  exact ⟨table, htab, frontTableRefines_of_ofCert htab, by rw [runFir_withTable]; exact hf⟩

/-- **Table-refinement-free backward soundness to the checked-table source program**:
eliminates the undischarged `FrontTableRefines` hypothesis by discharging it directly from
`htab : Src.Table.ofCert cfg.table P c.table = .ok table` via `frontTableRefines_of_ofCert`. -/
theorem runFir_backward_to_checked_table {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f) (hall : AllRelTerms P)
    {table : Src.Table} (htab : Src.Table.ofCert cfg.table P c.table = .ok table)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hP : P.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (hns : InstalledNotStuck cfg P c root srcArgs)
    {kP : Nat} {vP : Src.Value} (hRunP : Src.run { P with table } kP root srcArgs = .ok vP)
    {kFir : Nat} {w : Fir.Val} (hFir : Fir.run f.fir kFir g firArgs = .ok w) :
    ObsPullback (srcInputObs { P with table } f.checked vP) (Fir.obsV w) :=
  runFir_backward_to_input (by rw [runFir_withTable]; exact h)
    (allRelTerms_withTable table hall) (frontTableRefines_of_ofCert htab)
    hP hexp hargs hcov (installedNotStuck_withTable table hns) hRunP hFir

/-- **Table-refinement-free structured forward simulation from the checked-table source program**:
eliminates the undischarged `FrontTableRefines` hypothesis via `frontTableRefines_of_ofCert`. -/
theorem runFir_forward_from_checked_table {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f) (hall : AllRelTerms P)
    {table : Src.Table} (htab : Src.Table.ofCert cfg.table P c.table = .ok table)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hP : P.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hexact : ExactDeclaredFO f.src idx firArgs.length)
    (hns : InstalledNotStuck cfg P c root srcArgs)
    {kP : Nat} {vP : Src.Value} (hRunP : Src.run { P with table } kP root srcArgs = .ok vP) :
    ∃ kFir vAnf w, Fir.run f.fir kFir g firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧
      f.fir.ctors = f.anf.ctors ∧
      ObsPullback (srcInputObs { P with table } f.checked vP) (Fir.obsV w) :=
  runFir_forward_from_input (by rw [runFir_withTable]; exact h)
    (allRelTerms_withTable table hall) (frontTableRefines_of_ofCert htab)
    hP hexp hargs hexact (installedNotStuck_withTable table hns) hRunP

/-- **Table-refinement-free behaviour refinement from the checked-table source program**:
eliminates the undischarged `FrontTableRefines` hypothesis via `frontTableRefines_of_ofCert`. -/
theorem runFir_refines_checked_table {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f) (hall : AllRelTerms P)
    {table : Src.Table} (htab : Src.Table.ofCert cfg.table P c.table = .ok table)
    {idx : Nat} {ns : List Nat} {addr : Ixon.Address} {root : Src.CId}
    (hcov : f.Covered c (idx, ns))
    (hP : P.roots[idx]? = some (addr, root))
    (htos : ((∃ k v, Src.run { P with table } k root (ns.map .lit) = .ok v) ∧
              InstalledNotStuck cfg P c root (ns.map .lit)) ∨
            (∃ k, Src.run { P with table } k root (ns.map .lit) = .stuck)) :
    Behaviour.Refines ObsPullback
      (behaviour fun k => (Src.run { P with table } k root (ns.map .lit)).map (srcInputObs { P with table } f.checked))
      (behaviour fun k => (Sem.Lang.run f.fir (idx, ns) k).map Fir.obsV) :=
  runFir_refines_input (by rw [runFir_withTable]; exact h)
    (allRelTerms_withTable table hall) (frontTableRefines_of_ofCert htab) hcov hP
    (htos.imp (fun ⟨h1, h2⟩ => ⟨h1, installedNotStuck_withTable table h2⟩) id)

/-! ## Section 6: Axiom Footprint Pins -/

/--
info: 'IxCC.Recheck.front_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_decomp

/--
info: 'IxCC.Recheck.ofCert_allRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ofCert_allRel

/--
info: 'IxCC.Recheck.front_forward_of_tableRefines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_forward_of_tableRefines

/--
info: 'IxCC.Recheck.front_backward_of_terminates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_backward_of_terminates

/--
info: 'IxCC.Recheck.front_refines_src' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_refines_src

/--
info: 'IxCC.Recheck.runFir_forward_from_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms runFir_forward_from_input

/--
info: 'IxCC.Recheck.runFir_backward_to_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms runFir_backward_to_input

/--
info: 'IxCC.Recheck.runFir_refines_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms runFir_refines_input

/--
info: 'IxCC.Recheck.allRelTerms_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms allRelTerms_of_check

/--
info: 'IxCC.Recheck.frontTableRefines_of_ofCert' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frontTableRefines_of_ofCert

/--
info: 'IxCC.Recheck.runFir_checkedTable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms runFir_checkedTable

/--
info: 'IxCC.Recheck.runFir_backward_to_checked_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms runFir_backward_to_checked_table

/--
info: 'IxCC.Recheck.runFir_refines_checked_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms runFir_refines_checked_table

end IxCC.Recheck
