import IxVM_A_Refinement.Ordinary.MemberInputs

/-! # Rule declarations for every recursor slot -/

namespace IxVM_A.Ordinary.Declared

open Aiur Aiur.Generic.SourceSemantics IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (ixAddr)
open Ix.Kernel Ix.Kernel.Inductives.Gate
open Ix.Kernel.Reader (recRecordOf recParam recLps)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- An actual target of the generated class walk fixes the constructor
owner and member index for every branch of the recursor. -/
def Target (calls : List (Call F)) (last : Heap F) (entry : SV) (r : Ixon.Recursor)
    (ip : Ixon.InductiveProj) : Prop :=
  ∃ (a : ByteAddr) (expected aux args levels : SV)
      (bytes raw : ByteArray) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ind : Ixon.Inductive),
    entry = .tuple [expected, aux, args, levels] ∧ AddressRef last a expected ∧
    Hashed calls raw ∧ _root_.Address.blake3Pure raw = ixAddr a ∧
    Ixon.deConstantExact raw = .ok c ∧ c.info = .iPrj ip ∧
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = ip.block ∧
    Ixon.deConstantExact bytes = .ok cb ∧ cb.info = .muts ms ∧
    ms[ip.idx.toNat]? = some (.indc ind) ∧
    r.indices.toNat = ind.indices.toNat ∧
    r.rules.toList.map (·.fields.toNat) = ind.ctors.toList.map (·.fields.toNat)

def RecInput (calls : List (Call F)) (t : RoleTable) (env : Ixon.Env) (b : ByteAddr)
    (c : Ixon.Constant) (ms : Array Ixon.MutConst) (params : List LevelParam)
    (entries : List SV) (last : Heap F) (i : Nat) (r : Ixon.Recursor) (e : Eliminator) : Prop :=
  let read := exprReader t (fun x => env.blobs.get? x) c (recParam params)
    (blockSelf t (ixAddr b) ms)
  e.key = keyOf t (memberAddr (ixAddr b) i (.recr r)) ∧
  e.raw = recRecordOf r ∧ e.params = params ∧ read.read r.typ = .ok e.type ∧
  ∃ item ip, entries[i]? = some item ∧ Target calls last item r ip ∧
    List.Forall₂ (RuleReads t read ip.block ip.idx.toNat) r.rules.toList.zipIdx e.rules

variable {calls : List (Call F)} {t : RoleTable} {env : Ixon.Env}
    {b : ByteAddr} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {params : List LevelParam} {entries : List SV} {last : Heap F} {i : Nat} {r : Ixon.Recursor}

private theorem fieldCounts {rs : List Ixon.RecursorRule} {rules : List (RecRule .anon)}
    {P : Ixon.RecursorRule → RecRule .anon → Prop}
    (paired : List.Forall₂ (fun x y => y.nfields = x.fields.toNat ∧ P x y) rs rules) :
    rs.map (·.fields.toNat) = rules.map (·.nfields) := by
  induction paired with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.1, ih]

theorem eliminate {siblingEntries : List SV} {after : Heap F}
    {block locator rc originals flat family np bnl off : SV}
    (ok : t.check = .ok ()) (store : LoadedReads.RunStore calls env)
    (levels : r.lvls.toNat = params.length)
    (selected : ∃ item, entries[i]? = some item ∧ TargetShape calls last item r)
    (slot : CheckedSibling calls siblingEntries after block locator rc originals flat family
      np bnl off b c ms i r) :
    ∃ e, RecInput calls t env b c ms params entries last i r e := by
  obtain ⟨item, itemAt, a, expected, aux, args, ls, data, image, projection, ip,
    source, siblings, ind, target⟩ := selected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, blobs, _, _, inside, ⟨_, pairs⟩,
    _, raw, _⟩ := slot
  have blob : ∀ x bs, (x, bs) ∈ blobs → env.blobs.get? x = some bs := by
    intro x bs mem
    obtain ⟨hash, eq⟩ := pairs (x, bs) mem
    change _root_.Address.blake3Pure bs = x at eq
    rw [← eq]
    exact store.blobs _ (Core.hashed_mono inside hash)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, readType, readRules⟩ := raw
  have none : ∀ j x, ([] : List _root_.Address)[j]? = some x →
      ∃ m k, blockSelf t (ixAddr b) ms j = some m ∧ m = .ok k := fun _ _ h => by simp at h
  obtain ⟨ty, typ⟩ := LoadedReads.exprReader_read_ok ok
    (src := c) (param := recParam params) readType none blob
  obtain ⟨rules, ruleKeys, ruleFields⟩ := LoadedReads.rules_reading ok
    (src := c) (param := recParam params) (LoadedReads.blockSelf_ok t (ixAddr b) ms)
    blob ip.block ip.idx.toNat readRules
  let e : Eliminator := ⟨keyOf t (memberAddr (ixAddr b) i (.recr r)),
    recRecordOf r, params, ty, rules, levels, fieldCounts ruleFields⟩
  exact ⟨e, rfl, rfl, rfl, typ, item, ip, itemAt,
    ⟨a, expected, aux, args, ls, data, image, projection, source, siblings, ind, target⟩, ruleKeys⟩

def AtSlots (P : Nat → Ixon.Recursor → Eliminator → Prop)
    (xs : List Ixon.MutConst) (es : List Eliminator) : Prop :=
  es.map Eliminator.raw = recordRows xs ∧
  ∀ j r, xs[j]? = some (.recr r) → ∃ e, es[j]? = some e ∧ P j r e

theorem collect {P : Nat → Ixon.Recursor → Eliminator → Prop} {xs : List Ixon.MutConst}
    (only : ∀ m ∈ xs, ∃ r, m = .recr r)
    (choose : ∀ j r, xs[j]? = some (.recr r) → ∃ e, e.raw = recRecordOf r ∧ P j r e) :
    ∃ es, AtSlots P xs es := by
  induction xs generalizing P with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨r, rfl⟩ := only _ List.mem_cons_self
    obtain ⟨e, equal, head⟩ := choose 0 r rfl
    obtain ⟨es, rows, atJ⟩ := ih (P := fun j => P (j + 1))
      (fun y hy => only y (List.mem_cons_of_mem _ hy)) (fun j y hy => choose (j + 1) y hy)
    refine ⟨e :: es, ?_, ?_⟩
    · rw [List.map_cons, equal, rows]; rfl
    intro j q atQ
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Ixon.MutConst.recr.injEq] at atQ
      subst q
      exact ⟨e, rfl, head⟩
    | succ j => exact atJ j q atQ

end IxVM_A.Ordinary.Declared
