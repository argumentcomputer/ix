import Aiur.Optimized.DedupCertificate
import Aiur.Memory.Partition
import Aiur.LayoutComposition
import Std.Data.HashMap.Lemmas

/-!
The physical calling convention contains words, not nominal types or argument
grouping. Type erasure is a separate certified pass: the typed compiler and its
provenance invariant remain available when a physical derivation is lifted.
All equations, hint validation, guards, and memory widths are preserved.
-/

namespace Aiur.Circuit.Erasure

def pack (words : List α) : WireValue α :=
  ⟨.tuple (List.replicate words.length .field), words⟩

@[simp] theorem pack_words (words : List α) : (pack words).words = words := rfl

@[simp] theorem pack_map (f : α → β) (words : List α) :
    (pack words).map f = pack (words.map f) := by
  simp [pack, WireValue.map]

def shape (wire : WireValue α) : Ty × Nat := (wire.type, wire.words.length)

@[simp] theorem shape_map (f : α → β) (wire : WireValue α) :
    shape (wire.map f) = shape wire := by simp [shape, WireValue.map]

def readWords : List (Ty × Nat) → List α → List (WireValue α)
  | [], _ => []
  | (type, width) :: rest, words =>
      ⟨type, words.take width⟩ :: readWords rest (words.drop width)

theorem readWords_flatten (values : List (WireValue α)) :
    readWords (values.map shape) (values.flatMap WireValue.words) = values := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      simp only [List.map_cons, List.flatMap_cons, shape, readWords,
        List.take_left, List.drop_left, ih]

def messageShape (message : Message F) : List (Ty × Nat) × (Ty × Nat) :=
  (message.args.map shape, shape message.result)

def flatten (message : Message F) : Message F :=
  ⟨message.channel, [pack (message.args.flatMap WireValue.words)], pack message.result.words⟩

theorem flatten_injective {a b : Message F}
    (shapes : messageShape a = messageShape b) (same : flatten a = flatten b) : a = b := by
  have names := congrArg Message.channel same
  have args := congrArg (fun m => m.args.flatMap WireValue.words) same
  have result := congrArg (fun m => m.result.words) same
  have argShapes := congrArg Prod.fst shapes
  have resultTypes := congrArg (fun s => s.2.1) shapes
  have sameArgs : a.args = b.args := by
    rw [← readWords_flatten a.args, ← readWords_flatten b.args]
    change a.args.map shape = b.args.map shape at argShapes
    simp only [flatten, List.flatMap_cons, List.flatMap_nil, pack_words, List.append_nil] at args
    rw [argShapes, args]
  cases a; cases b
  simp only [flatten, pack, messageShape, shape] at *
  cases names; cases sameArgs
  congr 1
  cases ‹WireValue F›; cases ‹WireValue F›
  simp_all only

def dynamic (system : System F) (name : String) : Bool := (system.findChip? name).isSome

def message (system : System F) (claim : Message F) : Message F :=
  if dynamic system claim.channel then flatten claim else claim

def send (system : System F) (call : Send F) : Send F :=
  if dynamic system call.channel then
    { call with args := [pack (call.args.flatMap WireValue.words)], result := pack call.result.words }
  else call

def memory (lookup : MemoryLookup F) : MemoryLookup F :=
  { lookup with value := pack lookup.value.words }

def chip (system : System F) (original : Chip F) : Chip F :=
  { original with
    inputs := [pack (original.inputs.flatMap WireValue.words)]
    output := pack original.output.words
    sends := original.sends.map (send system)
    memory := original.memory.map memory }

def system (original : System F) : System F :=
  { original with chips := original.chips.map (chip original) }

def signature (chip : Chip F) : List (Ty × Nat) × (Ty × Nat) :=
  (chip.inputs.map shape, shape chip.output)

/-- Calls keep the source signature in the proof, even after their physical
message has been flattened. This is a finite syntactic check, not a row check. -/
def Compatible (source : System F) : Prop :=
  (∀ c ∈ source.chips, ∀ call ∈ c.sends, ∀ target,
    source.findChip? call.channel = some target →
    (call.args.map shape, shape call.result) = signature target) ∧
  (∀ c ∈ source.chips, ∀ lookup ∈ c.memory,
    (source.enums.layout lookup.value.type).toOption.map Layout.width = some lookup.value.words.length)

def buildChipMap (chips : List (Chip F)) : Std.HashMap String (Chip F) :=
  chips.foldr (fun c acc => acc.insert c.name c) {}

theorem buildChipMap_getElem? (chips : List (Chip F)) (name : String) :
    (buildChipMap chips)[name]? = chips.find? (fun c => c.name == name) := by
  induction chips with
  | nil => simp [buildChipMap]
  | cons c cs ih =>
      simp only [buildChipMap, List.foldr_cons, List.find?_cons] at ih ⊢
      rw [Std.HashMap.getElem?_insert]
      by_cases h : c.name = name
      · subst h; simp
      · have hne : (c.name == name) = false := beq_false_of_ne h
        simp [hne, ih]

private def buildSigMap (chips : List (Chip F)) :
    Std.HashMap String (List (Ty × Nat) × (Ty × Nat)) :=
  chips.foldr (fun c acc => acc.insert c.name (signature c)) {}

private theorem buildSigMap_getElem? (chips : List (Chip F)) (name : String) :
    (buildSigMap chips)[name]? = (chips.find? (fun c => c.name == name)).map signature := by
  induction chips with
  | nil => simp [buildSigMap]
  | cons c cs ih =>
      simp only [buildSigMap, List.foldr_cons, List.find?_cons] at ih ⊢
      rw [Std.HashMap.getElem?_insert]
      by_cases h : c.name = name
      · subst h; simp
      · have hne : (c.name == name) = false := beq_false_of_ne h
        simp [hne, ih]

private def buildEnumMap (decls : Declarations) : Std.HashMap String EnumDecl :=
  decls.foldr (fun d acc => acc.insert d.name d) {}

private theorem buildEnumMap_getElem? (decls : Declarations) (name : String) :
    (buildEnumMap decls)[name]? = decls.findEnum? name := by
  induction decls with
  | nil => simp [buildEnumMap, Declarations.findEnum?]
  | cons d ds ih =>
      simp only [buildEnumMap, List.foldr_cons, Declarations.findEnum?, List.find?_cons] at ih ⊢
      rw [Std.HashMap.getElem?_insert]
      by_cases h : d.name = name
      · subst h; simp
      · have hne : (d.name == name) = false := beq_false_of_ne h
        simp [hne, ih]

mutual
  private def checkNamesFast (enumMap : Std.HashMap String EnumDecl) : Ty → Bool
    | .field => true
    | .ptr target => checkNamesFast enumMap target
    | .tuple items => checkNamesListFast enumMap items
    | .enum name => (enumMap[name]?).isSome
  termination_by ty => sizeOf ty

  private def checkNamesListFast (enumMap : Std.HashMap String EnumDecl) : List Ty → Bool
    | [] => true
    | t :: ts => checkNamesFast enumMap t && checkNamesListFast enumMap ts
  termination_by ts => sizeOf ts
end

mutual
  private theorem checkNamesFast_iff (decls : Declarations) (ty : Ty) :
      checkNamesFast (buildEnumMap decls) ty = true ↔ ty.checkNames decls = .ok () := by
    cases ty with
    | field => simp [checkNamesFast, Ty.checkNames]
    | ptr target =>
        simp only [checkNamesFast, Ty.checkNames]
        exact checkNamesFast_iff decls target
    | tuple items =>
        simp only [checkNamesFast, Ty.checkNames]
        exact checkNamesListFast_iff decls items
    | enum name =>
        simp only [checkNamesFast, Ty.checkNames, buildEnumMap_getElem?]
        cases decls.findEnum? name <;> simp
  termination_by sizeOf ty

  private theorem checkNamesListFast_iff (decls : Declarations) (ts : List Ty) :
      checkNamesListFast (buildEnumMap decls) ts = true ↔
        (do for item in ts do item.checkNames decls : Except DeclError Unit) = .ok () := by
    cases ts with
    | nil => simp [checkNamesListFast, List.forIn_nil, bind, Except.bind, pure, Except.pure]
    | cons t ts =>
        simp only [checkNamesListFast, Bool.and_eq_true, List.forIn_cons]
        rw [checkNamesFast_iff decls t]
        constructor
        · rintro ⟨ht, hts⟩
          simp only [ht, bind, Except.bind, pure, Except.pure]
          exact (checkNamesListFast_iff decls ts).mp hts
        · intro h
          cases ht : t.checkNames decls with
          | error _ => simp [ht, bind, Except.bind] at h
          | ok u =>
              cases u
              simp only [ht, bind, Except.bind, pure, Except.pure] at h
              exact ⟨rfl, (checkNamesListFast_iff decls ts).mpr h⟩
  termination_by sizeOf ts
end

private theorem mapM_ok_mono {α β ε : Type} {f g : α → Except ε β} {xs : List α} {ys : List β}
    (hf : ∀ x ∈ xs, ∀ {y}, f x = .ok y → g x = .ok y)
    (h : xs.mapM f = .ok ys) : xs.mapM g = .ok ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons x xs ih =>
      simp only [List.mapM_cons] at h ⊢
      obtain ⟨y, hy, hrest⟩ := except_bind_ok.mp h
      obtain ⟨ys', hys', hret⟩ := except_bind_ok.mp hrest
      obtain rfl := except_pure_ok.mp hret
      simp [hf x List.mem_cons_self hy, ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) hys',
        bind, Except.bind, pure, Except.pure]

private theorem layoutWith_ok_mono {r₁ r₂ : String → Except DeclError Layout}
    (hmono : ∀ name layout, r₁ name = .ok layout → r₂ name = .ok layout) :
    ∀ (ty : Ty) {layout : Layout}, ty.layoutWith r₁ = .ok layout → ty.layoutWith r₂ = .ok layout
  | .field, _, h => by simp only [Ty.layoutWith] at h ⊢; exact h
  | .ptr _, _, h => by simp only [Ty.layoutWith] at h ⊢; exact h
  | .enum name, _, h => by simp only [Ty.layoutWith] at h ⊢; exact hmono name _ h
  | .tuple items, _, h => by
      unfold Ty.layoutWith at h ⊢
      obtain ⟨ls, hls, hret⟩ := except_bind_ok.mp h
      obtain rfl := except_pure_ok.mp hret
      have hls' : items.mapM (Ty.layoutWith r₂) = .ok ls :=
        mapM_ok_mono (fun t ht _ hl => layoutWith_ok_mono hmono t hl) hls
      simp [hls', bind, Except.bind, pure, Except.pure]
termination_by ty => sizeOf ty
decreasing_by
  simp_wf
  have h := List.sizeOf_lt_of_mem ht
  omega

private theorem expand_mono {decls : Declarations} :
    ∀ {d₁ d₂ : Nat}, d₁ ≤ d₂ → ∀ {ty : Ty} {layout : Layout},
      decls.expand d₁ ty = .ok layout → decls.expand d₂ ty = .ok layout
  | 0, 0, _, _, _, h => h
  | 0, _ + 1, _, ty, _, h =>
      layoutWith_ok_mono (fun _ _ he => by cases he) ty h
  | _ + 1, 0, hle, _, _, _ => by omega
  | d₁ + 1, d₂ + 1, hle, ty, _, h => by
      refine layoutWith_ok_mono (fun name _ he => ?_) ty h
      cases hfind : decls.findEnum? name with
      | none => simp [hfind] at he
      | some decl =>
          simp only [hfind] at he ⊢
          obtain ⟨cs, hcs, hret⟩ := except_bind_ok.mp he
          obtain rfl := except_pure_ok.mp hret
          have hcs' : decl.constructors.mapM (fun ctor => do
              return (ctor.name, Layout.tuple (← ctor.fields.mapM (decls.expand d₂)))) = .ok cs :=
            mapM_ok_mono (fun c _ _ hp => by
              obtain ⟨fs, hfs, hpr⟩ := except_bind_ok.mp hp
              obtain rfl := except_pure_ok.mp hpr
              have hfs' := mapM_ok_mono
                (fun _ _ _ hx => expand_mono (Nat.le_of_succ_le_succ hle) hx) hfs
              rw [hfs']; rfl) hcs
          rw [hcs']; rfl

private theorem expand_tuple (decls : Declarations) (depth : Nat) (items : List Ty)
    {ls : List Layout} (h : items.mapM (decls.expand depth) = .ok ls) :
    decls.expand depth (.tuple items) = .ok (.tuple ls) := by
  cases depth with
  | zero =>
      have h' : items.mapM (Ty.layoutWith fun name => .error (.inlineRecursion name)) = .ok ls := h
      simp only [Declarations.expand, Ty.layoutWith]
      rw [h']; rfl
  | succ d =>
      simp only [Declarations.expand, Ty.layoutWith]
      change (items.mapM (decls.expand (d + 1)) >>= fun x => pure (Layout.tuple x)) = .ok (.tuple ls)
      rw [h]; rfl

mutual
  private def tyWidthWith (enumWidths : Std.HashMap String Nat) : Ty → Option Nat
    | .field | .ptr _ => some 1
    | .tuple items => tyListWidthWith enumWidths items 0
    | .enum name => enumWidths[name]?
  termination_by ty => sizeOf ty

  private def tyListWidthWith (enumWidths : Std.HashMap String Nat) : List Ty → Nat → Option Nat
    | [], w => some w
    | t :: ts, w => do
        let tw ← tyWidthWith enumWidths t
        tyListWidthWith enumWidths ts (w + tw)
  termination_by ts _ => sizeOf ts
end

private def ctorsWidthWith (enumWidths : Std.HashMap String Nat) :
    List ConstructorDecl → Nat → Option Nat
  | [], mx => some mx
  | c :: cs, mx => do
      let cw ← tyListWidthWith enumWidths c.fields 0
      ctorsWidthWith enumWidths cs (max mx cw)

private def computeEnumWidthsStep (enumMap : Std.HashMap String EnumDecl)
    (decls : Declarations) (m : Std.HashMap String Nat) :
    Std.HashMap String Nat × Bool :=
  decls.foldl (init := (m, false)) fun (w, ch) decl =>
    if w.contains decl.name then (w, ch)
    else match enumMap[decl.name]? with
    | some found =>
        match ctorsWidthWith m found.constructors 0 with
        | some maxPayload =>
            (w.insert decl.name (Layout.tagWidth found.constructors.length + maxPayload), true)
        | none => (w, ch)
    | none => (w, ch)

private def computeEnumWidthsPass (enumMap : Std.HashMap String EnumDecl)
    (decls : Declarations) : Nat → Std.HashMap String Nat → Std.HashMap String Nat
  | 0, m => m
  | fuel' + 1, m =>
      let (next, changed) := computeEnumWidthsStep enumMap decls m
      if changed then computeEnumWidthsPass enumMap decls fuel' next else next

private def computeEnumWidths (enumMap : Std.HashMap String EnumDecl)
    (decls : Declarations) : Std.HashMap String Nat :=
  computeEnumWidthsPass enumMap decls (decls.length + 1) {}

private def EnumWidthsValid (decls : Declarations) (depth : Nat)
    (m : Std.HashMap String Nat) : Prop :=
  ∀ name w, m[name]? = some w →
    ∃ layout : Layout, decls.expand depth (.enum name) = .ok layout ∧ layout.width = w

mutual
  private theorem tyWidthWith_sound {decls : Declarations} {depth : Nat}
      {m : Std.HashMap String Nat} (hm : EnumWidthsValid decls depth m)
      {ty : Ty} {w : Nat} (h : tyWidthWith m ty = some w) :
      ∃ layout : Layout, decls.expand depth ty = .ok layout ∧ layout.width = w := by
    cases ty with
    | field =>
        simp only [tyWidthWith, Option.some.injEq] at h
        subst h
        refine ⟨.field, ?_, by simp [Layout.width]⟩
        cases depth <;> simp [Declarations.expand, Ty.layoutWith]
    | ptr target =>
        simp only [tyWidthWith, Option.some.injEq] at h
        subst h
        refine ⟨.ptr target, ?_, by simp [Layout.width]⟩
        cases depth <;> simp [Declarations.expand, Ty.layoutWith]
    | tuple items =>
        simp only [tyWidthWith] at h
        obtain ⟨ls, hls, hw⟩ := tyListWidthWith_sound hm h
        exact ⟨.tuple ls, expand_tuple decls depth items hls, by simpa [Layout.width] using hw.symm⟩
    | enum name =>
        simp only [tyWidthWith] at h
        exact hm name w h
  termination_by sizeOf ty

  private theorem tyListWidthWith_sound {decls : Declarations} {depth : Nat}
      {m : Std.HashMap String Nat} (hm : EnumWidthsValid decls depth m)
      {ts : List Ty} {w0 w : Nat} (h : tyListWidthWith m ts w0 = some w) :
      ∃ ls : List Layout, ts.mapM (decls.expand depth) = .ok ls ∧
        w = w0 + (ls.map Layout.width).sum := by
    cases ts with
    | nil =>
        simp only [tyListWidthWith, Option.some.injEq] at h
        subst h
        exact ⟨[], rfl, by simp⟩
    | cons t ts =>
        simp only [tyListWidthWith, bind, Option.bind] at h
        cases ht : tyWidthWith m t with
        | none => simp [ht] at h
        | some tw =>
            simp only [ht] at h
            obtain ⟨l, hl, hlw⟩ := tyWidthWith_sound hm ht
            obtain ⟨ls, hls, hw⟩ := tyListWidthWith_sound hm h
            refine ⟨l :: ls, ?_, by simp [hw, hlw]; omega⟩
            simp [List.mapM_cons, hl, hls, bind, Except.bind, pure, Except.pure]
  termination_by sizeOf ts
end

private theorem ctorsWidthWith_sound {decls : Declarations} {depth : Nat}
    {m : Std.HashMap String Nat} (hm : EnumWidthsValid decls depth m)
    {ctors : List ConstructorDecl} {mx0 mx : Nat}
    (h : ctorsWidthWith m ctors mx0 = some mx) :
    ∃ cs : List (String × Layout),
      ctors.mapM (fun ctor => do
        return (ctor.name, Layout.tuple (← ctor.fields.mapM (decls.expand depth)))) = .ok cs ∧
      cs.length = ctors.length ∧
      mx = max mx0 ((cs.map fun c => c.2.width).foldr max 0) := by
  induction ctors generalizing mx0 with
  | nil =>
      simp only [ctorsWidthWith, Option.some.injEq] at h
      subst h
      exact ⟨[], rfl, rfl, by simp⟩
  | cons c cs ih =>
      simp only [ctorsWidthWith, bind, Option.bind] at h
      cases hf : tyListWidthWith m c.fields 0 with
      | none => simp [hf] at h
      | some cw =>
          simp only [hf] at h
          obtain ⟨fls, hfls, hcw⟩ := tyListWidthWith_sound hm hf
          obtain ⟨rest, hrest, hlen, hmx⟩ := ih h
          refine ⟨(c.name, .tuple fls) :: rest, ?_, by simp [hlen], ?_⟩
          · rw [List.mapM_cons, hfls, hrest]; rfl
          · simp only [List.map_cons, List.foldr_cons, Layout.width]
            simp only [Nat.zero_add] at hcw
            rw [hmx, hcw, Nat.max_assoc]

private theorem computeEnumWidthsStep_valid {decls : Declarations} {depth : Nat}
    {m : Std.HashMap String Nat} (hm : EnumWidthsValid decls depth m)
    (xs : List EnumDecl) {w : Std.HashMap String Nat} (ch0 : Bool)
    (hw : EnumWidthsValid decls (depth + 1) w) :
    EnumWidthsValid decls (depth + 1)
      (xs.foldl (init := (w, ch0)) fun (w, ch) decl =>
        if w.contains decl.name then (w, ch)
        else match (buildEnumMap decls)[decl.name]? with
        | some found =>
            match ctorsWidthWith m found.constructors 0 with
            | some maxPayload =>
                (w.insert decl.name (Layout.tagWidth found.constructors.length + maxPayload), true)
            | none => (w, ch)
        | none => (w, ch)).1 := by
  induction xs generalizing w ch0 with
  | nil => exact hw
  | cons decl rest ih =>
      simp only [List.foldl_cons]
      apply ih
      cases w.contains decl.name with
      | true =>
          dsimp only
          exact hw
      | false =>
          dsimp only
          cases hfind : (buildEnumMap decls)[decl.name]? with
          | none => exact hw
          | some found =>
              dsimp only
              cases hctors : ctorsWidthWith m found.constructors 0 with
              | none => exact hw
              | some maxPayload =>
                  dsimp only
                  intro name w' hget
                  change (w.insert decl.name
                    (Layout.tagWidth found.constructors.length + maxPayload))[name]? =
                    some w' at hget
                  rw [Std.HashMap.getElem?_insert] at hget
                  by_cases hnm : decl.name = name
                  · subst hnm
                    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
                    subst hget
                    rw [buildEnumMap_getElem?] at hfind
                    obtain ⟨cs, hcs, hlen, hmx⟩ := ctorsWidthWith_sound hm hctors
                    refine ⟨.enum decl.name cs, ?_, ?_⟩
                    · simp only [Declarations.expand, Ty.layoutWith, hfind]
                      rw [hcs]; rfl
                    · simp only [Layout.width, hlen]
                      simp only [Nat.zero_max] at hmx
                      rw [hmx]
                  · have hne : (decl.name == name) = false := beq_false_of_ne hnm
                    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hget
                    exact hw name w' hget

private theorem computeEnumWidths_valid (decls : Declarations) :
    EnumWidthsValid decls (decls.length + 1) (computeEnumWidths (buildEnumMap decls) decls) := by
  unfold computeEnumWidths
  suffices h : ∀ (fuel depth : Nat) (m : Std.HashMap String Nat),
      EnumWidthsValid decls depth m →
      EnumWidthsValid decls (depth + fuel) (computeEnumWidthsPass (buildEnumMap decls) decls fuel m) by
    have h0 := h (decls.length + 1) 0 {} (fun _ _ hget => by simp at hget)
    simpa only [Nat.zero_add] using h0
  intro fuel
  induction fuel with
  | zero => intro depth m hm; exact hm
  | succ fuel' ih =>
      intro depth m hm
      simp only [computeEnumWidthsPass]
      have hm1 : EnumWidthsValid decls (depth + 1) m := fun name w hget => by
        obtain ⟨l, hl, hw⟩ := hm name w hget
        exact ⟨l, expand_mono (Nat.le_succ depth) hl, hw⟩
      have hstep : EnumWidthsValid decls (depth + 1)
          (computeEnumWidthsStep (buildEnumMap decls) decls m).1 :=
        computeEnumWidthsStep_valid hm decls false hm1
      split
      · have hnext := ih (depth + 1) _ hstep
        simpa only [Nat.add_assoc, Nat.add_comm 1 fuel'] using hnext
      · intro name w hget
        obtain ⟨l, hl, hw⟩ := hstep name w hget
        exact ⟨l, expand_mono (by omega) hl, hw⟩

private def widthFast (decls : Declarations) (enumMap : Std.HashMap String EnumDecl)
    (enumWidths : Std.HashMap String Nat) (ty : Ty) : Option Nat :=
  if checkNamesFast enumMap ty then
    match tyWidthWith enumWidths ty with
    | some w => some w
    | none => (decls.layout ty).toOption.map Layout.width
  else
    none

private theorem widthFast_eq (decls : Declarations) (ty : Ty) :
    widthFast decls (buildEnumMap decls)
      (computeEnumWidths (buildEnumMap decls) decls) ty =
      (decls.layout ty).toOption.map Layout.width := by
  unfold widthFast
  by_cases hcn : checkNamesFast (buildEnumMap decls) ty = true
  · rw [if_pos hcn]
    have hnames : ty.checkNames decls = .ok () := (checkNamesFast_iff decls ty).mp hcn
    cases hinfo : tyWidthWith (computeEnumWidths (buildEnumMap decls) decls) ty with
    | none => rfl
    | some w =>
        obtain ⟨layout, hexp, hw⟩ := tyWidthWith_sound (computeEnumWidths_valid decls) hinfo
        have hlay : decls.layout ty = .ok layout := by
          simp [Declarations.layout, hnames, hexp, bind, Except.bind]
        simp [hlay, hw, Except.toOption]
  · rw [if_neg hcn]
    cases hchk : ty.checkNames decls with
    | ok u =>
        cases u
        exact absurd ((checkNamesFast_iff decls ty).mpr hchk) hcn
    | error _ =>
        simp [Declarations.layout, hchk, bind, Except.bind, Except.toOption]

instance (source : System F) : Decidable (Compatible source) := by
  let sigMap := buildSigMap source.chips
  let enumMap := buildEnumMap source.enums
  let enumWidths := computeEnumWidths enumMap source.enums
  letI (call : Send F) : Decidable (∀ target, source.findChip? call.channel = some target →
      (call.args.map shape, shape call.result) = signature target) :=
    match hsig : sigMap[call.channel]? with
    | none =>
        isTrue (by
          intro target hfind
          have hnone : (source.chips.find? (fun c => c.name == call.channel)).map signature = none := by
            simpa only [sigMap, buildSigMap_getElem?] using hsig
          change source.chips.find? (fun c => c.name == call.channel) = some target at hfind
          simp [hfind] at hnone)
    | some sig =>
        decidable_of_iff ((call.args.map shape, shape call.result) = sig) (by
          have hsome : (source.chips.find? (fun c => c.name == call.channel)).map signature = some sig := by
            simpa only [sigMap, buildSigMap_getElem?] using hsig
          cases hfind : source.chips.find? (fun c => c.name == call.channel) with
          | none => simp [hfind] at hsome
          | some target =>
              simp only [hfind, Option.map_some, Option.some.injEq] at hsome
              subst hsome
              simp [System.findChip?, hfind])
  letI (lookup : MemoryLookup F) : Decidable
      ((source.enums.layout lookup.value.type).toOption.map Layout.width =
        some lookup.value.words.length) :=
    decidable_of_iff
      (widthFast source.enums enumMap enumWidths lookup.value.type =
        some lookup.value.words.length)
      (by rw [widthFast_eq])
  unfold Compatible
  infer_instance

def memoryTypes (source : System F) : List Ty :=
  source.chips.flatMap fun c => c.memory.map (·.value.type)

def typedROM (source : System F) (rom : WidthROM F) : WireROM F :=
  rom.toWireROM source.enums (memoryTypes source)

def rawROM (rom : WidthROM F) : WireROM F :=
  ⟨rom.entries.map fun (address, words) => (address, pack words)⟩

@[simp] theorem mem_rawROM {rom : WidthROM F} {address : F} {words : List F} :
    (address, pack words) ∈ (rawROM rom).entries ↔ (address, words) ∈ rom.entries := by
  simp only [rawROM, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ws, member, rfl, equal⟩
    have same := congrArg WireValue.words equal
    change ws = words at same
    simpa only [same] using member
  · intro member; exact ⟨address, words, member, rfl, rfl⟩

theorem rawROM_valid {rom : WidthROM F} (valid : rom.Valid) : (rawROM rom).Valid := by
  rintro a ha b hb address types
  obtain ⟨⟨x, xs⟩, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨y, ys⟩, hy, rfl⟩ := List.mem_map.mp hb
  have lengths : xs.length = ys.length := by
    simp only [pack, Ty.tuple.injEq] at types
    simpa using congrArg List.length types
  have words := valid _ hx _ hy address lengths
  exact congrArg pack words

variable [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem send_message (source : System F) (call : Send F) (assignment : Var → F) :
    (send source call).message assignment = message source (call.message assignment) := by
  simp only [send, message, Send.message]
  split <;> simp_all [flatten, pack, WireValue.map, List.flatMap_map, List.map_flatMap]

omit [DecidableEq F] in
theorem chip_receive (source : System F) (original : Chip F) (row : Row F) :
    (chip source original).receive row = flatten (original.receive row) := by
  simp [chip, Chip.receive, flatten, pack, WireValue.map, List.flatMap_map,
    List.map_flatMap]

theorem chip_premises (source : System F) (original : Chip F) (row : Row F) :
    (chip source original).premises row = (original.premises row).map (message source) := by
  simp only [chip, Chip.premises, List.filterMap_map, List.map_filterMap, Function.comp_def]
  congr 1
  funext call
  have enabled : (send source call).enable = call.enable := by unfold send; split <;> rfl
  rw [enabled]
  split <;> simp [send_message]

omit [Field F] [DecidableEq F] in
@[simp] theorem chip_wellFormed (source : System F) (original : Chip F) :
    (chip source original).wellFormed = original.wellFormed := by
  have calls (call : Send F) : (send source call).inBounds original.numVars = call.inBounds original.numVars := by
    unfold send
    split <;> simp [Send.inBounds, pack]
  simp only [chip, Chip.wellFormed, pack, MemoryLookup.inBounds, memory, List.all_map,
    Function.comp_def, calls]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_flatMap]
  rfl

omit [DecidableEq F] in
theorem chip_validRow (source : System F) (compatible : Compatible source)
    {original : Chip F} (member : original ∈ source.chips) (rom : WidthROM F) (row : Row F) :
    (chip source original).ValidRow (rawROM rom) row ↔ original.ValidRow (typedROM source rom) row := by
  simp only [Chip.ValidRow, chip_wellFormed]
  change (_ ∧ _ ∧ _ ∧ ∀ lookup ∈ original.memory.map memory,
    lookup.Valid (rawROM rom) row.assignment) ↔ _
  simp only [List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  apply and_congr_right'; apply and_congr_right'; apply and_congr_right'
  apply forall_congr'
  intro lookup
  apply forall_congr'
  intro lookupMember
  have sized := compatible.2 original member lookup lookupMember
  have typeMember : lookup.value.type ∈ memoryTypes source :=
    List.mem_flatMap.mpr ⟨original, member, List.mem_map.mpr ⟨lookup, lookupMember, rfl⟩⟩
  simp only [MemoryLookup.Valid, memory]
  rw [pack_map, mem_rawROM]
  simp only [typedROM, WidthROM.mem_toWireROM, WireValue.map, List.length_map]
  simp only [typeMember, sized, and_true]

omit [Field F] [DecidableEq F] in
@[simp] theorem system_findChip (source : System F) (name : String) :
    (system source).findChip? name = (source.findChip? name).map (chip source) := by
  simp [system, System.findChip?, List.find?_map, chip, Function.comp_def]

omit [DecidableEq F] in
@[simp] theorem system_mapClaims (source : System F) : (system source).mapClaims = source.mapClaims := rfl

omit [DecidableEq F] in
theorem receive_shape (original : Chip F) (row : Row F) :
    messageShape (original.receive row) = signature original := by
  simp [messageShape, Chip.receive, signature, List.map_map, Function.comp_def]

omit [DecidableEq F] in
theorem send_shape (source : System F) (compatible : Compatible source)
    {original : Chip F} (member : original ∈ source.chips) {call : Send F} (present : call ∈ original.sends)
    {target : Chip F} (found : source.findChip? call.channel = some target) (assignment : Var → F) :
    messageShape (call.message assignment) = signature target := by
  simpa [messageShape, Send.message, List.map_map, Function.comp_def] using
    compatible.1 original member call present target found

def Signed (source : System F) (claim : Message F) : Prop :=
  ∀ target, source.findChip? claim.channel = some target → messageShape claim = signature target

theorem premise_signed (source : System F) (compatible : Compatible source)
    {original : Chip F} (member : original ∈ source.chips) (row : Row F)
    {claim : Message F} (required : claim ∈ original.premises row) : Signed source claim := by
  obtain ⟨call, present, equal⟩ := List.mem_filterMap.mp required
  unfold Chip.premises at required
  split at equal
  · cases equal
    exact fun target found => send_shape source compatible member present found row.assignment
  · cases equal

omit [Field F] [DecidableEq F] in
@[simp] theorem message_channel (source : System F) (claim : Message F) :
    (message source claim).channel = claim.channel := by
  unfold message; split <;> rfl

theorem derives_forward (source : System F) (compatible : Compatible source)
    (separated : ∀ claim, source.MapClaim claim → source.findChip? claim.channel = none)
    {rom : WidthROM F} {root : Message F}
    (derived : Derives source (typedROM source rom) root) :
    Derives (system source) (rawROM rom) (message source root) := by
  obtain ⟨tree⟩ := derived
  induction tree using Derivation.rec
    (motive_2 := fun messages _ => ∀ m ∈ messages, Derives (system source) (rawROM rom) (message source m)) with
  | node original row found valid children ih =>
      have named := System.findChip_name found
      have dynamicName : dynamic source original.name = true := by simp [dynamic, named, found]
      have conclusion : message source (original.receive row) = (chip source original).receive row := by
        rw [chip_receive]; simp [message, Chip.receive, dynamicName]
      rw [conclusion]
      apply (RuleInstance.node (chip source original) row (by simp [found])
        ((chip_validRow source compatible (List.mem_of_find?_eq_some found) rom row).mpr valid)).derives
      intro claim required
      rw [RuleInstance.premises, chip_premises] at required
      obtain ⟨old, member, rfl⟩ := List.mem_map.mp required
      exact ih old member
  | table member =>
      rename_i claim
      have unchanged : message source claim = claim := by simp [message, dynamic, separated _ member]
      rw [unchanged]
      exact ⟨.table member⟩
  | nil => simp_all
  | cons _ _ head tail =>
      rename_i claim member
      rcases List.mem_cons.mp member with rfl | member
      · exact head
      · exact tail claim member

/-- A physical proof can be interpreted separately at every original call
signature. Sharing a row never requires a runtime type discriminator. -/
theorem derives_backward (source : System F) (compatible : Compatible source)
    (separated : ∀ claim, source.MapClaim claim → source.findChip? claim.channel = none)
    {rom : WidthROM F} {root : Message F} (signed : Signed source root)
    (derived : Derives (system source) (rawROM rom) (message source root)) :
    Derives source (typedROM source rom) root := by
  obtain ⟨tree⟩ := derived
  have lift {m : Message F} (tree : Derivation (system source) (rawROM rom) m) :
      ∀ claim, Signed source claim → message source claim = m → Derives source (typedROM source rom) claim := by
    refine Derivation.rec
      (motive_1 := fun m _ => ∀ claim, Signed source claim → message source claim = m →
        Derives source (typedROM source rom) claim)
      (motive_2 := fun messages _ => ∀ m ∈ messages, ∀ claim, Signed source claim → message source claim = m →
        Derives source (typedROM source rom) claim) ?_ ?_ ?_ ?_ tree
    · intro next row found valid children ih claim signed same
      rw [system_findChip] at found
      obtain ⟨original, originalFound, rfl⟩ := Option.map_eq_some_iff.mp found
      have names : claim.channel = original.name := by
        simpa [Chip.receive, chip] using congrArg Message.channel same
      have foundClaim : source.findChip? claim.channel = some original := by
        rw [names, System.findChip_name originalFound]; exact originalFound
      have sameFlat : flatten claim = flatten (original.receive row) := by
        simpa only [message, dynamic, foundClaim, Option.isSome_some, ↓reduceIte, chip_receive] using same
      have equal : claim = original.receive row :=
        flatten_injective ((signed original foundClaim).trans (receive_shape original row).symm) sameFlat
      rw [equal]
      apply (RuleInstance.node original row originalFound
        ((chip_validRow source compatible (List.mem_of_find?_eq_some originalFound) rom row).mp valid)).derives
      intro required member
      apply ih (message source required) ?_ required
        (premise_signed source compatible (List.mem_of_find?_eq_some originalFound) row member) rfl
      rw [chip_premises]
      exact List.mem_map.mpr ⟨required, member, rfl⟩
    · intro m member claim _ same
      have names : claim.channel = m.channel := by simpa using congrArg Message.channel same
      have fixed : message source claim = claim := by
        simp [message, dynamic, names, separated m member]
      rw [fixed] at same
      exact ⟨same.symm ▸ .table member⟩
    · simp
    · intro head tail headTree tailTrees headIH tailIH m member claim signed same
      rcases List.mem_cons.mp member with rfl | member
      · exact headIH claim signed same
      · exact tailIH m member claim signed same
  exact lift tree root signed rfl

theorem derives_iff (source : System F) (compatible : Compatible source)
    (separated : ∀ claim, source.MapClaim claim → source.findChip? claim.channel = none)
    {rom : WidthROM F} {root : Message F} (signed : Signed source root) :
    Derives source (typedROM source rom) root ↔ Derives (system source) (rawROM rom) (message source root) :=
  ⟨derives_forward source compatible separated, derives_backward source compatible separated signed⟩

/-- Height-preserving backward transport of a physical derivation through type erasure. -/
theorem derives_bounded_backward (source : System F) (compatible : Compatible source)
    (separated : ∀ claim, source.MapClaim claim → source.findChip? claim.channel = none)
    {rom : WidthROM F} {bound : Nat} {root : Message F} (signed : Signed source root)
    (derived : DerivesBounded (system source) (rawROM rom) bound (message source root)) :
    DerivesBounded source (typedROM source rom) bound root := by
  obtain ⟨tree, hbound⟩ := derived
  have lift {m : Message F} (tree : Derivation (system source) (rawROM rom) m) :
      ∀ claim, Signed source claim → message source claim = m →
        DerivesBounded source (typedROM source rom) tree.height claim := by
    refine Derivation.rec
      (motive_1 := fun m t => ∀ claim, Signed source claim → message source claim = m →
        DerivesBounded source (typedROM source rom) t.height claim)
      (motive_2 := fun messages ts => ∀ m ∈ messages, ∀ claim, Signed source claim →
        message source claim = m → DerivesBounded source (typedROM source rom) ts.height claim)
      ?_ ?_ ?_ ?_ tree
    · intro next row found valid children ih claim signed same
      rw [system_findChip] at found
      obtain ⟨original, originalFound, rfl⟩ := Option.map_eq_some_iff.mp found
      have names : claim.channel = original.name := by
        simpa [Chip.receive, chip] using congrArg Message.channel same
      have foundClaim : source.findChip? claim.channel = some original := by
        rw [names, System.findChip_name originalFound]; exact originalFound
      have sameFlat : flatten claim = flatten (original.receive row) := by
        simpa only [message, dynamic, foundClaim, Option.isSome_some, ↓reduceIte, chip_receive] using same
      have equal : claim = original.receive row :=
        flatten_injective ((signed original foundClaim).trans (receive_shape original row).symm) sameFlat
      rw [equal]
      have premBounded : ∀ required ∈ original.premises row,
          DerivesBounded source (typedROM source rom) children.height required := by
        intro required member
        apply ih (message source required) ?_ required
          (premise_signed source compatible (List.mem_of_find?_eq_some originalFound) row member) rfl
        rw [chip_premises]
        exact List.mem_map.mpr ⟨required, member, rfl⟩
      obtain ⟨forest, hforest⟩ := derivations_bounded_iff.mpr premBounded
      exact ⟨.node original row originalFound
        ((chip_validRow source compatible (List.mem_of_find?_eq_some originalFound) rom row).mp valid)
        forest, Nat.add_le_add_right hforest 1⟩
    · intro m member claim _ same
      have names : claim.channel = m.channel := by simpa using congrArg Message.channel same
      have fixed : message source claim = claim := by
        simp [message, dynamic, names, separated m member]
      rw [fixed] at same
      cases same
      exact ⟨.table member, Nat.zero_le _⟩
    · simp
    · intro _ _ _ _ headIH tailIH m member claim signed same
      rcases List.mem_cons.mp member with rfl | member
      · exact (headIH claim signed same).mono (Nat.le_max_left _ _)
      · exact (tailIH m member claim signed same).mono (Nat.le_max_right _ _)
  exact (lift tree root signed rfl).mono hbound

end Aiur.Circuit.Erasure
