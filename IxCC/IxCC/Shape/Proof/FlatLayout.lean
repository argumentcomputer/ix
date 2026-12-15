import IxCC.Shape.FlatLayout

/-!
# Formal Soundness Proofs for Flat Value Layouts (`IxCC.Shape.Proof.FlatLayout`)

Proves (with zero `sorry` and standard axioms only):
1. `validateFlatLayout_sound`: every validated `FlatLayout` has strictly positive `stride`,
   `align ∈ {1, 2, 4, 8}`, `align ∣ stride`, `size ≤ stride`, counted-heap cell capacity fit,
   aligned in-bounds fields, and pairwise byte-range disjointness (`f_i.offset + f_i.size ≤ f_j.offset`
   for `i < j`).
2. `flattenLeaves_disjoint_aligned_inBounds`: every flattened scalar leaf `(off, atom)` emitted
   by `flattenLeaves` (across arbitrarily nested structs and inline `fixedArr` arrays) is aligned
   to `atom.bytes`, strictly within `[baseOff, baseOff + fl.stride)`, and pairwise byte-disjoint.
3. `flatCapOfClass_spec` & `flatCellWords_le_classWords`: exact payload fit for `tagFlatArray = 0x7F06`
   leaf cells across `Rt.Rc.Classes`.
4. `computeFlatLayout_valid` & `computeFlatEnv_valid`: every layout computed by `computeFlatLayout`
   or the bottom-up DAG resolver `computeFlatEnv` satisfies `validateFlatLayout`.
-/

set_option autoImplicit false

namespace IxCC.Shape

/-! ## 1. Alignment & Arithmetic Lemmas -/

theorem validAlign_iff (a : Nat) :
    validAlign a = true ↔ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 := by
  simp [validAlign, or_assoc]

theorem validAlign_pos {a : Nat} (h : validAlign a = true) : 0 < a := by
  rw [validAlign_iff] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem validAlign_le_eight {a : Nat} (h : validAlign a = true) : a ≤ 8 := by
  rw [validAlign_iff] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem validAlign_max {a b : Nat} (ha : validAlign a = true) (hb : validAlign b = true) :
    validAlign (max a b) = true := by
  rw [validAlign_iff] at ha hb ⊢
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> decide

theorem validAlign_dvd_of_le {a b : Nat} (ha : validAlign a = true) (hb : validAlign b = true)
    (hle : a ≤ b) : a ∣ b := by
  rw [validAlign_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> first | omega | decide

theorem alignUp_ge {n a : Nat} (ha : 0 < a) : n ≤ alignUp n a := by
  unfold alignUp
  have hne : (a == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hdm := Nat.div_add_mod (n + a - 1) a
  have hlt := Nat.mod_lt (n + a - 1) ha
  have hmul : ((n + a - 1) / a) * a = a * ((n + a - 1) / a) := Nat.mul_comm _ _
  omega

theorem alignUp_dvd {n a : Nat} (ha : 0 < a) : a ∣ alignUp n a := by
  unfold alignUp
  have hne : (a == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact Nat.dvd_mul_left a _

theorem FlatAtom.validAlign_bytes (a : FlatAtom) : validAlign a.bytes = true := by
  cases a with
  | word w => cases w <;> rfl
  | enum _ n =>
      simp only [bytes]
      split
      · rfl
      · split <;> rfl

theorem FlatAtom.bytes_pos (a : FlatAtom) : 0 < a.bytes :=
  validAlign_pos a.validAlign_bytes

/-! ## 2. `validateFlatLayout_sound` -/

private theorem validateFields_mem {env : List (Option FlatLayout)} {sz al idx prevEnd : Nat}
    {fs : List FlatField} (hv : validateFields env sz al idx prevEnd fs = true) :
    ∀ f ∈ fs,
      validAlign f.align = true ∧
      0 < f.size ∧
      f.align ∣ f.size ∧
      f.align ∣ f.offset ∧
      prevEnd ≤ f.offset ∧
      f.offset + f.size ≤ sz ∧
      f.align ≤ al ∧
      fieldTySizeAlign env f.ty = some (f.size, f.align) := by
  induction fs generalizing idx prevEnd with
  | nil => intro f hf; cases hf
  | cons f rest ih =>
      simp only [validateFields, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hval⟩, hpos⟩, hszMod⟩, hoffMod⟩, hprev⟩, hbound⟩, halLe⟩, hty⟩, hrest⟩ := hv
      intro g hg
      rw [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨hval, hpos, Nat.dvd_of_mod_eq_zero hszMod, Nat.dvd_of_mod_eq_zero hoffMod,
          hprev, hbound, halLe, hty⟩
      · obtain ⟨gv, gpos, gszd, goffd, gprev, gbound, galLe, gty⟩ := ih hrest g hg
        exact ⟨gv, gpos, gszd, goffd, by omega, gbound, galLe, gty⟩

private theorem validateFields_ordered {env : List (Option FlatLayout)} {sz al idx prevEnd : Nat}
    {fs : List FlatField} (hv : validateFields env sz al idx prevEnd fs = true) :
    ∀ (i j : Nat) (hi : i < fs.length) (hj : j < fs.length),
      i < j → fs[i].offset + fs[i].size ≤ fs[j].offset := by
  induction fs generalizing idx prevEnd with
  | nil => intro i _ hi; simp at hi
  | cons f rest ih =>
      simp only [validateFields, Bool.and_eq_true] at hv
      obtain ⟨_, hrest⟩ := hv
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              have hj' : j' < rest.length := by simp at hj; omega
              have hmem : rest[j'] ∈ rest := List.getElem_mem hj'
              have hspec := validateFields_mem hrest rest[j'] hmem
              simpa using hspec.2.2.2.2.1
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              have hi' : i' < rest.length := by simp at hi; omega
              have hj' : j' < rest.length := by simp at hj; omega
              exact ih hrest i' j' hi' hj' (by omega)

/-- **Validator Soundness (`validateFlatLayout_sound`)**:
every layout accepted by `validateFlatLayout` has strictly positive `stride`, valid natural
alignment `∈ {1, 2, 4, 8}`, `align ∣ stride`, `size ≤ stride`, counted-heap cell capacity fit,
aligned in-bounds fields, and pairwise byte-range disjointness. -/
theorem validateFlatLayout_sound {env : List (Option FlatLayout)} {fl : FlatLayout}
    (hv : validateFlatLayout env fl = true) :
    0 < fl.stride ∧
    (fl.align = 1 ∨ fl.align = 2 ∨ fl.align = 4 ∨ fl.align = 8) ∧
    fl.align ∣ fl.stride ∧
    fl.size ≤ fl.stride ∧
    1 + (fl.stride + 7) / 8 ≤ Rt.Rc.maxCellWords ∧
    (∀ f ∈ fl.fields, f.align ∣ f.offset ∧ 0 < f.size ∧ f.offset + f.size ≤ fl.size) ∧
    (∀ (i j : Nat) (hi : i < fl.fields.length) (hj : j < fl.fields.length),
      i < j → fl.fields[i].offset + fl.fields[i].size ≤ fl.fields[j].offset) := by
  simp only [validateFlatLayout, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨_, hval⟩, hszPos⟩, hle⟩, hstrEq⟩, hcap⟩, hfs⟩ := hv
  have halPos := validAlign_pos hval
  have hdvd : fl.align ∣ fl.stride := by rw [hstrEq]; exact alignUp_dvd halPos
  refine ⟨by omega, (validAlign_iff fl.align).mp hval, hdvd, hle, hcap, ?_, ?_⟩
  · intro f hf
    have hspec := validateFields_mem hfs f hf
    exact ⟨hspec.2.2.2.1, hspec.2.1, hspec.2.2.2.2.2.1⟩
  · exact validateFields_ordered hfs

/-! ## 3. `fieldTySizeAlign` Invariants & `flattenLeaves_disjoint_aligned_inBounds` -/

theorem fieldTySizeAlign_spec {env : List (Option FlatLayout)}
    (henv : ∀ (d : Nat) fl', env[d]? = some (some fl') → validateFlatLayout env fl' = true) :
    ∀ {ty : FlatFieldTy} {sz al : Nat},
      fieldTySizeAlign env ty = some (sz, al) →
      validAlign al = true ∧ 0 < sz ∧ al ∣ sz
  | .atom a, sz, al, h => by
      simp only [fieldTySizeAlign] at h
      split at h
      · cases h
        exact ⟨a.validAlign_bytes, a.bytes_pos, Nat.dvd_refl _⟩
      · cases h
  | .nested d, sz, al, h => by
      simp only [fieldTySizeAlign] at h
      cases hget : env[d]? with
      | none => simp [hget] at h
      | some opt =>
          cases opt with
          | none => simp [hget] at h
          | some fl =>
              simp only [hget, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hv := henv d fl hget
              have hs := validateFlatLayout_sound hv
              exact ⟨(validAlign_iff fl.align).mpr hs.2.1, hs.1, hs.2.2.1⟩
  | .fixedArr elem len, sz, al, h => by
      simp only [fieldTySizeAlign] at h
      by_cases hlen : (len == 0) = true
      · simp [hlen] at h
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
        have hlenPos : 0 < len := by
          have : len ≠ 0 := by intro hz; simp [hz] at hlen
          omega
        cases he : fieldTySizeAlign env elem with
        | none => simp [he] at h
        | some p =>
            obtain ⟨esz, eal⟩ := p
            simp only [he, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hval, hpos, hdvd⟩ := fieldTySizeAlign_spec henv he
            exact ⟨hval, Nat.mul_pos hpos hlenPos, Nat.dvd_mul_right_of_dvd hdvd len⟩

/-- Range-bounded, aligned, pairwise byte-disjoint scalar leaves predicate. -/
private def LeavesOk (lo hi : Nat) (leaves : List (Nat × FlatAtom)) : Prop :=
  (∀ p ∈ leaves, p.2.bytes ∣ p.1 ∧ lo ≤ p.1 ∧ p.1 + p.2.bytes ≤ hi) ∧
  (∀ (i j : Nat) (hiLt : i < leaves.length) (hjLt : j < leaves.length),
    i < j → leaves[i].1 + leaves[i].2.bytes ≤ leaves[j].1)

private theorem LeavesOk.nil (lo hi : Nat) : LeavesOk lo hi [] := by
  refine ⟨?_, ?_⟩
  · intro _ h; cases h
  · intro _ _ hiLt _ _; simp at hiLt

private theorem LeavesOk.singleton {off lo hi : Nat} {a : FlatAtom}
    (hdvd : a.bytes ∣ off) (hlo : lo ≤ off) (hhi : off + a.bytes ≤ hi) :
    LeavesOk lo hi [(off, a)] := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨hdvd, hlo, hhi⟩
  · intro i j hiLt hjLt hij
    simp at hiLt hjLt
    omega

private theorem LeavesOk.weaken {lo lo' hi hi' : Nat} {xs : List (Nat × FlatAtom)}
    (h : LeavesOk lo hi xs) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : LeavesOk lo' hi' xs := by
  refine ⟨?_, h.2⟩
  intro p hp
  obtain ⟨hd, hlo, hhi⟩ := h.1 p hp
  exact ⟨hd, Nat.le_trans h1 hlo, Nat.le_trans hhi h2⟩

private theorem LeavesOk.append {lo mid hi : Nat} {xs ys : List (Nat × FlatAtom)}
    (hx : LeavesOk lo mid xs) (hy : LeavesOk mid hi ys) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    LeavesOk lo hi (xs ++ ys) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨hd, hlo, hhi⟩ := hx.1 p hp
      exact ⟨hd, hlo, Nat.le_trans hhi h2⟩
    · obtain ⟨hd, hlo, hhi⟩ := hy.1 p hp
      exact ⟨hd, Nat.le_trans h1 hlo, hhi⟩
  · intro i j hiLt hjLt hij
    by_cases hiX : i < xs.length
    · by_cases hjX : j < xs.length
      · rw [List.getElem_append_left hiX, List.getElem_append_left hjX]
        exact hx.2 i j hiX hjX hij
      · have hjGe : xs.length ≤ j := Nat.le_of_not_lt hjX
        have hjY : j - xs.length < ys.length := by
          rw [List.length_append] at hjLt; omega
        rw [List.getElem_append_left hiX, List.getElem_append_right hjGe]
        have hxB := (hx.1 xs[i] (List.getElem_mem hiX)).2.2
        have hyB := (hy.1 ys[j - xs.length] (List.getElem_mem hjY)).2.1
        exact Nat.le_trans hxB hyB
    · have hiGe : xs.length ≤ i := Nat.le_of_not_lt hiX
      have hjGe : xs.length ≤ j := by omega
      have hiY : i - xs.length < ys.length := by
        rw [List.length_append] at hiLt; omega
      have hjY : j - xs.length < ys.length := by
        rw [List.length_append] at hjLt; omega
      rw [List.getElem_append_right hiGe, List.getElem_append_right hjGe]
      exact hy.2 (i - xs.length) (j - xs.length) hiY hjY (by omega)

private theorem flattenRepeat_ok {elemFn : Nat → List (Nat × FlatAtom)}
    {elemSz elemAl : Nat}
    (helemDvd : elemAl ∣ elemSz)
    (helemOk : ∀ off, elemAl ∣ off → LeavesOk off (off + elemSz) (elemFn off)) :
    ∀ (k curOff : Nat), elemAl ∣ curOff →
      LeavesOk curOff (curOff + elemSz * k)
        (flattenRepeat elemFn elemSz k curOff)
  | 0, curOff, _ => by
      simpa [flattenRepeat] using LeavesOk.nil curOff curOff
  | k + 1, curOff, hcur => by
      unfold flattenRepeat
      have hhead := helemOk curOff hcur
      have hnextDvd : elemAl ∣ curOff + elemSz := Nat.dvd_add hcur helemDvd
      have htail := flattenRepeat_ok helemDvd helemOk k (curOff + elemSz) hnextDvd
      have hmid : curOff + elemSz + elemSz * k = curOff + elemSz * (k + 1) := by
        rw [Nat.mul_succ]; omega
      rw [hmid] at htail
      exact LeavesOk.append hhead htail (Nat.le_add_right curOff elemSz) (by rw [Nat.mul_succ]; omega)

private theorem flattenFieldTyAux_ok {env : List (Option FlatLayout)}
    {recNested : Nat → Nat → List (Nat × FlatAtom)}
    (henv : ∀ (d : Nat) fl', env[d]? = some (some fl') → validateFlatLayout env fl' = true)
    (hrec : ∀ off d fl, env[d]? = some (some fl) → fl.align ∣ off →
      LeavesOk off (off + fl.stride) (recNested off d)) :
    ∀ {ty : FlatFieldTy} {baseOff sz al : Nat},
      fieldTySizeAlign env ty = some (sz, al) →
      al ∣ baseOff →
      LeavesOk baseOff (baseOff + sz) (flattenFieldTyAux env recNested baseOff ty)
  | .atom a, baseOff, sz, al, hty, hbase => by
      simp only [fieldTySizeAlign] at hty
      split at hty
      · cases hty
        exact LeavesOk.singleton hbase (Nat.le_refl _) (Nat.le_refl _)
      · cases hty
  | .nested d, baseOff, sz, al, hty, hbase => by
      simp only [fieldTySizeAlign] at hty
      cases hget : env[d]? with
      | none => simp [hget] at hty
      | some opt =>
          cases opt with
          | none => simp [hget] at hty
          | some fl =>
              simp only [hget, Option.some.injEq, Prod.mk.injEq] at hty
              obtain ⟨rfl, rfl⟩ := hty
              exact hrec baseOff d fl hget hbase
  | .fixedArr elem len, baseOff, sz, al, hty, hbase => by
      simp only [fieldTySizeAlign] at hty
      by_cases hlen : (len == 0) = true
      · simp [hlen] at hty
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hty
        cases he : fieldTySizeAlign env elem with
        | none => simp [he] at hty
        | some p =>
            obtain ⟨esz, eal⟩ := p
            simp only [he, Option.some.injEq, Prod.mk.injEq] at hty
            obtain ⟨rfl, rfl⟩ := hty
            obtain ⟨_, _, hedvd⟩ := fieldTySizeAlign_spec henv he
            simp only [flattenFieldTyAux, he]
            exact flattenRepeat_ok hedvd
              (fun off hoff => flattenFieldTyAux_ok henv hrec he hoff) len baseOff hbase

private theorem flattenFieldsStep_ok {env : List (Option FlatLayout)}
    {recNested : Nat → Nat → List (Nat × FlatAtom)}
    (henv : ∀ (d : Nat) fl', env[d]? = some (some fl') → validateFlatLayout env fl' = true)
    (hrec : ∀ off d fl, env[d]? = some (some fl) → fl.align ∣ off →
      LeavesOk off (off + fl.stride) (recNested off d))
    {sz al : Nat} (hal : validAlign al = true) :
    ∀ {idx prevEnd baseOff : Nat} {fs : List FlatField},
      al ∣ baseOff →
      prevEnd ≤ sz →
      validateFields env sz al idx prevEnd fs = true →
      LeavesOk (baseOff + prevEnd) (baseOff + sz)
        (fs.flatMap fun f => flattenFieldTyAux env recNested (baseOff + f.offset) f.ty)
  | _, prevEnd, baseOff, [], _, _, _ => by
      simpa using LeavesOk.nil (baseOff + prevEnd) (baseOff + sz)
  | idx, prevEnd, baseOff, f :: rest, hbase, hprevLe, hv => by
      simp only [validateFields, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hval⟩, _⟩, _⟩, hoffMod⟩, hprev⟩, hbound⟩, halLe⟩, hty⟩, hrest⟩ := hv
      have hfalDvdAl : f.align ∣ al := validAlign_dvd_of_le hval hal halLe
      have hfalDvdBase : f.align ∣ baseOff := Nat.dvd_trans hfalDvdAl hbase
      have hfalDvdOff : f.align ∣ f.offset := Nat.dvd_of_mod_eq_zero hoffMod
      have hfalDvdSum : f.align ∣ baseOff + f.offset := Nat.dvd_add hfalDvdBase hfalDvdOff
      have hhead := flattenFieldTyAux_ok henv hrec hty hfalDvdSum
      have hhead' : LeavesOk (baseOff + prevEnd) (baseOff + (f.offset + f.size))
          (flattenFieldTyAux env recNested (baseOff + f.offset) f.ty) :=
        LeavesOk.weaken hhead (by omega) (by omega)
      have htail := flattenFieldsStep_ok henv hrec hal hbase hbound hrest
      simp only [List.flatMap_cons]
      exact LeavesOk.append hhead' htail (by omega) (by omega)

private theorem flattenFieldsFuel_ok {env : List (Option FlatLayout)}
    (henv : ∀ (d : Nat) fl', env[d]? = some (some fl') → validateFlatLayout env fl' = true) :
    ∀ (fuel : Nat) (fl : FlatLayout) (baseOff : Nat),
      validateFlatLayout env fl = true →
      fl.align ∣ baseOff →
      LeavesOk baseOff (baseOff + fl.stride) (flattenFieldsFuel env fuel baseOff fl.fields)
  | 0, fl, baseOff, _, _ => by
      simpa [flattenFieldsFuel] using LeavesOk.nil baseOff (baseOff + fl.stride)
  | fuel + 1, fl, baseOff, hfl, hbase => by
      have hfl' := hfl
      simp only [validateFlatLayout, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfl'
      obtain ⟨⟨⟨⟨⟨⟨_, hval⟩, _⟩, hle⟩, _⟩, _⟩, hfs⟩ := hfl'
      unfold flattenFieldsFuel
      have hrec : ∀ (off d : Nat) (fl' : FlatLayout), env[d]? = some (some fl') → fl'.align ∣ off →
          LeavesOk off (off + fl'.stride)
            (match env[d]? with
             | some (some fl'') => flattenFieldsFuel env fuel off fl''.fields
             | _ => []) := by
        intro off d fl' hget hoff
        simp only [hget]
        exact flattenFieldsFuel_ok henv fuel fl' off (henv d fl' hget) hoff
      have hstep := flattenFieldsStep_ok henv hrec hval hbase (Nat.zero_le _) hfs
      exact LeavesOk.weaken hstep (by omega) (by omega)

/-- **Flattened Leaf Disjointness, Alignment & Bounds (`flattenLeaves_disjoint_aligned_inBounds`)**:
for any validated layout `fl` over a validated layout environment `env` and any aligned base
offset `baseOff`, every flattened scalar leaf `(off, atom)` produced by `flattenLeaves`
(including through arbitrarily nested structs and inline `fixedArr` arrays) is aligned to
`atom.bytes`, lies inside `[baseOff, baseOff + fl.stride)`, and all leaves are pairwise
byte-disjoint in strictly ascending offset order. -/
theorem flattenLeaves_disjoint_aligned_inBounds {env : List (Option FlatLayout)}
    {fl : FlatLayout} {baseOff : Nat}
    (henv : ∀ (d : Nat) fl', env[d]? = some (some fl') → validateFlatLayout env fl' = true)
    (hfl : validateFlatLayout env fl = true)
    (hbase : fl.align ∣ baseOff) :
    let leaves := flattenLeaves env fl baseOff
    (∀ p ∈ leaves, p.2.bytes ∣ p.1 ∧ baseOff ≤ p.1 ∧ p.1 + p.2.bytes ≤ baseOff + fl.stride) ∧
    (∀ (i j : Nat) (hi : i < leaves.length) (hj : j < leaves.length),
      i < j → leaves[i].1 + leaves[i].2.bytes ≤ leaves[j].1) :=
  flattenFieldsFuel_ok henv (env.length + 1) fl baseOff hfl hbase

/-! ## 4. Flat AoS Array Capacity Fit (`flatCapOfClass_spec`) -/

/-- **Flat AoS Payload Fit (`flatCapOfClass_spec`)**:
`flatCapOfClass stride cls` elements of `stride` bytes fit inside the `8 * (classWords cls - 3)`
payload bytes of a `tagFlatArray = 0x7F06` leaf cell. -/
theorem flatCapOfClass_spec {stride cls : Nat} (_hs : 0 < stride) :
    stride * flatCapOfClass stride cls ≤ 8 * (Rt.Rc.classWords cls - 3) := by
  unfold flatCapOfClass
  exact Nat.mul_div_le (8 * (Rt.Rc.classWords cls - 3)) stride

/-- Total header + payload words of a flat AoS cell of capacity `flatCapOfClass stride cls`
never exceed `Rt.Rc.classWords cls` (for any array size class with `3 ≤ classWords cls`). -/
theorem flatCellWords_le_classWords {stride cls : Nat} (hs : 0 < stride)
    (hcls : 3 ≤ Rt.Rc.classWords cls) :
    flatCellWords stride (flatCapOfClass stride cls) ≤ Rt.Rc.classWords cls := by
  have hfit := flatCapOfClass_spec (cls := cls) hs
  unfold flatCellWords
  omega

/-! ## 5. Calculator Soundness (`computeFlatLayout_valid` & `computeFlatEnv_valid`) -/

private theorem computeFieldsAux_spec {env : List (Option FlatLayout)}
    (henv : ∀ (d : Nat) fl', env[d]? = some (some fl') → validateFlatLayout env fl' = true) :
    ∀ {idx curOff maxAl : Nat} {tys : List FlatFieldTy} {fs : List FlatField} {endOff finalAl : Nat},
      validAlign maxAl = true →
      computeFieldsAux env idx curOff maxAl tys = some (fs, endOff, finalAl) →
      (tys.isEmpty = fs.isEmpty) ∧
      curOff ≤ endOff ∧
      (tys ≠ [] → curOff < endOff) ∧
      maxAl ≤ finalAl ∧
      validAlign finalAl = true ∧
      validateFields env endOff finalAl idx curOff fs = true
  | _, curOff, maxAl, [], fs, endOff, finalAl, hmaxAl, hc => by
      simp only [computeFieldsAux, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact ⟨rfl, Nat.le_refl _, fun h => absurd rfl h, Nat.le_refl _, hmaxAl, rfl⟩
  | idx, curOff, maxAl, ty :: rest, fs, endOff, finalAl, hmaxAl, hc => by
      simp only [computeFieldsAux] at hc
      cases hty : fieldTySizeAlign env ty with
      | none => simp [hty] at hc
      | some p =>
          obtain ⟨sz, al⟩ := p
          simp only [hty] at hc
          cases hrec : computeFieldsAux env (idx + 1) (alignUp curOff al + sz) (max maxAl al) rest with
          | none => simp [hrec] at hc
          | some r =>
              obtain ⟨restFs, endOff', finalAl'⟩ := r
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              obtain ⟨halVal, hszPos, hszDvd⟩ := fieldTySizeAlign_spec henv hty
              have hmaxVal' := validAlign_max hmaxAl halVal
              obtain ⟨_, hleEnd, _, hmaxLe, hfinalVal, hvRest⟩ :=
                computeFieldsAux_spec henv hmaxVal' hrec
              have halPos := validAlign_pos halVal
              have hoffGe := alignUp_ge (n := curOff) halPos
              have hoffDvd := alignUp_dvd (n := curOff) halPos
              refine ⟨rfl, by omega, fun _ => by omega, by omega, hfinalVal, ?_⟩
              simp only [validateFields, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, halVal⟩, hszPos⟩, Nat.mod_eq_zero_of_dvd hszDvd⟩,
                Nat.mod_eq_zero_of_dvd hoffDvd⟩, hoffGe⟩, hleEnd⟩, by omega⟩, hty⟩, hvRest⟩

/-- **Layout Calculator Soundness (`computeFlatLayout_valid`)**:
every layout returned by `computeFlatLayout env fieldTys` over a valid environment `env`
passes `validateFlatLayout env`. -/
theorem computeFlatLayout_valid {env : List (Option FlatLayout)}
    {fieldTys : List FlatFieldTy} {fl : FlatLayout}
    (henv : ∀ (d : Nat) fl', env[d]? = some (some fl') → validateFlatLayout env fl' = true)
    (hc : computeFlatLayout env fieldTys = some fl) :
    validateFlatLayout env fl = true := by
  unfold computeFlatLayout at hc
  by_cases hemp : fieldTys.isEmpty = true
  · simp [hemp] at hc
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hc
    cases haux : computeFieldsAux env 0 0 1 fieldTys with
    | none => simp [haux] at hc
    | some r =>
        obtain ⟨fs, sz, al⟩ := r
        simp only [haux] at hc
        split at hc
        · rename_i hcond
          cases hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨hstrPos, halVal⟩, hcap⟩ := hcond
          have hne : fieldTys ≠ [] := by
            intro hnil; subst hnil; simp at hemp
          obtain ⟨hempEq, _, hszPos, _, _, hvFs⟩ :=
            computeFieldsAux_spec henv (by rfl) haux
          have hfsNe : fs.isEmpty = false := by
            rw [← hempEq]; exact Bool.eq_false_iff.mpr hemp
          have hleStr : sz ≤ alignUp sz al := alignUp_ge (validAlign_pos halVal)
          simp only [validateFlatLayout, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨⟨⟨⟨⟨by simp [hfsNe], halVal⟩, hszPos hne⟩, hleStr⟩, trivial⟩, hcap⟩, hvFs⟩
        · cases hc

/-! ### Monotonicity & Full Bottom-Up DAG Resolver Soundness (`computeFlatEnv_valid`) -/

private def EnvSub (e₁ e₂ : List (Option FlatLayout)) : Prop :=
  ∀ (d : Nat) fl, e₁[d]? = some (some fl) → e₂[d]? = some (some fl)

private theorem fieldTySizeAlign_mono {e₁ e₂ : List (Option FlatLayout)} (hsub : EnvSub e₁ e₂) :
    ∀ {ty : FlatFieldTy} {p : Nat × Nat},
      fieldTySizeAlign e₁ ty = some p → fieldTySizeAlign e₂ ty = some p
  | .atom a, p, h => h
  | .nested d, p, h => by
      simp only [fieldTySizeAlign] at h ⊢
      cases hget : e₁[d]? with
      | none => simp [hget] at h
      | some opt =>
          cases opt with
          | none => simp [hget] at h
          | some fl =>
              simp only [hget] at h
              rw [hsub d fl hget]
              exact h
  | .fixedArr elem len, p, h => by
      simp only [fieldTySizeAlign] at h ⊢
      by_cases hlen : (len == 0) = true
      · simp [hlen] at h
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases he : fieldTySizeAlign e₁ elem with
        | none => simp [he] at h
        | some q =>
            simp only [he] at h
            rw [fieldTySizeAlign_mono hsub he]
            exact h

private theorem validateFields_mono_env {e₁ e₂ : List (Option FlatLayout)} (hsub : EnvSub e₁ e₂)
    {sz al : Nat} :
    ∀ {idx prevEnd : Nat} {fs : List FlatField},
      validateFields e₁ sz al idx prevEnd fs = true →
      validateFields e₂ sz al idx prevEnd fs = true
  | _, _, [], _ => rfl
  | idx, prevEnd, f :: rest, hv => by
      simp only [validateFields, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hty⟩, hrest⟩ := hv
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, fieldTySizeAlign_mono hsub hty⟩,
        validateFields_mono_env hsub hrest⟩

private theorem validateFlatLayout_mono_env {e₁ e₂ : List (Option FlatLayout)} (hsub : EnvSub e₁ e₂)
    {fl : FlatLayout} (hv : validateFlatLayout e₁ fl = true) :
    validateFlatLayout e₂ fl = true := by
  simp only [validateFlatLayout, Bool.and_eq_true] at hv ⊢
  exact ⟨hv.1, validateFields_mono_env hsub hv.2⟩

private theorem resolveEnvStep_length (datas : List FlatStructDecl) (env : List (Option FlatLayout)) :
    (resolveEnvStep datas env).length = datas.length := by
  simp [resolveEnvStep]

private theorem resolveEnvStep_sub {datas : List FlatStructDecl} {env : List (Option FlatLayout)}
    (hlen : env.length = datas.length) : EnvSub env (resolveEnvStep datas env) := by
  intro d fl hget
  have hd : d < datas.length := by
    have : d < env.length := by
      cases Nat.lt_or_ge d env.length with
      | inl h => exact h
      | inr h => simp [List.getElem?_eq_none h] at hget
    omega
  simp [resolveEnvStep, List.getElem?_map, List.getElem?_range hd, hget]

private theorem resolveEnvStep_valid {datas : List FlatStructDecl} {env : List (Option FlatLayout)}
    (hlen : env.length = datas.length)
    (henv : ∀ (d : Nat) fl, env[d]? = some (some fl) → validateFlatLayout env fl = true) :
    ∀ (d : Nat) fl, (resolveEnvStep datas env)[d]? = some (some fl) →
      validateFlatLayout (resolveEnvStep datas env) fl = true := by
  have hsub := resolveEnvStep_sub hlen
  intro d fl hget
  unfold resolveEnvStep at hget
  rw [List.getElem?_map] at hget
  cases hr : (List.range datas.length)[d]? with
  | none => simp [hr] at hget
  | some i =>
      obtain ⟨_, rfl⟩ : d < datas.length ∧ d = i := by
        by_cases hd : d < datas.length
        · rw [List.getElem?_range hd] at hr; cases hr; exact ⟨hd, rfl⟩
        · rw [List.getElem?_eq_none (by simp; omega)] at hr; cases hr
      simp only [hr, Option.map_some, Option.some.injEq] at hget
      cases he : env[d]? with
      | some opt =>
          cases opt with
          | some fl₀ =>
              simp only [he, Option.some.injEq] at hget
              subst hget
              exact validateFlatLayout_mono_env hsub (henv d fl₀ he)
          | none =>
              simp only [he] at hget
              cases hd : datas[d]? with
              | none => simp [hd] at hget
              | some decl =>
                  simp only [hd] at hget
                  exact validateFlatLayout_mono_env hsub (computeFlatLayout_valid henv hget)
      | none =>
          simp only [he] at hget
          cases hd : datas[d]? with
          | none => simp [hd] at hget
          | some decl =>
              simp only [hd] at hget
              exact validateFlatLayout_mono_env hsub (computeFlatLayout_valid henv hget)

private theorem resolveEnvAux_valid (datas : List FlatStructDecl) :
    ∀ (fuel : Nat) (env : List (Option FlatLayout)),
      env.length = datas.length →
      (∀ (d : Nat) fl, env[d]? = some (some fl) → validateFlatLayout env fl = true) →
      ∀ (d : Nat) fl, (resolveEnvAux datas fuel env)[d]? = some (some fl) →
        validateFlatLayout (resolveEnvAux datas fuel env) fl = true
  | 0, _, _, henv => henv
  | fuel + 1, env, hlen, henv =>
      resolveEnvAux_valid datas fuel (resolveEnvStep datas env)
        (resolveEnvStep_length datas env)
        (resolveEnvStep_valid hlen henv)

/-- **Bottom-Up DAG Resolver Soundness (`computeFlatEnv_valid`)**:
every layout resolved by `computeFlatEnv datas` passes `validateFlatLayout (computeFlatEnv datas)`. -/
theorem computeFlatEnv_valid (datas : List FlatStructDecl) :
    ∀ (d : Nat) fl, (computeFlatEnv datas)[d]? = some (some fl) →
      validateFlatLayout (computeFlatEnv datas) fl = true := by
  apply resolveEnvAux_valid datas datas.length (List.replicate datas.length none)
  · simp
  · intro d fl hget
    by_cases hd : d < datas.length
    · simp [hd] at hget
    · rw [List.getElem?_eq_none (by simp; omega)] at hget; cases hget

end IxCC.Shape
