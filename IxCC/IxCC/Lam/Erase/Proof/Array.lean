import IxCC.Lam.Erase.Proof.Forms
import IxCC.Lam.Erase.Proof.Word

/-! # Erasure's native array case

An `array` table entry (`Array.{mk, emptyWithCapacity, size, push, pop, getInternal, getD, set,
setIfInBounds}`) erases to native `Lam.Prim.arr` operations (`arrayPrimTerm`), and `Array.toList` /
`Array.casesOn` / `Array.rec` convert back to boxed `List` via `.prim (.arr .toList)`.

* `arrayPinsOk_of_B`: erasure's `Input.arrayPinsOkB` check decides `ArrayPinsOk`;
* `Val.ofList_asList` / `Val.asList_ofList`: Lam's `Val.ofList`/`Val.asList` round-trip;
* `vr_asList` / `vr_mkList` / `vr_asArray` / `vr_mkArray`: `VR` commutes with `List` and `Array`
  reading and construction;
* `arrToList_eval`: `.prim (.arr .toList)` recovers the list field of any `VR.arr` array value;
* `array_form`: F6a (`Src.fire (.array op)`) simulates `arrayPrimTerm` on all 9 supported array
  operations with zero clock overhead. -/

set_option autoImplicit false

namespace IxCC.Lam.Erase.Proof

open IxCC.Src (CId ArrayOp Levels)
open IxCC.Sem (Result SimUpTo)

/-! ## The pin check -/

/-- **The check erasure runs decides `ArrayPinsOk`.** -/
theorem arrayPinsOk_of_B {I : Input} (h : I.arrayPinsOkB = true) : ArrayPinsOk I := by
  unfold Input.arrayPinsOkB at h
  cases hMk : I.known.arrayMk with
  | none => rw [hMk] at h; cases h
  | some cMk =>
  cases hNil : I.known.listNil with
  | none => rw [hMk, hNil] at h; cases h
  | some cNil =>
  cases hCons : I.known.listCons with
  | none => rw [hMk, hNil, hCons] at h; cases h
  | some cCons =>
  cases hBf : I.known.boolFalse with
  | none => rw [hMk, hNil, hCons, hBf] at h; cases h
  | some bf =>
  cases hBt : I.known.boolTrue with
  | none => rw [hMk, hNil, hCons, hBf, hBt] at h; cases h
  | some bt =>
  rw [hMk, hNil, hCons, hBf, hBt] at h; dsimp only at h
  cases dMk : I.decl? cMk with
  | none => rw [dMk] at h; cases h
  | some declMk =>
    cases declMk with
    | ctor sfMk lvMk indArr cidxMk npMk nfMk tyMk =>
      cases cidxMk with | succ _ => rw [dMk] at h; cases h | zero =>
      cases npMk with | zero => rw [dMk] at h; cases h | succ npMk' =>
      cases npMk' with | succ _ => rw [dMk] at h; cases h | zero =>
      cases nfMk with | zero => rw [dMk] at h; cases h | succ nfMk' =>
      cases nfMk' with | succ _ => rw [dMk] at h; cases h | zero =>
      cases dNil : I.decl? cNil with
      | none => rw [dMk, dNil] at h; cases h
      | some declNil =>
        cases declNil with
        | ctor sfNil lvNil indList cidxNil npNil nfNil tyNil =>
          cases cidxNil with | succ _ => rw [dMk, dNil] at h; cases h | zero =>
          cases npNil with | zero => rw [dMk, dNil] at h; cases h | succ npNil' =>
          cases npNil' with | succ _ => rw [dMk, dNil] at h; cases h | zero =>
          cases nfNil with | succ _ => rw [dMk, dNil] at h; cases h | zero =>
          cases dCons : I.decl? cCons with
          | none => rw [dMk, dNil, dCons] at h; cases h
          | some declCons =>
            cases declCons with
            | ctor sfCons lvCons indList' cidxCons npCons nfCons tyCons =>
              cases cidxCons with | zero => rw [dMk, dNil, dCons] at h; cases h | succ cidxCons' =>
              cases cidxCons' with | succ _ => rw [dMk, dNil, dCons] at h; cases h | zero =>
              cases npCons with | zero => rw [dMk, dNil, dCons] at h; cases h | succ npCons' =>
              cases npCons' with | succ _ => rw [dMk, dNil, dCons] at h; cases h | zero =>
              cases nfCons with | zero => rw [dMk, dNil, dCons] at h; cases h | succ nfCons1 =>
              cases nfCons1 with | zero => rw [dMk, dNil, dCons] at h; cases h | succ nfCons2 =>
              cases nfCons2 with | succ _ => rw [dMk, dNil, dCons] at h; cases h | zero =>
              cases dBf : I.decl? bf with
              | none => rw [dMk, dNil, dCons, dBf] at h; cases h
              | some declBf =>
                cases declBf with
                | ctor sfBf lvBf indBf cidxBf npBf nfBf tyBf =>
                  cases cidxBf with | succ _ => rw [dMk, dNil, dCons, dBf] at h; cases h | zero =>
                  cases npBf with | succ _ => rw [dMk, dNil, dCons, dBf] at h; cases h | zero =>
                  cases nfBf with | succ _ => rw [dMk, dNil, dCons, dBf] at h; cases h | zero =>
                  cases dBt : I.decl? bt with
                  | none => rw [dMk, dNil, dCons, dBf, dBt] at h; cases h
                  | some declBt =>
                    cases declBt with
                    | ctor sfBt lvBt indBt cidxBt npBt nfBt tyBt =>
                      cases cidxBt with | zero => rw [dMk, dNil, dCons, dBf, dBt] at h; cases h | succ cidxBt' =>
                      cases cidxBt' with | succ _ => rw [dMk, dNil, dCons, dBf, dBt] at h; cases h | zero =>
                      cases npBt with | succ _ => rw [dMk, dNil, dCons, dBf, dBt] at h; cases h | zero =>
                      cases nfBt with | succ _ => rw [dMk, dNil, dCons, dBf, dBt] at h; cases h | zero =>
                      rw [dMk, dNil, dCons, dBf, dBt] at h
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at h
                      obtain ⟨hInd, hCtors, hNoArr, hNoList,
                        hKeptMk, hKeptC0, hKeptC1, hAlMk, hAlNil, hAlCons,
                        hNe1, hNe2, hNe3, hZ1, hS1, hZ2, hS2, hZ3, hS3,
                        hB1, hB2, hB3, hB4, hB5, hB6, hZ4, hS4, hZ5, hS5,
                        hNeBfBt, hResMk⟩ := h
                      subst hInd
                      have hRes : ∃ thm, I.resolve.get? cMk = some (.array .mk thm) := by
                        cases hr : I.resolve.get? cMk with
                        | none => rw [hr] at hResMk; cases hResMk
                        | some res =>
                          rw [hr] at hResMk
                          cases res with
                          | array op thm =>
                            cases op with
                            | mk => exact ⟨thm, rfl⟩
                            | _ => cases hResMk
                          | _ => cases hResMk
                      exact {
                        hMk := by simp [hMk]
                        hNil := by simp [hNil]
                        hCons := by simp [hCons]
                        hBf := by simp [hBf]
                        hBt := by simp [hBt]
                        dMk := ⟨sfMk, lvMk, tyMk, by simp [hMk, dMk]⟩
                        dNil := ⟨sfNil, lvNil, tyNil, by simp [hNil, dNil]⟩
                        dCons := ⟨sfCons, lvCons, tyCons, by simp [hNil, hCons, dNil, dCons]⟩
                        dBf := ⟨sfBf, lvBf, indBf, tyBf, by simp [hBf, dBf]⟩
                        dBt := ⟨sfBt, lvBt, indBt, tyBt, by simp [hBt, dBt]⟩
                        ctorsArr := by simpa [hMk, dMk] using hCtors
                        noUnboxArr := by simpa [hMk, dMk] using hNoArr
                        noUnboxList := by simpa [hNil, dNil] using hNoList
                        keptMk := by simpa [hMk] using hKeptMk
                        keptCons0 := by simpa [hCons] using hKeptC0
                        keptCons1 := by simpa [hCons] using hKeptC1
                        aliasMk := by simpa [hMk] using hAlMk
                        aliasNil := by simpa [hNil] using hAlNil
                        aliasCons := by simpa [hCons] using hAlCons
                        neMkNil := by simpa [hMk, hNil] using hNe1
                        neMkCons := by simpa [hMk, hCons] using hNe2
                        neNilCons := by simpa [hNil, hCons] using hNe3
                        neZeroMk := by simpa [hMk] using hZ1
                        neSuccMk := by simpa [hMk] using hS1
                        neZeroNil := by simpa [hNil] using hZ2
                        neSuccNil := by simpa [hNil] using hS2
                        neZeroCons := by simpa [hCons] using hZ3
                        neSuccCons := by simpa [hCons] using hS3
                        neBfMk := by simpa [hMk, hBf] using hB1
                        neBtMk := by simpa [hMk, hBt] using hB2
                        neBfNil := by simpa [hNil, hBf] using hB3
                        neBtNil := by simpa [hNil, hBt] using hB4
                        neBfCons := by simpa [hCons, hBf] using hB5
                        neBtCons := by simpa [hCons, hBt] using hB6
                        neZeroBf := by simpa [hBf] using hZ4
                        neSuccBf := by simpa [hBf] using hS4
                        neZeroBt := by simpa [hBt] using hZ5
                        neSuccBt := by simpa [hBt] using hS5
                        neBfBt := by simpa [hBf, hBt] using hNeBfBt
                        resMk := by simpa [hMk] using hRes
                      }
                    | _ => rw [dMk, dNil, dCons, dBf, dBt] at h; cases h
                | _ => rw [dMk, dNil, dCons, dBf] at h; cases h
            | _ => rw [dMk, dNil, dCons] at h; cases h
        | _ => rw [dMk, dNil] at h; cases h
    | _ => rw [dMk] at h; cases h

/-! ## `Val.ofList` / `Val.asList` and `Forall2` helpers -/

theorem Val.ofList_asList {nilK consK : Key.CtorKey} :
    ∀ {l' : Val} {xs' : List Val}, Val.asList nilK consK l' = some xs' →
      Val.ofList nilK consK xs' = l'
  | .con k [], xs', h => by
    simp only [Val.asList] at h
    split at h
    · next hk => cases h; subst hk; rfl
    · cases h
  | .con k [hd, tl], xs', h => by
    simp only [Val.asList] at h
    split at h
    · next hk =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨rest, htl, rfl⟩ := h
      subst hk
      simp only [Val.ofList, Val.ofList_asList htl]
    · cases h
  | .con _ [_], _, h | .con _ (_ :: _ :: _ :: _), _, h | .clos .., _, h | .lit _, _, h
  | .box, _, h => by simp [Val.asList] at h

theorem Val.asList_ofList {nilK consK : Key.CtorKey} :
    ∀ (xs' : List Val), Val.asList nilK consK (Val.ofList nilK consK xs') = some xs'
  | [] => by simp [Val.ofList, Val.asList]
  | x :: xs => by simp [Val.ofList, Val.asList, Val.asList_ofList xs]

theorem Forall2.dropLast {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Forall2 R xs ys → Forall2 R xs.dropLast ys.dropLast
  | [], [], .nil => .nil
  | [_], [_], .cons _ .nil => .nil
  | _ :: _ :: _, _ :: _ :: _, .cons h hr => .cons h (Forall2.dropLast hr)

theorem Forall2.set {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Forall2 R xs ys →
      ∀ (i : Nat) {a : α} {b : β}, R a b → Forall2 R (xs.set i a) (ys.set i b)
  | [], [], .nil, _, _, _, _ => .nil
  | _ :: _, _ :: _, .cons _ hr, 0, _, _, hab => .cons hab hr
  | _ :: _, _ :: _, .cons h hr, i + 1, _, _, hab => .cons h (Forall2.set hr i hab)

/-! ## Relating `Src` lists and arrays to `Lam` values -/

section Rel

variable {I : Input} {G : Key.GKey → GlobalId → Prop}

theorem vr_asList {p : Src.Program} (hk : p.known = I.known) (ha : I.hasArray = true)
    (hp : ArrayPinsOk I) :
    ∀ {l : Src.Value} {l' : Val} {xs : List Src.Value},
      p.asList? l = some xs → VR I G l l' →
      ∃ xs', Val.asList (.src hp.cNil) (.src hp.cCons) l' = some xs' ∧ Forall2 (VR I G) xs xs'
  | .con c ls [sα] [], l', xs, hl, hv => by
    unfold Src.Program.asList? at hl
    rw [hk, hp.hNil] at hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    split at hl
    · next hc =>
      obtain ⟨hcn, _⟩ := hc
      cases hcn; cases hl
      obtain ⟨_, _, _, hdNil⟩ := hp.dNil
      obtain ⟨_, hvr⟩ := hv.con_inv hdNil
      rcases hvr with ⟨_, _, hu, _⟩ | ⟨_, _, fs', rfl, hkr⟩ | ⟨_, _, hmk, _⟩
      · rw [hp.noUnboxList] at hu; cases hu
      · cases hkr
        refine ⟨[], ?_, .nil⟩
        simp only [Input.ctorKey, hp.aliasNil, Val.asList, ↓reduceIte]
      · rw [hp.hMk] at hmk; exact absurd (Option.some.inj hmk) hp.neMkNil
    · cases hl
  | .con c ls [sα] [hd, tl], l', xs, hl, hv => by
    unfold Src.Program.asList? at hl
    rw [hk, hp.hCons] at hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    split at hl
    · next hc =>
      obtain ⟨hcc, _⟩ := hc
      cases hcc
      simp only [Option.map_eq_some_iff] at hl
      obtain ⟨rest, htl, rfl⟩ := hl
      obtain ⟨_, _, _, hdCons⟩ := hp.dCons
      obtain ⟨_, hvr⟩ := hv.con_inv hdCons
      rcases hvr with ⟨_, _, hu, _⟩ | ⟨_, _, fs', rfl, hkr⟩ | ⟨_, _, hmk, _⟩
      · rw [hp.noUnboxList] at hu; cases hu
      · cases hkr with
        | drop hk0 => rw [hp.keptCons0] at hk0; cases hk0
        | kept _ hhd hkr1 =>
          cases hkr1 with
          | drop hk1 => rw [hp.keptCons1] at hk1; cases hk1
          | kept _ htlV hkr2 =>
            cases hkr2
            obtain ⟨xs', has', hfa⟩ := vr_asList hk ha hp htl htlV
            refine ⟨_ :: xs', ?_, .cons hhd hfa⟩
            simp only [Input.ctorKey, hp.aliasCons, Val.asList, ↓reduceIte, has', Option.map_some]
      · rw [hp.hMk] at hmk; exact absurd (Option.some.inj hmk) hp.neMkCons
    · cases hl
  | .con _ _ [] _, _, _, hl, _ | .con _ _ (_ :: _ :: _) _, _, _, hl, _
  | .con _ _ [_] [_], _, _, hl, _ | .con _ _ [_] (_ :: _ :: _ :: _), _, _, hl, _
  | .lit _, _, _, hl, _ | .str _, _, _, hl, _ | .irr .., _, _, hl, _
  | .clo .., _, _, hl, _ | .pap .., _, _, hl, _ => by
    simp [Src.Program.asList?] at hl

theorem vr_mkList {p : Src.Program} (hk : p.known = I.known) (ha : I.hasArray = true)
    (hp : ArrayPinsOk I) {sα : Src.Slot} :
    ∀ {xs : List Src.Value} {xs' : List Val} {l : Src.Value},
      Forall2 (VR I G) xs xs' → p.mkList? sα xs = some l →
      VR I G l (Val.ofList (.src hp.cNil) (.src hp.cCons) xs')
  | [], [], l, .nil, hm => by
    unfold Src.Program.mkList? at hm
    rw [hk, hp.hNil] at hm
    dsimp only [Bind.bind, Option.bind, Pure.pure] at hm
    cases hm
    obtain ⟨_, _, _, hdNil⟩ := hp.dNil
    have hkNil : I.ctorKey hp.cNil = .src hp.cNil := by simp [Input.ctorKey, hp.aliasNil]
    have hnil : VR I G (.con hp.cNil [0] [sα] []) (.con (I.ctorKey hp.cNil) []) :=
      VR.con hdNil rfl hp.noUnboxList (fun _ hmk => by
        rw [hp.hMk] at hmk; exact hp.neMkNil (Option.some.inj hmk)) .nil
    simpa only [Val.ofList, hkNil] using hnil
  | x :: xs, x' :: xs', l, .cons hx hrest, hm => by
    unfold Src.Program.mkList? at hm
    rw [hk, hp.hCons] at hm
    dsimp only [Bind.bind, Option.bind] at hm
    cases hm' : p.mkList? sα xs with
    | none => rw [hm'] at hm; cases hm
    | some tl =>
      rw [hm'] at hm
      dsimp only [Bind.bind, Option.bind, Pure.pure] at hm
      cases hm
      have htl := vr_mkList hk ha hp hrest hm'
      obtain ⟨_, _, _, hdCons⟩ := hp.dCons
      have hkCons : I.ctorKey hp.cCons = .src hp.cCons := by simp [Input.ctorKey, hp.aliasCons]
      have hcons : VR I G (.con hp.cCons [0] [sα] [x, tl])
          (.con (I.ctorKey hp.cCons) [x', Val.ofList (.src hp.cNil) (.src hp.cCons) xs']) :=
        VR.con hdCons rfl hp.noUnboxList (fun _ hmk => by
          rw [hp.hMk] at hmk; exact hp.neMkCons (Option.some.inj hmk))
          (.kept hp.keptCons0 hx (.kept hp.keptCons1 htl .nil))
      simpa only [Val.ofList, hkCons] using hcons

theorem vr_asArray {p : Src.Program} (hk : p.known = I.known) (ha : I.hasArray = true)
    (hp : ArrayPinsOk I) {a : Src.Value} {a' : Val} {xs : List Src.Value}
    (has : p.asArray? a = some xs) (hv : VR I G a a') :
    ∃ xs', a' = .con .arr xs' ∧ Forall2 (VR I G) xs xs' := by
  cases a with
  | con c ls ps fs =>
    cases ps with
    | cons sα ps' =>
      cases ps' with
      | nil =>
        cases fs with
        | cons l fs' =>
          cases fs' with
          | nil =>
            unfold Src.Program.asArray? at has
            rw [hk, hp.hMk] at has
            simp only [Bool.and_eq_true, beq_iff_eq] at has
            split at has
            · next hcond =>
              obtain ⟨hcmk, hls⟩ := hcond
              cases hcmk
              obtain ⟨_, _, _, hdMk⟩ := hp.dMk
              obtain ⟨_, hvr⟩ := hv.con_inv hdMk
              rcases hvr with ⟨_, _, hu, _⟩ | ⟨_, hna, _⟩ |
                ⟨_, _, _, _, _, l₁, l', xs', hlEq, rfl, hlV, hasL⟩
              · rw [hp.noUnboxArr] at hu; cases hu
              · exact absurd hp.hMk (hna ha)
              · cases hlEq
                obtain ⟨xs'', hasL'', hfa⟩ := vr_asList hk ha hp has hlV
                rw [hasL] at hasL''
                cases hasL''
                exact ⟨xs', rfl, hfa⟩
            · cases has
          | cons _ _ => simp [Src.Program.asArray?] at has
        | nil => simp [Src.Program.asArray?] at has
      | cons _ _ => simp [Src.Program.asArray?] at has
    | nil => simp [Src.Program.asArray?] at has
  | _ => simp [Src.Program.asArray?] at has

theorem vr_mkArray {p : Src.Program} (hk : p.known = I.known) (ha : I.hasArray = true)
    (hp : ArrayPinsOk I) {sα : Src.Slot} {xs : List Src.Value} {xs' : List Val} {a : Src.Value}
    (hxs : Forall2 (VR I G) xs xs') (hm : p.mkArray? sα xs = some a) :
    VR I G a (.con .arr xs') := by
  unfold Src.Program.mkArray? at hm
  rw [hk, hp.hMk] at hm
  dsimp only [Bind.bind, Option.bind] at hm
  cases hml : p.mkList? sα xs with
  | none => rw [hml] at hm; cases hm
  | some l =>
    rw [hml] at hm
    dsimp only [Bind.bind, Option.bind, Pure.pure] at hm
    cases hm
    have hl := vr_mkList hk ha hp hxs hml
    exact VR.arr ha hp hp.hMk rfl rfl hl (Val.asList_ofList xs')


/-- The towers `mapM (mkWord? .w64)` builds are related to their numbers' literals. -/
theorem vr_mapM_mkWord {p : Src.Program} (hk : p.known = I.known) (hu : WordUnboxAt I .w64) :
    ∀ {ns : List Nat} {ws : List Src.Value}, ns.mapM (p.mkWord? .w64) = some ws →
      Forall2 (VR I G) ws (ns.map fun n => Val.lit (.nat n))
  | [], ws, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact .nil
  | n :: ns, ws, h => by
    cases hw : p.mkWord? .w64 n with
    | none => simp [List.mapM_cons, hw] at h
    | some w =>
      cases hws : ns.mapM (p.mkWord? .w64) with
      | none => simp [List.mapM_cons, hw, hws] at h
      | some ws' =>
        simp only [List.mapM_cons, hw, hws, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        exact .cons (vr_mkWord hk hu hw) (vr_mapM_mkWord hk hu hws)

/-- Elements `asWord? .w64` reads as `ns` are related only to the literals of `ns`, which
`limbVals` reads back as limbs. -/
theorem vr_limbVals {p : Src.Program} (hk : p.known = I.known) (hu : WordUnboxAt I .w64) :
    ∀ {xs : List Src.Value} {xs' : List Val} {ns : List Nat}, Forall2 (VR I G) xs xs' →
      xs.mapM (p.asWord? .w64) = some ns → Src.ArrOp.limbVals Val.asNat xs' = some ns
  | [], [], ns, .nil, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | x :: xs, x' :: xs', ns, .cons hx hr, h => by
    cases hw : p.asWord? .w64 x with
    | none => simp [List.mapM_cons, hw] at h
    | some n =>
      cases hws : xs.mapM (p.asWord? .w64) with
      | none => simp [List.mapM_cons, hw, hws] at h
      | some ns' =>
        simp only [List.mapM_cons, hw, hws, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        have e := vr_word hk hu hw hx
        subst e
        have hlt : n < NatRep.limbBase := (asWord?_some hw).1
        simp [Src.ArrOp.limbVals, Val.asNat, vr_limbVals hk hu hr hws, hlt]
end Rel

/-! ## `Array.toList` and F6a simulation -/

namespace Setting

variable (S : Setting)

/-- Converting any `VR`-related `Array.mk` value with `.prim (.arr .toList)` recovers its
`VR`-related list field. -/
theorem arrToList_eval (ha : S.I.hasArray = true) (hp : ArrayPinsOk S.I) {c : CId} {ls : Levels}
    {ps : List Src.Slot} {l : Src.Value} {v' : Val} (hc : S.I.known.arrayMk = some c)
    (hv : VR S.I S.G (.con c ls ps [l]) v') :
    ∃ l', Lam.primResult S.L.known (.arr .toList) [v'] = .ok l' ∧ VR S.I S.G l l' := by
  rw [hp.hMk] at hc; cases hc
  obtain ⟨_, _, _, hdMk⟩ := hp.dMk
  obtain ⟨_, hvr⟩ := hv.con_inv hdMk
  rcases hvr with ⟨_, _, hu, _⟩ | ⟨_, hna, _⟩ |
    ⟨_, _, _, _, _, l₁, l', xs', hlEq, rfl, hlV, hasL⟩
  · rw [hp.noUnboxArr] at hu; cases hu
  · exact absurd hp.hMk (hna ha)
  · cases hlEq
    refine ⟨l', ?_, hlV⟩
    rw [Lam.primResult_arr, S.known]
    simp only [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, Input.lamKnown, ha, ↓reduceIte]
    rw [hp.hNil, hp.hCons]
    simp only [Option.map_some]
    rw [Val.ofList_asList hasL]

private theorem result_map_ok {α β : Type} (f : α → β) (a : α) :
    (Result.ok a).map f = .ok (f a) := rfl

private theorem evalList_nil (k : Nat) (ρ : Env) : Lam.evalList S.L k ρ [] = .ok [] := by
  simp [Lam.evalList]

private theorem evalList_cons (k : Nat) (ρ : Env) (t : Term) (ts : List Term) :
    Lam.evalList S.L k ρ (t :: ts) =
      (Lam.eval S.L k ρ t).bind fun v => (Lam.evalList S.L k ρ ts).map (v :: ·) := by
  rw [Lam.evalList]
  cases Lam.eval S.L k ρ t <;> try rfl
  simp only [Sem.Result.bind_ok]
  cases Lam.evalList S.L k ρ ts <;> rfl

/-- Evaluate `arrayPrimTerm` against `Src.Program.arrayValue` when the 3 argument terms evaluate
freely to values related to `vs`. -/
theorem array_value_sim (ha : S.I.hasArray = true) (hp : ArrayPinsOk S.I) {op : ArrayOp}
    (hw : op.isNatRep = true → S.I.wordUnboxAtB .w64 = true)
    {bt bf : CId} (hbf : S.I.known.boolFalse = some bf) (hbt : S.I.known.boolTrue = some bt)
    {v1 v2 v3 body : Term} (hbody : arrayPrimTerm bt bf op v1 v2 v3 = some body)
    {ls' : Levels} {sα : Src.Slot} {vs : List Src.Value} {ρ'' : Env} {m : Nat}
    {x1 x2 x3 : Val}
    (h1 : vs.length ≥ 1 → ∃ a, vs[0]? = some a ∧ VR S.I S.G a x1 ∧
      ∀ k, Lam.eval S.L k ρ'' v1 = .ok x1)
    (h2 : vs.length ≥ 2 → ∃ a, vs[1]? = some a ∧ VR S.I S.G a x2 ∧
      ∀ k, Lam.eval S.L k ρ'' v2 = .ok x2)
    (h3 : vs.length ≥ 3 → ∃ a, vs[2]? = some a ∧ VR S.I S.G a x3 ∧
      ∀ k, Lam.eval S.L k ρ'' v3 = .ok x3) :
    SimUpTo (VR S.I S.G) m (fun _ => S.p.arrayValue op ls' sα vs)
      (fun k => Lam.eval S.L k ρ'' body) := by
  have simStuck : ∀ {r : Result Src.Value} {e : Nat → Result Val},
      r = .stuck → SimUpTo (VR S.I S.G) m (fun _ => r) e := fun h =>
    (SimUpTo.stuck _).congr (fun _ => h) (fun _ => rfl)
  by_cases hls : ls' = [0]
  · subst hls
    have hK : S.L.known = S.I.lamKnown := S.known
    have hBfEq : bf = hp.bf := by rw [hp.hBf] at hbf; cases hbf; rfl
    have hBtEq : bt = hp.bt := by rw [hp.hBt] at hbt; cases hbt; rfl
    subst hBfEq; subst hBtEq
    cases op with
    | toLimbs | ofLimbs => exact simStuck (by simp [Src.Program.arrayValue, Src.Program.natRepValue])
    | mk =>
      simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
      cases vs with
      | cons l rest =>
        cases rest with
        | nil =>
          obtain ⟨a0, ha0, hv0, hev1⟩ := h1 (by simp)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0; subst ha0
          cases hl : S.p.asList? l with
          | none => exact simStuck (by simp [Src.Program.arrayValue, hl])
          | some xs =>
            obtain ⟨xs', hasL, hfa⟩ := vr_asList rfl ha hp hl hv0
            cases hm : S.p.mkArray? sα xs with
            | none => exact simStuck (by simp [Src.Program.arrayValue, hl, hm, Result.ofOption])
            | some arrV =>
              refine (SimUpTo.ok (vr_mkArray rfl ha hp hfa hm)).congr
                (fun _ => by simp [Src.Program.arrayValue, hl, hm, Result.ofOption]) fun k => ?_
              rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_nil,
                result_map_ok, Sem.Result.bind_ok, Lam.primResult_arr, hK]
              simp only [Src.ArrOp.eval, Lam.modelOf, Input.lamKnown, ha, ↓reduceIte]
              rw [hp.hNil, hp.hCons]
              simp only [Option.map_some, hasL]
        | cons _ _ => exact simStuck (by simp [Src.Program.arrayValue])
      | nil => exact simStuck (by simp [Src.Program.arrayValue])
    | emptyWithCapacity =>
      simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
      cases vs with
      | cons vc rest =>
        cases rest with
        | nil =>
          cases vc with
          | lit n =>
            obtain ⟨a0, ha0, hv0, hev1⟩ := h1 (by simp)
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0; subst ha0
            cases hv0
            cases hm : S.p.mkArray? sα [] with
            | none => exact simStuck (by simp [Src.Program.arrayValue, hm, Result.ofOption])
            | some arrV =>
              refine (SimUpTo.ok (vr_mkArray rfl ha hp .nil hm)).congr
                (fun _ => by simp [Src.Program.arrayValue, hm, Result.ofOption]) fun k => ?_
              rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_nil,
                result_map_ok, Sem.Result.bind_ok, Lam.primResult_arr]
              rfl
          | _ => exact simStuck (by simp [Src.Program.arrayValue])
        | cons _ _ => exact simStuck (by simp [Src.Program.arrayValue])
      | nil => exact simStuck (by simp [Src.Program.arrayValue])
    | size =>
      simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          obtain ⟨a0, ha0, hv0, hev1⟩ := h1 (by simp)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0; subst ha0
          cases has : S.p.asArray? a with
          | none => exact simStuck (by simp [Src.Program.arrayValue, has])
          | some xs =>
            obtain ⟨xs', rfl, hfa⟩ := vr_asArray rfl ha hp has hv0
            refine (SimUpTo.ok (VR.lit (n := xs.length))).congr
              (fun _ => by simp [Src.Program.arrayValue, has]) fun k => ?_
            rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_nil,
              result_map_ok, Sem.Result.bind_ok, Lam.primResult_arr]
            simp [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, hfa.length]
        | cons _ _ => exact simStuck (by simp [Src.Program.arrayValue])
      | nil => exact simStuck (by simp [Src.Program.arrayValue])
    | push =>
      simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
      cases vs with
      | cons a rest =>
        cases rest with
        | cons v rest' =>
          cases rest' with
          | nil =>
            obtain ⟨a0, ha0, hv0, hev1⟩ := h1 (by simp)
            obtain ⟨a1, ha1, hv1, hev2⟩ := h2 (by simp)
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0; subst ha0
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha1; subst ha1
            cases has : S.p.asArray? a with
            | none => exact simStuck (by simp [Src.Program.arrayValue, has])
            | some xs =>
              obtain ⟨xs', rfl, hfa⟩ := vr_asArray rfl ha hp has hv0
              cases hm : S.p.mkArray? sα (xs ++ [v]) with
              | none => exact simStuck (by simp [Src.Program.arrayValue, has, hm, Result.ofOption])
              | some arrV =>
                refine (SimUpTo.ok (vr_mkArray rfl ha hp (hfa.append (.cons hv1 .nil)) hm)).congr
                  (fun _ => by simp [Src.Program.arrayValue, has, hm, Result.ofOption]) fun k => ?_
                rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_cons, hev2,
                  Sem.Result.bind_ok, evalList_nil, result_map_ok, result_map_ok,
                  Sem.Result.bind_ok, Lam.primResult_arr]
                rfl
          | cons _ _ => exact simStuck (by simp [Src.Program.arrayValue])
        | nil => exact simStuck (by simp [Src.Program.arrayValue])
      | nil => exact simStuck (by simp [Src.Program.arrayValue])
    | pop =>
      simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          obtain ⟨a0, ha0, hv0, hev1⟩ := h1 (by simp)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0; subst ha0
          cases has : S.p.asArray? a with
          | none => exact simStuck (by simp [Src.Program.arrayValue, has])
          | some xs =>
            obtain ⟨xs', rfl, hfa⟩ := vr_asArray rfl ha hp has hv0
            cases hm : S.p.mkArray? sα xs.dropLast with
            | none => exact simStuck (by simp [Src.Program.arrayValue, has, hm, Result.ofOption])
            | some arrV =>
              refine (SimUpTo.ok (vr_mkArray rfl ha hp (Forall2.dropLast hfa) hm)).congr
                (fun _ => by simp [Src.Program.arrayValue, has, hm, Result.ofOption]) fun k => ?_
              rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_nil,
                result_map_ok, Sem.Result.bind_ok, Lam.primResult_arr]
              rfl
        | cons _ _ => exact simStuck (by simp [Src.Program.arrayValue])
      | nil => exact simStuck (by simp [Src.Program.arrayValue])
    | getInternal =>
      simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
      cases vs with
      | cons a rest =>
        cases rest with
        | cons vi rest' =>
          cases rest' with
          | nil =>
            cases vi with
            | lit i =>
              obtain ⟨a0, ha0, hv0, hev1⟩ := h1 (by simp)
              obtain ⟨a1, ha1, hv1, hev2⟩ := h2 (by simp)
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0; subst ha0
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha1; subst ha1
              cases hv1
              cases has : S.p.asArray? a with
              | none => exact simStuck (by simp [Src.Program.arrayValue, has])
              | some xs =>
                obtain ⟨xs', rfl, hfa⟩ := vr_asArray rfl ha hp has hv0
                cases hxi : xs[i]? with
                | none =>
                  have hge : xs'.length ≤ i := by
                    rw [← hfa.length]
                    exact List.getElem?_eq_none_iff.1 hxi
                  have hxi' : xs'[i]? = none := List.getElem?_eq_none hge
                  refine SimUpTo.trap.congr
                    (fun _ => by simp [Src.Program.arrayValue, has, hxi]) fun k => ?_
                  rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_cons, hev2,
                    Sem.Result.bind_ok, evalList_nil, result_map_ok, result_map_ok,
                    Sem.Result.bind_ok, Lam.primResult_arr]
                  simp [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, Lam.Val.asNat, hxi']
                | some x =>
                  obtain ⟨x', hxi', hvx⟩ := hfa.get hxi
                  refine (SimUpTo.ok hvx).congr
                    (fun _ => by simp [Src.Program.arrayValue, has, hxi]) fun k => ?_
                  rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_cons, hev2,
                    Sem.Result.bind_ok, evalList_nil, result_map_ok, result_map_ok,
                    Sem.Result.bind_ok, Lam.primResult_arr]
                  simp [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, Lam.Val.asNat, hxi']
            | _ => exact simStuck (by simp [Src.Program.arrayValue])
          | cons _ _ => exact simStuck (by simp [Src.Program.arrayValue])
        | nil => exact simStuck (by simp [Src.Program.arrayValue])
      | nil => exact simStuck (by simp [Src.Program.arrayValue])
    | getD =>
      simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
      cases vs with
      | cons a rest =>
        cases rest with
        | cons vi rest1 =>
          cases rest1 with
          | cons d rest2 =>
            cases rest2 with
            | nil =>
              cases vi with
              | lit i =>
                obtain ⟨a0, ha0, hv0, hev1⟩ := h1 (by simp)
                obtain ⟨a1, ha1, hv1, hev2⟩ := h2 (by simp)
                obtain ⟨a2, ha2, hv2, hev3⟩ := h3 (by simp)
                simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0; subst ha0
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha1; subst ha1
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha2; subst ha2
                cases hv1
                cases has : S.p.asArray? a with
                | none => exact simStuck (by simp [Src.Program.arrayValue, has])
                | some xs =>
                  obtain ⟨xs', rfl, hfa⟩ := vr_asArray rfl ha hp has hv0
                  by_cases hilt : i < xs.length
                  · have hilt' : i < xs'.length := by rw [← hfa.length]; exact hilt
                    have hxi : xs[i]? = some (xs[i]'hilt) := List.getElem?_eq_getElem hilt
                    obtain ⟨x', hxi', hvx⟩ := hfa.get hxi
                    have hgetD : xs.getD i d = xs[i]'hilt := by
                      rw [List.getD_eq_getElem?_getD, hxi]; rfl
                    refine (SimUpTo.ok hvx).congr
                      (fun _ => by simp [Src.Program.arrayValue, has, hxi]) fun k => ?_
                    rw [Lam.eval_case, Lam.eval_prim, evalList_cons, hev2, Sem.Result.bind_ok,
                      evalList_cons, Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok,
                      evalList_nil, result_map_ok, Sem.Result.bind_ok, Lam.primResult_arr]
                    simp only [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, Sem.Result.bind_ok,
                      result_map_ok, Lam.primResult, Lam.natArgs, Lam.Prim.sem,
                      hK, Input.lamKnown]
                    rw [hp.hBt]
                    simp only [decide_eq_true hilt', ↓reduceIte, Option.map_some,
                      Sem.Result.bind_ok, Lam.Val.asCtor, Lam.evalAlts_cons, List.length_nil,
                      and_self, List.reverse_nil, List.map_nil, List.nil_append]
                    rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_cons, hev2,
                      Sem.Result.bind_ok, evalList_nil, result_map_ok, result_map_ok,
                      Sem.Result.bind_ok, Lam.primResult_arr]
                    simp [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, Lam.Val.asNat, hxi']
                  · have hilt' : ¬ i < xs'.length := by rw [← hfa.length]; exact hilt
                    have hxi : xs[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hilt)
                    have hneKey : Key.CtorKey.src hp.bt ≠ Key.CtorKey.src hp.bf := fun h =>
                      hp.neBfBt (Key.CtorKey.src.inj h).symm
                    refine (SimUpTo.ok hv2).congr
                      (fun _ => by simp [Src.Program.arrayValue, has, hxi]) fun k => ?_
                    rw [Lam.eval_case, Lam.eval_prim, evalList_cons, hev2, Sem.Result.bind_ok,
                      evalList_cons, Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok,
                      evalList_nil, result_map_ok, Sem.Result.bind_ok, Lam.primResult_arr]
                    simp only [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, Sem.Result.bind_ok,
                      result_map_ok, Lam.primResult, Lam.natArgs, Lam.Prim.sem,
                      hK, Input.lamKnown]
                    rw [hp.hBf]
                    simp only [decide_eq_false hilt', Bool.false_eq_true, ↓reduceIte,
                      Option.map_some, Sem.Result.bind_ok, Lam.Val.asCtor, Lam.evalAlts_cons,
                      List.length_nil, hneKey, false_and, and_self, List.reverse_nil, List.map_nil,
                      List.nil_append]
                    exact hev3 k
              | _ => exact simStuck (by simp [Src.Program.arrayValue])
            | cons _ _ => exact simStuck (by simp [Src.Program.arrayValue])
          | nil => exact simStuck (by simp [Src.Program.arrayValue])
        | nil => exact simStuck (by simp [Src.Program.arrayValue])
      | nil => exact simStuck (by simp [Src.Program.arrayValue])
    | set | setIfInBounds =>
      simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
      cases vs with
      | cons a rest =>
        cases rest with
        | cons vi rest1 =>
          cases rest1 with
          | cons v rest2 =>
            cases rest2 with
            | nil =>
              cases vi with
              | lit i =>
                obtain ⟨a0, ha0, hv0, hev1⟩ := h1 (by simp)
                obtain ⟨a1, ha1, hv1, hev2⟩ := h2 (by simp)
                obtain ⟨a2, ha2, hv2, hev3⟩ := h3 (by simp)
                simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0; subst ha0
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha1; subst ha1
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha2; subst ha2
                cases hv1
                cases has : S.p.asArray? a with
                | none => exact simStuck (by simp [Src.Program.arrayValue, has])
                | some xs =>
                  obtain ⟨xs', rfl, hfa⟩ := vr_asArray rfl ha hp has hv0
                  cases hm : S.p.mkArray? sα (xs.set i v) with
                  | none => exact simStuck (by simp [Src.Program.arrayValue, has, hm, Result.ofOption])
                  | some arrV =>
                    by_cases hilt : i < xs.length
                    · have hilt' : i < xs'.length := by rw [← hfa.length]; exact hilt
                      refine (SimUpTo.ok (vr_mkArray rfl ha hp (Forall2.set hfa i hv2) hm)).congr
                        (fun _ => by simp [Src.Program.arrayValue, has, hm, Result.ofOption]) fun k => ?_
                      rw [Lam.eval_case, Lam.eval_prim, evalList_cons, hev2, Sem.Result.bind_ok,
                        evalList_cons, Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok,
                        evalList_nil, result_map_ok, Sem.Result.bind_ok, Lam.primResult_arr]
                      simp only [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, Sem.Result.bind_ok,
                        result_map_ok, Lam.primResult, Lam.natArgs, Lam.Prim.sem,
                        hK, Input.lamKnown]
                      rw [hp.hBt]
                      simp only [decide_eq_true hilt', ↓reduceIte, Option.map_some,
                        Sem.Result.bind_ok, Lam.Val.asCtor, Lam.evalAlts_cons, List.length_nil,
                        and_self, List.reverse_nil, List.map_nil, List.nil_append]
                      rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_cons,
                        hev2, Sem.Result.bind_ok, evalList_cons, hev3, Sem.Result.bind_ok,
                        evalList_nil, result_map_ok, result_map_ok, result_map_ok,
                        Sem.Result.bind_ok, Lam.primResult_arr]
                      simp [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, Lam.Val.asNat, hilt']
                    · have hilt' : ¬ i < xs'.length := by rw [← hfa.length]; exact hilt
                      have hsetEq : xs.set i v = xs :=
                        Src.ArraySpec.setList_oob xs i v (Nat.le_of_not_lt hilt)
                      have hm' : S.p.mkArray? sα xs = some arrV := hsetEq ▸ hm
                      have hneKey : Key.CtorKey.src hp.bt ≠ Key.CtorKey.src hp.bf := fun h =>
                        hp.neBfBt (Key.CtorKey.src.inj h).symm
                      refine (SimUpTo.ok (vr_mkArray rfl ha hp hfa hm')).congr
                        (fun _ => by simp [Src.Program.arrayValue, has, hm, Result.ofOption]) fun k => ?_
                      rw [Lam.eval_case, Lam.eval_prim, evalList_cons, hev2, Sem.Result.bind_ok,
                        evalList_cons, Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok,
                        evalList_nil, result_map_ok, Sem.Result.bind_ok, Lam.primResult_arr]
                      simp only [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, Sem.Result.bind_ok,
                        result_map_ok, Lam.primResult, Lam.natArgs, Lam.Prim.sem,
                        hK, Input.lamKnown]
                      rw [hp.hBf]
                      simp only [decide_eq_false hilt', Bool.false_eq_true, ↓reduceIte,
                        Option.map_some, Sem.Result.bind_ok, Lam.Val.asCtor, Lam.evalAlts_cons,
                        List.length_nil, hneKey, false_and, and_self, List.reverse_nil, List.map_nil,
                        List.nil_append]
                      exact hev1 k
              | _ => exact simStuck (by simp [Src.Program.arrayValue])
            | cons _ _ => exact simStuck (by simp [Src.Program.arrayValue])
          | nil => exact simStuck (by simp [Src.Program.arrayValue])
        | nil => exact simStuck (by simp [Src.Program.arrayValue])
      | nil => exact simStuck (by simp [Src.Program.arrayValue])
    | extract | copySlice | swap => simp [arrayPrimTerm] at hbody
  · have hne : (ls' != [0]) = true := bne_iff_ne.2 hls
    have natRepStuck : ∀ {o : ArrayOp}, o.isNatRep = true → ls' ≠ [] →
        S.p.arrayValue o ls' sα vs = .stuck := fun ho hl0 => by
      have : (ls' != []) = true := bne_iff_ne.2 hl0
      simp only [Src.Program.arrayValue, Src.Program.natRepValue]
      rw [ite_eq_left ho, ite_eq_left this]
    cases op with
    | toLimbs =>
      simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
      have hu := wordUnboxAt_of_B (hw rfl)
      by_cases hl0 : ls' = []
      · subst hl0
        cases vs with
        | cons vc rest =>
          cases rest with
          | nil =>
            cases vc with
            | lit n =>
              obtain ⟨a0, ha0, hv0, hev1⟩ := h1 (by simp)
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0; subst ha0
              cases hv0
              cases hcu : S.p.known.uint64 with
              | none =>
                exact simStuck (by simp [Src.Program.arrayValue, Src.Program.natRepValue, hcu])
              | some cU64 =>
                cases hws : (NatRep.limbsOf n).mapM (S.p.mkWord? .w64) with
                | none =>
                  exact simStuck (by
                    simp [Src.Program.arrayValue, Src.Program.natRepValue, hcu, hws])
                | some ws =>
                  cases hm : S.p.mkArray? (.val (.irr (some (.const cU64 [])) [] [])) ws with
                  | none =>
                    exact simStuck (by simp [Src.Program.arrayValue, Src.Program.natRepValue,
                      hcu, hws, hm, Result.ofOption])
                  | some arrV =>
                    refine (SimUpTo.ok (vr_mkArray rfl ha hp (vr_mapM_mkWord rfl hu hws) hm)).congr
                      (fun _ => by simp [Src.Program.arrayValue, Src.Program.natRepValue, hcu, hws,
                        hm, Result.ofOption]) fun k => ?_
                    rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_nil,
                      result_map_ok, Sem.Result.bind_ok, Lam.primResult_arr]
                    simp [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asNat]
            | _ => exact simStuck (by simp [Src.Program.arrayValue, Src.Program.natRepValue])
          | cons _ _ => exact simStuck (by simp [Src.Program.arrayValue, Src.Program.natRepValue])
        | nil => exact simStuck (by simp [Src.Program.arrayValue, Src.Program.natRepValue])
      · exact simStuck (natRepStuck rfl hl0)
    | ofLimbs =>
      simp only [arrayPrimTerm, Option.some.injEq] at hbody; subst hbody
      have hu := wordUnboxAt_of_B (hw rfl)
      by_cases hl0 : ls' = []
      · subst hl0
        cases vs with
        | cons a rest =>
          cases rest with
          | nil =>
            obtain ⟨a0, ha0, hv0, hev1⟩ := h1 (by simp)
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha0; subst ha0
            cases has : S.p.asArray? a with
            | none => exact simStuck (by simp [Src.Program.arrayValue, Src.Program.natRepValue, has])
            | some xs =>
              obtain ⟨xs', rfl, hfa⟩ := vr_asArray rfl ha hp has hv0
              cases hns : xs.mapM (S.p.asWord? .w64) with
              | none =>
                exact simStuck (by simp [Src.Program.arrayValue, Src.Program.natRepValue, has, hns])
              | some ns =>
                refine (SimUpTo.ok (VR.lit (n := NatRep.natOfLimbs ns))).congr
                  (fun _ => by simp [Src.Program.arrayValue, Src.Program.natRepValue, has, hns])
                  fun k => ?_
                rw [Lam.eval_prim, evalList_cons, hev1, Sem.Result.bind_ok, evalList_nil,
                  result_map_ok, Sem.Result.bind_ok, Lam.primResult_arr]
                simp [Src.ArrOp.eval, Lam.modelOf, Lam.Val.asArr, vr_limbVals rfl hu hfa hns]
          | cons _ _ => exact simStuck (by simp [Src.Program.arrayValue, Src.Program.natRepValue])
        | nil => exact simStuck (by simp [Src.Program.arrayValue, Src.Program.natRepValue])
      · exact simStuck (natRepStuck rfl hl0)
    | mk | emptyWithCapacity | size | getInternal | getD | set | setIfInBounds | push | pop
    | extract | copySlice | swap =>
      exact simStuck (by simp [Src.Program.arrayValue, hne])

/-- **F6a against `arrayPrimTerm`** (used by both saturated array spines and array wrappers). -/
theorem array_form (ha : S.I.hasArray = true) (hp : ArrayPinsOk S.I) {op : ArrayOp}
    (hw : op.isNatRep = true → S.I.wordUnboxAtB .w64 = true)
    {bt bf : CId} (hbf : S.I.known.boolFalse = some bf) (hbt : S.I.known.boolTrue = some bt)
    {cx : Cx} {ρ : Src.Env} {ρ'' : Env} {ls ls' : Levels} (hd : cx.depth = ρ''.length)
    {refs : List Ref} {ss : List Src.Slot}
    (hfa : FormArgs S.I S.G (.array op) ls ρ ρ'' refs ss) (hlen : ss.length = op.srcArity)
    (hnn : ∀ i, ∀ a, refs.getD i .box ≠ .name a)
    {v1 v2 v3 body : Term}
    (hr1 : RefR S.I S.G cx (refs.getD op.firstArg .box) v1)
    (hr2 : RefR S.I S.G cx (refs.getD 2 .box) v2)
    (hr3 : RefR S.I S.G cx (refs.getD 3 .box) v3)
    (hbody : arrayPrimTerm bt bf op v1 v2 v3 = some body) {m : Nat} :
    SimUpTo (VR S.I S.G) m (fun k => Src.fire S.p k (.array op) ls' ss)
      (fun k => Lam.eval S.L k ρ'' body) := by
  have evalAt : ∀ i (v : Term), i < ss.length → headReads S.I (.array op) i = true →
      RefR S.I S.G cx (refs.getD i .box) v →
      ∃ x x', VR S.I S.G x x' ∧
        ∀ k, Src.force S.p k (ss.getD i default) = .ok x ∧ Lam.eval S.L k ρ'' v = .ok x' := by
    intro i v hi hread hrv
    have hrs : RefSlot S.I S.G ls ρ ρ'' (refs.getD i .box) (ss.getD i default) := by
      have hi' : i < refs.length := hfa.length ▸ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hfa.at_ i _ _ (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hi) hread
    exact hrs.eval_ref hrv (hnn i) hd (P := S.L) (p := S.p)
  -- Helper: match `ss` by exact arity of each supported op.
  cases op with
  | mk | emptyWithCapacity | size | pop =>
    cases ss with
    | cons sα rest =>
      cases rest with
      | cons s1 rest1 =>
        cases rest1 with
        | nil =>
          obtain ⟨x1, x1', hv1, hk1⟩ := evalAt 1 v1 (by simp) (by simp [headReads]) hr1
          refine (S.array_value_sim ha hp hw hbf hbt hbody (ls' := ls') (sα := sα) (vs := [x1])
            (x1 := x1') (x2 := .box) (x3 := .box)
            (fun _ => ⟨x1, rfl, hv1, fun k => (hk1 k).2⟩) (fun h => by simp at h)
            (fun h => by simp at h)).congr (fun k => ?_) (fun _ => rfl)
          rw [Src.fire_array]
          simp only [Src.Program.arrayForceSlots, Src.forceAll_cons, Src.forceAll_nil,
            Sem.Result.bind_ok]
          have h1s : Src.force S.p k s1 = .ok x1 := (hk1 k).1
          rw [h1s]; rfl
        | cons _ _ => simp [ArrayOp.srcArity] at hlen
      | nil => simp [ArrayOp.srcArity] at hlen
    | nil => simp [ArrayOp.srcArity] at hlen
  | push =>
    cases ss with
    | cons sα rest =>
      cases rest with
      | cons s1 rest1 =>
        cases rest1 with
        | cons s2 rest2 =>
          cases rest2 with
          | nil =>
            obtain ⟨x1, x1', hv1, hk1⟩ := evalAt 1 v1 (by simp) (by simp [headReads]) hr1
            obtain ⟨x2, x2', hv2, hk2⟩ := evalAt 2 v2 (by simp) (by simp [headReads]) hr2
            refine (S.array_value_sim ha hp hw hbf hbt hbody (ls' := ls') (sα := sα) (vs := [x1, x2])
              (x1 := x1') (x2 := x2') (x3 := .box)
              (fun _ => ⟨x1, rfl, hv1, fun k => (hk1 k).2⟩)
              (fun _ => ⟨x2, rfl, hv2, fun k => (hk2 k).2⟩)
              (fun h => by simp at h)).congr (fun k => ?_) (fun _ => rfl)
            rw [Src.fire_array]
            simp only [Src.Program.arrayForceSlots, Src.forceAll_cons, Src.forceAll_nil]
            have h1s : Src.force S.p k s1 = .ok x1 := (hk1 k).1
            have h2s : Src.force S.p k s2 = .ok x2 := (hk2 k).1
            rw [h1s, Sem.Result.bind_ok, h2s]; rfl
          | cons _ _ => simp [ArrayOp.srcArity] at hlen
        | nil => simp [ArrayOp.srcArity] at hlen
      | nil => simp [ArrayOp.srcArity] at hlen
    | nil => simp [ArrayOp.srcArity] at hlen
  | getInternal =>
    cases ss with
    | cons sα rest =>
      cases rest with
      | cons s1 rest1 =>
        cases rest1 with
        | cons s2 rest2 =>
          cases rest2 with
          | cons s3 rest3 =>
            cases rest3 with
            | nil =>
              obtain ⟨x1, x1', hv1, hk1⟩ := evalAt 1 v1 (by simp) (by simp [headReads]) hr1
              obtain ⟨x2, x2', hv2, hk2⟩ := evalAt 2 v2 (by simp) (by simp [headReads]) hr2
              refine (S.array_value_sim ha hp hw hbf hbt hbody (ls' := ls') (sα := sα) (vs := [x1, x2])
                (x1 := x1') (x2 := x2') (x3 := .box)
                (fun _ => ⟨x1, rfl, hv1, fun k => (hk1 k).2⟩)
                (fun _ => ⟨x2, rfl, hv2, fun k => (hk2 k).2⟩)
                (fun h => by simp at h)).congr (fun k => ?_) (fun _ => rfl)
              rw [Src.fire_array]
              simp only [Src.Program.arrayForceSlots, Src.forceAll_cons, Src.forceAll_nil]
              have h1s : Src.force S.p k s1 = .ok x1 := (hk1 k).1
              have h2s : Src.force S.p k s2 = .ok x2 := (hk2 k).1
              rw [h1s, Sem.Result.bind_ok, h2s]; rfl
            | cons _ _ => simp [ArrayOp.srcArity] at hlen
          | nil => simp [ArrayOp.srcArity] at hlen
        | nil => simp [ArrayOp.srcArity] at hlen
      | nil => simp [ArrayOp.srcArity] at hlen
    | nil => simp [ArrayOp.srcArity] at hlen
  | getD | setIfInBounds =>
    cases ss with
    | cons sα rest =>
      cases rest with
      | cons s1 rest1 =>
        cases rest1 with
        | cons s2 rest2 =>
          cases rest2 with
          | cons s3 rest3 =>
            cases rest3 with
            | nil =>
              obtain ⟨x1, x1', hv1, hk1⟩ := evalAt 1 v1 (by simp) (by simp [headReads]) hr1
              obtain ⟨x2, x2', hv2, hk2⟩ := evalAt 2 v2 (by simp) (by simp [headReads]) hr2
              obtain ⟨x3, x3', hv3, hk3⟩ := evalAt 3 v3 (by simp) (by simp [headReads]) hr3
              refine (S.array_value_sim ha hp hw hbf hbt hbody (ls' := ls') (sα := sα)
                (vs := [x1, x2, x3]) (x1 := x1') (x2 := x2') (x3 := x3')
                (fun _ => ⟨x1, rfl, hv1, fun k => (hk1 k).2⟩)
                (fun _ => ⟨x2, rfl, hv2, fun k => (hk2 k).2⟩)
                (fun _ => ⟨x3, rfl, hv3, fun k => (hk3 k).2⟩)).congr (fun k => ?_) (fun _ => rfl)
              rw [Src.fire_array]
              simp only [Src.Program.arrayForceSlots, Src.forceAll_cons, Src.forceAll_nil]
              have h1s : Src.force S.p k s1 = .ok x1 := (hk1 k).1
              have h2s : Src.force S.p k s2 = .ok x2 := (hk2 k).1
              have h3s : Src.force S.p k s3 = .ok x3 := (hk3 k).1
              rw [h1s, Sem.Result.bind_ok, h2s, Sem.Result.bind_ok, h3s]; rfl
            | cons _ _ => simp [ArrayOp.srcArity] at hlen
          | nil => simp [ArrayOp.srcArity] at hlen
        | nil => simp [ArrayOp.srcArity] at hlen
      | nil => simp [ArrayOp.srcArity] at hlen
    | nil => simp [ArrayOp.srcArity] at hlen
  | set =>
    cases ss with
    | cons sα rest =>
      cases rest with
      | cons s1 rest1 =>
        cases rest1 with
        | cons s2 rest2 =>
          cases rest2 with
          | cons s3 rest3 =>
            cases rest3 with
            | cons s4 rest4 =>
              cases rest4 with
              | nil =>
                obtain ⟨x1, x1', hv1, hk1⟩ := evalAt 1 v1 (by simp) (by simp [headReads]) hr1
                obtain ⟨x2, x2', hv2, hk2⟩ := evalAt 2 v2 (by simp) (by simp [headReads]) hr2
                obtain ⟨x3, x3', hv3, hk3⟩ := evalAt 3 v3 (by simp) (by simp [headReads]) hr3
                refine (S.array_value_sim ha hp hw hbf hbt hbody (ls' := ls') (sα := sα)
                  (vs := [x1, x2, x3]) (x1 := x1') (x2 := x2') (x3 := x3')
                  (fun _ => ⟨x1, rfl, hv1, fun k => (hk1 k).2⟩)
                  (fun _ => ⟨x2, rfl, hv2, fun k => (hk2 k).2⟩)
                  (fun _ => ⟨x3, rfl, hv3, fun k => (hk3 k).2⟩)).congr (fun k => ?_) (fun _ => rfl)
                rw [Src.fire_array]
                simp only [Src.Program.arrayForceSlots, Src.forceAll_cons, Src.forceAll_nil]
                have h1s : Src.force S.p k s1 = .ok x1 := (hk1 k).1
                have h2s : Src.force S.p k s2 = .ok x2 := (hk2 k).1
                have h3s : Src.force S.p k s3 = .ok x3 := (hk3 k).1
                rw [h1s, Sem.Result.bind_ok, h2s, Sem.Result.bind_ok, h3s]; rfl
              | cons _ _ => simp [ArrayOp.srcArity] at hlen
            | nil => simp [ArrayOp.srcArity] at hlen
          | nil => simp [ArrayOp.srcArity] at hlen
        | nil => simp [ArrayOp.srcArity] at hlen
      | nil => simp [ArrayOp.srcArity] at hlen
    | nil => simp [ArrayOp.srcArity] at hlen
  | toLimbs | ofLimbs =>
    cases ss with
    | cons s0 rest =>
      cases rest with
      | nil =>
        obtain ⟨x1, x1', hv1, hk1⟩ := evalAt 0 v1 (by simp) (by simp [headReads]) hr1
        refine (S.array_value_sim ha hp hw hbf hbt hbody (ls' := ls')
          (sα := .val (.irr none [] [])) (vs := [x1]) (x1 := x1') (x2 := .box) (x3 := .box)
          (fun _ => ⟨x1, rfl, hv1, fun k => (hk1 k).2⟩) (fun h => by simp at h)
          (fun h => by simp at h)).congr (fun k => ?_) (fun _ => rfl)
        rw [Src.fire_array]
        simp only [Src.Program.arrayForceSlots, Src.forceAll_cons, Src.forceAll_nil,
          Sem.Result.bind_ok]
        have h1s : Src.force S.p k s0 = .ok x1 := (hk1 k).1
        rw [h1s]; rfl
      | cons _ _ => simp [ArrayOp.srcArity] at hlen
    | nil => simp [ArrayOp.srcArity] at hlen
  | extract | copySlice | swap => simp [arrayPrimTerm] at hbody

end Setting

end IxCC.Lam.Erase.Proof
