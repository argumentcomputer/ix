import Ix.IxVM_A.Refinement.Deserialize.Base

/-! # Expression representation (`RepExpr`), telescope helpers, and `get_expr_let` refinement -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace IxVM.Refinement.Deserialize

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Refinement.TagN

set_option linter.unusedSimpArgs false

/-! ### Let headers and the representation of `Ixon.Expr` / `RepShareVec` -/

/-- The `let` mode whose code is `c` (`< 8`): a value `let` at the binder mode of
that code, or a `borrow` (code 7). -/
def letModeOfCode : Nat → Ixon.LetMode
  | 0 => .value .many
  | 1 => .value .borrowed
  | 2 => .value .unique
  | 3 => .value .uniqueBorrowed
  | 4 => .value .once
  | 5 => .value .onceBorrowed
  | 6 => .value .erased
  | _ => .borrow

/-- **A `let` header value below 16** decodes (`LetMode.ofHeader?`) to its low
bit and the mode whose code is the rest, and is that pair's header. -/
theorem letMode_ofHeader?_of_lt16 {sz : UInt64} (hsz : sz.toNat < 16) :
    Ixon.LetMode.ofHeader? sz = some (sz.toNat % 2 == 1, letModeOfCode (sz.toNat / 2)) ∧
      (Ixon.LetMode.header (sz.toNat % 2 == 1) (letModeOfCode (sz.toNat / 2))).toNat =
        sz.toNat := by
  have hsz_eq : UInt64.ofNat sz.toNat = sz := UInt64.ofNat_toNat
  rw [← hsz_eq]
  generalize sz.toNat = n at hsz
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals try omega
  all_goals exact ⟨rfl, rfl⟩

/-- `RepExpr h e v` asserts that `v` is a heap pointer `.ptr (.enum "Ixon::Expr") addr`
in `h : Heap F` pointing to an `Ixon::Expr` constructor cell representing `e : Ixon.Expr`. -/
inductive RepExpr (h : Heap F) : Ixon.Expr → SourceValue F → Prop where
  | sort {idx : UInt64} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "Srt" [u64Value idx.toNat])) :
      RepExpr h (.sort idx) (.ptr (.enum "Ixon::Expr") addr)
  | var {idx : UInt64} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "Var" [u64Value idx.toNat])) :
      RepExpr h (.var idx) (.ptr (.enum "Ixon::Expr") addr)
  | ref {idx : UInt64} {univs : Array UInt64} {listPtr : SourceValue F} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "Ref" [u64Value idx.toNat, listPtr]))
      (listRep : Aiur.Library.List.RepList u64ListEnum Aiur.Library.RepU64 h univs.toList listPtr) :
      RepExpr h (.ref idx univs) (.ptr (.enum "Ixon::Expr") addr)
  | recur {idx : UInt64} {univs : Array UInt64} {listPtr : SourceValue F} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "Rec" [u64Value idx.toNat, listPtr]))
      (listRep : Aiur.Library.List.RepList u64ListEnum Aiur.Library.RepU64 h univs.toList listPtr) :
      RepExpr h (.recur idx univs) (.ptr (.enum "Ixon::Expr") addr)
  | prj {tIdx fIdx : UInt64} {val : Ixon.Expr} {valPtr : SourceValue F} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "Prj" [u64Value tIdx.toNat, u64Value fIdx.toNat, valPtr]))
      (valRep : RepExpr h val valPtr) :
      RepExpr h (.prj tIdx fIdx val) (.ptr (.enum "Ixon::Expr") addr)
  | str {idx : UInt64} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "Str" [u64Value idx.toNat])) :
      RepExpr h (.str idx) (.ptr (.enum "Ixon::Expr") addr)
  | nat {idx : UInt64} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "Nat" [u64Value idx.toNat])) :
      RepExpr h (.nat idx) (.ptr (.enum "Ixon::Expr") addr)
  | app {fnE arg : Ixon.Expr} {fnPtr argPtr : SourceValue F} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "App" [fnPtr, argPtr]))
      (fnRep : RepExpr h fnE fnPtr)
      (argRep : RepExpr h arg argPtr) :
      RepExpr h (.app fnE arg) (.ptr (.enum "Ixon::Expr") addr)
  | lam {ty body : Ixon.Expr} {tyPtr bodyPtr : SourceValue F} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "Lam" [tyPtr, bodyPtr]))
      (tyRep : RepExpr h ty tyPtr)
      (bodyRep : RepExpr h body bodyPtr) :
      RepExpr h (.lam ty body) (.ptr (.enum "Ixon::Expr") addr)
  | all {ty body : Ixon.Expr} {tyPtr bodyPtr : SourceValue F} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "All" [tyPtr, bodyPtr]))
      (tyRep : RepExpr h ty tyPtr)
      (bodyRep : RepExpr h body bodyPtr) :
      RepExpr h (.all ty body) (.ptr (.enum "Ixon::Expr") addr)
  | letE {nonDep : Bool} {mode : Ixon.LetMode} {ty val body : Ixon.Expr}
      {tyPtr valPtr bodyPtr : SourceValue F} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "Let"
        [.field (((Ixon.LetMode.header nonDep mode).toNat : Nat) : F), tyPtr, valPtr, bodyPtr]))
      (tyRep : RepExpr h ty tyPtr)
      (valRep : RepExpr h val valPtr)
      (bodyRep : RepExpr h body bodyPtr) :
      RepExpr h (.letE nonDep mode ty val body) (.ptr (.enum "Ixon::Expr") addr)
  | share {idx : UInt64} {addr : Nat}
      (cell : h[addr]? = some (.construct "Ixon::Expr" "Share" [u64Value idx.toNat])) :
      RepExpr h (.share idx) (.ptr (.enum "Ixon::Expr") addr)

theorem RepExpr.mono {h₁ h₂ : Heap F} {e : Ixon.Expr} {ptr : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (rep : RepExpr h₁ e ptr) : RepExpr h₂ e ptr := by
  induction rep with
  | sort cell => exact .sort (ext.getElem?_eq cell)
  | var cell => exact .var (ext.getElem?_eq cell)
  | ref cell listRep =>
    exact .ref (ext.getElem?_eq cell)
      (listRep.mono Aiur.Library.repU64_heapMono₂ ext)
  | recur cell listRep =>
    exact .recur (ext.getElem?_eq cell)
      (listRep.mono Aiur.Library.repU64_heapMono₂ ext)
  | prj cell _ ih => exact .prj (ext.getElem?_eq cell) ih
  | str cell => exact .str (ext.getElem?_eq cell)
  | nat cell => exact .nat (ext.getElem?_eq cell)
  | app cell _ _ ih1 ih2 => exact .app (ext.getElem?_eq cell) ih1 ih2
  | lam cell _ _ ih1 ih2 => exact .lam (ext.getElem?_eq cell) ih1 ih2
  | all cell _ _ ih1 ih2 => exact .all (ext.getElem?_eq cell) ih1 ih2
  | letE cell _ _ _ ih1 ih2 ih3 => exact .letE (ext.getElem?_eq cell) ih1 ih2 ih3
  | share cell => exact .share (ext.getElem?_eq cell)

theorem repExpr_heapMono₂ : HeapMono₂ RepExpr :=
  fun _ _ _ _ ext rep => rep.mono ext

/-- The prepared enum symbol for `Lists::Node<&Ixon::Expr>`. -/
abbrev exprListEnum : String :=
  instanceName [] "Lists::Node" (some [(.ptr (.named "Ixon::Expr" []))])

/-- `RepShareVec h exprs v` asserts that `v` is a `Lists::Node<&Ixon::Expr>` linked list
in `h` representing `exprs : List Ixon.Expr`. -/
abbrev RepShareVec (h : Heap F) (exprs : List Ixon.Expr) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList exprListEnum RepExpr h exprs v

theorem RepShareVec.mono {h₁ h₂ : Heap F} {exprs : List Ixon.Expr} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (rep : RepShareVec h₁ exprs v) : RepShareVec h₂ exprs v :=
  Aiur.Library.List.repList_heapMono₂ exprListEnum repExpr_heapMono₂ ext rep

theorem repShareVec_heapMono₂ : HeapMono₂ RepShareVec :=
  fun _ _ _ _ ext rep => RepShareVec.mono ext rep

/-! ### Mutual / Telescopic Refinement for `Expr` and `ShareVec` Deserialization -/

theorem getU8_of_drop_cons {bytes : List UInt8} {i : Nat} {b : UInt8} {rest : List UInt8}
    (hcons : bytes.drop i = b :: rest) :
    Ixon.getU8 { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok b { idx := i + 1, bytes := ⟨bytes.toArray⟩ } ∧
    bytes.drop (i + 1) = rest ∧
    (bytes.drop (i + 1)).length < (bytes.drop i).length := by
  have hlen : 0 < (bytes.drop i).length := by simp [hcons]
  have hi : i < bytes.length := by rw [List.length_drop] at hlen; omega
  have hget : bytes[i] = b := by
    have h0 : (bytes.drop i)[0]? = some b := by simp [hcons]
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi, Option.some.injEq] at h0
    exact h0
  have hdrop : bytes.drop (i + 1) = rest := by
    rw [← List.drop_drop, hcons, List.drop_succ_cons, List.drop_zero]
  refine ⟨?_, hdrop, ?_⟩
  · rw [getU8_at hi, hget]
  · rw [hdrop, hcons, List.length_cons]; omega

theorem checkCount_ok {bytes : List UInt8} {i : Nat} {count : UInt64} {minBytes : Nat}
    (hle : count.toNat * minBytes ≤ (bytes.drop i).length) :
    Ixon.checkCount count minBytes { idx := i, bytes := ⟨bytes.toArray⟩ } =
      .ok () { idx := i, bytes := ⟨bytes.toArray⟩ } := by
  have hng : ¬ (count.toNat * minBytes > (ByteArray.mk bytes.toArray).size - i) := by
    simp only [ByteArray.size, List.size_toArray]
    rw [List.length_drop] at hle
    omega
  simp [Ixon.checkCount, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure, hng]

/-- Strengthening of `getU64List_refines_at` recording that reading `count`
`TagN 0` values consumes at least `count` bytes and shrinks `bytes.drop` by at
least `count`. -/
theorem getU64List_progress (count : Nat) (hcount : count < 18446744073709551616)
    {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_u64_list" [stream, u64Value count] h r h') :
    Heap.Extends h h' ∧
    ∃ (vals : List UInt64) (n : Nat) (listPtr restPtr : SourceValue F),
      (bytes.drop (i + n)).length + count ≤ (bytes.drop i).length ∧
      Ixon.getTagN0Values count { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok vals { idx := i + n, bytes := ⟨bytes.toArray⟩ } ∧
      vals.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      Aiur.Library.List.RepList u64ListEnum Aiur.Library.RepU64 h' vals listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  induction count generalizing i stream r h h' with
  | zero =>
    obtain ⟨ext, vals, n, listPtr, restPtr, hok, hlen, hr, listRep, dropRep⟩ :=
      getU64List_refines_at 0 hcount rep ev
    simp only [Ixon.getTagN0Values, pure, EStateM.pure] at hok
    injection hok with hvals hs
    have hn : n = 0 := by
      have hidx := congrArg Ixon.GetState.idx hs
      dsimp at hidx
      omega
    subst hn hvals
    refine ⟨ext, [], 0, listPtr, restPtr, by simp,
      by simp [Ixon.getTagN0Values, pure, EStateM.pure], hlen, hr, listRep, dropRep⟩
  | succ count ih =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_u64_list.lookup
      (by simp [IxVM_A.IxonDeserialize.get_u64_list, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_u64_list] at body
    obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
    obtain ⟨vs6, m7, args8, callee9⟩ := d3.call_inv
    obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args8.cons_inv
    obtain ⟨l15, rfl⟩ := d13.var_inv; simp at l15; subst l15
    obtain ⟨rfl, rfl⟩ := args14.nil_inv
    rw [instanceName_plain_some] at callee9
    obtain ⟨hiz, rfl⟩ := u64IsZero_refines hcount callee9
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hiz; subst hiz
    rw [matchPattern_bind] at mt4
    simp only [Except.ok.injEq, Option.some.injEq] at mt4; subst mt4
    obtain ⟨v18, m19, bs20, body21, d22, sel23, d24⟩ := d5.matchValue_inv
    obtain ⟨l25, rfl⟩ := d22.var_inv; simp at l25; subst l25
    rcases selectArm_literal_inv sel23 with ⟨hc26, _, _⟩ | ⟨_, sel27⟩
    · simp at hc26
    · rcases selectArm_literal_inv sel27 with ⟨_, rfl, rfl⟩ | ⟨hc28, _⟩
      · obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d24.letValue_inv
        obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
        obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
        obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
        obtain ⟨rfl, rfl⟩ := args44.nil_inv
        rw [instanceName_plain_some] at callee39
        obtain ⟨rfl, t, n1, restPtr1, hok_drop, _, hrep1, rfl⟩ := getTagN0_refines rep callee39
        have hok1 := getTagN_drop hok_drop
        have hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length := by
          rw [← List.drop_drop]
          exact drop_length_lt_of_getTagN hok_drop
        rw [List.drop_drop] at hrep1
        obtain rfl := matchPattern_tuple2_bind rfl mt34
        obtain ⟨v54, m55, bs56, d57, mt58, d59⟩ := d35.letValue_inv
        obtain ⟨vs60, m61, args62, callee63⟩ := d57.call_inv
        obtain ⟨v64, vs65, m66, rfl, d67, args68⟩ := args62.cons_inv
        obtain ⟨l69, rfl⟩ := d67.var_inv; simp at l69; subst l69
        obtain ⟨v70, vs71, m72, rfl, d73, args74⟩ := args68.cons_inv
        obtain ⟨vs75, m76, args77, callee78⟩ := d73.call_inv
        obtain ⟨v79, vs80, m81, rfl, d82, args83⟩ := args77.cons_inv
        obtain ⟨l84, rfl⟩ := d82.var_inv; simp at l84; subst l84
        obtain ⟨rfl, rfl⟩ := args83.nil_inv
        rw [instanceName_plain_some] at callee78
        obtain ⟨hsp, rfl⟩ := u64SaturatingPred_refines hcount callee78
        simp only [Nat.add_sub_cancel] at hsp; subst hsp
        obtain ⟨rfl, rfl⟩ := args74.nil_inv
        rw [instanceName_plain_some] at callee63
        obtain ⟨ext1, tailVals, n2, tailListPtr, restPtr2, hprog2, hok2, hlen2, rfl, tailListRep, hrep2⟩ :=
          ih (by omega) hrep1 callee63
        obtain rfl := matchPattern_tuple2_bind rfl mt58
        obtain ⟨vs95, args96, rfl⟩ := d59.tuple_inv
        obtain ⟨v97, vs98, m99, rfl, d100, args101⟩ := args96.cons_inv
        obtain ⟨v102, m103, d104, rfl, rfl⟩ := d100.store_inv
        obtain ⟨vs105, args106, rfl⟩ := d104.construct_inv
        obtain ⟨v107, vs108, m109, rfl, d110, args111⟩ := args106.cons_inv
        obtain ⟨l112, rfl⟩ := d110.var_inv; simp at l112; subst l112
        obtain ⟨v113, vs114, m115, rfl, d116, args117⟩ := args111.cons_inv
        obtain ⟨l118, rfl⟩ := d116.var_inv; simp at l118; subst l118
        obtain ⟨rfl, rfl⟩ := args117.nil_inv
        obtain ⟨v119, vs120, m121, rfl, d122, args123⟩ := args101.cons_inv
        obtain ⟨l124, rfl⟩ := d122.var_inv; simp at l124; subst l124
        obtain ⟨rfl, rfl⟩ := args123.nil_inv
        rw [value_type_construct]
        have ext2 := Aiur.Library.List.allocCons_extends u64ListEnum (u64Value t.value.toNat) tailListPtr m103
        refine ⟨ext1.trans ext2, t.value :: tailVals, n1 + n2,
          (Aiur.Library.List.allocCons u64ListEnum (u64Value t.value.toNat) tailListPtr m103).1, restPtr2,
          ?_, ?_, by simp [hlen2], rfl,
          Aiur.Library.List.allocCons_rep u64ListEnum Aiur.Library.repU64_heapMono₂
            (repU64_u64Value m103 t.value) tailListRep,
          by rw [← Nat.add_assoc]; exact Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext2 hrep2⟩
        · rw [show i + (n1 + n2) = i + n1 + n2 by omega]
          omega
        · simp [Ixon.getTagN0Values, bind, EStateM.bind, hok1, hok2, pure, EStateM.pure, Nat.add_assoc]
      · exact (hc28 rfl).elim

theorem natCast_ne_zero_of_lt {n : Nat} (hpos : 0 < n) (hlt : n < 72057594037927936) :
    (n : F) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have hmod : 72057594037927936 < Aiur.Library.U32.Goldilocks.modulus := by decide
  rw [ZMod.val_natCast_of_lt (Nat.lt_trans hlt hmod), ZMod.val_zero] at hv
  omega

theorem natCast_ne_one_of_lt {n : Nat} (hgt : 1 < n) (hlt : n < 72057594037927936) :
    (n : F) ≠ 1 := by
  intro h
  have hv := congrArg ZMod.val h
  have hmod : 72057594037927936 < Aiur.Library.U32.Goldilocks.modulus := by decide
  rw [ZMod.val_natCast_of_lt (Nat.lt_trans hlt hmod), ZMod.val_one] at hv
  omega

/-- Field-counted `get_u64_list_f` refinement with progress bound. -/
theorem getU64ListF_progress (count : Nat) (hcount : count < 72057594037927936)
    {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F}
    (rep : Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream)
    (ev : EvalFn W "IxonDeserialize::get_u64_list_f" [stream, .field (count : F)] h r h') :
    Heap.Extends h h' ∧
    ∃ (vals : List UInt64) (n : Nat) (listPtr restPtr : SourceValue F),
      (bytes.drop (i + n)).length + count ≤ (bytes.drop i).length ∧
      Ixon.getTagN0Values count { idx := i, bytes := ⟨bytes.toArray⟩ } =
        .ok vals { idx := i + n, bytes := ⟨bytes.toArray⟩ } ∧
      vals.length = count ∧
      r = .tuple [listPtr, restPtr] ∧
      Aiur.Library.List.RepList u64ListEnum Aiur.Library.RepU64 h' vals listPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  induction count generalizing i stream r h h' with
  | zero =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_u64_list_f.lookup
      (by simp [IxVM_A.IxonDeserialize.get_u64_list_f, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_u64_list_f] at body
    obtain ⟨v0, m1, bs2, body3, d4, sel5, d6⟩ := body.matchValue_inv
    obtain ⟨l7, rfl⟩ := d4.var_inv; simp at l7; subst l7
    rcases selectArm_literal_inv sel5 with ⟨_, rfl, rfl⟩ | ⟨hc, _⟩
    · obtain ⟨vs8, args9, rfl⟩ := d6.tuple_inv
      obtain ⟨v10, vs11, m12, rfl, d13, args14⟩ := args9.cons_inv
      obtain ⟨v15, m16, d17, rfl, rfl⟩ := d13.store_inv
      obtain ⟨vs18, args19, rfl⟩ := d17.construct_inv
      obtain ⟨rfl, rfl⟩ := args19.nil_inv
      obtain ⟨v20, vs21, m22, rfl, d23, args24⟩ := args14.cons_inv
      obtain ⟨l25, rfl⟩ := d23.var_inv; simp at l25; subst l25
      obtain ⟨rfl, rfl⟩ := args24.nil_inv
      rw [value_type_construct]
      have ext := Aiur.Library.List.allocNil_extends u64ListEnum m16
      refine ⟨ext, [], 0, (Aiur.Library.List.allocNil u64ListEnum m16).1, stream, by simp,
        by simp [Ixon.getTagN0Values, pure, EStateM.pure], rfl, rfl,
        Aiur.Library.List.allocNil_rep u64ListEnum Aiur.Library.RepU64 m16,
        by simpa [Aiur.Library.List.allocNil, u64ListEnum] using Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext rep⟩
    · exact (hc (by simp)).elim
  | succ count ih =>
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_u64_list_f.lookup
      (by simp [IxVM_A.IxonDeserialize.get_u64_list_f, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_u64_list_f] at body
    obtain ⟨v0, m1, bs2, body3, d4, sel5, d6⟩ := body.matchValue_inv
    obtain ⟨l7, rfl⟩ := d4.var_inv; simp at l7; subst l7
    have hne0 : ((count + 1 : Nat) : F) ≠ 0 := natCast_ne_zero_of_lt (by omega) hcount
    rcases selectArm_literal_inv sel5 with ⟨hc0, _, _⟩ | ⟨_, sel6⟩
    · exact (hne0 (by simpa using Value.field.inj hc0)).elim
    · cases count with
      | zero =>
        rcases selectArm_literal_inv sel6 with ⟨_, rfl, rfl⟩ | ⟨hc1, _⟩
        · obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d6.letValue_inv
          obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
          obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
          obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
          obtain ⟨rfl, rfl⟩ := args44.nil_inv
          rw [instanceName_plain_some] at callee39
          obtain ⟨rfl, t, n1, restPtr1, hok_drop, _, hrep1, rfl⟩ := getTagN0_refines rep callee39
          have hok1 := getTagN_drop hok_drop
          have hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length := by
            rw [← List.drop_drop]; exact drop_length_lt_of_getTagN hok_drop
          rw [List.drop_drop] at hrep1
          obtain rfl := matchPattern_tuple2_bind rfl mt34
          obtain ⟨vs50, args51, rfl⟩ := d35.tuple_inv
          obtain ⟨v52, vs53, m54, rfl, d55, args56⟩ := args51.cons_inv
          obtain ⟨v57, m58, d59, rfl, rfl⟩ := d55.store_inv
          obtain ⟨vs60, args61, rfl⟩ := d59.construct_inv
          obtain ⟨v62, vs63, m64, rfl, d65, args66⟩ := args61.cons_inv
          obtain ⟨l67, rfl⟩ := d65.var_inv; simp at l67; subst l67
          obtain ⟨v68, vs69, m70, rfl, d71, args72⟩ := args66.cons_inv
          obtain ⟨v73, m74, d75, rfl, rfl⟩ := d71.store_inv
          obtain ⟨vs76, args77, rfl⟩ := d75.construct_inv
          obtain ⟨rfl, rfl⟩ := args77.nil_inv
          obtain ⟨rfl, rfl⟩ := args72.nil_inv
          obtain ⟨v78, vs79, m80, rfl, d81, args82⟩ := args56.cons_inv
          obtain ⟨l83, rfl⟩ := d81.var_inv; simp at l83; subst l83
          obtain ⟨rfl, rfl⟩ := args82.nil_inv
          rw [value_type_construct, value_type_construct]
          have extNil := Aiur.Library.List.allocNil_extends u64ListEnum m74
          let nilPtr := (Aiur.Library.List.allocNil u64ListEnum m74).1
          let mNil := (Aiur.Library.List.allocNil u64ListEnum m74).2
          have nilRep := Aiur.Library.List.allocNil_rep u64ListEnum Aiur.Library.RepU64 m74
          have extCons := Aiur.Library.List.allocCons_extends u64ListEnum (u64Value t.value.toNat) nilPtr mNil
          refine ⟨extNil.trans extCons, [t.value], n1,
            (Aiur.Library.List.allocCons u64ListEnum (u64Value t.value.toNat) nilPtr mNil).1, restPtr1,
            by omega,
            by simp [Ixon.getTagN0Values, bind, EStateM.bind, hok1, pure, EStateM.pure],
            rfl, rfl,
            Aiur.Library.List.allocCons_rep u64ListEnum Aiur.Library.repU64_heapMono₂
              (repU64_u64Value mNil t.value) nilRep,
            Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum (extNil.trans extCons) hrep1⟩
        · exact (hc1 (by simp)).elim
      | succ count =>
        have hne1 : ((count + 2 : Nat) : F) ≠ 1 := natCast_ne_one_of_lt (by omega) hcount
        rcases selectArm_literal_inv sel6 with ⟨hc1, _, _⟩ | ⟨_, sel7⟩
        · exact (hne1 (by
            rw [show ((count + 2 : Nat) : F) = ((count + 1 : Nat) : F) + 1 by push_cast; ring]
            exact Value.field.inj hc1)).elim
        · obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel7
          obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d6.letValue_inv
          obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
          obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
          obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
          obtain ⟨rfl, rfl⟩ := args44.nil_inv
          rw [instanceName_plain_some] at callee39
          obtain ⟨rfl, t, n1, restPtr1, hok_drop, _, hrep1, rfl⟩ := getTagN0_refines rep callee39
          have hok1 := getTagN_drop hok_drop
          have hdrop_lt1 : (bytes.drop (i + n1)).length < (bytes.drop i).length := by
            rw [← List.drop_drop]; exact drop_length_lt_of_getTagN hok_drop
          rw [List.drop_drop] at hrep1
          obtain rfl := matchPattern_tuple2_bind rfl mt34
          obtain ⟨v54, m55, bs56, d57, mt58, d59⟩ := d35.letValue_inv
          obtain ⟨vs60, m61, args62, callee63⟩ := d57.call_inv
          obtain ⟨v64, vs65, m66, rfl, d67, args68⟩ := args62.cons_inv
          obtain ⟨l69, rfl⟩ := d67.var_inv; simp at l69; subst l69
          obtain ⟨v70, vs71, m72, rfl, d73, args74⟩ := args68.cons_inv
          obtain ⟨x75, y76, m77, d78, d79, op80⟩ := d73.binary_inv
          obtain ⟨l81, rfl⟩ := d78.var_inv; simp at l81; subst l81
          obtain ⟨rfl, rfl⟩ := d79.literal_inv
          simp only [evalBinOp, Except.ok.injEq] at op80
          have hv70 : v70 = .field ((count + 1 : Nat) : F) := by
            rw [← op80]; congr 1; push_cast; ring
          subst hv70
          obtain ⟨rfl, rfl⟩ := args74.nil_inv
          rw [instanceName_plain_some] at callee63
          obtain ⟨ext1, tailVals, n2, tailListPtr, restPtr2, hprog2, hok2, hlen2, rfl, tailListRep, hrep2⟩ :=
            ih (by omega) hrep1 callee63
          obtain rfl := matchPattern_tuple2_bind rfl mt58
          obtain ⟨vs95, args96, rfl⟩ := d59.tuple_inv
          obtain ⟨v97, vs98, m99, rfl, d100, args101⟩ := args96.cons_inv
          obtain ⟨v102, m103, d104, rfl, rfl⟩ := d100.store_inv
          obtain ⟨vs105, args106, rfl⟩ := d104.construct_inv
          obtain ⟨v107, vs108, m109, rfl, d110, args111⟩ := args106.cons_inv
          obtain ⟨l112, rfl⟩ := d110.var_inv; simp at l112; subst l112
          obtain ⟨v113, vs114, m115, rfl, d116, args117⟩ := args111.cons_inv
          obtain ⟨l118, rfl⟩ := d116.var_inv; simp at l118; subst l118
          obtain ⟨rfl, rfl⟩ := args117.nil_inv
          obtain ⟨v119, vs120, m121, rfl, d122, args123⟩ := args101.cons_inv
          obtain ⟨l124, rfl⟩ := d122.var_inv; simp at l124; subst l124
          obtain ⟨rfl, rfl⟩ := args123.nil_inv
          rw [value_type_construct]
          have ext2 := Aiur.Library.List.allocCons_extends u64ListEnum (u64Value t.value.toNat) tailListPtr m103
          refine ⟨ext1.trans ext2, t.value :: tailVals, n1 + n2,
            (Aiur.Library.List.allocCons u64ListEnum (u64Value t.value.toNat) tailListPtr m103).1, restPtr2,
            ?_, ?_, by simp [hlen2], rfl,
            Aiur.Library.List.allocCons_rep u64ListEnum Aiur.Library.repU64_heapMono₂
              (repU64_u64Value m103 t.value) tailListRep,
            by rw [← Nat.add_assoc]; exact Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext2 hrep2⟩
          · rw [show i + (n1 + n2) = i + n1 + n2 by omega]; omega
          · rw [Ixon.getTagN0Values]
            simp [bind, EStateM.bind, hok1, hok2, pure, EStateM.pure, Nat.add_assoc]

theorem evalExpr_reject_ctor_inv {types : Types} {locals : Environment F Nat}
    {varName ctor : String} {wildcards : List (Generic.Pattern F)} {ptr : SourceValue F}
    {msg : Option String} {failBody okBody : Generic.Expr F}
    {before after : Heap F} {result : SourceValue F}
    (hvar : locals.find? (·.1 == varName) = some (varName, ptr))
    (ev : EvalExpr W types locals
      (.matchValue (.load (.var varName)) [
        ((.construct (.named "Ixon::Expr" []) ctor wildcards),
         (.letValue .wildcard
           (.builtin (.assertEq { message := msg, runtimeCheck := true }) [(.literal 0), (.literal 1)])
           failBody)),
        (.wildcard, okBody)])
      before result after) :
    (∃ v, loadValue before ptr = .ok v ∧
      W.matchPattern types before (.construct (.named "Ixon::Expr" []) ctor wildcards) v = .ok none) ∧
    EvalExpr W types locals okBody before result after := by
  obtain ⟨v_scrut, m_scrut, bs_arm, body_arm, d_scrut, sel_arm, d_arm⟩ := ev.matchValue_inv
  obtain ⟨v_ptr, d_var, hload⟩ := d_scrut.load_inv
  obtain ⟨l_var, rfl⟩ := d_var.var_inv
  rw [hvar, Option.some.injEq, Prod.mk.injEq] at l_var
  rcases l_var with ⟨_, rfl⟩
  rw [SourceSemantics.selectArm] at sel_arm
  cases hmp : W.matchPattern types m_scrut (.construct (.named "Ixon::Expr" []) ctor wildcards) v_scrut with
  | error e =>
    rw [hmp] at sel_arm
    cases sel_arm
  | ok opt =>
    rw [hmp] at sel_arm
    cases opt with
    | some bs =>
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
        Prod.mk.injEq] at sel_arm
      rcases sel_arm with ⟨rfl, rfl⟩
      exact (evalExpr_assertEq_zero_one_false d_arm).elim
    | none =>
      simp only [bind, Except.bind] at sel_arm
      obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel_arm
      exact ⟨⟨v_scrut, hload, hmp⟩, d_arm⟩

theorem repExpr_ne_app {h : Heap F} {e : Ixon.Expr} {ptr v : SourceValue F}
    (rep : RepExpr h e ptr) (hload : loadValue h ptr = .ok v)
    (hmp : W.matchPattern [] h (.construct (.named "Ixon::Expr" []) "App" [.wildcard, .wildcard]) v = .ok none) :
    ∀ fnE arg, e ≠ .app fnE arg := by
  intro fnE arg heq
  subst heq
  cases rep with
  | app cell _ _ =>
    simp only [loadValue, cell, value_type_construct, ne_self_iff_false, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hload
    subst hload
    have hctor : constructorName [] (.named "Ixon::Expr" []) = "Ixon::Expr" := by
      simp [constructorName, Ty.toCore, Instance.symbol]
    simp [matchPattern_construct, hctor, matchListWith, matchPattern_wildcard,
      bind, Except.bind, pure, Except.pure] at hmp

theorem repExpr_ne_lam {h : Heap F} {e : Ixon.Expr} {ptr v : SourceValue F}
    (rep : RepExpr h e ptr) (hload : loadValue h ptr = .ok v)
    (hmp : W.matchPattern [] h (.construct (.named "Ixon::Expr" []) "Lam" [.wildcard, .wildcard]) v = .ok none) :
    ∀ ty body, e ≠ .lam ty body := by
  intro ty body heq
  subst heq
  cases rep with
  | lam cell _ _ =>
    simp only [loadValue, cell, value_type_construct, ne_self_iff_false, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hload
    subst hload
    have hctor : constructorName [] (.named "Ixon::Expr" []) = "Ixon::Expr" := by
      simp [constructorName, Ty.toCore, Instance.symbol]
    simp [matchPattern_construct, hctor, matchListWith, matchPattern_wildcard,
      bind, Except.bind, pure, Except.pure] at hmp

theorem repExpr_ne_all {h : Heap F} {e : Ixon.Expr} {ptr v : SourceValue F}
    (rep : RepExpr h e ptr) (hload : loadValue h ptr = .ok v)
    (hmp : W.matchPattern [] h (.construct (.named "Ixon::Expr" []) "All" [.wildcard, .wildcard]) v = .ok none) :
    ∀ ty body, e ≠ .all ty body := by
  intro ty body heq
  subst heq
  cases rep with
  | all cell _ _ =>
    simp only [loadValue, cell, value_type_construct, ne_self_iff_false, Bool.false_eq_true, ↓reduceIte,
      bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hload
    subst hload
    have hctor : constructorName [] (.named "Ixon::Expr" []) = "Ixon::Expr" := by
      simp [constructorName, Ty.toCore, Instance.symbol]
    simp [matchPattern_construct, hctor, matchListWith, matchPattern_wildcard,
      bind, Except.bind, pure, Except.pure] at hmp

theorem match_not_app_ok {e : Ixon.Expr} (hne : ∀ fnE arg, e ≠ .app fnE arg) :
    (match e with
     | .app .. => (throw "getExpr: non-canonical app base" : Ixon.GetM Unit)
     | _ => pure ()) = pure () := by
  cases e with
  | app fnE arg => exact (hne fnE arg rfl).elim
  | _ => rfl

theorem match_not_lam_ok {e : Ixon.Expr} (hne : ∀ ty body, e ≠ .lam ty body) :
    (match e with
     | .lam .. => (throw "getExpr: non-canonical lam telescope" : Ixon.GetM Unit)
     | _ => pure ()) = pure () := by
  cases e with
  | lam ty body => exact (hne ty body rfl).elim
  | _ => rfl

theorem match_not_all_ok {e : Ixon.Expr} (hne : ∀ ty body, e ≠ .all ty body) :
    (match e with
     | .all .. => (throw "getExpr: non-canonical all telescope" : Ixon.GetM Unit)
     | _ => pure ()) = pure () := by
  cases e with
  | all ty body => exact (hne ty body rfl).elim
  | _ => rfl

theorem matchPattern_u64Value_array8 {types : Types} {heap : Heap F} {sz : Nat}
    {bs : Environment F Nat}
    (mt : W.matchPattern types heap
      (.array [(.bind "head"), (.bind "b1"), (.bind "b2"), (.bind "b3"),
               (.bind "b4"), (.bind "b5"), (.bind "b6"), (.bind "b7")])
      (u64Value sz) = .ok (some bs)) :
    bs = [
      ("head", .field ((sz % 256 : Nat) : F)),
      ("b1", .field ((sz / 256 % 256 : Nat) : F)),
      ("b2", .field ((sz / 65536 % 256 : Nat) : F)),
      ("b3", .field ((sz / 16777216 % 256 : Nat) : F)),
      ("b4", .field ((sz / 4294967296 % 256 : Nat) : F)),
      ("b5", .field ((sz / 1099511627776 % 256 : Nat) : F)),
      ("b6", .field ((sz / 281474976710656 % 256 : Nat) : F)),
      ("b7", .field ((sz / 72057594037927936 % 256 : Nat) : F))] := by
  unfold u64Value at mt
  rw [matchPattern_array] at mt
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, Option.some.injEq] at mt
  exact mt.symm

/-- Bounded inductive hypothesis for `IxonDeserialize::get_expr` at any reader
offset `j` whose remaining slice `bytes.drop j` has length `< bound`. -/
def ExprRefinesAtUpTo (bytes : List UInt8) (bound : Nat) : Prop :=
  ∀ {j : Nat} {stream r : SourceValue F} {h h' : Heap F},
    (bytes.drop j).length < bound →
    Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop j) stream →
    EvalFn W "IxonDeserialize::get_expr" [stream] h r h' →
    Heap.Extends h h' ∧
    ∃ (e : Ixon.Expr) (n : Nat) (exprPtr restPtr : SourceValue F),
      0 < n ∧
      (bytes.drop (j + n)).length < (bytes.drop j).length ∧
      (∀ fuel, (bytes.drop j).length < fuel →
        Ixon.getExprFuel fuel { idx := j, bytes := ⟨bytes.toArray⟩ } =
          .ok e { idx := j + n, bytes := ⟨bytes.toArray⟩ }) ∧
      r = .tuple [exprPtr, restPtr] ∧
      RepExpr h' e exprPtr ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (j + n)) restPtr

theorem ExprRefinesAtUpTo.mono {bytes : List UInt8} {b1 b2 : Nat} (hle : b1 ≤ b2)
    (h : ExprRefinesAtUpTo bytes b2) : ExprRefinesAtUpTo bytes b1 :=
  fun hlt rep ev => h (Nat.lt_of_lt_of_le hlt hle) rep ev

/-- **Refinement of `IxonDeserialize::get_app_telescope` at offset `i`** under
`ExprRefinesAtUpTo bytes ((bytes.drop i).length + 1)`. -/
theorem getAppTelescope_refines_at_of_ih (count : Nat) (hpos : 0 < count)
    (hcount : count < 72057594037927936) :
    ∀ {bytes : List UInt8} {i : Nat} {acc : Ixon.Expr}
      {accPtr stream r : SourceValue F} {h h' : Heap F},
      ExprRefinesAtUpTo bytes ((bytes.drop i).length + 1) →
      RepExpr h acc accPtr →
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream →
      EvalFn W "IxonDeserialize::get_app_telescope" [accPtr, stream, .field (count : F)] h r h' →
      Heap.Extends h h' ∧
      ∃ (res : Ixon.Expr) (n : Nat) (resPtr restPtr : SourceValue F),
        (bytes.drop (i + n)).length + count ≤ (bytes.drop i).length ∧
        (∀ fuel, (bytes.drop i).length < fuel →
          Ixon.getExprAppArgs (Ixon.getExprFuel fuel) count acc
            { idx := i, bytes := ⟨bytes.toArray⟩ } =
            .ok res { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
        r = .tuple [resPtr, restPtr] ∧
        RepExpr h' res resPtr ∧
        Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  induction count with
  | zero => omega
  | succ count ih =>
    intro bytes i acc accPtr stream r h h' hIH hacc hrep ev
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_app_telescope.lookup
      (by simp [IxVM_A.IxonDeserialize.get_app_telescope, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_app_telescope] at body
    obtain ⟨v0, m1, bs2, body3, d4, sel5, d6⟩ := body.matchValue_inv
    obtain ⟨l7, rfl⟩ := d4.var_inv; simp at l7; subst l7
    cases count with
    | zero =>
      rcases selectArm_literal_inv sel5 with ⟨_, rfl, rfl⟩ | ⟨hc1, _⟩
      · obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d6.letValue_inv
        obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
        obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
        obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
        obtain ⟨rfl, rfl⟩ := args44.nil_inv
        rw [instanceName_plain_some] at callee39
        obtain ⟨ext1, arg, n1, argPtr, restPtr1, hn1_pos, hdrop_lt1, hfuel_arg, rfl, argRep, hrep1⟩ :=
          hIH (Nat.lt_succ_self _) hrep callee39
        obtain rfl := matchPattern_tuple2_bind rfl mt34
        obtain ⟨vs50, args51, rfl⟩ := d35.tuple_inv
        obtain ⟨v52, vs53, m54, rfl, d55, args56⟩ := args51.cons_inv
        obtain ⟨v57, m58, d59, rfl, rfl⟩ := d55.store_inv
        obtain ⟨vs60, args61, rfl⟩ := d59.construct_inv
        obtain ⟨v62, vs63, m64, rfl, d65, args66⟩ := args61.cons_inv
        obtain ⟨l67, rfl⟩ := d65.var_inv; simp at l67; subst l67
        obtain ⟨v68, vs69, m70, rfl, d71, args72⟩ := args66.cons_inv
        obtain ⟨l73, rfl⟩ := d71.var_inv; simp at l73; subst l73
        obtain ⟨rfl, rfl⟩ := args72.nil_inv
        obtain ⟨v74, vs75, m76, rfl, d77, args78⟩ := args56.cons_inv
        obtain ⟨l79, rfl⟩ := d77.var_inv; simp at l79; subst l79
        obtain ⟨rfl, rfl⟩ := args78.nil_inv
        simp only [instanceName_plain_some, value_type_construct]
        let cellApp : SourceValue F := .construct "Ixon::Expr" "App" [accPtr, argPtr]
        have extStore : Heap.Extends m58 (m58 ++ [cellApp]) := Heap.Extends.snoc m58 cellApp
        have happRep : RepExpr (m58 ++ [cellApp]) (.app acc arg) (.ptr (.enum "Ixon::Expr") m58.length) :=
          .app (by simp [cellApp]) ((hacc.mono ext1).mono extStore) (argRep.mono extStore)
        have hrep1' := Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum extStore hrep1
        refine ⟨ext1.trans extStore, .app acc arg, n1, .ptr (.enum "Ixon::Expr") m58.length, restPtr1,
          by omega, fun fuel hfuel => ?_, rfl, happRep, hrep1'⟩
        have harg_ok := hfuel_arg fuel hfuel
        simp [Ixon.getExprAppArgs, bind, EStateM.bind, harg_ok, pure, EStateM.pure]
      · exact (hc1 (by simp)).elim
    | succ count =>
      have hne1 : ((count + 2 : Nat) : F) ≠ 1 := natCast_ne_one_of_lt (by omega) hcount
      rcases selectArm_literal_inv sel5 with ⟨hc1, _, _⟩ | ⟨_, sel6⟩
      · exact (hne1 (by
          rw [show ((count + 2 : Nat) : F) = ((count + 1 : Nat) : F) + 1 by push_cast; ring]
          exact Value.field.inj hc1)).elim
      · obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel6
        obtain ⟨v30, m31, bs32, d33, mt34, d35⟩ := d6.letValue_inv
        obtain ⟨vs36, m37, args38, callee39⟩ := d33.call_inv
        obtain ⟨v40, vs41, m42, rfl, d43, args44⟩ := args38.cons_inv
        obtain ⟨l45, rfl⟩ := d43.var_inv; simp at l45; subst l45
        obtain ⟨rfl, rfl⟩ := args44.nil_inv
        rw [instanceName_plain_some] at callee39
        obtain ⟨ext1, arg, n1, argPtr, restPtr1, hn1_pos, hdrop_lt1, hfuel_arg, rfl, argRep, hrep1⟩ :=
          hIH (Nat.lt_succ_self _) hrep callee39
        obtain rfl := matchPattern_tuple2_bind rfl mt34
        obtain ⟨vs46, m47, args48, callee49⟩ := d35.call_inv
        obtain ⟨v50, vs51, m52, rfl, d53, args54⟩ := args48.cons_inv
        obtain ⟨v55, m56, d57, rfl, rfl⟩ := d53.store_inv
        obtain ⟨vs58, args59, rfl⟩ := d57.construct_inv
        obtain ⟨v60, vs61, m62, rfl, d63, args64⟩ := args59.cons_inv
        obtain ⟨l65, rfl⟩ := d63.var_inv; simp at l65; subst l65
        obtain ⟨v66, vs67, m68, rfl, d69, args70⟩ := args64.cons_inv
        obtain ⟨l71, rfl⟩ := d69.var_inv; simp at l71; subst l71
        obtain ⟨rfl, rfl⟩ := args70.nil_inv
        obtain ⟨v72, vs73, m74, rfl, d75, args76⟩ := args54.cons_inv
        obtain ⟨l77, rfl⟩ := d75.var_inv; simp at l77; subst l77
        obtain ⟨v78, vs79, m80, rfl, d81, args82⟩ := args76.cons_inv
        obtain ⟨x83, y84, m85, d86, d87, op88⟩ := d81.binary_inv
        obtain ⟨l89, rfl⟩ := d86.var_inv; simp at l89; subst l89
        obtain ⟨rfl, rfl⟩ := d87.literal_inv
        simp only [evalBinOp, Except.ok.injEq] at op88
        have hv78 : v78 = .field ((count + 1 : Nat) : F) := by
          rw [← op88]; congr 1; push_cast; ring
        subst hv78
        obtain ⟨rfl, rfl⟩ := args82.nil_inv
        simp only [instanceName_plain_some, value_type_construct] at callee49
        let cellApp : SourceValue F := .construct "Ixon::Expr" "App" [accPtr, argPtr]
        have extStore : Heap.Extends m56 (m56 ++ [cellApp]) := Heap.Extends.snoc m56 cellApp
        have happRep : RepExpr (m56 ++ [cellApp]) (.app acc arg) (.ptr (.enum "Ixon::Expr") m56.length) :=
          .app (by simp [cellApp]) ((hacc.mono ext1).mono extStore) (argRep.mono extStore)
        have hrep1' := Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum extStore hrep1
        have hIH' : ExprRefinesAtUpTo bytes ((bytes.drop (i + n1)).length + 1) :=
          hIH.mono (by omega)
        obtain ⟨ext2, res, n2, resPtr, restPtr2, hprog2, hfuel_rest, rfl, resRep, hrep2⟩ :=
          ih (by omega) (by omega) hIH' happRep hrep1' callee49
        rw [Nat.add_assoc] at hprog2 hrep2
        refine ⟨(ext1.trans extStore).trans ext2, res, n1 + n2, resPtr, restPtr2,
          by omega, fun fuel hfuel => ?_, rfl, resRep, hrep2⟩
        have harg_ok := hfuel_arg fuel hfuel
        have hrest_ok := hfuel_rest fuel (by omega)
        rw [Nat.add_assoc] at hrest_ok
        rw [Ixon.getExprAppArgs]
        simp [bind, EStateM.bind, harg_ok, hrest_ok]

/-- **Refinement of `IxonDeserialize::get_lam_telescope` at offset `i`** under
`ExprRefinesAtUpTo bytes ((bytes.drop i).length + 1)`. -/
theorem getLamTelescope_refines_at_of_ih (count : Nat) (hcount : count < 72057594037927936) :
    ∀ {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F},
      ExprRefinesAtUpTo bytes ((bytes.drop i).length + 1) →
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream →
      EvalFn W "IxonDeserialize::get_lam_telescope" [stream, .field (count : F)] h r h' →
      Heap.Extends h h' ∧
      ∃ (binders : List Ixon.Expr) (body : Ixon.Expr)
        (nb n : Nat) (resPtr restPtr : SourceValue F),
        0 < n ∧
        (bytes.drop (i + n)).length + (count + 1) ≤ (bytes.drop i).length ∧
        (∀ ty b, body ≠ .lam ty b) ∧
        (∀ fuel, (bytes.drop i).length < fuel →
          Ixon.getExprLamBinders (Ixon.getExprFuel fuel) count
            { idx := i, bytes := ⟨bytes.toArray⟩ } =
            .ok binders { idx := i + nb, bytes := ⟨bytes.toArray⟩ } ∧
          Ixon.getExprFuel fuel { idx := i + nb, bytes := ⟨bytes.toArray⟩ } =
            .ok body { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
        r = .tuple [resPtr, restPtr] ∧
        RepExpr h' (binders.foldr (fun ty result => .lam ty result) body) resPtr ∧
        Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  induction count with
  | zero =>
    intro bytes i stream r h h' hIH hrep ev
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_lam_telescope.lookup
      (by simp [IxVM_A.IxonDeserialize.get_lam_telescope, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_lam_telescope] at body
    obtain ⟨v0, m1, bs2, body3, d4, sel5, d6⟩ := body.matchValue_inv
    obtain ⟨l7, rfl⟩ := d4.var_inv; simp at l7; subst l7
    rcases selectArm_literal_inv sel5 with ⟨_, rfl, rfl⟩ | ⟨hc0, _⟩
    · obtain ⟨v27, m28, bs29, d30, mt31, d32⟩ := d6.letValue_inv
      obtain ⟨vs33, m34, args35, callee36⟩ := d30.call_inv
      obtain ⟨v37, vs38, m39, rfl, d40, args41⟩ := args35.cons_inv
      obtain ⟨l42, rfl⟩ := d40.var_inv; simp at l42; subst l42
      obtain ⟨rfl, rfl⟩ := args41.nil_inv
      rw [instanceName_plain_some] at callee36
      obtain ⟨ext1, bodyExpr, n1, bodyPtr, restPtr1, hn1_pos, hdrop_lt1, hfuel_body, rfl, bodyRep, hrep1⟩ :=
        hIH (Nat.lt_succ_self _) hrep callee36
      obtain rfl := matchPattern_tuple2_bind rfl mt31
      obtain ⟨⟨v_load, hload, hmp⟩, d_ok⟩ := evalExpr_reject_ctor_inv rfl d32
      have hne_lam := repExpr_ne_lam bodyRep hload hmp
      obtain ⟨vs50, args51, rfl⟩ := d_ok.tuple_inv
      obtain ⟨v52, vs53, m54, rfl, d55, args56⟩ := args51.cons_inv
      obtain ⟨l57, rfl⟩ := d55.var_inv; simp at l57; subst l57
      obtain ⟨v58, vs59, m60, rfl, d61, args62⟩ := args56.cons_inv
      obtain ⟨l63, rfl⟩ := d61.var_inv; simp at l63; subst l63
      obtain ⟨rfl, rfl⟩ := args62.nil_inv
      refine ⟨ext1, [], bodyExpr, 0, n1, bodyPtr, restPtr1, hn1_pos, by omega, hne_lam,
        fun fuel hfuel => ⟨by simp [Ixon.getExprLamBinders, pure, EStateM.pure],
          by simpa using hfuel_body fuel hfuel⟩,
        rfl, bodyRep, hrep1⟩
    · exact (hc0 (by simp)).elim
  | succ count ih =>
    intro bytes i stream r h h' hIH hrep ev
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_lam_telescope.lookup
      (by simp [IxVM_A.IxonDeserialize.get_lam_telescope, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_lam_telescope] at body
    obtain ⟨v0, m1, bs2, body3, d4, sel5, d6⟩ := body.matchValue_inv
    obtain ⟨l7, rfl⟩ := d4.var_inv; simp at l7; subst l7
    have hne0 : ((count + 1 : Nat) : F) ≠ 0 := natCast_ne_zero_of_lt (by omega) hcount
    rcases selectArm_literal_inv sel5 with ⟨hc0, _, _⟩ | ⟨_, sel6⟩
    · exact (hne0 (by simpa using Value.field.inj hc0)).elim
    · obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel6
      -- let (ty, s2) = get_expr(stream)
      obtain ⟨v46, m47, bs48, d49, mt50, d51⟩ := d6.letValue_inv
      obtain ⟨vs52, m53, args54, callee55⟩ := d49.call_inv
      obtain ⟨v56, vs57, m58, rfl, d59, args60⟩ := args54.cons_inv
      obtain ⟨l61, rfl⟩ := d59.var_inv; simp at l61; subst l61
      obtain ⟨rfl, rfl⟩ := args60.nil_inv
      rw [instanceName_plain_some] at callee55
      obtain ⟨ext1, ty, n2, tyPtr, restPtr2, hn2_pos, hdrop_lt2, hfuel_ty, rfl, tyRep, hrep2⟩ :=
        hIH (Nat.lt_succ_self _) hrep callee55
      obtain rfl := matchPattern_tuple2_bind rfl mt50
      -- let (inner, s3) = get_lam_telescope(s2, count - 1)
      obtain ⟨v62, m63, bs64, d65, mt66, d67⟩ := d51.letValue_inv
      obtain ⟨vs68, m69, args70, callee71⟩ := d65.call_inv
      obtain ⟨v72, vs73, m74, rfl, d75, args76⟩ := args70.cons_inv
      obtain ⟨l77, rfl⟩ := d75.var_inv; simp at l77; subst l77
      obtain ⟨v78, vs79, m80, rfl, d81, args82⟩ := args76.cons_inv
      obtain ⟨x83, y84, m85, d86, d87, op88⟩ := d81.binary_inv
      obtain ⟨l89, rfl⟩ := d86.var_inv; simp at l89; subst l89
      obtain ⟨rfl, rfl⟩ := d87.literal_inv
      simp only [evalBinOp, Except.ok.injEq] at op88
      have hv78 : v78 = .field (count : F) := by
        rw [← op88]; congr 1; ring
      subst hv78
      obtain ⟨rfl, rfl⟩ := args82.nil_inv
      rw [instanceName_plain_some] at callee71
      have hIH2 : ExprRefinesAtUpTo bytes ((bytes.drop (i + n2)).length + 1) :=
        hIH.mono (by omega)
      obtain ⟨ext2, tailBinders, bodyExpr, nb, n3, innerPtr, restPtr3,
          hn3_pos, hprog3, hne_lam, hfuel_tail, rfl, innerRep, hrep3⟩ :=
        ih (by omega) hIH2 hrep2 callee71
      obtain rfl := matchPattern_tuple2_bind rfl mt66
      -- ((&(Lam(ty, inner))), s3)
      obtain ⟨vs93, args94, rfl⟩ := d67.tuple_inv
      obtain ⟨v95, vs96, m97, rfl, d98, args99⟩ := args94.cons_inv
      obtain ⟨v100, m101, d102, rfl, rfl⟩ := d98.store_inv
      obtain ⟨vs103, args104, rfl⟩ := d102.construct_inv
      obtain ⟨v111, vs112, m113, rfl, d114, args115⟩ := args104.cons_inv
      obtain ⟨l116, rfl⟩ := d114.var_inv; simp at l116; subst l116
      obtain ⟨v117, vs118, m119, rfl, d120, args121⟩ := args115.cons_inv
      obtain ⟨l122, rfl⟩ := d120.var_inv; simp at l122; subst l122
      obtain ⟨rfl, rfl⟩ := args121.nil_inv
      obtain ⟨v123, vs124, m125, rfl, d126, args127⟩ := args99.cons_inv
      obtain ⟨l128, rfl⟩ := d126.var_inv; simp at l128; subst l128
      obtain ⟨rfl, rfl⟩ := args127.nil_inv
      simp only [instanceName_plain_some, value_type_construct]
      let cellLam : SourceValue F := .construct "Ixon::Expr" "Lam" [tyPtr, innerPtr]
      have extStore : Heap.Extends m101 (m101 ++ [cellLam]) := Heap.Extends.snoc m101 cellLam
      have lamRep : RepExpr (m101 ++ [cellLam])
          ((ty :: tailBinders).foldr (fun ty result => .lam ty result) bodyExpr)
          (.ptr (.enum "Ixon::Expr") m101.length) :=
        .lam (by simp [cellLam]) ((tyRep.mono ext2).mono extStore) (innerRep.mono extStore)
      have hrep3' := Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum extStore hrep3
      rw [show i + n2 + n3 = i + (n2 + n3) by omega] at hprog3 hrep3'
      refine ⟨(ext1.trans ext2).trans extStore, ty :: tailBinders, bodyExpr,
        n2 + nb, n2 + n3, .ptr (.enum "Ixon::Expr") m101.length, restPtr3,
        by omega, by omega, hne_lam, fun fuel hfuel => ?_, rfl, lamRep, hrep3'⟩
      have hty_ok := hfuel_ty fuel (by omega)
      obtain ⟨htail_b, htail_body⟩ := hfuel_tail fuel (by omega)
      rw [show i + n2 + nb = i + (n2 + nb) by omega] at htail_b htail_body
      rw [show i + n2 + n3 = i + (n2 + n3) by omega] at htail_body
      refine ⟨?_, htail_body⟩
      simp [Ixon.getExprLamBinders, bind, EStateM.bind, hty_ok, htail_b, pure, EStateM.pure]

/-- **Refinement of `IxonDeserialize::get_all_telescope` at offset `i`** under
`ExprRefinesAtUpTo bytes ((bytes.drop i).length + 1)`. -/
theorem getAllTelescope_refines_at_of_ih (count : Nat) (hcount : count < 72057594037927936) :
    ∀ {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F},
      ExprRefinesAtUpTo bytes ((bytes.drop i).length + 1) →
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream →
      EvalFn W "IxonDeserialize::get_all_telescope" [stream, .field (count : F)] h r h' →
      Heap.Extends h h' ∧
      ∃ (binders : List Ixon.Expr) (body : Ixon.Expr)
        (nb n : Nat) (resPtr restPtr : SourceValue F),
        0 < n ∧
        (bytes.drop (i + n)).length + (count + 1) ≤ (bytes.drop i).length ∧
        (∀ ty b, body ≠ .all ty b) ∧
        (∀ fuel, (bytes.drop i).length < fuel →
          Ixon.getExprAllBinders (Ixon.getExprFuel fuel) count
            { idx := i, bytes := ⟨bytes.toArray⟩ } =
            .ok binders { idx := i + nb, bytes := ⟨bytes.toArray⟩ } ∧
          Ixon.getExprFuel fuel { idx := i + nb, bytes := ⟨bytes.toArray⟩ } =
            .ok body { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
        r = .tuple [resPtr, restPtr] ∧
        RepExpr h' (binders.foldr (fun ty result => .all ty result) body) resPtr ∧
        Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  induction count with
  | zero =>
    intro bytes i stream r h h' hIH hrep ev
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_all_telescope.lookup
      (by simp [IxVM_A.IxonDeserialize.get_all_telescope, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_all_telescope] at body
    obtain ⟨v0, m1, bs2, body3, d4, sel5, d6⟩ := body.matchValue_inv
    obtain ⟨l7, rfl⟩ := d4.var_inv; simp at l7; subst l7
    rcases selectArm_literal_inv sel5 with ⟨_, rfl, rfl⟩ | ⟨hc0, _⟩
    · obtain ⟨v27, m28, bs29, d30, mt31, d32⟩ := d6.letValue_inv
      obtain ⟨vs33, m34, args35, callee36⟩ := d30.call_inv
      obtain ⟨v37, vs38, m39, rfl, d40, args41⟩ := args35.cons_inv
      obtain ⟨l42, rfl⟩ := d40.var_inv; simp at l42; subst l42
      obtain ⟨rfl, rfl⟩ := args41.nil_inv
      rw [instanceName_plain_some] at callee36
      obtain ⟨ext1, bodyExpr, n1, bodyPtr, restPtr1, hn1_pos, hdrop_lt1, hfuel_body, rfl, bodyRep, hrep1⟩ :=
        hIH (Nat.lt_succ_self _) hrep callee36
      obtain rfl := matchPattern_tuple2_bind rfl mt31
      obtain ⟨⟨v_load, hload, hmp⟩, d_ok⟩ := evalExpr_reject_ctor_inv rfl d32
      have hne_all := repExpr_ne_all bodyRep hload hmp
      obtain ⟨vs50, args51, rfl⟩ := d_ok.tuple_inv
      obtain ⟨v52, vs53, m54, rfl, d55, args56⟩ := args51.cons_inv
      obtain ⟨l57, rfl⟩ := d55.var_inv; simp at l57; subst l57
      obtain ⟨v58, vs59, m60, rfl, d61, args62⟩ := args56.cons_inv
      obtain ⟨l63, rfl⟩ := d61.var_inv; simp at l63; subst l63
      obtain ⟨rfl, rfl⟩ := args62.nil_inv
      refine ⟨ext1, [], bodyExpr, 0, n1, bodyPtr, restPtr1, hn1_pos, by omega, hne_all,
        fun fuel hfuel => ⟨by simp [Ixon.getExprAllBinders, pure, EStateM.pure],
          by simpa using hfuel_body fuel hfuel⟩,
        rfl, bodyRep, hrep1⟩
    · exact (hc0 (by simp)).elim
  | succ count ih =>
    intro bytes i stream r h h' hIH hrep ev
    have body := ev.function_inv IxVM_A.IxonDeserialize.get_all_telescope.lookup
      (by simp [IxVM_A.IxonDeserialize.get_all_telescope, ControlLower.hasControl])
    simp only [IxVM_A.IxonDeserialize.get_all_telescope] at body
    obtain ⟨v0, m1, bs2, body3, d4, sel5, d6⟩ := body.matchValue_inv
    obtain ⟨l7, rfl⟩ := d4.var_inv; simp at l7; subst l7
    have hne0 : ((count + 1 : Nat) : F) ≠ 0 := natCast_ne_zero_of_lt (by omega) hcount
    rcases selectArm_literal_inv sel5 with ⟨hc0, _, _⟩ | ⟨_, sel6⟩
    · exact (hne0 (by simpa using Value.field.inj hc0)).elim
    · obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel6
      -- let (ty, s2) = get_expr(stream)
      obtain ⟨v46, m47, bs48, d49, mt50, d51⟩ := d6.letValue_inv
      obtain ⟨vs52, m53, args54, callee55⟩ := d49.call_inv
      obtain ⟨v56, vs57, m58, rfl, d59, args60⟩ := args54.cons_inv
      obtain ⟨l61, rfl⟩ := d59.var_inv; simp at l61; subst l61
      obtain ⟨rfl, rfl⟩ := args60.nil_inv
      rw [instanceName_plain_some] at callee55
      obtain ⟨ext1, ty, n2, tyPtr, restPtr2, hn2_pos, hdrop_lt2, hfuel_ty, rfl, tyRep, hrep2⟩ :=
        hIH (Nat.lt_succ_self _) hrep callee55
      obtain rfl := matchPattern_tuple2_bind rfl mt50
      -- let (inner, s3) = get_all_telescope(s2, count - 1)
      obtain ⟨v62, m63, bs64, d65, mt66, d67⟩ := d51.letValue_inv
      obtain ⟨vs68, m69, args70, callee71⟩ := d65.call_inv
      obtain ⟨v72, vs73, m74, rfl, d75, args76⟩ := args70.cons_inv
      obtain ⟨l77, rfl⟩ := d75.var_inv; simp at l77; subst l77
      obtain ⟨v78, vs79, m80, rfl, d81, args82⟩ := args76.cons_inv
      obtain ⟨x83, y84, m85, d86, d87, op88⟩ := d81.binary_inv
      obtain ⟨l89, rfl⟩ := d86.var_inv; simp at l89; subst l89
      obtain ⟨rfl, rfl⟩ := d87.literal_inv
      simp only [evalBinOp, Except.ok.injEq] at op88
      have hv78 : v78 = .field (count : F) := by
        rw [← op88]; congr 1; ring
      subst hv78
      obtain ⟨rfl, rfl⟩ := args82.nil_inv
      rw [instanceName_plain_some] at callee71
      have hIH2 : ExprRefinesAtUpTo bytes ((bytes.drop (i + n2)).length + 1) :=
        hIH.mono (by omega)
      obtain ⟨ext2, tailBinders, bodyExpr, nb, n3, innerPtr, restPtr3,
          hn3_pos, hprog3, hne_all, hfuel_tail, rfl, innerRep, hrep3⟩ :=
        ih (by omega) hIH2 hrep2 callee71
      obtain rfl := matchPattern_tuple2_bind rfl mt66
      -- ((&(All(ty, inner))), s3)
      obtain ⟨vs93, args94, rfl⟩ := d67.tuple_inv
      obtain ⟨v95, vs96, m97, rfl, d98, args99⟩ := args94.cons_inv
      obtain ⟨v100, m101, d102, rfl, rfl⟩ := d98.store_inv
      obtain ⟨vs103, args104, rfl⟩ := d102.construct_inv
      obtain ⟨v111, vs112, m113, rfl, d114, args115⟩ := args104.cons_inv
      obtain ⟨l116, rfl⟩ := d114.var_inv; simp at l116; subst l116
      obtain ⟨v117, vs118, m119, rfl, d120, args121⟩ := args115.cons_inv
      obtain ⟨l122, rfl⟩ := d120.var_inv; simp at l122; subst l122
      obtain ⟨rfl, rfl⟩ := args121.nil_inv
      obtain ⟨v123, vs124, m125, rfl, d126, args127⟩ := args99.cons_inv
      obtain ⟨l128, rfl⟩ := d126.var_inv; simp at l128; subst l128
      obtain ⟨rfl, rfl⟩ := args127.nil_inv
      simp only [instanceName_plain_some, value_type_construct]
      let cellAll : SourceValue F := .construct "Ixon::Expr" "All" [tyPtr, innerPtr]
      have extStore : Heap.Extends m101 (m101 ++ [cellAll]) := Heap.Extends.snoc m101 cellAll
      have allRep : RepExpr (m101 ++ [cellAll])
          ((ty :: tailBinders).foldr (fun ty result => .all ty result) bodyExpr)
          (.ptr (.enum "Ixon::Expr") m101.length) :=
        .all (by simp [cellAll]) ((tyRep.mono ext2).mono extStore) (innerRep.mono extStore)
      have hrep3' := Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum extStore hrep3
      rw [show i + n2 + n3 = i + (n2 + n3) by omega] at hprog3 hrep3'
      refine ⟨(ext1.trans ext2).trans extStore, ty :: tailBinders, bodyExpr,
        n2 + nb, n2 + n3, .ptr (.enum "Ixon::Expr") m101.length, restPtr3,
        by omega, by omega, hne_all, fun fuel hfuel => ?_, rfl, allRep, hrep3'⟩
      have hty_ok := hfuel_ty fuel (by omega)
      obtain ⟨htail_b, htail_body⟩ := hfuel_tail fuel (by omega)
      rw [show i + n2 + nb = i + (n2 + nb) by omega] at htail_b htail_body
      rw [show i + n2 + n3 = i + (n2 + n3) by omega] at htail_body
      refine ⟨?_, htail_body⟩
      simp [Ixon.getExprAllBinders, bind, EStateM.bind, hty_ok, htail_b, pure, EStateM.pure]

/-- **Refinement of `IxonDeserialize::get_expr_let` at offset `i`** under
`ExprRefinesAtUpTo bytes ((bytes.drop i).length + 1)`: the header value `sz` is
below 16 (a `nonDep` bit and a `let` mode's code), and the type, value and body
follow. -/
theorem getExprLet_refines_at_of_ih (sz : UInt64) :
    ∀ {bytes : List UInt8} {i : Nat} {stream r : SourceValue F} {h h' : Heap F},
      ExprRefinesAtUpTo bytes ((bytes.drop i).length + 1) →
      Aiur.Library.Bytes.RepByteStream byteStreamEnum h (bytes.drop i) stream →
      EvalFn W "IxonDeserialize::get_expr_let" [stream, u64Value sz.toNat] h r h' →
      Heap.Extends h h' ∧
      sz.toNat < 16 ∧
      ∃ (ty val body : Ixon.Expr) (n : Nat) (resPtr restPtr : SourceValue F),
        0 < n ∧
        (bytes.drop (i + n)).length < (bytes.drop i).length ∧
        (∀ fuel, (bytes.drop i).length < fuel →
          (do
            let ty ← Ixon.getExprFuel fuel
            let val ← Ixon.getExprFuel fuel
            let body ← Ixon.getExprFuel fuel
            return Ixon.Expr.letE (sz.toNat % 2 == 1) (letModeOfCode (sz.toNat / 2)) ty val body :
              Ixon.GetM Ixon.Expr)
            { idx := i, bytes := ⟨bytes.toArray⟩ } =
            .ok (.letE (sz.toNat % 2 == 1) (letModeOfCode (sz.toNat / 2)) ty val body)
              { idx := i + n, bytes := ⟨bytes.toArray⟩ }) ∧
        r = .tuple [resPtr, restPtr] ∧
        RepExpr h' (.letE (sz.toNat % 2 == 1) (letModeOfCode (sz.toNat / 2)) ty val body) resPtr ∧
        Aiur.Library.Bytes.RepByteStream byteStreamEnum h' (bytes.drop (i + n)) restPtr := by
  intro bytes i stream r h h' hIH hrep ev
  have body := ev.function_inv IxVM_A.IxonDeserialize.get_expr_let.lookup
    (by simp [IxVM_A.IxonDeserialize.get_expr_let, ControlLower.hasControl])
  simp only [IxVM_A.IxonDeserialize.get_expr_let] at body
  obtain ⟨v0, m1, bs2, d3, mt4, d5⟩ := body.letValue_inv
  obtain ⟨l3, rfl⟩ := d3.var_inv; simp at l3; subst l3
  obtain rfl := matchPattern_u64Value_array8 mt4
  obtain ⟨_, m6, bs7, d8, mt9, d10⟩ := d5.letValue_inv
  obtain ⟨vs11, args12, app13⟩ := d8.builtin_inv
  obtain ⟨v14, vs15, m16, rfl, d17, args18⟩ := args12.cons_inv
  obtain ⟨x1, y7, _, d_add6, d_b7, op7⟩ := d17.binary_inv
  obtain ⟨x2, y6, _, d_add5, d_b6, op6⟩ := d_add6.binary_inv
  obtain ⟨x3, y5, _, d_add4, d_b5, op5⟩ := d_add5.binary_inv
  obtain ⟨x4, y4, _, d_add3, d_b4, op4⟩ := d_add4.binary_inv
  obtain ⟨x5, y3, _, d_add2, d_b3, op3⟩ := d_add3.binary_inv
  obtain ⟨y1, y2, _, d_b1, d_b2, op2⟩ := d_add2.binary_inv
  obtain ⟨lb1, rfl⟩ := evalExpr_toField_var d_b1; simp at lb1; subst lb1
  obtain ⟨lb2, rfl⟩ := evalExpr_toField_var d_b2; simp at lb2; subst lb2
  obtain ⟨lb3, rfl⟩ := evalExpr_toField_var d_b3; simp at lb3; subst lb3
  obtain ⟨lb4, rfl⟩ := evalExpr_toField_var d_b4; simp at lb4; subst lb4
  obtain ⟨lb5, rfl⟩ := evalExpr_toField_var d_b5; simp at lb5; subst lb5
  obtain ⟨lb6, rfl⟩ := evalExpr_toField_var d_b6; simp at lb6; subst lb6
  obtain ⟨lb7, rfl⟩ := evalExpr_toField_var d_b7; simp at lb7; subst lb7
  simp only [evalBinOp, Except.ok.injEq] at op2; subst op2
  simp only [evalBinOp, Except.ok.injEq] at op3; subst op3
  simp only [evalBinOp, Except.ok.injEq] at op4; subst op4
  simp only [evalBinOp, Except.ok.injEq] at op5; subst op5
  simp only [evalBinOp, Except.ok.injEq] at op6; subst op6
  simp only [evalBinOp, Except.ok.injEq] at op7; subst op7
  obtain ⟨v19, vs20, m21, rfl, d22, args23⟩ := args18.cons_inv
  obtain ⟨rfl, rfl⟩ := d22.literal_inv
  obtain ⟨rfl, rfl⟩ := args23.nil_inv
  simp only [Builtin.apply, evalAssertEq, Value.pointerFree, Bool.and_self,
    ↓reduceIte, Value.field.injEq] at app13
  split_ifs at app13 with hsum_eq
  have hsz_lt256 : sz.toNat < 256 := by
    have hlt_bound := sz.toNat_lt
    let S := sz.toNat / 256 % 256 + sz.toNat / 65536 % 256 + sz.toNat / 16777216 % 256 +
      sz.toNat / 4294967296 % 256 + sz.toNat / 1099511627776 % 256 +
      sz.toNat / 281474976710656 % 256 + sz.toNat / 72057594037927936 % 256
    have hcast : ((S : Nat) : F) = 0 := by
      dsimp [S]
      push_cast
      exact hsum_eq
    have hval := congrArg ZMod.val hcast
    rw [zmod_val_natCast_of_lt (by dsimp [S]; omega), ZMod.val_zero] at hval
    dsimp [S] at hval
    have hb7 : sz.toNat / 72057594037927936 % 256 = 0 := by omega
    have hb6 : sz.toNat / 281474976710656 % 256 = 0 := by omega
    have hb5 : sz.toNat / 1099511627776 % 256 = 0 := by omega
    have hb4 : sz.toNat / 4294967296 % 256 = 0 := by omega
    have hb3 : sz.toNat / 16777216 % 256 = 0 := by omega
    have hb2 : sz.toNat / 65536 % 256 = 0 := by omega
    have hb1 : sz.toNat / 256 % 256 = 0 := by omega
    have hlt7 : sz.toNat < 72057594037927936 := by omega
    have hlt6 : sz.toNat < 281474976710656 := by omega
    have hlt5 : sz.toNat < 1099511627776 := by omega
    have hlt4 : sz.toNat < 4294967296 := by omega
    have hlt3 : sz.toNat < 16777216 := by omega
    have hlt2 : sz.toNat < 65536 := by omega
    omega
  have hmod256 : sz.toNat % 256 = sz.toNat := Nat.mod_eq_of_lt hsz_lt256
  rw [matchPattern_wildcard] at mt9
  simp only [Except.ok.injEq, Option.some.injEq] at mt9; subst mt9
  obtain ⟨_, m24, bs25, d26, mt27, d28⟩ := d10.letValue_inv
  obtain ⟨vs29, args30, app31⟩ := d26.builtin_inv
  obtain ⟨v32, vs33, m34, rfl, d35, args36⟩ := args30.cons_inv
  obtain ⟨vs37, m38, args39, callee40⟩ := d35.call_inv
  obtain ⟨v41, vs42, m43, rfl, d44, args45⟩ := args39.cons_inv
  obtain ⟨l46, rfl⟩ := d44.var_inv; simp at l46; subst l46
  obtain ⟨v47, vs48, m49, rfl, d50, args51⟩ := args45.cons_inv
  obtain ⟨rfl, rfl⟩ := d50.global_literal_inv (x := ((16 : Nat) : F)) (eq_of_isLiteral (by decide +kernel))
  obtain ⟨rfl, rfl⟩ := args51.nil_inv
  rw [instanceName_plain_some, hmod256] at callee40
  obtain ⟨rfl, rfl⟩ := u8LessThan_refines hsz_lt256 (by omega) callee40
  obtain ⟨v52, vs53, m54, rfl, d55, args56⟩ := args36.cons_inv
  obtain ⟨rfl, rfl⟩ := d55.literal_inv
  obtain ⟨rfl, rfl⟩ := args56.nil_inv
  have hsz_lt16 : sz.toNat < 16 := by
    by_contra hge
    simp [hge, Builtin.apply, evalAssertEq, Value.pointerFree] at app31
  rw [matchPattern_wildcard] at mt27
  simp only [Except.ok.injEq, Option.some.injEq] at mt27; subst mt27
  -- let (ty, s1) = get_expr(s)
  obtain ⟨v57, m58, bs59, d60, mt61, d62⟩ := d28.letValue_inv
  obtain ⟨vs63, m64, args65, callee66⟩ := d60.call_inv
  obtain ⟨v67, vs68, m69, rfl, d70, args71⟩ := args65.cons_inv
  obtain ⟨l72, rfl⟩ := d70.var_inv; simp at l72; subst l72
  obtain ⟨rfl, rfl⟩ := args71.nil_inv
  rw [instanceName_plain_some] at callee66
  obtain ⟨ext1, ty, n2, tyPtr, restPtr2, hn2_pos, hdrop_lt2, hfuel_ty, rfl, tyRep, hrep2⟩ :=
    hIH (Nat.lt_succ_self _) hrep callee66
  obtain rfl := matchPattern_tuple2_bind rfl mt61
  -- let (value, s2) = get_expr(s1)
  obtain ⟨v118, m119, bs120, d121, mt122, d123⟩ := d62.letValue_inv
  obtain ⟨vs124, m125, args126, callee127⟩ := d121.call_inv
  obtain ⟨v128, vs129, m130, rfl, d131, args132⟩ := args126.cons_inv
  obtain ⟨l133, rfl⟩ := d131.var_inv; simp at l133; subst l133
  obtain ⟨rfl, rfl⟩ := args132.nil_inv
  rw [instanceName_plain_some] at callee127
  obtain ⟨ext2, val, n3, valPtr, restPtr3, hn3_pos, hdrop_lt3, hfuel_val, rfl, valRep, hrep3⟩ :=
    hIH (by omega) hrep2 callee127
  obtain rfl := matchPattern_tuple2_bind rfl mt122
  -- let (body, rest) = get_expr(s2)
  obtain ⟨v134, m135, bs136, d137, mt138, d139⟩ := d123.letValue_inv
  obtain ⟨vs140, m141, args142, callee143⟩ := d137.call_inv
  obtain ⟨v144, vs145, m146, rfl, d147, args148⟩ := args142.cons_inv
  obtain ⟨l149, rfl⟩ := d147.var_inv; simp at l149; subst l149
  obtain ⟨rfl, rfl⟩ := args148.nil_inv
  rw [instanceName_plain_some] at callee143
  obtain ⟨ext3, bodyExpr, n4, bodyPtr, restPtr4, hn4_pos, hdrop_lt4, hfuel_body, rfl, bodyRep, hrep4⟩ :=
    hIH (by omega) hrep3 callee143
  obtain rfl := matchPattern_tuple2_bind rfl mt138
  -- ((&(Let(UInt8::to_field(head), ty, value, body))), rest)
  obtain ⟨vs150, args151, rfl⟩ := d139.tuple_inv
  obtain ⟨v152, vs153, m154, rfl, d155, args156⟩ := args151.cons_inv
  obtain ⟨v157, m158, d159, rfl, rfl⟩ := d155.store_inv
  obtain ⟨vs160, args161, rfl⟩ := d159.construct_inv
  obtain ⟨v162, vs163, m164, rfl, d165, args166⟩ := args161.cons_inv
  obtain ⟨lhead, rfl⟩ := evalExpr_toField_var d165; simp at lhead; subst lhead
  obtain ⟨v186, vs187, m188, rfl, d189, args190⟩ := args166.cons_inv
  obtain ⟨l191, rfl⟩ := d189.var_inv; simp at l191; subst l191
  obtain ⟨v192, vs193, m194, rfl, d195, args196⟩ := args190.cons_inv
  obtain ⟨l197, rfl⟩ := d195.var_inv; simp at l197; subst l197
  obtain ⟨v198, vs199, m200, rfl, d201, args202⟩ := args196.cons_inv
  obtain ⟨l203, rfl⟩ := d201.var_inv; simp at l203; subst l203
  obtain ⟨rfl, rfl⟩ := args202.nil_inv
  obtain ⟨v204, vs205, m206, rfl, d207, args208⟩ := args156.cons_inv
  obtain ⟨l209, rfl⟩ := d207.var_inv; simp at l209; subst l209
  obtain ⟨rfl, rfl⟩ := args208.nil_inv
  simp only [instanceName_plain_some, value_type_construct]
  obtain ⟨-, hheader⟩ := letMode_ofHeader?_of_lt16 hsz_lt16
  let cellLet : SourceValue F := .construct "Ixon::Expr" "Let"
    [.field ((sz.toNat % 256 : Nat) : F), tyPtr, valPtr, bodyPtr]
  have hcell : (.construct "Ixon::Expr" "Let"
      [.field (((Ixon.LetMode.header (sz.toNat % 2 == 1) (letModeOfCode (sz.toNat / 2))).toNat : Nat) : F),
        tyPtr, valPtr, bodyPtr] : SourceValue F) =
      .construct "Ixon::Expr" "Let" [.field ((sz.toNat % 256 : Nat) : F), tyPtr, valPtr, bodyPtr] := by
    rw [hheader, hmod256]
  have extStore : Heap.Extends m158 (m158 ++ [cellLet]) := Heap.Extends.snoc m158 cellLet
  have letRep : RepExpr (m158 ++ [cellLet])
      (.letE (sz.toNat % 2 == 1) (letModeOfCode (sz.toNat / 2)) ty val bodyExpr)
      (.ptr (.enum "Ixon::Expr") m158.length) :=
    .letE (by rw [hcell]; simp [cellLet])
      (((tyRep.mono ext2).mono ext3).mono extStore)
      ((valRep.mono ext3).mono extStore)
      (bodyRep.mono extStore)
  have hrep4' := Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum extStore hrep4
  rw [show i + n2 + n3 + n4 = i + (n2 + n3 + n4) by omega] at hdrop_lt4 hrep4'
  refine ⟨((ext1.trans ext2).trans ext3).trans extStore, hsz_lt16, ty, val, bodyExpr,
    n2 + n3 + n4, .ptr (.enum "Ixon::Expr") m158.length, restPtr4,
    by omega, by omega, fun fuel hfuel => ?_, rfl, letRep, hrep4'⟩
  have hty_ok := hfuel_ty fuel (by omega)
  have hval_ok := hfuel_val fuel (by omega)
  have hbody_ok := hfuel_body fuel (by omega)
  rw [show i + n2 + n3 + n4 = i + (n2 + n3 + n4) by omega] at hbody_ok
  simp [bind, EStateM.bind, hty_ok, hval_ok, hbody_ok, pure, EStateM.pure]

end IxVM.Refinement.Deserialize
