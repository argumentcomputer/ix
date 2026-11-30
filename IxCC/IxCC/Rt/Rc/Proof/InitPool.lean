import IxCC.Rt.Rc.Pool
import IxCC.Rt.Rc.Gen.Proof.InitReady
import IxCC.Rt.Rc.Array.Proof.NatCell

/-! # `cx_init` with a literal pool, run (obligation O13 of lane nat-rc, option B)

`cxInitPool pool` (`Rt/Rc/Pool.lean`) is `cx_init` with the first object moved past the literal
pool and the pool's words stored after the context words. From its entry
(`cxInitPool_cases_exact`, the counterpart of `cxInit_cases_exact`): it fails with `heap` exactly
where `cx_init` does (`¬ RegionOk`); otherwise, on a region Lir may use, it returns without
charging the clock, with `InitPost` (the empty heap invariant, the stack budget, the permissions)
and exactly the memory `initMemoryPool`. The pool must fit the smallest region
(`Pool.bytes pool ≤ Pool.maxBytes`).

`cxInitPool_ready` is the counted heap's start: the empty allocator invariant
(`Gen.AllocatorReady`), the arena's extent, and the **static prefix**: every literal's static cell
(`StaticNatCell`) at `ctx + Pool.offset pool i` (`PoolAt`), all of them between the context block
and the arena (`PoolBelow`), so no allocator byte and no allocated cell is a pool byte
(`PoolBelow.not_allocBytes`, `PoolBelow.apart_allocated`). -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Pool

open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Procs IxCC.Lir
open IxCC.Rt.Rc.Procs (freeHeadAddress)
open IxCC.Rt.Rc.Array (StaticArrCell StaticNatCell ElemKind elemAddr ValAt arrayPayloadOffset)
open IxCC.X86 (Memory)

/-! ## The pool's stores -/

/-- The address of pool word `j`, as the store computes it. -/
def wordAddr (ctx : Word) (j : Nat) : Word := ctx + 0 + dispWord ((start + 8 * j : Nat) : Int)

theorem start_eq : start = 576 := rfl

theorem wordAddr_toNat {ctx : Word} {j : Nat} (h : ctx.toNat + start + 8 * j + 8 ≤ 2 ^ 64) :
    (wordAddr ctx j).toNat = ctx.toNat + start + 8 * j := by
  unfold wordAddr
  rw [dispWord_ofNat, UInt64.add_zero, addr_toNat (by omega)]
  omega

/-- The memory after storing `ws` as pool words `j, j + 1, …`. -/
def poolMem (m : Memory) (ctx : Word) : Nat → List Word → Memory
  | _, [] => m
  | j, w :: ws => poolMem (m.write .w64 (wordAddr ctx j) w) ctx (j + 1) ws

@[simp] theorem poolMem_readable {ctx : Word} : ∀ (m : Memory) (j : Nat) (ws : List Word),
    (poolMem m ctx j ws).readable = m.readable
  | _, _, [] => rfl
  | m, j, _ :: ws => by rw [poolMem, poolMem_readable _ _ ws]; simp [Memory.write]

@[simp] theorem poolMem_writable {ctx : Word} : ∀ (m : Memory) (j : Nat) (ws : List Word),
    (poolMem m ctx j ws).writable = m.writable
  | _, _, [] => rfl
  | m, j, _ :: ws => by rw [poolMem, poolMem_writable _ _ ws]; simp [Memory.write]

theorem poolMem_append {ctx : Word} : ∀ (m : Memory) (j : Nat) (xs ys : List Word),
    poolMem m ctx j (xs ++ ys) = poolMem (poolMem m ctx j xs) ctx (j + xs.length) ys
  | _, _, [], _ => rfl
  | m, j, x :: xs, ys => by
    rw [List.cons_append, poolMem, poolMem, poolMem_append _ (j + 1) xs ys, List.length_cons]
    congr 1
    omega

theorem execList_stores {ρ : Env} {ctx : Word} : ∀ (m : Memory) (j : Nat) (ws : List Word),
    (∀ k, j ≤ k → k < j + ws.length → ∀ i < 8, m.writable (wordAddr ctx k + UInt64.ofNat i) = true) →
    execList ρ m ctx (stores j ws) = some (ρ, poolMem m ctx j ws)
  | _, _, [], _ => rfl
  | m, j, w :: ws, h => by
    simp only [stores, execList, store, Stmt.exec, Addr.eval, Arg.eval_imm, Option.bind_eq_bind,
      Option.bind_some]
    have hw : m.write? .w64 (ctx + 0 + dispWord ((start + 8 * j : Nat) : Int)) w =
        .ok (m.write .w64 (wordAddr ctx j) w) :=
      write?_ok (w := .w64) (fun i hi => h j (Nat.le_refl _) (by simp) i (by simpa [X86.Width.bytes] using hi))
    rw [hw]
    simp only
    exact execList_stores _ (j + 1) ws fun k h1 h2 i hi => by
      simpa [Memory.write] using h k (by omega) (by simp; omega) i hi

/-- A word clear of every stored pool word keeps its value. -/
theorem poolMem_keep {ctx b v : Word} (hb : b.toNat + 8 ≤ 2 ^ 64) :
    ∀ (m : Memory) (j : Nat) (ws : List Word), WordAt m b v →
    (∀ k, j ≤ k → k < j + ws.length → (wordAddr ctx k).toNat + 8 ≤ 2 ^ 64 ∧
      (b.toNat + 8 ≤ (wordAddr ctx k).toNat ∨ (wordAddr ctx k).toNat + 8 ≤ b.toNat)) →
    WordAt (poolMem m ctx j ws) b v
  | _, _, [], hw, _ => hw
  | m, j, w :: ws, hw, h => by
    obtain ⟨ha, hd⟩ := h j (Nat.le_refl _) (by simp)
    exact poolMem_keep hb _ (j + 1) ws (hw.write_disjoint ha hb hd)
      fun k h1 h2 => h k (by omega) (by simp; omega)

/-- Each stored pool word holds its value. -/
theorem poolMem_word {ctx : Word} : ∀ (m : Memory) (j : Nat) (ws : List Word),
    ctx.toNat + start + 8 * (j + ws.length) ≤ 2 ^ 64 →
    (∀ k, j ≤ k → k < j + ws.length → ∀ i < 8, m.readable (wordAddr ctx k + UInt64.ofNat i) = true) →
    ∀ t (ht : t < ws.length), WordAt (poolMem m ctx j ws) (wordAddr ctx (j + t)) ws[t]
  | _, _, [], _, _, t, ht => absurd ht (by simp)
  | m, j, w :: ws, hfit, hr, t, ht => by
    simp only [List.length_cons] at hfit
    cases t with
    | zero =>
      have hw : WordAt (m.write .w64 (wordAddr ctx j) w) (wordAddr ctx j) w :=
        wordAt_write64 (fun i hi => hr j (Nat.le_refl _) (by simp) i hi)
      have hj := wordAddr_toNat (ctx := ctx) (j := j) (by omega)
      simp only [Nat.add_zero, List.getElem_cons_zero]
      exact poolMem_keep (b := wordAddr ctx j) (v := w) (by omega) _ (j + 1) ws hw fun k h1 h2 => by
        have hk := wordAddr_toNat (ctx := ctx) (j := k) (by omega)
        exact ⟨by omega, .inl (by omega)⟩
    | succ t =>
      have := poolMem_word (ctx := ctx) (m.write .w64 (wordAddr ctx j) w) (j + 1) ws (by omega)
        (fun k h1 h2 i hi => by
          simpa [Memory.write] using hr k (by omega) (by simp; omega) i hi) t (by simpa using ht)
      rw [show j + (t + 1) = j + 1 + t by omega, List.getElem_cons_succ]
      exact this

/-! ## The procedure's blocks -/

theorem cxInitPool_b0 (pool : List Nat) : (cxInitPool pool).blocks[0]? = some {
    body := #[.assign 2 (.addr { base := some .ctx, disp := -(ctxOffset : Int) }),
      .assign 3 (.bin .and .w64 (.v 2) (.imm (UInt64.ofNat 7)))]
    term := .br .ne .w64 (.v 3) (.imm (UInt64.ofNat 0)) ⟨1, []⟩ ⟨2, []⟩ } := rfl
theorem cxInitPool_b1 (pool : List Nat) :
    (cxInitPool pool).blocks[1]? = some { term := .fail .heap, cold := true } := rfl
theorem cxInitPool_b2 (pool : List Nat) : (cxInitPool pool).blocks[2]? =
    some { term := .br .ult .w64 (.v 0) (.imm (UInt64.ofNat minRegion)) ⟨3, []⟩ ⟨4, []⟩ } := rfl
theorem cxInitPool_b3 (pool : List Nat) :
    (cxInitPool pool).blocks[3]? = some { term := .fail .heap, cold := true } := rfl
theorem cxInitPool_b4 (pool : List Nat) : (cxInitPool pool).blocks[4]? =
    some { term := .brOvf .addC 4 (.v 2) (.v 0) ⟨5, []⟩ ⟨6, []⟩ } := rfl
theorem cxInitPool_b5 (pool : List Nat) : (cxInitPool pool).blocks[5]? =
    some { term := .br .slt .w64 (.v 4) (.imm (UInt64.ofNat 0)) ⟨7, []⟩ ⟨8, []⟩ } := rfl
theorem cxInitPool_b6 (pool : List Nat) :
    (cxInitPool pool).blocks[6]? = some { term := .fail .heap, cold := true } := rfl
theorem cxInitPool_b7 (pool : List Nat) :
    (cxInitPool pool).blocks[7]? = some { term := .fail .heap, cold := true } := rfl
theorem cxInitPool_b8 (pool : List Nat) : (cxInitPool pool).blocks[8]? =
    some { body := (body pool).toArray, term := .ret [.v 7] } := rfl
theorem cxInitPool_params (pool : List Nat) : (cxInitPool pool).params = [0, 1] := rfl

theorem body_noCall (pool : List Nat) : ∀ s ∈ body pool, s.isCall = false := by
  intro s hs
  simp only [body, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hs
  rcases hs with ((hs | ⟨d, -, rfl⟩) | hs) | rfl
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl
  · suffices ∀ j (ws : List Word), ∀ s ∈ stores j ws, s.isCall = false from this _ _ s hs
    intro j ws
    induction ws generalizing j with
    | nil => intro s hs; simp [stores] at hs
    | cons w ws ih =>
      intro s hs
      simp only [stores, List.mem_cons] at hs
      rcases hs with rfl | hs
      · rfl
      · exact ih (j + 1) s hs
  · rfl

/-! ## The first object -/

/-- The context block's end plus the pool, from the region base (`v5`). -/
def blockEndP (base : Word) (pool : List Nat) : Word :=
  base + 0 + dispWord ((ctxBlockBytes + bytes pool + objectAlign - 1 : Nat) : Int)

/-- The first object: past the context block and the pool, aligned down to `objectAlign`. -/
def bumpP (base : Word) (pool : List Nat) : Word :=
  blockEndP base pool &&& (0 - UInt64.ofNat objectAlign)

theorem bumpP_toNat {base : Word} {pool : List Nat} (h : base.toNat + 703 + bytes pool < 2 ^ 64) :
    (bumpP base pool).toNat = (base.toNat + 703 + bytes pool) / 64 * 64 := by
  have h703 : (ctxBlockBytes + bytes pool + objectAlign - 1 : Nat) = bytes pool + 703 := by
    unfold ctxBlockBytes objectAlign; omega
  simp only [bumpP, blockEndP, h703, dispWord_ofNat, UInt64.add_zero]
  rw [show objectAlign = 64 from rfl, word_alignDown, addr_toNat (by omega)]
  congr 1
  omega

theorem bytes_mul (pool : List Nat) : bytes pool = 8 * (words pool).length := rfl

/-- The memory `cxInitPool` leaves. -/
def initMemoryPool (mem : Memory) (ctx size budget : Word) (pool : List Nat) : Memory :=
  poolMem (zeros ((((mem.write .w64 (ctx-48) budget).write .w64 (ctx-40) (bumpP (ctx-64) pool)).write
    .w64 (ctx-32) (ctx-64+size)).write .w64 (ctx-24) (ctx-64)) ctx
    (reservedOffs ++ headClasses.map headOffset)) ctx 0 (words pool)

/-! ## The run -/

/-- **`cxInitPool` from its entry**: as `cx_init` (`cxInit_cases_exact`), with the pool's memory
and the heap facts at the first object past the pool. -/
theorem cxInitPool_cases_exact {pool : List Nat} (hpb : bytes pool ≤ maxBytes) {q : Program}
    {g : FunId} (hq : q.funcs[g]? = some (cxInitPool pool)) (hmain : q.main = g)
    (size budget ctx : Word) (mem : Memory) :
    ((∀ k, eval q k [size, budget] mem ctx = .resource .heap) ∧ ¬ RegionOk ctx size) ∨
      (RegionOk ctx size ∧ (LirRegion mem ctx size → ∃ left mem',
        (∀ k, eval q k [size, budget] mem ctx = .ok ([left], mem')) ∧ InitPost ctx budget mem mem' ∧
        mem' = initMemoryPool mem ctx size budget pool ∧
        ∀ T, HeapAt T [] { cells := #[] } ctx mem' (bumpP (ctx - 64) pool) (ctx - 64 + size))) := by
  let ρ₀ : Env := (({} : Env).insert 0 size).insert 1 budget
  have hinit : State.initial q [size, budget] mem ctx = some (atState mem ctx g 0 0 ρ₀ []) := by
    simp [State.initial, enter, hmain, hq, (cxInitPool_params pool), bindParams, ρ₀]
  have hB := base_toNat ctx
  have hctx := word_lt ctx
  have hS := word_lt size
  -- block 0: the base and its misalignment
  let ρ₁ : Env := (ρ₀.insert 2 (ctx - 64)).insert 3 ((ctx - 64) &&& UInt64.ofNat 7)
  have hbase : ctx + 0 + dispWord (-(ctxOffset : Int)) = ctx - 64 := ctx_disp_neg ctx (k := ctxOffset) (by decide)
  have hx0 : execList ρ₀ mem ctx [.assign 2 (.addr { base := some .ctx, disp := -(ctxOffset : Int) }),
      .assign 3 (.bin .and .w64 (.v 2) (.imm (UInt64.ofNat 7)))] = some (ρ₁, mem) := by
    rw [execList_cons_of (exec_assign (v := ctx - 64) (by simp only [lir_eval]; rw [hbase])),
      execList_cons_of (exec_assign (v := (ctx - 64) &&& UInt64.ofNat 7) (by simp only [lir_eval, env_insert_self]))]
    rfl
  have hstar0 := stmts_at (p := q) (rest := []) (pre := []) (post := []) hq (cxInitPool_b0 pool) (by rfl)
    (by simp [Stmt.isCall]) hx0
  by_cases h7n : (ctx - 64) &&& UInt64.ofNat 7 ≠ 0
  · -- misaligned
    left
    have hs := br_at (p := q) (mem := mem) (ctx := ctx) (rest := []) (pos := 2) (ρ := ρ₁)
      (e := ⟨1, []⟩) (va := (ctx - 64) &&& UInt64.ofNat 7) (vb := 0) (vals := []) (ρ' := ρ₁)
      hq (cxInitPool_b0 pool) rfl rfl (by simp [ρ₁]) rfl (by rw [holds_ne, decide_eq_true h7n]; rfl) rfl (cxInitPool_b1 pool) rfl
    refine ⟨eval_fail_of hinit (hstar0.trans (star_of_step hs)) rfl (fail_at hq (cxInitPool_b1 pool) rfl rfl), ?_⟩
    rintro ⟨h8, -, -⟩
    apply h7n
    apply UInt64.toNat_inj.mp
    rw [and7_toNat, h8]
    rfl
  have h7 : (ctx - 64) &&& UInt64.ofNat 7 = 0 := Decidable.of_not_not h7n
  have hs0 := br_at (p := q) (mem := mem) (ctx := ctx) (rest := []) (pos := 2) (ρ := ρ₁)
    (e := ⟨2, []⟩) (va := (ctx - 64) &&& UInt64.ofNat 7) (vb := 0) (vals := []) (ρ' := ρ₁)
    hq (cxInitPool_b0 pool) rfl rfl (by simp [ρ₁]) rfl (by rw [holds_ne, h7]; rfl) rfl (cxInitPool_b2 pool) rfl
  have hstar1 := hstar0.trans (star_of_step hs0)
  -- block 2: at least `minRegion` bytes
  have hv0 : (Arg.v 0).eval ρ₁ = some size := by
    simp (config := { decide := true }) only [lir_eval, ↓reduceIte, ρ₁, ρ₀]
  have hmin' : (UInt64.ofNat minRegion : Word).toNat = 4096 := rfl
  by_cases hmin : size < UInt64.ofNat minRegion
  · left
    have hs := br_at (p := q) (mem := mem) (ctx := ctx) (rest := []) (pos := 0) (ρ := ρ₁)
      (e := ⟨3, []⟩) (va := size) (vb := UInt64.ofNat minRegion) (vals := []) (ρ' := ρ₁)
      hq (cxInitPool_b2 pool) rfl rfl hv0 rfl (by rw [holds_ult, decide_eq_true hmin]; rfl) rfl (cxInitPool_b3 pool) rfl
    refine ⟨eval_fail_of hinit (hstar1.trans (star_of_step hs)) rfl (fail_at hq (cxInitPool_b3 pool) rfl rfl), ?_⟩
    rintro ⟨-, hm, -⟩
    rw [UInt64.lt_iff_toNat_lt, hmin'] at hmin
    exact absurd hm (Nat.not_le.2 hmin)
  have hs2 := br_at (p := q) (mem := mem) (ctx := ctx) (rest := []) (pos := 0) (ρ := ρ₁)
    (e := ⟨4, []⟩) (va := size) (vb := UInt64.ofNat minRegion) (vals := []) (ρ' := ρ₁)
    hq (cxInitPool_b2 pool) rfl rfl hv0 rfl (by rw [holds_ult, decide_eq_false hmin]; rfl) rfl (cxInitPool_b4 pool) rfl
  have hstar2 := hstar1.trans (star_of_step hs2)
  -- block 4: the limit, without a carry
  have hv2 : (Arg.v 2).eval ρ₁ = some (ctx - 64) := by
    simp (config := { decide := true }) only [lir_eval, ↓reduceIte, ρ₁, ρ₀]
  let ρ₄ : Env := ρ₁.insert 4 (ctx - 64 + size)
  by_cases hcar : ctx - 64 + size < ctx - 64
  · left
    have hs := brOvf_at (p := q) (mem := mem) (ctx := ctx) (rest := []) (pos := 0) (ρ := ρ₁) (o := .addC)
      (x := 4) (e := ⟨6, []⟩) (va := ctx - 64) (vb := size) (vals := []) (ρ' := ρ₄)
      hq (cxInitPool_b4 pool) rfl rfl hv2 hv0 (by simp [Ovf.eval, hcar]) rfl (cxInitPool_b6 pool) rfl
    refine ⟨eval_fail_of hinit (hstar2.trans (star_of_step hs)) rfl (fail_at hq (cxInitPool_b6 pool) rfl rfl), ?_⟩
    rintro ⟨-, -, hlt⟩
    rw [UInt64.lt_iff_toNat_lt, add_word_toNat] at hcar
    omega
  have hs4 := brOvf_at (p := q) (mem := mem) (ctx := ctx) (rest := []) (pos := 0) (ρ := ρ₁) (o := .addC)
    (x := 4) (e := ⟨5, []⟩) (va := ctx - 64) (vb := size) (vals := []) (ρ' := ρ₄)
    hq (cxInitPool_b4 pool) rfl rfl hv2 hv0 (by simp [Ovf.eval, hcar]) rfl (cxInitPool_b5 pool) rfl
  have hstar4 := hstar2.trans (star_of_step hs4)
  -- block 5: below `2^63`
  have hv4 : (Arg.v 4).eval ρ₄ = some (ctx - 64 + size) := by
    simp (config := { decide := true }) only [lir_eval, ↓reduceIte, ρ₄]
  by_cases hneg : 2 ^ 63 ≤ (ctx - 64 + size).toNat
  · left
    have hs := br_at (p := q) (mem := mem) (ctx := ctx) (rest := []) (pos := 0) (ρ := ρ₄)
      (e := ⟨7, []⟩) (va := ctx - 64 + size) (vb := 0) (vals := []) (ρ' := ρ₄)
      hq (cxInitPool_b5 pool) rfl rfl hv4 rfl (by rw [holds_slt_zero, decide_eq_true hneg]; rfl) rfl (cxInitPool_b7 pool) rfl
    refine ⟨eval_fail_of hinit (hstar4.trans (star_of_step hs)) rfl (fail_at hq (cxInitPool_b7 pool) rfl rfl), ?_⟩
    rintro ⟨-, -, hlt⟩
    rw [add_word_toNat] at hneg
    omega
  have hs5 := br_at (p := q) (mem := mem) (ctx := ctx) (rest := []) (pos := 0) (ρ := ρ₄)
    (e := ⟨8, []⟩) (va := ctx - 64 + size) (vb := 0) (vals := []) (ρ' := ρ₄)
    hq (cxInitPool_b5 pool) rfl rfl hv4 rfl (by rw [holds_slt_zero, decide_eq_false hneg]; rfl) rfl (cxInitPool_b8 pool) rfl
  have hstar5 := hstar4.trans (star_of_step hs5)
  -- the region passes the checks
  rw [UInt64.lt_iff_toNat_lt, add_word_toNat] at hcar
  rw [UInt64.lt_iff_toNat_lt, hmin'] at hmin
  rw [add_word_toNat] at hneg
  have h7' : (ctx - 64).toNat % 8 = 0 := by rw [← and7_toNat, h7]; rfl
  have hc64 : 64 ≤ ctx.toNat := by omega
  have hBc : (ctx - 64).toNat = ctx.toNat - 64 := by omega
  have hlim : (ctx - 64 + size).toNat = (ctx - 64).toNat + size.toNat := by rw [add_word_toNat]; omega
  right
  refine ⟨⟨h7', by rw [show minRegion = 4096 from rfl]; omega, by omega⟩, fun hreg => ?_⟩
  -- block 8
  have hW : ∀ (a : Word) (i : Nat), ctx.toNat - 48 ≤ a.toNat + i → a.toNat + i < ctx.toNat - 64 + size.toNat →
      mem.readable (a + UInt64.ofNat i) = true ∧ mem.writable (a + UInt64.ofNat i) = true :=
    fun a i h1 h2 => lirRegion_at hreg (by omega) (by omega) (by omega)
  have h48 : (ctx - 48).toNat = ctx.toNat - 48 := ctx_sub_toNat (k := 48) hc64 (by omega)
  have h40 : (ctx - 40).toNat = ctx.toNat - 40 := ctx40_toNat hc64
  have h32 : (ctx - 32).toNat = ctx.toNat - 32 := ctx32_toNat hc64
  have h24 : (ctx - 24).toNat = ctx.toNat - 24 := ctx_sub_toNat (k := 24) hc64 (by omega)
  have hpbN : bytes pool ≤ 3392 := hpb
  have hwl : bytes pool = 8 * (words pool).length := rfl
  have hbump := bumpP_toNat (base := ctx - 64) (pool := pool) (by omega)
  let bump := bumpP (ctx - 64) pool
  let limit := ctx - 64 + size
  let ρ₅ : Env := (ρ₄.insert 5 (blockEndP (ctx - 64) pool)).insert 6 bump
  let ρ₈ : Env := ρ₅.insert 7 (limit - bump)
  let m₁ := mem.write .w64 (ctx - 48) budget
  let m₂ := m₁.write .w64 (ctx - 40) bump
  let m₃ := m₂.write .w64 (ctx - 32) limit
  let m₄ := m₃.write .w64 (ctx - 24) (ctx - 64)
  let ds := reservedOffs ++ headClasses.map headOffset
  let m₅ := zeros m₄ ctx ds
  let m₆ := poolMem m₅ ctx 0 (words pool)
  have hp₄ : m₄.readable = mem.readable ∧ m₄.writable = mem.writable := by
    simp [m₄, m₃, m₂, m₁, Memory.write]
  have e5 : (Stmt.assign 5
      (.addr { base := some (.v 2), disp := ((ctxBlockBytes + bytes pool + objectAlign - 1 : Nat) : Int) })).exec
        ρ₄ mem ctx = some (ρ₄.insert 5 (blockEndP (ctx - 64) pool), mem) :=
    exec_assign (by simp (config := { decide := true }) only [lir_eval, ↓reduceIte, ρ₄, ρ₁, ρ₀]; rfl)
  have e6 : (Stmt.assign 6 (.bin .and .w64 (.v 5) (.imm (0 - UInt64.ofNat objectAlign)))).exec
      (ρ₄.insert 5 (blockEndP (ctx - 64) pool)) mem ctx = some (ρ₅, mem) :=
    exec_assign (by simp only [lir_eval, env_insert_self]; rfl)
  have eB : (Stmt.store .w64 { base := some .ctx, disp := stackBudgetOff } (.v 1)).exec ρ₅ mem ctx =
      some (ρ₅, m₁) :=
    exec_store (ctx_disp_neg ctx (k := 48) (by omega))
      (by simp (config := { decide := true }) only [lir_eval, ↓reduceIte, ρ₅, ρ₄, ρ₁, ρ₀])
      (fun i hi => (hW _ i (by omega) (by omega)).2)
  have eP : (Stmt.store .w64 { base := some .ctx, disp := bumpOff } (.v 6)).exec ρ₅ m₁ ctx =
      some (ρ₅, m₂) :=
    exec_store (ctx_disp_neg ctx (k := 40) (by omega))
      (by simp (config := { decide := true }) only [lir_eval, ↓reduceIte, ρ₅])
      (fun i hi => by simpa [m₁, Memory.write] using (hW (ctx - 40) i (by omega) (by omega)).2)
  have eL : (Stmt.store .w64 { base := some .ctx, disp := limitOff } (.v 4)).exec ρ₅ m₂ ctx =
      some (ρ₅, m₃) :=
    exec_store (ctx_disp_neg ctx (k := 32) (by omega))
      (by simp (config := { decide := true }) only [lir_eval, ↓reduceIte, ρ₅, ρ₄]; rfl)
      (fun i hi => by simpa [m₂, m₁, Memory.write] using (hW (ctx - 32) i (by omega) (by omega)).2)
  have eR : (Stmt.store .w64 { base := some .ctx, disp := regionBaseOff } (.v 2)).exec ρ₅ m₃ ctx =
      some (ρ₅, m₄) :=
    exec_store (ctx_disp_neg ctx (k := 24) (by omega))
      (by simp (config := { decide := true }) only [lir_eval, ↓reduceIte, ρ₅, ρ₄, ρ₁, ρ₀])
      (fun i hi => by simpa [m₃, m₂, m₁, Memory.write] using (hW (ctx - 24) i (by omega) (by omega)).2)
  have hfit : ctx.toNat + 576 < 2 ^ 64 := by omega
  have hwz : ∀ d ∈ ds, ∀ i < 8, m₄.writable (ctx + 0 + dispWord d + UInt64.ofNat i) = true := by
    intro d hd i hi
    obtain ⟨h1, h2⟩ := zeroAddr hc64 hfit hd
    rw [hp₄.2]
    exact (hW _ i (by omega) (by omega)).2
  have hz : execList ρ₅ m₄ ctx ((reservedOffs ++ headClasses.map headOffset).map
      (fun d => Stmt.store .w64 { base := some .ctx, disp := d } (.imm 0))) = some (ρ₅, m₅) :=
    execList_zeros _ _ hwz
  have hwa : ∀ k, k < (words pool).length → (wordAddr ctx k).toNat = ctx.toNat + start + 8 * k :=
    fun k hk => wordAddr_toNat (by rw [start_eq]; omega)
  have hwp : ∀ k, 0 ≤ k → k < 0 + (words pool).length → ∀ i < 8,
      m₅.writable (wordAddr ctx k + UInt64.ofNat i) = true := by
    intro k _ hk i hi
    have ha := hwa k (by omega)
    rw [zeros_writable, hp₄.2]
    exact (hW _ i (by rw [ha, start_eq]; omega) (by rw [ha, start_eq]; omega)).2
  have hps : execList ρ₅ m₅ ctx (stores 0 (words pool)) = some (ρ₅, m₆) :=
    execList_stores _ 0 _ hwp
  have e7 : (Stmt.assign 7 (.bin .sub .w64 (.v 4) (.v 6))).exec ρ₅ m₆ ctx = some (ρ₈, m₆) :=
    exec_assign (by simp (config := { decide := true }) only [lir_eval, ↓reduceIte, ρ₅, ρ₄]; rfl)
  have hx8 : execList ρ₄ mem ctx (body pool) = some (ρ₈, m₆) := by
    simp only [body, List.cons_append, List.nil_append, List.append_assoc]
    rw [execList_cons_of e5, execList_cons_of e6, execList_cons_of eB, execList_cons_of eP,
      execList_cons_of eL, execList_cons_of eR, execList_append, hz, Option.bind_some,
      execList_append, hps, Option.bind_some, execList_cons_of e7]
    rfl
  have hstar8 := stmts_at (p := q) (rest := []) (pre := []) (post := []) hq (cxInitPool_b8 pool)
    (by simp) (body_noCall pool) hx8
  have hdone : step q (atState m₆ ctx g 8 (([] : List Stmt).length + (body pool).length) ρ₈ []) =
      .done [limit - bump] m₆ :=
    step_ret_done (fr := { fn := g, label := 8, pos := ([] : List Stmt).length + (body pool).length, env := ρ₈ }) hq (cxInitPool_b8 pool) (by simp) rfl (by simp [ρ₈])
  refine ⟨limit - bump, m₆, eval_done_of hinit (hstar5.trans hstar8) rfl hdone, ?_⟩
  -- the words the context block holds
  have hR : ∀ (a : Word) (i : Nat), ctx.toNat - 48 ≤ a.toNat + i →
      a.toNat + i < ctx.toNat - 64 + size.toNat →
      mem.readable (a + UInt64.ofNat i) = true := fun a i h1 h2 => (hW a i h1 h2).1
  have w8 : 8 = X86.Width.bytes .w64 := rfl
  have wB₁ : WordAt m₁ (ctx - 48) budget := wordAt_write64 fun i hi => hR _ i (by omega) (by omega)
  have wB₂ : WordAt m₂ (ctx - 48) budget :=
    wB₁.write_disjoint (by rw [← w8]; omega) (by omega) (.inl (by omega))
  have wP₂ : WordAt m₂ (ctx - 40) bump :=
    wordAt_write64 fun i hi => by simpa [m₁, Memory.write] using hR (ctx - 40) i (by omega) (by omega)
  have wB₃ : WordAt m₃ (ctx - 48) budget :=
    wB₂.write_disjoint (by rw [← w8]; omega) (by omega) (.inl (by omega))
  have wP₃ : WordAt m₃ (ctx - 40) bump :=
    wP₂.write_disjoint (by rw [← w8]; omega) (by omega) (.inl (by omega))
  have wL₃ : WordAt m₃ (ctx - 32) limit :=
    wordAt_write64 fun i hi => by
      simpa [m₂, m₁, Memory.write] using hR (ctx - 32) i (by omega) (by omega)
  have wB₄ : WordAt m₄ (ctx - 48) budget :=
    wB₃.write_disjoint (by rw [← w8]; omega) (by omega) (.inl (by omega))
  have wP₄ : WordAt m₄ (ctx - 40) bump :=
    wP₃.write_disjoint (by rw [← w8]; omega) (by omega) (.inl (by omega))
  have wL₄ : WordAt m₄ (ctx - 32) limit :=
    wL₃.write_disjoint (by rw [← w8]; omega) (by omega) (.inl (by omega))
  have hkeep : ∀ (b v : Word), b.toNat + 8 ≤ ctx.toNat - 16 → WordAt m₄ b v → WordAt m₆ b v :=
    fun b v hb hw => poolMem_keep (by omega) _ 0 _
      (zeros_keep (by omega) _ ds hw fun d hd => by
        obtain ⟨h1, h2⟩ := zeroAddr hc64 hfit hd
        exact ⟨by omega, .inl (by omega)⟩)
      fun k _ hk => by
        have ha := hwa k (by omega)
        exact ⟨by rw [ha, start_eq]; omega, .inl (by rw [ha, start_eq]; omega)⟩
  have hp' : m₆.readable = mem.readable ∧ m₆.writable = mem.writable := by
    simp only [m₆, m₅, poolMem_readable, poolMem_writable, zeros_readable, zeros_writable]
    exact hp₄
  have hheap : ∀ T, HeapAt T [] { cells := #[] } ctx m₆ bump limit := fun T => {
    len := rfl
    ctxLo := hc64
    bumpWord := hkeep _ _ (by omega) wP₄
    bumpWritable := fun i hi => by rw [hp'.2]; exact (hW (ctx - 40) i (by omega) (by omega)).2
    limitWord := hkeep _ _ (by omega) wL₄
    start := by show ctx.toNat + 576 ≤ (bumpP (ctx - 64) pool).toNat; omega
    bumpLe := by show (bumpP (ctx - 64) pool).toNat ≤ (ctx - 64 + size).toNat; omega
    limitLt := by show (ctx - 64 + size).toNat < 2 ^ 63; omega
    bumpAligned := by show (bumpP (ctx - 64) pool).toNat % 8 = 0; omega
    free := fun k hk hk' => by
      rw [hp'.1, hp'.2]
      exact hreg k (by
          show (ctx - 64).toNat + 16 ≤ k
          change (bumpP (ctx - 64) pool).toNat ≤ k at hk; omega)
        (by change k < (ctx - 64 + size).toNat at hk'; omega)
    cells := fun ℓ h => absurd h (Nat.not_lt_zero ℓ)
    ordered := fun ℓ ℓ' a a' rc b _ hP => by simp at hP }
  exact ⟨⟨fun T => ⟨bump, limit, hheap T⟩, hkeep _ _ (by omega) wB₄, hp'.1, hp'.2⟩, rfl, hheap⟩

/-! ## What the pool holds -/

theorem words_append : ∀ (a b : List Nat), words (a ++ b) = words a ++ words b
  | [], _ => rfl
  | n :: ns, b => by rw [List.cons_append, words, words, words_append ns b, List.append_assoc]

/-- The pool's words around literal `i`'s cell. -/
theorem words_split (pool : List Nat) (i : Nat) (hi : i < pool.length) :
    words pool = words (pool.take i) ++ (cellWords pool[i] ++ words (pool.drop (i + 1))) := by
  conv => lhs; rw [← List.take_append_drop i pool]
  simp only [words_append, List.drop_eq_getElem_cons hi, words]

theorem cellWords_length (n : Nat) : (cellWords n).length = (NatRep.toLimbs n).size + 3 := by
  simp only [cellWords, List.length_cons, Array.length_toList] <;> omega

theorem wordAddr_eq {ctx b : Word} {j : Nat} (hj : ctx.toNat + start + 8 * j + 8 ≤ 2 ^ 64)
    (hb : b.toNat = ctx.toNat + start + 8 * j) : wordAddr ctx j = b :=
  UInt64.toNat_inj.mp (by rw [wordAddr_toNat hj, hb])

/-- Every literal's static cell, at its offset from `ctx`. -/
def PoolAt (mem : Memory) (ctx : Word) (pool : List Nat) : Prop :=
  ∀ i (hi : i < pool.length), StaticNatCell mem (ctx + UInt64.ofNat (offset pool i)) pool[i]

/-- The pool lies after the context block and before the arena's base. -/
def PoolBelow (ctx base : Word) (pool : List Nat) : Prop :=
  ctx.toNat + start + bytes pool ≤ base.toNat

/-- **The pool's stores lay out every literal's static cell.** -/
theorem poolMem_poolAt {m : Memory} {ctx : Word} {pool : List Nat}
    (hal : ctx.toNat % 8 = 0) (hfit : ctx.toNat + start + bytes pool < 2 ^ 63)
    (hr : ∀ k, k < (words pool).length → ∀ i < 8,
      m.readable (wordAddr ctx k + UInt64.ofNat i) = true) :
    PoolAt (poolMem m ctx 0 (words pool)) ctx pool := by
  intro i hi
  have hsplit := words_split pool i hi
  have hlen : (words pool).length = (words (pool.take i)).length +
      ((cellWords pool[i]).length + (words (pool.drop (i + 1))).length) := by
    rw [hsplit]; simp only [List.length_append]
  have hC := cellWords_length pool[i]
  have hbw : bytes pool = 8 * (words pool).length := rfl
  have hs : start = 576 := rfl
  have hw : ∀ t (ht : t < (cellWords pool[i]).length),
      WordAt (poolMem (poolMem (poolMem m ctx 0 (words (pool.take i))) ctx
          (0 + (words (pool.take i)).length) (cellWords pool[i])) ctx
          (0 + (words (pool.take i)).length + (cellWords pool[i]).length)
          (words (pool.drop (i + 1))))
        (wordAddr ctx (0 + (words (pool.take i)).length + t)) (cellWords pool[i])[t] := by
    intro t ht
    have inner := poolMem_word (ctx := ctx) (poolMem m ctx 0 (words (pool.take i)))
      (0 + (words (pool.take i)).length) (cellWords pool[i]) (by omega)
      (fun k h1 h2 j hj => by rw [poolMem_readable]; exact hr k (by omega) j hj) t ht
    have ht' := wordAddr_toNat (ctx := ctx) (j := 0 + (words (pool.take i)).length + t) (by omega)
    exact poolMem_keep (b := wordAddr ctx (0 + (words (pool.take i)).length + t)) (by omega) _ _ _
      inner (fun k h1 h2 => by
        have hk := wordAddr_toNat (ctx := ctx) (j := k) (by omega)
        exact ⟨by omega, .inl (by omega)⟩)
  rw [hsplit, poolMem_append, poolMem_append]
  have ho : (ctx + UInt64.ofNat (offset pool i)).toNat =
      ctx.toNat + start + 8 * (words (pool.take i)).length := by
    unfold offset; rw [addr_toNat (by omega)]; omega
  have hb8 : (ElemKind.packed .w64).bytes = 8 := rfl
  have hsz : (NatRep.toLimbs pool[i]).toList.length = (NatRep.toLimbs pool[i]).size :=
    Array.length_toList
  unfold StaticNatCell
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho]; omega
  · intro h0
    have := congrArg UInt64.toNat h0
    rw [ho] at this
    simp at this
    omega
  · exact Nat.le_of_eq hsz
  · rw [ho, hb8]; unfold arrayPayloadOffset; omega
  · have h := hw 0 (by omega)
    rw [wordAddr_eq (by omega) (by rw [ho]; omega)] at h
    exact h
  · have h := hw 1 (by omega)
    have h8' : (ctx + UInt64.ofNat (offset pool i) + 8).toNat =
        (ctx + UInt64.ofNat (offset pool i)).toNat + 8 := addr_toNat (i := 8) (by rw [ho]; omega)
    rw [wordAddr_eq (by omega) (b := ctx + UInt64.ofNat (offset pool i) + 8)
      (by rw [h8', ho]; omega)] at h
    rw [hsz]; exact h
  · have h := hw 2 (by omega)
    have h16 : (ctx + UInt64.ofNat (offset pool i) + 16).toNat =
        (ctx + UInt64.ofNat (offset pool i)).toNat + 16 := addr_toNat (i := 16) (by rw [ho]; omega)
    rw [wordAddr_eq (by omega) (b := ctx + UInt64.ofNat (offset pool i) + 16)
      (by rw [h16, ho]; omega)] at h
    exact h
  · intro j hj
    rw [hsz] at hj
    have h := hw (j + 3) (by omega)
    rw [wordAddr_eq (by omega) (b := elemAddr (ctx + UInt64.ofNat (offset pool i)) (.packed .w64) j)
      (by unfold elemAddr; rw [addr_toNat (by rw [ho, hb8]; unfold arrayPayloadOffset; omega), ho, hb8]
          unfold arrayPayloadOffset; omega)] at h
    exact ValAt.of_wordAt h
  · intro x _
    exact x.toNat_lt_size

/-- The free-list heads are zero after the pool's stores too. -/
theorem initMemoryPool_head {m : Memory} {ctx size budget : Word} {pool : List Nat} {cls : Nat}
    (hlo : 64 ≤ ctx.toNat) (hfit : ctx.toNat + start + bytes pool < 2 ^ 63)
    (hc : 1 ≤ cls) (hc' : cls ≤ maxClass)
    (hr : ∀ j < 8, m.readable (freeHeadAddress ctx (UInt64.ofNat cls) + UInt64.ofNat j) = true) :
    WordAt (initMemoryPool m ctx size budget pool) (freeHeadAddress ctx (UInt64.ofNat cls)) 0 := by
  have hs : start = 576 := rfl
  have hbw : bytes pool = 8 * (words pool).length := rfl
  have hmc : maxClass = 71 := rfl
  have hn := Procs.Init.head_nat (ctx := ctx) (cls := cls) (by omega) (by omega)
  unfold initMemoryPool
  exact poolMem_keep (by omega) _ 0 _
    (Gen.Init.zeroed_head_all hlo (by omega) hc hc' (by simpa [Memory.write] using hr))
    (fun k _ hk => by
      have ha := wordAddr_toNat (ctx := ctx) (j := k) (by omega)
      exact ⟨by omega, .inl (by omega)⟩)

/-- **The counted heap's start with a literal pool.** `cxInitPool pool` runs to the empty
allocator invariant, with the arena's extent, every literal's static cell in place (`PoolAt`) and
the pool between the context block and the arena (`PoolBelow`). -/
theorem cxInitPool_ready {pool : List Nat} (hpb : bytes pool ≤ maxBytes) {q : Program} {g : FunId}
    (hq : q.funcs[g]? = some (cxInitPool pool)) (hmain : q.main = g)
    {size budget ctx : Word} {mem : Memory}
    (hok : RegionOk ctx size) (hreg : LirRegion mem ctx size) :
    ∃ left mem' base limit,
      (∀ k, eval q k [size, budget] mem ctx = .ok ([left], mem')) ∧
      InitPost ctx budget mem mem' ∧
      Gen.AllocatorReady maxClass { cells := #[] } (fun _ => none) mem' (fun _ => 0)
        ctx base base limit [] (fun _ => []) ∧
      limit.toNat - base.toNat ≤ size.toNat ∧
      PoolAt mem' ctx pool ∧ PoolBelow ctx base pool := by
  rcases cxInitPool_cases_exact hpb hq hmain size budget ctx mem with ⟨_, hbad⟩ | ⟨_, hgood⟩
  · exact False.elim (hbad hok)
  obtain ⟨left, mem', heval, hp, hm, hh⟩ := hgood hreg
  have hh0 := hh { ctors := [], known := {}, bools := none, natPow := 0, natGcd := 0 }
  have hlo := hh0.ctxLo
  have hb : (ctx - 64).toNat = ctx.toNat - 64 := ctx_sub_toNat hlo (by decide)
  have hpbN : bytes pool ≤ 3392 := hpb
  have hbw : bytes pool = 8 * (words pool).length := rfl
  have hs : start = 576 := rfl
  have hmin : 4096 ≤ size.toNat := hok.2.1
  have hal : (ctx - 64).toNat % 8 = 0 := hok.1
  have hlim := hok.2.2
  have hbump := bumpP_toNat (base := ctx - 64) (pool := pool) (by omega)
  have hlimN : (ctx - 64 + size).toNat = ctx.toNat - 64 + size.toNat := by
    rw [add_word_toNat, hb]; omega
  have hfitP : ctx.toNat + start + bytes pool < 2 ^ 63 := by omega
  have hmc : maxClass = 71 := rfl
  refine ⟨left, mem', bumpP (ctx - 64) pool, ctx - 64 + size, heval, hp,
    Gen.Init.empty_ready hh0 ?_ ?_, ?_, ?_, ?_⟩
  · intro cls hc hc'
    rw [hm]
    have hn := Procs.Init.head_nat (ctx := ctx) (cls := cls) (by omega) (by omega)
    exact initMemoryPool_head hlo hfitP hc hc' (fun j hj =>
      (lirRegion_at hreg (by omega) (by omega) (by omega)).1)
  · intro cls hc hc' j hj
    have hn := Procs.Init.head_nat (ctx := ctx) (cls := cls) (by omega) (by omega)
    rw [hp.writable]
    exact (lirRegion_at hreg (by omega) (by omega) (by omega)).2
  · rw [hlimN, hbump, hb]; omega
  · rw [hm]
    unfold initMemoryPool
    exact poolMem_poolAt (by omega) hfitP (fun k hk i hi => by
      have ha := wordAddr_toNat (ctx := ctx) (j := k) (by omega)
      simp only [zeros_readable, Memory.write]
      exact (lirRegion_at hreg (by omega) (by omega) (by omega)).1)
  · unfold PoolBelow; rw [hbump, hb]; omega

end IxCC.Rt.Rc.Pool
