import IxMP.Word
import IxMP.Nat.Basic
import IxMP.Nat.Add
import IxMP.Nat.Sub
import IxMP.Nat.Cmp
import IxMP.Nat.Bits
import IxMP.Nat.MulFast
import IxMP.Nat.Div
import IxMP.Mpn.Row
import IxMP.Mpn.Div
import IxMP.Mpn.DivN

/-!
# Barrett / Newton subquadratic division (`IxMP.Mpn.Barrett`)

Subquadratic division above `barrettThreshold` limbs (256 limbs) using a recursive Newton
reciprocal `invertAppr` (unproved candidate) and checked Barrett division `barrettDivModNorm` with
fallback to `IxMP.Natural.divModBZ`.

All theorems are unconditional (`IxMP.Mpn.Proof.Barrett`): `invertAppr` carries zero proof burden.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Natural

/-- Divisor size (in limbs) from which `barrettDivMod` uses 2-block shared-NTT Barrett/Newton
division. -/
def barrettThreshold : Nat := 512

/-- Minimum quotient limb count (`x.limbs.size - y.limbs.size`) from which `barrettDivMod` /
`barrettDiv` computes a Newton reciprocal; short-quotient divisions avoid `O(M(n))` reciprocal
computation and fall back to `O(1)` `divTopFast` / `O(qLen · n)` schoolbook division. -/
def barrettMinQ : Nat := 64

/-- Recursive Newton reciprocal candidate for normalized `b` (`b.size = n ≥ 1`, top bit set):
approximates `⌊2^{128n} / b⌋`. Below 64 limbs uses `divModSchool`; above, uses the 2-mul Newton
step `v₂ = 2 · v₁ · B^k - ⌊v₁² · b / B^{2h}⌋` with `h = n / 2 + 1`, `k = n - h`. -/
def invertAppr (fuel : Nat) (b : Array UInt64) : Natural :=
  let n := b.size
  if n = 0 then ofNat 0
  else
    match fuel with
    | 0 => (divModSchool (shiftLeft (ofNat 1) (128 * n)) (ofLimbs b)).q
    | f + 1 =>
      if n < 64 then
        (divModSchool (shiftLeft (ofNat 1) (128 * n)) (ofLimbs b)).q
      else
        let h := n / 2 + 1
        let k := n - h
        let bHi := hiNat (ofLimbs b) k
        let v1 := invertAppr f bHi.limbs
        let t1 := shiftLeft v1 (64 * k + 1)
        let v1sq := sqrFast v1
        let t2 := hiNat (mulFast v1sq (ofLimbs b)) (2 * h)
        Natural.sub t1 t2

/-- Upward adjustment loop for Barrett division: maintains `q * y + r = x`, stepping
`(q, r) ↦ (q + 1, r - y)` until `r < y`, or falling back to `divModBZ`. -/
def barrettAdjustUp (fuel : Nat) (x y q r : Natural) : QR :=
  if Natural.blt r y = true then ⟨q, r⟩
  else
    match fuel with
    | 0 => divModBZ (x.limbs.size + y.limbs.size) x y
    | f + 1 =>
      barrettAdjustUp f x y (Natural.addIn q (ofNat 1)) (Natural.subIn r y)

/-- Adjustment loop for Barrett division given `p = q * y`: decrements `(q, p)` by `(1, y)` while
`p > x`, then forms `r = x - p` and runs `barrettAdjustUp` while `r ≥ y`. Falls back to `divModBZ`
if `fuel` runs out. -/
def barrettAdjust (fuel : Nat) (x y q p : Natural) : QR :=
  if Natural.blt x p = true then
    match fuel with
    | 0 => divModBZ (x.limbs.size + y.limbs.size) x y
    | f + 1 =>
      if q.limbs.size = 0 then divModBZ (x.limbs.size + y.limbs.size) x y
      else barrettAdjust f x y (Natural.pred q) (Natural.subIn p y)
  else
    let r := Natural.sub x p
    if Natural.blt r y = true then ⟨q, r⟩
    else barrettAdjustUp fuel x y q r

/-- Single-block normalized Barrett division for `x.limbs.size ≤ 2 * y.limbs.size`. -/
def barrettDivModBlock (x y mu : Natural) : QR :=
  let n := y.limbs.size
  if n = 0 then divModBZ (x.limbs.size + y.limbs.size) x y
  else
    let qHat := hiNat (mulFast (hiNat x (n - 1)) mu) (n + 1)
    let p := mulFast qHat y
    barrettAdjust 4 x y qHat p

/-- Multi-block normalized Barrett division processing `x` in blocks of `n = y.limbs.size` limbs. -/
def barrettDivModNormFuel (fuel : Nat) (x y mu : Natural) : QR :=
  let n := y.limbs.size
  if n = 0 then divModSchool x y
  else if x.limbs.size ≤ 2 * n then
    barrettDivModBlock x y mu
  else
    match fuel with
    | 0 => divModBZ (x.limbs.size + y.limbs.size) x y
    | f + 1 =>
      let xHi := hiNat x n
      let xLo := loNat x n
      let qr1 := barrettDivModNormFuel f xHi y mu
      let u := shiftAddNat qr1.r xLo n
      let qr2 :=
        if u.limbs.size ≤ 2 * n then barrettDivModBlock u y mu
        else divModBZ (u.limbs.size + y.limbs.size) u y
      ⟨shiftAddNat qr1.q qr2.q n, qr2.r⟩

/-- **Barrett division of `x` by normalized `y`** given reciprocal candidate `mu ≈ ⌊2^{128n} / y⌋`.
Processes `x` in `n`-limb blocks when `x.limbs.size > 2n`, or a single block otherwise, falling back
to `divModBZ` on any check failure. -/
def barrettDivModNorm (x y : Natural) (mu : Natural) : QR :=
  barrettDivModNormFuel (x.limbs.size + 1) x y mu

/-- Multiply `x` by small factor `qTop` (`0, 1, 2` without any multiplication). -/
def scaleSmall (qTop x : Natural) : Natural :=
  if h0 : qTop.limbs.size = 0 then qTop
  else if h1 : qTop.limbs.size = 1 then
    let d := qTop.limbs[0]'(by omega)
    if d = 1 then x
    else if d = 2 then shiftLeft x 1
    else mulFast qTop x
  else mulFast qTop x

/-- Unproved Mulders low-product oracle: computes the low `m` limbs of `a * b` using `h ≈ 2m/3`
Karatsuba splits (`a0 * b0` full + two recursive `rem`-limb low products). Used strictly inside
unproved `invertApprFast`. -/
def mulLoAppr (fuel : Nat) (a b : Natural) (m : Nat) : Natural :=
  let a' := loNat a m
  let b' := loNat b m
  if m < 40 || a'.limbs.size = 0 || b'.limbs.size = 0 || a'.limbs.size + b'.limbs.size ≤ m + 16 then
    loNat (mulFast a' b') m
  else
    match fuel with
    | 0 => loNat (mulFast a' b') m
    | f + 1 =>
      let h := (2 * m + 2) / 3
      let rem := m - h
      let a0 := loNat a' h
      let a1 := hiNat a' h
      let b0 := loNat b' h
      let b1 := hiNat b' h
      let p0 := mulFast a0 b0
      let p1 := mulLoAppr f a0 b1 rem
      let p2 := mulLoAppr f a1 b0 rem
      loNat (shiftAddNat (Natural.add p1 p2) p0 h) m

/-- Unproved Mulders high-product oracle: approximates `hiNat (a * b) s` from below within small
constant error using `t ≈ 2m/3` splits (`a1 * b1` full + two recursive `r`-limb high products).
Used strictly inside unproved `invertApprFast` with a 1-limb guard. -/
def mulHiAppr (fuel : Nat) (a b : Natural) (s : Nat) : Natural :=
  let m := if a.limbs.size ≤ b.limbs.size then b.limbs.size else a.limbs.size
  if m < 40 || a.limbs.size = 0 || b.limbs.size = 0 || s < 32 || m + 1 < s then
    hiNat (mulFast a b) s
  else
    match fuel with
    | 0 => hiNat (mulFast a b) s
    | f + 1 =>
      let t := (2 * m + 2) / 3
      let r := m - t
      if s < 2 * r then hiNat (mulFast a b) s
      else
        let d := s - 2 * r
        let a1 := hiNat a r
        let a0 := loNat a r
        let b1 := hiNat b r
        let b0 := loNat b r
        let pHi := hiNat (mulFast a1 b1) d
        let p1 := mulHiAppr f (hiNat a1 d) b0 r
        let p2 := mulHiAppr f (hiNat b1 d) a0 r
        Natural.add pHi (Natural.add p1 p2)

/-- Fast recursive Newton reciprocal candidate `≈ ⌊B^(2n) / b⌋` for normalized `b` (`b.size = n`),
using `h = n / 2 + 1`, `k = n - h < h`:
* `n < 64` → schoolbook `divModSchool`;
* `64 ≤ n < 384` → Mulders half-products `mulLoAppr`/`mulHiAppr` with 1-limb guard (avoids `N=512`
  NTT overhead on `n = 256`!);
* `384 ≤ n` → half-size cyclic NTT middle products (`N = 2^⌈log2(n+1)⌉`) reusing `F(v1Lo)` and
  `NttCtx` in-place via `nttCyclicSliceConsumeWithCtx` for both `v1Lo * b` and `v1Lo * eHi`.
100% unproved candidate oracle (checked by `barrettAdjust` / certified `P = mu * y1`). -/
def invertApprFast (fuel : Nat) (b : Array UInt64) : Natural :=
  let n := b.size
  if n = 0 then ofNat 0
  else
    match fuel with
    | 0 => (divModSchool (shiftLeft (ofNat 1) (128 * n)) (ofLimbs b)).q
    | f + 1 =>
      if n < 64 then
        (divModSchool (shiftLeft (ofNat 1) (128 * n)) (ofLimbs b)).q
      else
        let h := n / 2 + 1
        let k := n - h
        let bNat := ofLimbs b
        let bHi := hiNat bNat k
        let v1Raw := invertApprFast f bHi.limbs
        let v1 := Natural.sub v1Raw (ofNat 16)
        let qTop := hiNat v1 h
        let v1Lo := loNat v1 h
        let bLow := loNat bNat (k + 1)
        if 384 ≤ n && n + 1 ≤ 268435456 then
          let kN := NttFast.nextLog2 (n + 1)
          let ctx := NttFast.makeNttCtx kN
          let fv1 := NttFast.nttFwdWithCtx ctx v1Lo.limbs
          let fb := NttFast.nttFwdWithCtx ctx b
          let raw := ofLimbs (NttFast.nttCyclicSliceConsumeWithCtx ctx fb fv1 (h - 2) (k + 3))
          let midV1Lo := loNat (hiNat raw 2) (k + 1)
          let tMod := loNat (Natural.add (scaleSmall qTop bLow) midV1Lo) (k + 1)
          let eHi :=
            if tMod.limbs.size = 0 then tMod
            else Natural.sub (shiftLeft (ofNat 1) (64 * (k + 1))) tMod
          let fe := NttFast.nttFwdWithCtx ctx eHi.limbs
          let prodE := ofLimbs (NttFast.nttCyclicSliceConsumeWithCtx ctx fe fv1 (h - 2) (k + 3))
          let corr := Natural.add (scaleSmall qTop eHi) (hiNat prodE 2)
          shiftAddNat v1 corr k
        else
          let d := h - k
          let p1 := hiNat (mulLoAppr h v1Lo bHi (h + 1)) (d - 1)
          let p2 := mulHiAppr h v1Lo (loNat bNat k) (h - 1)
          let midV1Lo := loNat (hiNat (Natural.add p1 p2) 1) (k + 1)
          let tMod := loNat (Natural.add (scaleSmall qTop bLow) midV1Lo) (k + 1)
          let eHi :=
            if tMod.limbs.size = 0 then tMod
            else Natural.sub (shiftLeft (ofNat 1) (64 * (k + 1))) tMod
          let prodE := hiNat (mulHiAppr h v1Lo eHi (h - 1)) 1
          let corr := Natural.add (scaleSmall qTop eHi) prodE
          shiftAddNat v1 corr k

/-- Multiply `q * y` reusing precomputed NTT context `ctx` and forward transforms `fy0`, `fy1` of
`loNat y s`, `hiNat y s` (1 forward NTT of `q` + 2 inverse NTTs, consuming `fq` in-place on the
second product with zero intermediate allocations). Falls back to `mulFast q y` if `q` does not
fit in `ctx.n`. -/
def mulYWithCtx (ctx : NttFast.NttCtx) (fy0 fy1 : NttFast.NttFwd) (y : Natural) (s : Nat)
    (q : Natural) : Natural :=
  if q.limbs.size = 0 then q
  else if q.limbs.size + fy0.len ≤ ctx.n && q.limbs.size + fy1.len ≤ ctx.n then
    let fq := NttFast.nttFwdWithCtx ctx q.limbs
    let pLo := ofLimbs (NttFast.nttMulFwdWithCtx ctx fq fy0)
    let pHi := ofLimbs (NttFast.nttMulFwdConsumeWithCtx ctx fq fy1)
    shiftAddNat pHi pLo s
  else
    mulFast q y

/-- Estimate `m`-limb quotient digit `≈ ⌊uTop * (qTop * B^m + muLo) / B^m⌋` reusing `ctx` and
`fmu = nttFwdWithCtx ctx muLo` (1 forward NTT + 1 in-place inverse NTT + half-slice Garner CRT
starting at `m - 2`). Unproved candidate oracle. -/
def estQWithCtx (ctx : NttFast.NttCtx) (fmu : NttFast.NttFwd) (qTop : Natural) (m : Nat)
    (uTop : Natural) : Natural :=
  if uTop.limbs.size = 0 then uTop
  else if uTop.limbs.size + fmu.len ≤ ctx.n then
    let q :=
      if 2 ≤ m && m - 2 < uTop.limbs.size + fmu.len then
        let start := m - 2
        let count := uTop.limbs.size + fmu.len - start
        let fu := NttFast.nttFwdWithCtx ctx uTop.limbs
        let prod := ofLimbs (NttFast.nttCyclicSliceConsumeWithCtx ctx fu fmu start count)
        Natural.add (scaleSmall qTop uTop) (hiNat prod 2)
      else
        scaleSmall qTop uTop
    if m < q.limbs.size then
      Natural.sub (shiftLeft (ofNat 1) (64 * m)) (ofNat 1)
    else q
  else ofNat 0

/-- Estimate `m`-limb quotient digit `≈ ⌊uTop * (qTop * B^(m + 1) + muLo) / B^s⌋` (where
`s = m + 3`) reusing `ctx` and `fmu = nttFwdWithCtx ctx muLo`, consuming `fu` in-place with
half-slice Garner starting at `s - 2`. Unproved candidate oracle for `barrett2DivNorm`. -/
def estQDivWithCtx (ctx : NttFast.NttCtx) (fmu : NttFast.NttFwd) (qTop : Natural) (m s : Nat)
    (uTop : Natural) : Natural :=
  if uTop.limbs.size = 0 then uTop
  else if uTop.limbs.size + fmu.len ≤ ctx.n then
    let q :=
      if 2 ≤ s && s - 2 < uTop.limbs.size + fmu.len then
        let start := s - 2
        let count := uTop.limbs.size + fmu.len - start
        let fu := NttFast.nttFwdWithCtx ctx uTop.limbs
        let prod := ofLimbs (NttFast.nttCyclicSliceConsumeWithCtx ctx fu fmu start count)
        Natural.add (hiNat (scaleSmall qTop uTop) 2) (hiNat prod 2)
      else
        hiNat (scaleSmall qTop uTop) 2
    if m < q.limbs.size then
      Natural.sub (shiftLeft (ofNat 1) (64 * m)) (ofNat 1)
    else q
  else ofNat 0

/-- Fold `x` once modulo `B^bigN - 1` (`B = 2^64`): if `x.size ≤ bigN` return `x`, else return
`loNat x bigN + hiNat x bigN`. Preserves `x.toNat % (B^bigN - 1)` unconditionally. -/
def foldOnceBnm1 (x : Natural) (bigN : Nat) : Natural :=
  if x.limbs.size ≤ bigN then x
  else Natural.add (loNat x bigN) (hiNat x bigN)

/-- Fold `x` twice modulo `B^bigN - 1`; for any `x < 2 * B^bigN - 1` or `x.size ≤ 2 * bigN`,
produces `xMod` with `xMod.limbs.size ≤ bigN` and `xMod.toNat ≡ x.toNat (mod B^bigN - 1)`. -/
def foldBnm1 (x : Natural) (bigN : Nat) : Natural :=
  foldOnceBnm1 (foldOnceBnm1 x bigN) bigN

/-- Bitwise complement of `a` across `rem` limbs starting at `i` (computes `(B^bigN - 1) - d`
with zero borrows when `d.limbs.size ≤ bigN`). -/
def complLimbsLoop (a dst : Array UInt64) (i rem : Nat) : Array UInt64 :=
  match rem with
  | 0 => dst
  | rem' + 1 =>
    let v := if h : i < a.size then a[i]'h else 0
    complLimbsLoop a (dst.push ((0 - 1) - v)) (i + 1) rem'

/-- Compute `(B^bigN - 1) - d` in one linear pass (zero borrows) for `d.limbs.size ≤ bigN`. -/
def complBnm1 (d : Natural) (bigN : Nat) : Natural :=
  ofLimbs (complLimbsLoop d.limbs (Array.emptyWithCapacity bigN) 0 bigN)

/-- Recover exact remainder `r = u - q * y < y ≤ B^bigN - 1` from folded residues
`uMod ≡ u (mod B^bigN - 1)` and `pMod ≡ q * y (mod B^bigN - 1)` (both `< B^bigN`). -/
def subModBnm1Core (uMod pMod : Natural) (bigN : Nat) (y : Natural) : Natural :=
  if Natural.blt uMod pMod then
    complBnm1 (Natural.sub pMod uMod) bigN
  else
    let diff := Natural.sub uMod pMod
    if Natural.blt diff y then diff else ofNat 0

/-- **Certified `m`-limb quotient + remainder step using half-slice Garner + `mulmod_bnm1`**
(`4` in-place NTTs total!):
1. Computes the high slice `[m ..)` of `Z = uTop * mu` (1 fwd + 1 in-place inv NTT + half Garner)
   and certifies `q = hiNat zHi 3 = u / y` in `O(1)` via `q.size ≤ m ∧ 1 ≤ zTop ≤ B - 13`.
2. Recovers exact `r = u - q * y` via `nttCyclicModBnm1ConsumeWithCtx ctx fq fy` (1 fwd + 1
   in-place inv NTT + in-place Garner) + `O(n)` `subModBnm1Core` — ZERO `fy0`/`fy1` split,
   ZERO `pointwiseMulPushQ`, ZERO `barrettAdjust`!
Falls back to `mulFast` + `barrettAdjust` if any guard fails (`P ≈ 6×10⁻¹⁹`). -/
def barrettCertStepQR (u y : Natural) (ctx : NttFast.NttCtx)
    (fmu fy : NttFast.NttFwd) (qTop : Natural) (m s E : Nat) (certOk : Bool) : QR :=
  let uTop := hiNat u E
  if uTop.limbs.size = 0 then
    if Natural.blt u y = true then ⟨uTop, u⟩
    else barrettAdjust 12 u y (ofNat 0) (ofNat 0)
  else if certOk && uTop.limbs.size ≤ s - 1 && m ≤ uTop.limbs.size + fmu.len &&
      uTop.limbs.size + fmu.len ≤ ctx.n then
    let fu := NttFast.nttFwdWithCtx ctx uTop.limbs
    let prodHi := ofLimbs (NttFast.nttMulFwdHiConsumeWithCtx ctx fu fmu m)
    let zHi := shiftAddNat (scaleSmall qTop uTop) prodHi 1
    let q := hiNat zHi 3
    let zTop := if hsz : 2 < zHi.limbs.size then zHi.limbs[2]'hsz else 0
    if q.limbs.size ≤ m && (1 : UInt64) ≤ zTop && zTop ≤ (0 - 13 : UInt64) then
      if q.limbs.size = 0 then
        ⟨q, u⟩
      else if q.limbs.size ≤ ctx.n && fy.len ≤ ctx.n then
        let fq := NttFast.nttFwdWithCtx ctx q.limbs
        let g := NttFast.nttCyclicModBnm1ConsumeWithCtx ctx fq fy
        let cy := ofLimbs (((Array.emptyWithCapacity 2).push g.cy0).push g.cy1)
        let pSum := Natural.add (ofLimbs g.out) cy
        let uMod := foldBnm1 u ctx.n
        let pMod := foldBnm1 pSum ctx.n
        if uMod.limbs.size ≤ ctx.n && pMod.limbs.size ≤ ctx.n then
          ⟨q, subModBnm1Core uMod pMod ctx.n y⟩
        else
          barrettAdjust 12 u y q (mulFast q y)
      else
        barrettAdjust 12 u y q (mulFast q y)
    else
      barrettAdjust 12 u y q (mulFast q y)
  else
    let qHat := estQDivWithCtx ctx fmu qTop m s uTop
    barrettAdjust 12 u y qHat (mulFast qHat y)

/-- **Certified `m`-limb quotient-only step using half-slice Garner** (`2` in-place NTTs total!):
computes high slice `[m ..)` of `Z = uTop * mu` (1 fwd + 1 in-place inv NTT + half Garner) and
certifies `q = hiNat zHi 3 = u / y` in `O(1)`, completely skipping `mulY` and `barrettAdjust`! -/
def barrettCertStepQ (u y : Natural) (ctx : NttFast.NttCtx)
    (fmu : NttFast.NttFwd) (qTop : Natural) (m s E : Nat) (certOk : Bool) : Natural :=
  let uTop := hiNat u E
  if uTop.limbs.size = 0 then
    if Natural.blt u y = true then uTop
    else (barrettAdjust 12 u y (ofNat 0) (ofNat 0)).q
  else if certOk && uTop.limbs.size ≤ s - 1 && m ≤ uTop.limbs.size + fmu.len &&
      uTop.limbs.size + fmu.len ≤ ctx.n then
    let fu := NttFast.nttFwdWithCtx ctx uTop.limbs
    let prodHi := ofLimbs (NttFast.nttMulFwdHiConsumeWithCtx ctx fu fmu m)
    let zHi := shiftAddNat (scaleSmall qTop uTop) prodHi 1
    let q := hiNat zHi 3
    let zTop := if hsz : 2 < zHi.limbs.size then zHi.limbs[2]'hsz else 0
    if q.limbs.size ≤ m && (1 : UInt64) ≤ zTop && zTop ≤ (0 - 13 : UInt64) then
      q
    else
      (barrettAdjust 12 u y q (mulFast q y)).q
  else
    let qHat := estQDivWithCtx ctx fmu qTop m s uTop
    (barrettAdjust 12 u y qHat (mulFast qHat y)).q

/-- **Certified 2-block Barrett division (`q` and `r`)** using `mulmod_bnm1` on both chunks
(`8` in-place NTTs per `2*m`-limb block!). -/
def barrett2DivModBlockBody (u y : Natural) (ctx : NttFast.NttCtx)
    (fmu fy : NttFast.NttFwd) (qTop : Natural) (m s E : Nat) (certOk : Bool) : QR :=
  let n := y.limbs.size
  if n = 0 then divModSchool u y
  else
    let uHi := hiNat u m
    let uLo := loNat u m
    let qr1 := barrettCertStepQR uHi y ctx fmu fy qTop m s E certOk
    let u1 := shiftAddNat qr1.r uLo m
    let qr0 := barrettCertStepQR u1 y ctx fmu fy qTop m s E certOk
    ⟨shiftAddNat qr1.q qr0.q m, qr0.r⟩

/-- Multi-chunk driver reducing `x` in `2 * m`-limb chunks into `barrett2DivModBlockBody`. -/
def barrett2DivModBlockFuel (fuel : Nat) (x y : Natural) (ctx : NttFast.NttCtx)
    (fmu fy : NttFast.NttFwd) (qTop : Natural) (m s E : Nat) (certOk : Bool) : QR :=
  let n := y.limbs.size
  if n = 0 then divModSchool x y
  else if x.limbs.size ≤ n + 2 * m && Natural.blt (hiNat x (2 * m)) y then
    barrett2DivModBlockBody x y ctx fmu fy qTop m s E certOk
  else
    match fuel with
    | 0 => divModBZ (x.limbs.size + y.limbs.size) x y
    | f + 1 =>
      let xTop := hiNat x (2 * m)
      let xBot := loNat x (2 * m)
      let qrTop :=
        if xTop.limbs.size < n + bzMinQ then divModSchool xTop y
        else barrett2DivModBlockFuel f xTop y ctx fmu fy qTop m s E certOk
      let u := shiftAddNat qrTop.r xBot (2 * m)
      let qrLow := barrett2DivModBlockBody u y ctx fmu fy qTop m s E certOk
      ⟨shiftAddNat qrTop.q qrLow.q (2 * m), qrLow.r⟩

/-- **Certified shared-NTT 2-block Barrett division with `mulmod_bnm1`** (`q` and `r`) of `x` by
normalized `y` (`y.size = n ≥ 8`, top bit set).
Builds ONE `NttCtx`, computes ONE `(s - 1)`-limb reciprocal, certifies `P = mu * y1` in-place
consuming `fy1`, transforms full `y` ONCE (`fy`), and runs certified `mulmod_bnm1` on both chunks
(`12` in-place NTTs total for `2n / n`, ZERO `pointwiseMulPushQ`, ZERO `barrettAdjust`). -/
def barrett2DivModNorm (x y : Natural) : QR :=
  let n := y.limbs.size
  if hlt : n < 8 then
    divModBZ (x.limbs.size + y.limbs.size) x y
  else if hgt : 268435456 < n then
    divModBZ (x.limbs.size + y.limbs.size) x y
  else if hnorm : (y.limbs[n - 1]'(by omega) >>> 63) ≠ 1 then
    divModBZ (x.limbs.size + y.limbs.size) x y
  else
    let kN := NttFast.nextLog2 n
    let bigN := NttFast.pow2Nat kN
    let s := n / 2
    let h := n - s
    let m := s - 3
    let E := h + m + 1
    let y1 := hiNat y s
    if 1 ≤ kN && kN ≤ 28 && y1.limbs.size ≤ bigN && n ≤ bigN then
      let dRec := h - m - 2
      let y1Rec := hiNat y1 dRec
      let muRaw := invertApprFast y1Rec.limbs.size y1Rec.limbs
      let mu := Natural.sub (hiNat muRaw 1) (ofNat 4)
      let qTop := hiNat mu (m + 1)
      let muLo := loNat mu (m + 1)
      let ctx := NttFast.makeNttCtx kN
      let fmu := NttFast.nttFwdWithCtx ctx muLo.limbs
      let fy1 := NttFast.nttFwdWithCtx ctx y1.limbs
      let certOk : Bool :=
        if m ≤ muLo.limbs.size + y1.limbs.size && muLo.limbs.size + y1.limbs.size ≤ bigN then
          let pLoHi := ofLimbs (NttFast.nttMulFwdHiConsumeWithCtx ctx fy1 fmu m)
          let pHi := shiftAddNat (scaleSmall qTop y1) pLoHi 1
          let eHi := E - m
          let diffHi := Natural.sub (shiftLeft (ofNat 1) (64 * eHi)) pHi
          pHi.limbs.size ≤ eHi && 2 < diffHi.limbs.size &&
            Natural.blt diffHi (shiftLeft (hiNat y1 m) 3)
        else false
      let fy := NttFast.nttFwdWithCtx ctx y.limbs
      barrett2DivModBlockFuel (x.limbs.size + 1) x y ctx fmu fy qTop m s E certOk
    else
      divModBZ (x.limbs.size + y.limbs.size) x y

/-- **Certified quotient-only 2-block Barrett step** (`6` in-place NTTs per `2*m`-limb block!):
Chunk 1 uses certified `barrettCertStepQR` (`4` NTTs via `mulmod_bnm1`);
Chunk 0 uses certified `barrettCertStepQ` (`2` NTTs, skipping `mulY` completely!). -/
def barrett2DivBlockBody (u y : Natural) (ctx : NttFast.NttCtx)
    (fmu fy : NttFast.NttFwd) (qTop : Natural) (m s E : Nat) (certOk : Bool) : Natural :=
  let n := y.limbs.size
  if n = 0 then (divModSchool u y).q
  else
    let uHi := hiNat u m
    let uLo := loNat u m
    let qr1 := barrettCertStepQR uHi y ctx fmu fy qTop m s E certOk
    let u1 := shiftAddNat qr1.r uLo m
    let q0 := barrettCertStepQ u1 y ctx fmu qTop m s E certOk
    shiftAddNat qr1.q q0 m

/-- Multi-chunk quotient-only driver reducing `x` into a final quotient-only `barrett2DivBlockBody`
(skipping `mulY` on the bottom chunk!). -/
def barrett2DivBlockFuel (fuel : Nat) (x y : Natural) (ctx : NttFast.NttCtx)
    (fmu fy : NttFast.NttFwd) (qTop : Natural) (m s E : Nat) (certOk : Bool) : Natural :=
  let n := y.limbs.size
  if n = 0 then (divModSchool x y).q
  else if x.limbs.size ≤ n + 2 * m && Natural.blt (hiNat x (2 * m)) y then
    barrett2DivBlockBody x y ctx fmu fy qTop m s E certOk
  else
    match fuel with
    | 0 => (divModBZ (x.limbs.size + y.limbs.size) x y).q
    | f + 1 =>
      let xTop := hiNat x (2 * m)
      let xBot := loNat x (2 * m)
      let qrTop :=
        if xTop.limbs.size < n + bzMinQ then divModSchool xTop y
        else barrett2DivModBlockFuel f xTop y ctx fmu fy qTop m s E certOk
      let u := shiftAddNat qrTop.r xBot (2 * m)
      let qLow := barrett2DivBlockBody u y ctx fmu fy qTop m s E certOk
      shiftAddNat qrTop.q qLow (2 * m)

/-- **Certified quotient-only shared-NTT 2-block Barrett division with `mulmod_bnm1`** of `x` by
normalized `y` (`y.size = n ≥ 8`, top bit of `y[n - 1]` set).
Uses `10` in-place NTTs total for `2n / n` (ZERO `pointwiseMulPushQ`, ZERO `fy0`/`fy1` split,
ZERO `barrettAdjust` on normal path). -/
def barrett2DivNorm (x y : Natural) : Natural :=
  let n := y.limbs.size
  if hlt : n < 8 then
    (divModBZ (x.limbs.size + y.limbs.size) x y).q
  else if hgt : 268435456 < n then
    (divModBZ (x.limbs.size + y.limbs.size) x y).q
  else if hnorm : (y.limbs[n - 1]'(by omega) >>> 63) ≠ 1 then
    (divModBZ (x.limbs.size + y.limbs.size) x y).q
  else
    let kN := NttFast.nextLog2 n
    let bigN := NttFast.pow2Nat kN
    let s := n / 2
    let h := n - s
    let m := s - 3
    let E := h + m + 1
    let y1 := hiNat y s
    if 1 ≤ kN && kN ≤ 28 && y1.limbs.size ≤ bigN && n ≤ bigN then
      let dRec := h - m - 2
      let y1Rec := hiNat y1 dRec
      let muRaw := invertApprFast y1Rec.limbs.size y1Rec.limbs
      let mu := Natural.sub (hiNat muRaw 1) (ofNat 4)
      let qTop := hiNat mu (m + 1)
      let muLo := loNat mu (m + 1)
      let ctx := NttFast.makeNttCtx kN
      let fmu := NttFast.nttFwdWithCtx ctx muLo.limbs
      let fy1 := NttFast.nttFwdWithCtx ctx y1.limbs
      let certOk : Bool :=
        if m ≤ muLo.limbs.size + y1.limbs.size && muLo.limbs.size + y1.limbs.size ≤ bigN then
          let pLoHi := ofLimbs (NttFast.nttMulFwdHiConsumeWithCtx ctx fy1 fmu m)
          let pHi := shiftAddNat (scaleSmall qTop y1) pLoHi 1
          let eHi := E - m
          let diffHi := Natural.sub (shiftLeft (ofNat 1) (64 * eHi)) pHi
          pHi.limbs.size ≤ eHi && 2 < diffHi.limbs.size &&
            Natural.blt diffHi (shiftLeft (hiNat y1 m) 3)
        else false
      let fy := NttFast.nttFwdWithCtx ctx y.limbs
      barrett2DivBlockFuel (x.limbs.size + 1) x y ctx fmu fy qTop m s E certOk
    else
      (divModBZ (x.limbs.size + y.limbs.size) x y).q

/-- **Subquadratic Barrett/Newton division** of `x` by `y`. Normalizes `(x, y)` once by
`s = clz y_top`, runs `barrett2DivModNorm` (shared-NTT 2-block Barrett), and unnormalizes the
remainder. Falls back to `divModFast` below `barrettThreshold`, when the quotient has fewer than
`barrettMinQ` limbs, or when `y = 0` or `x < y`. -/
def barrettDivMod (x y : Natural) : QR :=
  if y.limbs.size < barrettThreshold || x.limbs.size < y.limbs.size + barrettMinQ then
    divModFast x y
  else if hy : 0 < y.limbs.size then
    let t := y.limbs[y.limbs.size - 1]'(by omega)
    let s := IxMP.Word.clz t
    if s = 0 then
      barrett2DivModNorm x y
    else
      let xn := ofLimbs (Mpn.lshiftPush x.limbs s)
      let yn := ofLimbs (Mpn.lshiftPush y.limbs s)
      let res := barrett2DivModNorm xn yn
      ⟨res.q, ofLimbs (Mpn.rshiftPush res.r.limbs s)⟩
  else
    divModFast x y

/-- **`O(1)` certified top-word exact quotient** for `2 ≤ y.limbs.size` and
`x.limbs.size ∈ {y.limbs.size, y.limbs.size + 1}`. Reads only the top 2–3 limbs of `x` and `y`,
normalizes by `s = clz y_top` so `v1 = ⌊y · 2^s / B^(n-1)⌋ ≥ 2^63` and
`u2 · B + u1 = ⌊x · 2^s / B^(n-1)⌋`, divides `(u2, u1)` by `v1` using `Mpn.recip`/`divQ`/`divR`,
and accepts `q` immediately whenever `q ≤ r` (provably exact: `q · y ≤ x < (q + 1) · y`).
Falls back to `divLimbsN` on boundary cases (`u2 ≥ v1`, overflow, or `r < q`). -/
def divTopFast (x y : Natural) : Natural :=
  if hy : 2 ≤ y.limbs.size then
    let n := y.limbs.size
    let y1 := y.limbs[n - 1]'(by omega)
    let y0 := y.limbs[n - 2]'(by omega)
    let s := IxMP.Word.clz y1
    let sh := 63 - s
    let v1 := (y1 <<< s) + ((y0 >>> 1) >>> sh)
    if hx0 : x.limbs.size = n then
      let x1 := x.limbs[n - 1]'(by omega)
      let x0 := x.limbs[n - 2]'(by omega)
      let u2 := (x1 >>> 1) >>> sh
      let u1 := (x1 <<< s) + ((x0 >>> 1) >>> sh)
      if u2 < v1 then
        let v := Mpn.recip v1
        let q := Mpn.divQ v1 v u2 u1
        let r := Mpn.divR v1 v u2 u1
        if q ≤ r then ofLimbs ((Array.emptyWithCapacity 1).push q)
        else ofLimbs (divLimbsN x.limbs y.limbs)
      else ofLimbs (divLimbsN x.limbs y.limbs)
    else if hx1 : x.limbs.size = n + 1 then
      let x2 := x.limbs[n]'(by omega)
      let ov := (x2 >>> 1) >>> sh
      if ov = 0 then
        let x1 := x.limbs[n - 1]'(by omega)
        let x0 := x.limbs[n - 2]'(by omega)
        let u2 := (x2 <<< s) + ((x1 >>> 1) >>> sh)
        let u1 := (x1 <<< s) + ((x0 >>> 1) >>> sh)
        if u2 < v1 then
          let v := Mpn.recip v1
          let q := Mpn.divQ v1 v u2 u1
          let r := Mpn.divR v1 v u2 u1
          if q ≤ r then ofLimbs ((Array.emptyWithCapacity 1).push q)
          else ofLimbs (divLimbsN x.limbs y.limbs)
        else ofLimbs (divLimbsN x.limbs y.limbs)
      else ofLimbs (divLimbsN x.limbs y.limbs)
    else ofLimbs (divLimbsN x.limbs y.limbs)
  else (divModSchool x y).q

/-- **Quotient-only division entry** (`IxCC.NatEntry.div`):
* `y = 0` or `x.size < y.size` → `0` in `O(1)`;
* `y.size = 1` → single-limb `divW`;
* `x.size = 2` → 2-limb `div22`;
* `x.size ≤ y.size + 1` → `O(1)` certified top-word `divTopFast`;
* short quotients (`< bzMinQ` or `y < bzThreshold`) → `divLimbsN` (no unused remainder unshift);
* medium quotients → `(divModFast x y).q`;
* large balanced divisions → `barrettDivModNorm` returning `.q` without unshifting the unused
  remainder. -/
def barrettDiv (x y : Natural) : Natural :=
  if h0 : y.limbs.size = 0 then
    ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)
  else if h1 : y.limbs.size = 1 then
    divW x (y.limbs[0]'(by omega))
  else if x.limbs.size < y.limbs.size then
    ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)
  else if x.limbs.size = 2 then
    div22 x y
  else if x.limbs.size ≤ y.limbs.size + 1 then
    divTopFast x y
  else if y.limbs.size < barrettThreshold || x.limbs.size < y.limbs.size + barrettMinQ then
    if y.limbs.size < bzThreshold || x.limbs.size < y.limbs.size + bzMinQ then
      ofLimbs (divLimbsN x.limbs y.limbs)
    else
      (divModFast x y).q
  else if hy : 0 < y.limbs.size then
    let t := y.limbs[y.limbs.size - 1]'(by omega)
    let s := IxMP.Word.clz t
    if s = 0 then
      barrett2DivNorm x y
    else
      let xn := ofLimbs (Mpn.lshiftPush x.limbs s)
      let yn := ofLimbs (Mpn.lshiftPush y.limbs s)
      barrett2DivNorm xn yn
  else
    ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)

end IxMP.Mpn
