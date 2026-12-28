import IxCCAiurZkml.Common
import IxCCAiurZkml.Matmul.Blake2bPacked
import IxCCAiurZkml.Matmul.Freivalds
import Ix.Crypto.Blake2b512
import Ix.Address.B2M16
import Ix.TensorBlobV1

/-! # End-to-End Certified Transformer Block Specification (`IxCCAiurZkml.Transformer.TransformerSpec`)

Pure, deterministic, Float-free fixed-point executable specification and witness/commitment
builder for a full causal Pre-Norm SwiGLU / GeLU Transformer block:
- **`TensorBlobV1` (`0xE9 14` `B2M16`) Weight Binding** across all 7 projection matrices
  (`W_Q, W_K, W_V, W_O, W_gate, W_up, W_down`), folded into a single `B2M16` manifest digest.
- **Zero-LUT Algebraic RMSNorm (`rsqrt`):** uniquely pinned by `y^2 * v ≤ 1024^2 * D < (y+1)^2 * v`
  (zero `Fp32Hinted`, guaranteed `∈ [-128, 127]` for all `D ≤ 1008`).
- **Batched Q/K/V & Gate/Up Right-Freivalds Projections** (`X_norm` & `H1_norm` streamed once).
- **Scaled Dot-Product Causal Multi-Head Attention + Shift-Invariant 2-Byte `512`-Row LUT Softmax**
  (`exp_hi_lut` 256 rows + `exp_lo_lut` 256 rows + exact max check + exact floor normalization).
- **`256`-Row Exact `SiLU` (SwiGLU) & `GeLU` LUTs** + **`256`-Row Piecewise-Quadratic `SiLU`/`GeLU` LUT**
  for high-resolution 12-bit activations.
- **Exact Residual Connections** `⌊(a + b) / 2⌋` (overflow-proof in `[-128, 127]`).

Parameterized cleanly for BOTH:
- **Mini-Transformer (`IxNN` `E9 09` scale):** `T = 16, d_model = 16, d_ff = 32, n_heads = 2, head_dim = 8`.
- **GPT-2-Layer Scale:** `d_model = 768, d_ff = 3072, n_heads = 12, head_dim = 64, T ∈ {16, 64, 128, 512}`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Transformer

open Ix.Crypto.Blake2b512
open Ix.Address.B2M16
open IxCCAiurZkml
open IxCCAiurZkml.Matmul.Blake2bPacked
open IxCCAiurZkml.Matmul.Freivalds

/-! ## Section 1: Parameterized Configurations (Mini + GPT-2 Layer Scale) -/

/-- Exact configuration for one certified causal Transformer block. -/
structure BlockConfig where
  tTiles     : Nat  -- T = 16 * tTiles (sequence length)
  dTiles     : Nat  -- d_model = 16 * dTiles
  ffTiles    : Nat  -- d_ff = 16 * ffTiles
  nHeads     : Nat  -- head_dim = d_model / nHeads (must divide d_model)
  qShift     : Nat  -- exact Euclidean quantization shift for Q/K/V/O/Gate/Up/Down (`Int32 → INT8`)
  scoreShift : Nat  -- exact scaling divisor for `Q·K` attention scores (`1 / √head_dim`)
  actMode    : Nat  -- `0` = SwiGLU (`SiLU`), `1` = GeLU-gated (`GeLU`)
  deriving BEq, DecidableEq, Repr, Inhabited

def BlockConfig.seqLen (cfg : BlockConfig) : Nat := 16 * cfg.tTiles
def BlockConfig.dModel (cfg : BlockConfig) : Nat := 16 * cfg.dTiles
def BlockConfig.dFfn   (cfg : BlockConfig) : Nat := 16 * cfg.ffTiles
def BlockConfig.headDim (cfg : BlockConfig) : Nat := cfg.dModel / cfg.nHeads

/-- Mini-Transformer configuration matching `IxNN` `E9 09` scale (fast end-to-end Xeon `v7` proving). -/
def miniConfig : BlockConfig := {
  tTiles     := 1     -- T = 16
  dTiles     := 1     -- d_model = 16
  ffTiles    := 2     -- d_ff = 32
  nHeads     := 2     -- head_dim = 8
  qShift     := 256
  scoreShift := 16
  actMode    := 0     -- SwiGLU
}

/-- GPT-2-Layer configuration (`d_model = 768, d_ff = 3072, n_heads = 12, head_dim = 64`) at `T = 16 * tTiles`. -/
def gpt2LayerConfig (tTiles : Nat) (actMode : Nat := 0) : BlockConfig := {
  tTiles     := tTiles
  dTiles     := 48    -- d_model = 768
  ffTiles    := 192   -- d_ff = 3072
  nHeads     := 12    -- head_dim = 64
  qShift     := 4096
  scoreShift := 64
  actMode    := actMode
}

/-! ## Section 2: Pure-Integer Exact Rational LUT Generators (Zero `Float` Nondeterminism!) -/

/-- Exact integer `round(65536 * exp(-k))` for `k ∈ [0, 255]` (`Q0.16`, `256`-row high-byte LUT). -/
def expHiTable : List Nat :=
  let nonzero : List Nat := [65536, 24109, 8869, 3263, 1200, 442, 162, 60, 22, 8, 3, 1]
  nonzero ++ List.replicate (256 - nonzero.length) 0

/-- Exact integer `round(65536 * exp(-lo / 256))` via 12-term exact rational Taylor series
(truncation error `< 1 / 12! < 2.1 × 10^{-9}`, 100% Float-free and bit-exact). -/
def expNegFracQ16 (num den : Nat) : Nat := Id.run do
  -- Compute `∑_{k=0}^{12} (-1)^k * (num/den)^k / k!` scaled by `S = 2^40`
  let scale : Int := (2 : Int) ^ 40
  let mut term : Int := scale
  let mut sum : Int := scale
  for k in [1:13] do
    term := -(term * (num : Int)) / ((den * k : Nat) : Int)
    sum := sum + term
  let numQ16 := sum * 65536 + scale / 2
  if numQ16 ≤ 0 then 0 else (numQ16 / scale).toNat

/-- Exact 256-row low-byte `exp(-lo / 256)` table in `Q0.16`. -/
def expLoTable : List Nat :=
  (List.range 256).map fun lo => expNegFracQ16 lo 256

/-- Exact `exp(-x)` in `Q0.16` for nonnegative `x = num / den` (using `expHiTable` + `expNegFracQ16`). -/
def expNegQ16 (num den : Nat) : Nat :=
  let intPart := num / den
  let remPart := num % den
  if intPart ≥ 12 then 0
  else
    let hi := expHiTable[intPart]!
    let lo := expNegFracQ16 remPart den
    (hi * lo + 32768) / 65536

/-- Exact `sigmoid(z / 16)` in `Q0.16` (`round(65536 / (1 + exp(-z/16)))`) using pure integer math. -/
def sigmoidSignedQ16 (z : Int) (scaleDen : Nat := 16) : Nat :=
  if z ≥ 0 then
    let e := expNegQ16 z.toNat scaleDen -- in Q0.16 (`0..65536`)
    -- `65536 / (1 + e/65536) = 65536^2 / (65536 + e)`
    (65536 * 65536 + (65536 + e) / 2) / (65536 + e)
  else
    let e := expNegQ16 (-z).toNat scaleDen
    -- `e / (1 + e) = 65536 * e / (65536 + e)`
    (65536 * e + (65536 + e) / 2) / (65536 + e)

/-- Exact `INT8` `SiLU(z / 16) * 16` rounded to signed `INT8` (`∈ [-5, 127]`). -/
def siluInt8 (z : Int) : Int :=
  let sig := (sigmoidSignedQ16 z 16 : Int)
  let prod := z * sig
  if prod ≥ 0 then (prod + 32768) / 65536
  else -((-prod + 32768) / 65536)

/-- Exact `INT8` `GeLU(z / 16) * 16 ≈ z * sigmoid(1.702 * z / 16)` rounded to signed `INT8` (`∈ [-3, 127]`). -/
def geluInt8 (z : Int) : Int :=
  -- `1.702 * z / 16 = (1702 * z) / 16000`
  let sig := (sigmoidSignedQ16 (1702 * z) 16000 : Int)
  let prod := z * sig
  if prod ≥ 0 then (prod + 32768) / 65536
  else -((-prod + 32768) / 65536)

/-- `256`-row `SiLU` LUT indexed by canonical two's-complement byte `u ∈ [0, 255]`. -/
def siluI8Table : List Int :=
  int8SignedOrder.map siluInt8

/-- `256`-row `GeLU` LUT indexed by canonical two's-complement byte `u ∈ [0, 255]`. -/
def geluI8Table : List Int :=
  int8SignedOrder.map geluInt8

/-- High-resolution `256`-row piecewise-quadratic `SiLU` LUT `(c0, c1, c2)` in `Q8.16`
over signed 12-bit `x = 16 * hi + lo` (`hi ∈ [-128, 127]`, `lo ∈ [0, 15]`, representing `x / 256.0`),
interpolating `f(0), f(8), f(15)` on each segment for degree-2 evaluation `c0 + c1*lo + c2*lo^2`. -/
def siluPwqCoeff (hiSigned : Int) : Int × Int × Int :=
  let evalF (x : Int) : Int :=
    let sig := (sigmoidSignedQ16 x 256 : Int)
    -- `x/256 * sig` in Q8.16 = `(x * sig) / 256`
    (x * sig) / 256
  let x0 := 16 * hiSigned
  let f0 := evalF x0
  let f8 := evalF (x0 + 8)
  let f16 := evalF (x0 + 16)
  -- Exact quadratic through `(0, f0), (8, f8), (16, f16)`:
  -- `c0 = f0`, `c1 = (-3*f0 + 4*f8 - f16) / 16`, `c2 = (f0 - 2*f8 + f16) / 128`
  -- Store `(256*c0, 256*c1, 256*c2)` so `eval = (C0 + C1*lo + C2*lo^2) / 256` has zero rounding drift!
  let c0 := 256 * f0
  let c1 := 16 * (-3 * f0 + 4 * f8 - f16)
  let c2 := 2 * (f0 - 2 * f8 + f16)
  (c0, c1, c2)

def siluPwqTable : List (Int × Int × Int) :=
  int8SignedOrder.map siluPwqCoeff

/-! ## Section 3: Pure Lean Reference Forward Pass & Witness / Advice Generator -/

/-- Signed Euclidean floor division `⌊num / div⌋` (`div > 0`, matching circuit `divmod(num + bias, div)`). -/
def floorDivExact (num : Int) (div : Nat) : Int :=
  if num ≥ 0 then (num.toNat / div : Int)
  else -(((-num).toNat + div - 1) / div : Int)

/-- All 7 signed `INT8` projection weight matrices of one Transformer block. -/
structure BlockWeights where
  wq    : Array Int  -- D × D
  wk    : Array Int  -- D × D
  wv    : Array Int  -- D × D
  wo    : Array Int  -- D × D
  wGate : Array Int  -- D × D_ff
  wUp   : Array Int  -- D × D_ff
  wDown : Array Int  -- D_ff × D
  deriving Repr, Inhabited

/-- 7-way `B2M16` node tree folding the 7 `TensorBlobV1` weight roots into one public manifest digest. -/
def hashWeightManifest7 (rwq rwk rwv rwo rwg rwu rwd : Digest64) : Digest64 :=
  let n01 := Ix.Address.B2M16.hashNode rwq rwk false
  let n23 := Ix.Address.B2M16.hashNode rwv rwo false
  let n45 := Ix.Address.B2M16.hashNode rwg rwu false
  let n0123 := Ix.Address.B2M16.hashNode n01 n23 false
  let n456 := Ix.Address.B2M16.hashNode n45 rwd false
  Ix.Address.B2M16.hashNode n0123 n456 true

/-- Deterministic pseudo-random `INT8` tensor generator (bounded in `[-mag, mag]`) for tests & benchmarks. -/
def genInt8Tensor (len : Nat) (seed : Nat) (mag : Nat := 16) : Array Int := Id.run do
  let span := 2 * mag + 1
  let mut out := Array.emptyWithCapacity len
  let mut s : UInt64 := (seed.toUInt64 ^^^ 0x9E3779B97F4A7C15) ||| 1
  for _ in [0:len] do
    s := s * 6364136223846793005 + 1442695040888963407
    let v : Int := ((s >>> 33).toNat % span : Int) - (mag : Int)
    out := out.push v
  return out

/-- Generate well-scaled `BlockWeights` for any `BlockConfig`. -/
def genBlockWeights (cfg : BlockConfig) (seed : Nat := 42) : BlockWeights :=
  let d := cfg.dModel
  let ff := cfg.dFfn
  {
    wq    := genInt8Tensor (d * d)  (seed + 1) 16
    wk    := genInt8Tensor (d * d)  (seed + 2) 16
    wv    := genInt8Tensor (d * d)  (seed + 3) 16
    wo    := genInt8Tensor (d * d)  (seed + 4) 16
    wGate := genInt8Tensor (d * ff) (seed + 5) 16
    wUp   := genInt8Tensor (d * ff) (seed + 6) 16
    wDown := genInt8Tensor (ff * d) (seed + 7) 16
  }

/-- Zero-LUT algebraic RMSNorm on a `T × D` signed `INT8` matrix (`C_scale = 1024, div = 256`).
Returns `(xNorm, rsqrtHints)` where each `y = Nat.sqrt (1048576 * D / v)` satisfies
`y^2 * v ≤ 1048576 * D < (y + 1)^2 * v`. -/
def rmsNormRef (t d : Nat) (x : Array Int) : Array Int × Array Nat := Id.run do
  let mut out := Array.emptyWithCapacity (t * d)
  let mut ys := Array.emptyWithCapacity t
  let num := 1048576 * d
  for i in [0:t] do
    let mut v : Nat := d -- eps = 1 per coord
    for j in [0:d] do
      let xv := x[i * d + j]!
      v := v + (xv * xv).toNat
    let y := Nat.sqrt (num / v)
    ys := ys.push y
    for j in [0:d] do
      let xv := x[i * d + j]!
      out := out.push (floorDivExact (xv * (y : Int)) 256)
  return (out, ys)

/-- Quantize `Int32` matmul output to signed `INT8` via exact `floorDivExact c qShift`. -/
def quantizeI32ToI8 (xs : Array Int) (qShift : Nat) : Array Int :=
  xs.map fun c => floorDivExact c qShift

/-- Causal Multi-Head Attention + Shift-Invariant 2-Byte `512`-Row LUT Softmax reference.
Returns `(attnOut, maxHints)` where `maxHints` has length `T * nHeads` in sequential `(i, h)` order. -/
def causalAttentionRef (cfg : BlockConfig) (q8 k8 v8 : Array Int) : Array Int × Array Int := Id.run do
  let t := cfg.seqLen
  let d := cfg.dModel
  let nh := cfg.nHeads
  let hd := cfg.headDim
  let mut attn := Array.replicate (t * d) (0 : Int)
  let mut maxHints := Array.emptyWithCapacity (t * nh)
  for i in [0:t] do
    for h in [0:nh] do
      let hOff := h * hd
      -- 1. Compute scaled scores `u_0 .. u_i`
      let mut scores := Array.emptyWithCapacity (i + 1)
      let mut m : Int := -1000000000
      for j in [0:i + 1] do
        let mut s : Int := 0
        for k in [0:hd] do
          s := s + q8[i * d + hOff + k]! * k8[j * d + hOff + k]!
        let u := floorDivExact s cfg.scoreShift
        scores := scores.push u
        if u > m then m := u
      maxHints := maxHints.push m
      -- 2. Compute 2-byte LUT `exp(-(m - u_j)/256)` and `Z = ∑ e_j`
      let mut es := Array.emptyWithCapacity (i + 1)
      let mut zSum : Nat := 0
      for j in [0:i + 1] do
        let diff := (m - scores[j]!).toNat
        let dHi := diff / 256
        let dLo := diff % 256
        let eHi := expHiTable[dHi]!
        let eLo := expLoTable[dLo]!
        let ej := (eHi * eLo) / 65536
        es := es.push ej
        zSum := zSum + ej
      -- 3. Exact floor normalization `p_j = (256 * e_j) / Z`
      let mut ps := Array.emptyWithCapacity (i + 1)
      for j in [0:i + 1] do
        ps := ps.push ((256 * es[j]!) / zSum)
      -- 4. Weighted value sum `Attn[i, hOff + k] = ⌊∑_j p_j * V[j, hOff + k] / 256⌋`
      for k in [0:hd] do
        let mut acc : Int := 0
        for j in [0:i + 1] do
          acc := acc + (ps[j]! : Int) * v8[j * d + hOff + k]!
        attn := attn.set! (i * d + hOff + k) (floorDivExact acc 256)
  return (attn, maxHints)

/-- Overflow-proof exact residual connection `⌊(a + b) / 2⌋`. -/
def residualHalfRef (a b : Array Int) : Array Int :=
  (Array.range a.size).map fun i => floorDivExact (a[i]! + b[i]!) 2

/-- SwiGLU / GeLU-gated FFN activation `⌊act(gate) * up / 128⌋`. -/
def ffnActRef (actMode : Nat) (gate8 up8 : Array Int) : Array Int :=
  (Array.range gate8.size).map fun i =>
    let g := if actMode == 0 then siluInt8 gate8[i]! else geluInt8 gate8[i]!
    floorDivExact (g * up8[i]!) 128

/-- Complete trace & commitment witness bundle for one certified `TransformerBlock` execution. -/
structure BlockWitness where
  cfg         : BlockConfig
  xIn         : Array Int
  yOut        : Array Int
  rootX       : Digest64
  rootWeights : Digest64
  rootOut     : Digest64
  -- Individual `TensorBlobV1` (`0xE9 14` `B2M16`) weight roots
  rootWq      : Digest64
  rootWk      : Digest64
  rootWv      : Digest64
  rootWo      : Digest64
  rootWGate   : Digest64
  rootWUp     : Digest64
  rootWDown   : Digest64
  -- Stream channels `(ch0, ch1, ch2, ch3)` ready for BOTH Lean `streamHints` AND Rust `.ixi`!
  arenas      : Array (Array F)
  deriving Repr

/-- Append a `Digest64` as 16 `F` words (`[w0.lo, w0.hi, ..., w7.lo, w7.hi]`) to an advice array. -/
def pushDigestF (arr : Array F) (d : Digest64) : Array F :=
  let ws := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
  ws.foldl (fun acc w =>
    acc.push ((w.toNat % 4294967296 : Nat) : F)
       |>.push ((w.toNat / 4294967296 : Nat) : F)) arr

/-- Execute the exact pure-Lean `TransformerBlock` specification and build all commitments & stream arenas.
Channel layout (100% compatible with `crates/stark-verifier` `stark.io.read{1,8}`):
- Channel 0: input activation matrix `X` (`T × D`, signed `INT8` in `F`).
- Channel 1: concatenated 7 weight matrices `W_Q || W_K || W_V || W_O || W_gate || W_up || W_down`.
- Channel 2: concatenated 7 `Int32` matmul output tensors `Q_i32 || K_i32 || V_i32 || O_i32 || Gate_i32 || Up_i32 || Down_i32`.
- Channel 3: advice stream:
  - 7 pre-committed `TensorBlobV1` weight roots `(rwq..rwd)` (`7 × 16 = 112` fields),
  - 7 pre-committed `Int32` output digests `(rq..rdown)` (`7 × 16 = 112` fields),
  - `T` RMSNorm-1 `rsqrt` hints `y_1[0..T-1]`,
  - `nHeads * T` Causal Softmax `max` hints `m[h, i]`,
  - `T` RMSNorm-2 `rsqrt` hints `y_2[0..T-1]`. -/
def runBlockWitness (cfg : BlockConfig) (w : BlockWeights) (xIn : Array Int) :
    Except String BlockWitness := do
  let t := cfg.seqLen
  let d := cfg.dModel
  let ff := cfg.dFfn
  let getBlobRoot (k n : Nat) (arr : Array Int) : Except String Digest64 :=
    match tensorBlobV1Int8 k n arr with
    | .ok (_, root) => .ok root
    | .error e => .error s!"TensorBlobV1 error: {repr e}"
  let rootWq    ← getBlobRoot d d  w.wq
  let rootWk    ← getBlobRoot d d  w.wk
  let rootWv    ← getBlobRoot d d  w.wv
  let rootWo    ← getBlobRoot d d  w.wo
  let rootWGate ← getBlobRoot d ff w.wGate
  let rootWUp   ← getBlobRoot d ff w.wUp
  let rootWDown ← getBlobRoot ff d w.wDown
  let rootWeights := hashWeightManifest7 rootWq rootWk rootWv rootWo rootWGate rootWUp rootWDown
  let rootX := hashMatrixBytes (encodeInt8MatrixBytes xIn)

  -- Phase 1: Pre-Attn RMSNorm
  let (xNorm, rms1Ys) := rmsNormRef t d xIn

  -- Phase 2: Q/K/V Projections (`Int32` + quantized `INT8`)
  let qI32 := matmulInt8 t d d xNorm w.wq
  let kI32 := matmulInt8 t d d xNorm w.wk
  let vI32 := matmulInt8 t d d xNorm w.wv
  let q8 := quantizeI32ToI8 qI32 cfg.qShift
  let k8 := quantizeI32ToI8 kI32 cfg.qShift
  let v8 := quantizeI32ToI8 vI32 cfg.qShift
  let rootQ := hashMatrixBytes (encodeInt32BiasedBytes qI32)
  let rootK := hashMatrixBytes (encodeInt32BiasedBytes kI32)
  let rootV := hashMatrixBytes (encodeInt32BiasedBytes vI32)

  -- Phase 3: Causal Multi-Head Attention + 2-Byte 512-Row LUT Softmax
  let (attn8, maxHints) := causalAttentionRef cfg q8 k8 v8

  -- Phase 4: O-Projection + Residual 1 + Pre-FFN RMSNorm
  let oI32 := matmulInt8 t d d attn8 w.wo
  let o8 := quantizeI32ToI8 oI32 cfg.qShift
  let rootO := hashMatrixBytes (encodeInt32BiasedBytes oI32)
  let h1 := residualHalfRef xIn o8
  let (h1Norm, rms2Ys) := rmsNormRef t d h1

  -- Phase 5: Gate / Up Projections + SwiGLU / GeLU Activation
  let gateI32 := matmulInt8 t d ff h1Norm w.wGate
  let upI32   := matmulInt8 t d ff h1Norm w.wUp
  let gate8 := quantizeI32ToI8 gateI32 cfg.qShift
  let up8   := quantizeI32ToI8 upI32   cfg.qShift
  let rootGate := hashMatrixBytes (encodeInt32BiasedBytes gateI32)
  let rootUp   := hashMatrixBytes (encodeInt32BiasedBytes upI32)
  let ffnMid := ffnActRef cfg.actMode gate8 up8

  -- Phase 6: Down Projection + Residual 2 + Output Commitment
  let downI32 := matmulInt8 t ff d ffnMid w.wDown
  let down8 := quantizeI32ToI8 downI32 cfg.qShift
  let rootDown := hashMatrixBytes (encodeInt32BiasedBytes downI32)
  let yOut := residualHalfRef h1 down8
  let rootOut := hashMatrixBytes (encodeInt8MatrixBytes yOut)

  -- Verify all quantized activations stayed strictly inside signed `INT8` `[-128, 127]`
  let checkI8 (label : String) (arr : Array Int) : Except String Unit := do
    for v in arr do
      if v < -128 || v > 127 then
        throw s!"{label}: quantized value {v} outside INT8 [-128, 127] (increase qShift)"
  checkI8 "xNorm" xNorm
  checkI8 "q8" q8; checkI8 "k8" k8; checkI8 "v8" v8
  checkI8 "attn8" attn8; checkI8 "o8" o8; checkI8 "h1" h1; checkI8 "h1Norm" h1Norm
  checkI8 "gate8" gate8; checkI8 "up8" up8; checkI8 "ffnMid" ffnMid
  checkI8 "down8" down8; checkI8 "yOut" yOut

  -- Build the 4 stream arenas (`ch0..ch3`)
  let ch0 := intsToFields xIn
  let ch1 := intsToFields (w.wq ++ w.wk ++ w.wv ++ w.wo ++ w.wGate ++ w.wUp ++ w.wDown)
  let ch2 := intsToFields (qI32 ++ kI32 ++ vI32 ++ oI32 ++ gateI32 ++ upI32 ++ downI32)
  let mut ch3 : Array F := #[]
  for dig in [rootWq, rootWk, rootWv, rootWo, rootWGate, rootWUp, rootWDown,
              rootQ, rootK, rootV, rootO, rootGate, rootUp, rootDown] do
    ch3 := pushDigestF ch3 dig
  for y in rms1Ys do
    ch3 := ch3.push (y : F)
  for m in maxHints do
    ch3 := ch3.push ((signedToGoldilocksNat m : Nat) : F)
  for y in rms2Ys do
    ch3 := ch3.push (y : F)

  pure {
    cfg, xIn, yOut, rootX, rootWeights, rootOut,
    rootWq, rootWk, rootWv, rootWo, rootWGate, rootWUp, rootWDown,
    arenas := #[ch0, ch1, ch2, ch3]
  }

/-! ## Section 4: Exact Analytical AIR Cost Model (Mini & GPT-2 Layer Scale) -/

/-- Exact breakdown of operations and BLAKE2b compressions for one `TransformerBlock` at `cfg`. -/
structure BlockCostSummary where
  seqLen              : Nat
  dModel              : Nat
  dFfn                : Nat
  nHeads              : Nat
  directMatmulMacs    : Nat   -- Total $O(n^3)$ MACs across all 7 linear projections
  freivaldsElems      : Nat   -- Total $O(n^2)$ matrix elements streamed across all 7 projections
  attentionMacs       : Nat   -- Causal `Q·K` + `P·V` MACs (`2 * H * (T(T+1)/2) * hd`)
  blake2bCompressions : Nat   -- Total packed `BLAKE2b-512` compressions (weights + I/O + FS)
  deriving Repr

/-- Exact deterministic operation & BLAKE2b compression count for any `BlockConfig`. -/
def blockCostSummary (cfg : BlockConfig) : BlockCostSummary :=
  let t := cfg.seqLen
  let d := cfg.dModel
  let ff := cfg.dFfn
  let directMacs := t * (4 * d * d + 3 * d * ff)
  -- Batched QKV: 1×X(T*D) + 3×W(D*D) + 3×Out(T*D); O: 1×Attn(T*D) + 1×W(D*D) + 1×Out(T*D);
  -- Batched Gate/Up: 1×H1(T*D) + 2×W(D*ff) + 2×Out(T*ff); Down: 1×Mid(T*ff) + 1×W(ff*D) + 1×Out(T*D)
  let frvElems :=
    (t * d + 3 * d * d + 3 * t * d) +
    (t * d + d * d + t * d) +
    (t * d + 2 * d * ff + 2 * t * ff) +
    (t * ff + ff * d + t * d)
  let causalPairs := t * (t + 1) / 2
  let attnMacs := 2 * causalPairs * d
  -- Compressions: 7 TensorBlobV1 weights (64 + bytes, ceil / 128 + B2M16 tree nodes),
  -- X & Y (INT8), 7 Int32 matmul outputs (4 B/elem), 4 intermediate activations, + ~20 FS/manifest
  let blobComps (bytes : Nat) : Nat :=
    let tot := 64 + bytes
    let blks := (tot + 127) / 128
    let chunks := (tot + 16383) / 16384
    blks + (chunks - 1)
  let weightComps := 4 * blobComps (d * d) + 3 * blobComps (d * ff)
  let ioAndOutComps :=
    (2 * t * d + 127) / 128 +                  -- X and Y
    (4 * (5 * t * d + 2 * t * ff) + 127) / 128 + -- 7 Int32 matmul outputs
    (3 * t * d + t * ff + 127) / 128 +         -- intermediate activation hashes
    24                                          -- FS transcripts + 7-way manifest
  {
    seqLen := t, dModel := d, dFfn := ff, nHeads := cfg.nHeads,
    directMatmulMacs := directMacs,
    freivaldsElems := frvElems,
    attentionMacs := attnMacs,
    blake2bCompressions := weightComps + ioAndOutComps
  }

end IxCCAiurZkml.Transformer
