# Constrained BLS12-381 pairings

> **Legacy demonstration status (NOT supported in production):** BLS12-381
> pairing compression endpoints are retained only as legacy academic
> demonstrations under `ix legacy` and refused by `ix verify` unless
> `--allow-legacy` is explicitly passed
> ([docs/legacy-pairing.md](../../../../../../docs/legacy-pairing.md)).
> Classical security is capped at **~113.4 bits** (Cheon's attack on the
> published Filecoin `challenge_19` `2^28` powers-of-tau setup — **not**
> 126–128 bits), with **0 bits post-quantum** (Shor's algorithm). Production
> Ix 0.5 proofs use transparent hash-based Endpoint 1 STARKs
> (`ix compress --stark` / `--stark-zk`).

The tower is `Fq2 = Fq[u]/(u²+1)`, `Fq6 = Fq2[v]/(v³-(1+u))`, and
`Fq12 = Fq6[w]/(w²-v)`. Components use the Fq library's canonical five
radix-2^80 limbs. Arithmetic, inverse checks and range checks run as Aiur
programs. There is no native pairing hint or unchecked tower inverse.

`FqProducts` reduces `ab ± cd + p² = q*p + r` in one constrained step. The
remainder is canonical, the five quotient limbs have 80-bit bounds, and four
signed carries (one per pair of coefficients) use a `32*2^80` bias with 86-bit
ranges and fixed endpoints. Each paired equation's two sides differ by less
than `128*radix³ < Fr`, which excludes scalar-field wraparound. Adding p² makes
subtraction nonnegative; the honest quotient is below 3p. Each coefficient has
at most twenty products of 80-bit limbs plus one remainder limb, so an incoming
signed carry of absolute value at most `24*(radix-1)` gives an outgoing carry
with the same bound. Register `pairing::register_for::<Bls12381>` in addition to
`fq::register_for::<Bls12381>` for the arithmetic channels.

`BLS12381Pairing::check(a,b)` checks `e(a,Q0) * e(b,Q1) = 1` for fixed,
authenticated G2 operands. Its G1 operands must already be checked points of
the prime-order subgroup, including the unique `(0,0,1)` infinity
representation; `check_chunks` decodes them from six little-endian 16-byte
chunks of two compressed points with that check. The prepared G2 lines are
immutable compiler tables, not witness input: 68 rows (63 doublings and 5
additions for `|x| = 0xd201000000010000`), each holding the square flag, two
activation flags and both line triples.

The implementation follows the pinned `ark-bls12-381 0.5.0` tower constants
and the `ark-ec 0.5.0` BLS12 implementation. Lines are evaluated for the M-type
twist with sparse `mul_014` multiplication. The loop parameter is negative, so
the Miller result is conjugated. Final exponentiation uses the easy
Frobenius/inverse part and the arkworks hard chain: five exponentiations by the
64-bit parameter, cyclotomic squaring and Frobenius maps 1 and 2. The chain
raises to three times the normalized exponent `(p⁴-p²+1)/r`, and 3 is
invertible modulo `r`, so the result is one exactly when the pairing product
is. Cyclotomic operations require cyclotomic-subgroup operands;
`final_exponentiation` establishes this by first running its easy part.

`Pairing.Preparation` independently reconstructs the line table in Lean from
canonical anchor coordinates, checks their compressed encoding and subgroup
membership, and rejects any differing coefficient. The terminal exporter runs
this check before compiling its fixed table.
