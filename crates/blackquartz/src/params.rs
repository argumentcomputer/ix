//! Shared FIPS 205 `256s` parameter set, 32-byte `ADRS` helpers, and domain types.

/// Hash output / security parameter length `n` in bytes.
pub const N: usize = 32;
/// Total hypertree height `h`.
pub const H: usize = 64;
/// Number of hypertree layers `d`.
pub const D: usize = 8;
/// Height of each XMSS subtree `h' = h / d`.
pub const HP: usize = H / D; // 8
/// Height of each FORS tree `a`.
pub const A: usize = 14;
/// Number of FORS trees `k`.
pub const K: usize = 22;
/// Winternitz bit-width `lg_w`.
pub const LG_W: usize = 4;
/// Winternitz parameter `w = 2^lg_w`.
pub const W: usize = 1 << LG_W; // 16
/// WOTS+ message chain count `len_1 = ceil(8n / lg_w)`.
pub const LEN1: usize = 2 * N; // 64
/// WOTS+ checksum chain count `len_2`.
pub const LEN2: usize = 3;
/// Total WOTS+ chain count `len = len_1 + len_2`.
pub const LEN: usize = LEN1 + LEN2; // 67

/// FORS message digest bytes `ceil(k * a / 8)`.
pub const MD_LEN: usize = (K * A).div_ceil(8); // 39
/// Hypertree index bytes `ceil((h - h/d) / 8)`.
pub const IDX_TREE_LEN: usize = (H - HP).div_ceil(8); // 7
/// Leaf index bytes `ceil((h/d) / 8)`.
pub const IDX_LEAF_LEN: usize = HP.div_ceil(8); // 1
/// Output length `m` of `H_msg` in bytes.
pub const M: usize = MD_LEN + IDX_TREE_LEN + IDX_LEAF_LEN; // 47

/// Encoded public key byte length (`PK.seed || PK.root`).
pub const PK_BYTES: usize = 2 * N; // 64
/// Encoded secret key byte length (`SK.seed || SK.prf || PK.seed || PK.root`).
pub const SK_BYTES: usize = 4 * N; // 128
/// Encoded FORS signature byte length `k * (1 + a) * n`.
pub const SIG_FORS_BYTES: usize = K * (1 + A) * N; // 10_560
/// Encoded single XMSS signature byte length `(len + h') * n`.
pub const SIG_XMSS_BYTES: usize = (LEN + HP) * N; // 2_400
/// Encoded hypertree signature byte length `(h + d * len) * n`.
pub const SIG_HT_BYTES: usize = D * SIG_XMSS_BYTES; // 19_200
/// Encoded SLH-DSA-256s signature byte length (`R || SIG_FORS || SIG_HT`).
pub const SIG_BYTES: usize = N + SIG_FORS_BYTES + SIG_HT_BYTES; // 29_792
/// Maximum pure-mode context byte length per FIPS 205 Algorithms 22 & 24.
pub const MAX_CONTEXT_BYTES: usize = 255;

/// `Ix 0.6.0` signature tag for `SLH-DSA-BLAKE2b-256s` (`F9 20`).
pub const TAG_BLAKE2B_256S: [u8; 2] = [0xF9, 0x20];
/// `Ix 0.6.0` signature tag for `SLH-DSA-SHAKE-256s` (`F9 21`).
pub const TAG_SHAKE_256S: [u8; 2] = [0xF9, 0x21];
/// Canonical `Ix 0.6.0` ("Bourbaki") outer wire version `[major = 0x00, minor = 0x06]`.
pub const IX_VERSION_V0_6: [u8; 2] = [0x00, 0x06];

/// Exact 16-byte RFC 7693 `personal` domain tags matching `Ix.Crypto.Blake2b512.DomainTag`.
pub const PERSONAL_SLH_F: &[u8; 16] = b"ix/slh/f/v1\0\0\0\0\0";
pub const PERSONAL_SLH_H: &[u8; 16] = b"ix/slh/h/v1\0\0\0\0\0";
pub const PERSONAL_SLH_TL: &[u8; 16] = b"ix/slh/tl/v1\0\0\0\0";
pub const PERSONAL_SLH_HMSG: &[u8; 16] = b"ix/slh/hmsg/v1\0\0";
pub const PERSONAL_SLH_PRF: &[u8; 16] = b"ix/slh/prf/v1\0\0\0";
pub const PERSONAL_SLH_PRF_MSG: &[u8; 16] = b"ix/slh/prfmsg/v1";

/// FIPS 205 `ADRS` address type constants.
pub(crate) const ADRS_WOTS_HASH: u32 = 0;
pub(crate) const ADRS_WOTS_PK: u32 = 1;
pub(crate) const ADRS_TREE: u32 = 2;
pub(crate) const ADRS_FORS_TREE: u32 = 3;
pub(crate) const ADRS_FORS_ROOTS: u32 = 4;
pub(crate) const ADRS_WOTS_PRF: u32 = 5;
pub(crate) const ADRS_FORS_PRF: u32 = 6;

/// `BlackQuartz` Cat-5 signature algorithm identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Algorithm {
    /// `SLH-DSA-BLAKE2b-256s` (`F9 20`).
    Blake2b256s,
    /// FIPS 205 `SLH-DSA-SHAKE-256s` (`F9 21`).
    Shake256s,
}

impl Algorithm {
    /// Returns the 2-byte `Ix.TagRegistry` tag bytes.
    #[must_use]
    pub const fn tag_bytes(self) -> [u8; 2] {
        match self {
            Self::Blake2b256s => TAG_BLAKE2B_256S,
            Self::Shake256s => TAG_SHAKE_256S,
        }
    }

    /// Returns the 4-byte `Ix 0.6.0` envelope header `[tag0, tag1, 0x00, 0x06]`.
    #[must_use]
    pub const fn header_bytes(self) -> [u8; 4] {
        let tag = self.tag_bytes();
        [tag[0], tag[1], IX_VERSION_V0_6[0], IX_VERSION_V0_6[1]]
    }
}

/// Errors returned by signing operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SignError {
    /// Pure-mode context exceeded `MAX_CONTEXT_BYTES` (255).
    ContextTooLong(usize),
    /// OS CSPRNG failed when generating hedged `opt_rand`.
    RngFailure,
    /// Mandatory verify-after-sign self-check rejected the freshly produced signature.
    FaultDetected,
}

/// Encoded `SLH-DSA-256s` public key (`PK.seed[32] || PK.root[32]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PublicKey(pub [u8; PK_BYTES]);

impl PublicKey {
    /// Returns `PK.seed`.
    #[must_use]
    pub fn seed(&self) -> &[u8; N] {
        self.0[0..N].try_into().expect("PK_BYTES >= N")
    }

    /// Returns `PK.root`.
    #[must_use]
    pub fn root(&self) -> &[u8; N] {
        self.0[N..PK_BYTES].try_into().expect("PK_BYTES == 2 * N")
    }

    /// Returns the raw 64-byte encoding.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; PK_BYTES] {
        &self.0
    }
}

/// Encoded `SLH-DSA-256s` secret key (`SK.seed || SK.prf || PK.seed || PK.root`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SecretKey(pub [u8; SK_BYTES]);

impl SecretKey {
    /// Returns `SK.seed`.
    #[must_use]
    pub fn sk_seed(&self) -> &[u8; N] {
        self.0[0..N].try_into().expect("SK_BYTES == 4 * N")
    }

    /// Returns `SK.prf`.
    #[must_use]
    pub fn sk_prf(&self) -> &[u8; N] {
        self.0[N..2 * N].try_into().expect("SK_BYTES == 4 * N")
    }

    /// Returns `PK.seed`.
    #[must_use]
    pub fn pk_seed(&self) -> &[u8; N] {
        self.0[2 * N..3 * N].try_into().expect("SK_BYTES == 4 * N")
    }

    /// Returns `PK.root`.
    #[must_use]
    pub fn pk_root(&self) -> &[u8; N] {
        self.0[3 * N..SK_BYTES].try_into().expect("SK_BYTES == 4 * N")
    }

    /// Extracts the embedded 64-byte public key.
    #[must_use]
    pub fn public_key(&self) -> PublicKey {
        let mut pk = [0u8; PK_BYTES];
        pk.copy_from_slice(&self.0[2 * N..SK_BYTES]);
        PublicKey(pk)
    }

    /// Returns the raw 128-byte encoding.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; SK_BYTES] {
        &self.0
    }
}

/// Heap-boxed 29,792-byte `SLH-DSA-256s` signature (avoids large stack frames).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature(pub Box<[u8; SIG_BYTES]>);

impl Signature {
    /// Constructs a signature from a boxed byte array.
    #[must_use]
    pub fn from_boxed(bytes: Box<[u8; SIG_BYTES]>) -> Self {
        Self(bytes)
    }

    /// Copies a slice into a `Signature`, returning `None` if length differs from `SIG_BYTES`.
    #[must_use]
    pub fn from_slice(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != SIG_BYTES {
            return None;
        }
        let mut buf = vec![0u8; SIG_BYTES];
        buf.copy_from_slice(bytes);
        let boxed: Box<[u8; SIG_BYTES]> = buf.into_boxed_slice().try_into().ok()?;
        Some(Self(boxed))
    }

    /// Returns the signature bytes as a slice.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; SIG_BYTES] {
        &self.0
    }

    /// Returns a cloned mutable copy as `Vec<u8>` (useful for fault/tamper tests).
    #[must_use]
    pub fn to_vec(&self) -> Vec<u8> {
        self.0.as_slice().to_vec()
    }
}

/// Standard 32-byte FIPS 205 `ADRS` (big-endian fields).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Adrs {
    pub(crate) bytes: [u8; 32],
}

impl Adrs {
    pub(crate) const fn new() -> Self {
        Self { bytes: [0u8; 32] }
    }

    pub(crate) fn set_layer_address(&mut self, layer: u32) {
        self.bytes[0..4].copy_from_slice(&layer.to_be_bytes());
    }

    pub(crate) fn set_tree_address(&mut self, tree: u64) {
        self.bytes[4..8].fill(0);
        self.bytes[8..16].copy_from_slice(&tree.to_be_bytes());
    }

    pub(crate) fn set_type_and_clear(&mut self, adrs_type: u32) {
        self.bytes[16..20].copy_from_slice(&adrs_type.to_be_bytes());
        self.bytes[20..32].fill(0);
    }

    pub(crate) fn set_key_pair_address(&mut self, kp: u32) {
        self.bytes[20..24].copy_from_slice(&kp.to_be_bytes());
    }

    pub(crate) fn get_key_pair_address(&self) -> u32 {
        u32::from_be_bytes(self.bytes[20..24].try_into().expect("slice len 4"))
    }

    pub(crate) fn set_chain_address(&mut self, chain: u32) {
        self.bytes[24..28].copy_from_slice(&chain.to_be_bytes());
    }

    pub(crate) fn set_tree_height(&mut self, height: u32) {
        self.bytes[24..28].copy_from_slice(&height.to_be_bytes());
    }

    pub(crate) fn set_hash_address(&mut self, hash: u32) {
        self.bytes[28..32].copy_from_slice(&hash.to_be_bytes());
    }

    pub(crate) fn set_tree_index(&mut self, idx: u32) {
        self.bytes[28..32].copy_from_slice(&idx.to_be_bytes());
    }

    pub(crate) fn get_tree_index(&self) -> u32 {
        u32::from_be_bytes(self.bytes[28..32].try_into().expect("slice len 4"))
    }
}

/// FIPS 205 Algorithm 2: big-endian byte slice to `u64` (requires `x.len() <= 8`).
pub(crate) fn to_int_be(x: &[u8]) -> u64 {
    let mut total = 0u64;
    for &b in x {
        total = (total << 8) | u64::from(b);
    }
    total
}

/// FIPS 205 Algorithm 4: `base_2^b(x, b, out)` for `b` in `{4, 14}`.
pub(crate) fn base_2b(x: &[u8], b: u32, out: &mut [u32]) {
    let mask = (1u64 << b) - 1;
    let mut in_idx = 0usize;
    let mut bits = 0u32;
    let mut total = 0u64;
    for slot in out.iter_mut() {
        while bits < b {
            total = (total << 8) | u64::from(x[in_idx]);
            in_idx += 1;
            bits += 8;
        }
        bits -= b;
        *slot = u32::try_from((total >> bits) & mask).expect("b <= 14 fits in u32");
        total &= (1u64 << bits) - 1;
    }
}

/// Constructs the FIPS 205 pure-mode message representative `0x00 || len(ctx) || ctx || msg`.
pub(crate) fn encode_pure_message(ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, SignError> {
    if ctx.len() > MAX_CONTEXT_BYTES {
        return Err(SignError::ContextTooLong(ctx.len()));
    }
    let mut out = Vec::with_capacity(2 + ctx.len() + msg.len());
    out.push(0x00);
    // `ctx.len() <= 255` checked above.
    #[allow(clippy::cast_possible_truncation)]
    out.push(ctx.len() as u8);
    out.extend_from_slice(ctx);
    out.extend_from_slice(msg);
    Ok(out)
}

/// Fills 32 bytes from the OS CSPRNG for hedged signing.
pub(crate) fn random_opt_rand() -> Result<[u8; N], SignError> {
    let mut out = [0u8; N];
    getrandom::fill(&mut out).map_err(|_err| SignError::RngFailure)?;
    Ok(out)
}

/// Generic FIPS 205 tweakable hash interface implemented by both `BLAKE2b-256s` and `SHAKE-256s`.
pub(crate) trait SlhHash {
    fn f(pk_seed: &[u8; N], adrs: &Adrs, m1: &[u8; N]) -> [u8; N];
    fn h(pk_seed: &[u8; N], adrs: &Adrs, m2_left: &[u8; N], m2_right: &[u8; N]) -> [u8; N];
    fn t_l(pk_seed: &[u8; N], adrs: &Adrs, ml: &[u8]) -> [u8; N];
    fn prf(pk_seed: &[u8; N], sk_seed: &[u8; N], adrs: &Adrs) -> [u8; N];
    fn prf_msg(sk_prf: &[u8; N], opt_rand: &[u8; N], msg: &[u8]) -> [u8; N];
    fn h_msg(r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], msg: &[u8]) -> [u8; M];
}

/// FIPS 205 Algorithm 5: `chain`.
fn chain<HImpl: SlhHash>(
    x: &[u8; N],
    i: u32,
    s: u32,
    pk_seed: &[u8; N],
    adrs: &mut Adrs,
) -> [u8; N] {
    let mut tmp = *x;
    for j in i..(i + s) {
        adrs.set_hash_address(j);
        tmp = HImpl::f(pk_seed, adrs, &tmp);
    }
    tmp
}

/// Computes `base_2^4(M) || base_2^4(csum)` of length `LEN = 67`.
fn wots_message_digits(msg: &[u8; N]) -> [u32; LEN] {
    let lg_w = u32::try_from(LG_W).expect("LG_W fits in u32");
    let w_minus_1 = u32::try_from(W - 1).expect("W fits in u32");
    let mut digits = [0u32; LEN];
    base_2b(msg, lg_w, &mut digits[0..LEN1]);
    let mut csum = 0u32;
    for &d in &digits[0..LEN1] {
        csum += w_minus_1 - d;
    }
    // `LEN2 * LG_W = 12`, so `(8 - (12 % 8)) % 8 = 4`.
    let csum_shifted = csum << ((8 - ((LEN2 * LG_W) % 8)) % 8);
    let csum_bytes = u16::try_from(csum_shifted)
        .expect("csum <= 0x3C00 fits in u16")
        .to_be_bytes();
    base_2b(&csum_bytes, lg_w, &mut digits[LEN1..LEN]);
    digits
}

/// FIPS 205 Algorithm 6: `wots_pkGen`.
fn wots_pk_gen<HImpl: SlhHash>(
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    adrs: &Adrs,
) -> [u8; N] {
    let mut sk_adrs = *adrs;
    sk_adrs.set_type_and_clear(ADRS_WOTS_PRF);
    sk_adrs.set_key_pair_address(adrs.get_key_pair_address());

    let mut hash_adrs = *adrs;
    let mut tmp = Vec::with_capacity(LEN * N);
    for i in 0..LEN {
        let idx = u32::try_from(i).expect("LEN fits in u32");
        sk_adrs.set_chain_address(idx);
        let sk = HImpl::prf(pk_seed, sk_seed, &sk_adrs);
        hash_adrs.set_chain_address(idx);
        let pk_i = chain::<HImpl>(
            &sk,
            0,
            u32::try_from(W - 1).expect("W fits in u32"),
            pk_seed,
            &mut hash_adrs,
        );
        tmp.extend_from_slice(&pk_i);
    }

    let mut pk_adrs = *adrs;
    pk_adrs.set_type_and_clear(ADRS_WOTS_PK);
    pk_adrs.set_key_pair_address(adrs.get_key_pair_address());
    HImpl::t_l(pk_seed, &pk_adrs, &tmp)
}

/// FIPS 205 Algorithm 7: `wots_sign`.
fn wots_sign<HImpl: SlhHash>(
    msg: &[u8; N],
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    adrs: &Adrs,
    out: &mut [u8],
) {
    let digits = wots_message_digits(msg);
    let mut sk_adrs = *adrs;
    sk_adrs.set_type_and_clear(ADRS_WOTS_PRF);
    sk_adrs.set_key_pair_address(adrs.get_key_pair_address());

    let mut hash_adrs = *adrs;
    for (i, &d) in digits.iter().enumerate() {
        let idx = u32::try_from(i).expect("LEN fits in u32");
        sk_adrs.set_chain_address(idx);
        let sk = HImpl::prf(pk_seed, sk_seed, &sk_adrs);
        hash_adrs.set_chain_address(idx);
        let sig_i = chain::<HImpl>(&sk, 0, d, pk_seed, &mut hash_adrs);
        out[i * N..(i + 1) * N].copy_from_slice(&sig_i);
    }
}

/// FIPS 205 Algorithm 8: `wots_pkFromSig`.
fn wots_pk_from_sig<HImpl: SlhHash>(
    sig: &[u8],
    msg: &[u8; N],
    pk_seed: &[u8; N],
    adrs: &Adrs,
) -> [u8; N] {
    let digits = wots_message_digits(msg);
    let mut hash_adrs = *adrs;
    let mut tmp = Vec::with_capacity(LEN * N);
    for (i, &d) in digits.iter().enumerate() {
        let idx = u32::try_from(i).expect("LEN fits in u32");
        hash_adrs.set_chain_address(idx);
        let sig_i: &[u8; N] = sig[i * N..(i + 1) * N].try_into().expect("WOTS sig slice");
        let pk_i = chain::<HImpl>(
            sig_i,
            d,
            u32::try_from(W - 1).expect("W fits in u32") - d,
            pk_seed,
            &mut hash_adrs,
        );
        tmp.extend_from_slice(&pk_i);
    }

    let mut pk_adrs = *adrs;
    pk_adrs.set_type_and_clear(ADRS_WOTS_PK);
    pk_adrs.set_key_pair_address(adrs.get_key_pair_address());
    HImpl::t_l(pk_seed, &pk_adrs, &tmp)
}

/// FIPS 205 Algorithm 9: `xmss_node`.
pub(crate) fn xmss_node<HImpl: SlhHash>(
    sk_seed: &[u8; N],
    i: u32,
    z: u32,
    pk_seed: &[u8; N],
    adrs: &mut Adrs,
) -> [u8; N] {
    if z == 0 {
        adrs.set_type_and_clear(ADRS_WOTS_HASH);
        adrs.set_key_pair_address(i);
        wots_pk_gen::<HImpl>(sk_seed, pk_seed, adrs)
    } else {
        let lnode = xmss_node::<HImpl>(sk_seed, 2 * i, z - 1, pk_seed, adrs);
        let rnode = xmss_node::<HImpl>(sk_seed, 2 * i + 1, z - 1, pk_seed, adrs);
        adrs.set_type_and_clear(ADRS_TREE);
        adrs.set_tree_height(z);
        adrs.set_tree_index(i);
        HImpl::h(pk_seed, adrs, &lnode, &rnode)
    }
}

/// FIPS 205 Algorithm 10: `xmss_sign`.
fn xmss_sign<HImpl: SlhHash>(
    msg: &[u8; N],
    sk_seed: &[u8; N],
    idx: u32,
    pk_seed: &[u8; N],
    adrs: &mut Adrs,
    out: &mut [u8],
) {
    let auth_offset = LEN * N;
    for j in 0..HP {
        let j_u32 = u32::try_from(j).expect("HP fits in u32");
        let k = (idx >> j_u32) ^ 1;
        let node = xmss_node::<HImpl>(sk_seed, k, j_u32, pk_seed, adrs);
        out[auth_offset + j * N..auth_offset + (j + 1) * N].copy_from_slice(&node);
    }
    adrs.set_type_and_clear(ADRS_WOTS_HASH);
    adrs.set_key_pair_address(idx);
    wots_sign::<HImpl>(msg, sk_seed, pk_seed, adrs, &mut out[0..auth_offset]);
}

/// FIPS 205 Algorithm 11: `xmss_pkFromSig`.
fn xmss_pk_from_sig<HImpl: SlhHash>(
    idx: u32,
    sig_xmss: &[u8],
    msg: &[u8; N],
    pk_seed: &[u8; N],
    adrs: &mut Adrs,
) -> [u8; N] {
    let auth_offset = LEN * N;
    adrs.set_type_and_clear(ADRS_WOTS_HASH);
    adrs.set_key_pair_address(idx);
    let mut node = wots_pk_from_sig::<HImpl>(&sig_xmss[0..auth_offset], msg, pk_seed, adrs);

    adrs.set_type_and_clear(ADRS_TREE);
    adrs.set_tree_index(idx);
    for k in 0..HP {
        let k_u32 = u32::try_from(k).expect("HP fits in u32");
        adrs.set_tree_height(k_u32 + 1);
        let auth_k: &[u8; N] = sig_xmss[auth_offset + k * N..auth_offset + (k + 1) * N]
            .try_into()
            .expect("XMSS auth slice");
        let tree_idx = adrs.get_tree_index();
        if (idx >> k_u32) & 1 == 0 {
            adrs.set_tree_index(tree_idx / 2);
            node = HImpl::h(pk_seed, adrs, &node, auth_k);
        } else {
            adrs.set_tree_index((tree_idx - 1) / 2);
            node = HImpl::h(pk_seed, adrs, auth_k, &node);
        }
    }
    node
}

/// FIPS 205 Algorithm 12: `ht_sign`.
fn ht_sign<HImpl: SlhHash>(
    msg: &[u8; N],
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    mut idx_tree: u64,
    mut idx_leaf: u32,
    out: &mut [u8],
) {
    let mut adrs = Adrs::new();
    adrs.set_tree_address(idx_tree);
    xmss_sign::<HImpl>(
        msg,
        sk_seed,
        idx_leaf,
        pk_seed,
        &mut adrs,
        &mut out[0..SIG_XMSS_BYTES],
    );
    let mut root = xmss_pk_from_sig::<HImpl>(
        idx_leaf,
        &out[0..SIG_XMSS_BYTES],
        msg,
        pk_seed,
        &mut adrs,
    );
    let leaf_mask = (1u64 << HP) - 1;
    for j in 1..D {
        #[allow(clippy::cast_possible_truncation)]
        {
            idx_leaf = (idx_tree & leaf_mask) as u32;
        }
        idx_tree >>= HP;
        let j_u32 = u32::try_from(j).expect("D fits in u32");
        adrs.set_layer_address(j_u32);
        adrs.set_tree_address(idx_tree);
        let start = j * SIG_XMSS_BYTES;
        let end = start + SIG_XMSS_BYTES;
        xmss_sign::<HImpl>(
            &root,
            sk_seed,
            idx_leaf,
            pk_seed,
            &mut adrs,
            &mut out[start..end],
        );
        if j < D - 1 {
            root = xmss_pk_from_sig::<HImpl>(
                idx_leaf,
                &out[start..end],
                &root,
                pk_seed,
                &mut adrs,
            );
        }
    }
}

/// FIPS 205 Algorithm 13: `ht_verify`.
fn ht_verify<HImpl: SlhHash>(
    msg: &[u8; N],
    sig_ht: &[u8],
    pk_seed: &[u8; N],
    mut idx_tree: u64,
    mut idx_leaf: u32,
    pk_root: &[u8; N],
) -> bool {
    let mut adrs = Adrs::new();
    adrs.set_tree_address(idx_tree);
    let mut node = xmss_pk_from_sig::<HImpl>(
        idx_leaf,
        &sig_ht[0..SIG_XMSS_BYTES],
        msg,
        pk_seed,
        &mut adrs,
    );
    let leaf_mask = (1u64 << HP) - 1;
    for j in 1..D {
        #[allow(clippy::cast_possible_truncation)]
        {
            idx_leaf = (idx_tree & leaf_mask) as u32;
        }
        idx_tree >>= HP;
        let j_u32 = u32::try_from(j).expect("D fits in u32");
        adrs.set_layer_address(j_u32);
        adrs.set_tree_address(idx_tree);
        let start = j * SIG_XMSS_BYTES;
        node = xmss_pk_from_sig::<HImpl>(
            idx_leaf,
            &sig_ht[start..start + SIG_XMSS_BYTES],
            &node,
            pk_seed,
            &mut adrs,
        );
    }
    node == *pk_root
}

/// FIPS 205 Algorithm 14: `fors_skGen`.
fn fors_sk_gen<HImpl: SlhHash>(
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    adrs: &Adrs,
    idx: u32,
) -> [u8; N] {
    let mut sk_adrs = *adrs;
    sk_adrs.set_type_and_clear(ADRS_FORS_PRF);
    sk_adrs.set_key_pair_address(adrs.get_key_pair_address());
    sk_adrs.set_tree_index(idx);
    HImpl::prf(pk_seed, sk_seed, &sk_adrs)
}

/// FIPS 205 Algorithm 15: `fors_node`.
fn fors_node<HImpl: SlhHash>(
    sk_seed: &[u8; N],
    i: u32,
    z: u32,
    pk_seed: &[u8; N],
    adrs: &mut Adrs,
) -> [u8; N] {
    if z == 0 {
        let sk = fors_sk_gen::<HImpl>(sk_seed, pk_seed, adrs, i);
        adrs.set_tree_height(0);
        adrs.set_tree_index(i);
        HImpl::f(pk_seed, adrs, &sk)
    } else {
        let lnode = fors_node::<HImpl>(sk_seed, 2 * i, z - 1, pk_seed, adrs);
        let rnode = fors_node::<HImpl>(sk_seed, 2 * i + 1, z - 1, pk_seed, adrs);
        adrs.set_tree_height(z);
        adrs.set_tree_index(i);
        HImpl::h(pk_seed, adrs, &lnode, &rnode)
    }
}

/// FIPS 205 Algorithm 16: `fors_sign`.
fn fors_sign<HImpl: SlhHash>(
    md: &[u8],
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    adrs: &mut Adrs,
    out: &mut [u8],
) {
    let mut indices = [0u32; K];
    base_2b(md, u32::try_from(A).expect("A fits in u32"), &mut indices);
    let tree_stride = (1 + A) * N;
    for (i, &idx) in indices.iter().enumerate() {
        let i_u32 = u32::try_from(i).expect("K fits in u32");
        let base = i_u32 * (1u32 << A);
        let sk = fors_sk_gen::<HImpl>(sk_seed, pk_seed, adrs, base + idx);
        let pos = i * tree_stride;
        out[pos..pos + N].copy_from_slice(&sk);
        for j in 0..A {
            let j_u32 = u32::try_from(j).expect("A fits in u32");
            let s = (idx >> j_u32) ^ 1;
            let auth_node = fors_node::<HImpl>(
                sk_seed,
                i_u32 * (1u32 << (A - j)) + s,
                j_u32,
                pk_seed,
                adrs,
            );
            let a_pos = pos + (1 + j) * N;
            out[a_pos..a_pos + N].copy_from_slice(&auth_node);
        }
    }
}

/// FIPS 205 Algorithm 17: `fors_pkFromSig`.
fn fors_pk_from_sig<HImpl: SlhHash>(
    sig_fors: &[u8],
    md: &[u8],
    pk_seed: &[u8; N],
    adrs: &mut Adrs,
) -> [u8; N] {
    let mut indices = [0u32; K];
    base_2b(md, u32::try_from(A).expect("A fits in u32"), &mut indices);
    let tree_stride = (1 + A) * N;
    let mut roots = Vec::with_capacity(K * N);
    for (i, &idx) in indices.iter().enumerate() {
        let i_u32 = u32::try_from(i).expect("K fits in u32");
        let pos = i * tree_stride;
        let sk: &[u8; N] = sig_fors[pos..pos + N].try_into().expect("FORS sk slice");
        adrs.set_tree_height(0);
        adrs.set_tree_index(i_u32 * (1u32 << A) + idx);
        let mut node = HImpl::f(pk_seed, adrs, sk);
        for j in 0..A {
            let j_u32 = u32::try_from(j).expect("A fits in u32");
            let a_pos = pos + (1 + j) * N;
            let auth_j: &[u8; N] = sig_fors[a_pos..a_pos + N]
                .try_into()
                .expect("FORS auth slice");
            adrs.set_tree_height(j_u32 + 1);
            let tree_idx = adrs.get_tree_index();
            if (idx >> j_u32) & 1 == 0 {
                adrs.set_tree_index(tree_idx / 2);
                node = HImpl::h(pk_seed, adrs, &node, auth_j);
            } else {
                adrs.set_tree_index((tree_idx - 1) / 2);
                node = HImpl::h(pk_seed, adrs, auth_j, &node);
            }
        }
        roots.extend_from_slice(&node);
    }

    let mut pk_adrs = *adrs;
    pk_adrs.set_type_and_clear(ADRS_FORS_ROOTS);
    pk_adrs.set_key_pair_address(adrs.get_key_pair_address());
    HImpl::t_l(pk_seed, &pk_adrs, &roots)
}

/// FIPS 205 Algorithm 18: `slh_keygen_internal`.
pub(crate) fn keygen_internal<HImpl: SlhHash>(
    sk_seed: &[u8; N],
    sk_prf: &[u8; N],
    pk_seed: &[u8; N],
) -> (SecretKey, PublicKey) {
    let mut adrs = Adrs::new();
    adrs.set_layer_address(u32::try_from(D - 1).expect("D fits in u32"));
    let pk_root = xmss_node::<HImpl>(
        sk_seed,
        0,
        u32::try_from(HP).expect("HP fits in u32"),
        pk_seed,
        &mut adrs,
    );

    let mut pk = [0u8; PK_BYTES];
    pk[0..N].copy_from_slice(pk_seed);
    pk[N..PK_BYTES].copy_from_slice(&pk_root);

    let mut sk = [0u8; SK_BYTES];
    sk[0..N].copy_from_slice(sk_seed);
    sk[N..2 * N].copy_from_slice(sk_prf);
    sk[2 * N..3 * N].copy_from_slice(pk_seed);
    sk[3 * N..SK_BYTES].copy_from_slice(&pk_root);

    (SecretKey(sk), PublicKey(pk))
}

/// FIPS 205 Algorithm 19: `slh_sign_internal`.
pub(crate) fn sign_internal<HImpl: SlhHash>(
    msg: &[u8],
    sk: &SecretKey,
    opt_rand: &[u8; N],
) -> Signature {
    let sk_seed = sk.sk_seed();
    let sk_prf = sk.sk_prf();
    let pk_seed = sk.pk_seed();
    let pk_root = sk.pk_root();

    let r = HImpl::prf_msg(sk_prf, opt_rand, msg);
    let digest = HImpl::h_msg(&r, pk_seed, pk_root, msg);
    let md = &digest[0..MD_LEN];
    let idx_tree = to_int_be(&digest[MD_LEN..MD_LEN + IDX_TREE_LEN]) & ((1u64 << (H - HP)) - 1);
    #[allow(clippy::cast_possible_truncation)]
    let idx_leaf =
        (to_int_be(&digest[MD_LEN + IDX_TREE_LEN..M]) & ((1u64 << HP) - 1)) as u32;

    let mut sig_buf = vec![0u8; SIG_BYTES];
    sig_buf[0..N].copy_from_slice(&r);

    let mut adrs = Adrs::new();
    adrs.set_tree_address(idx_tree);
    adrs.set_type_and_clear(ADRS_FORS_TREE);
    adrs.set_key_pair_address(idx_leaf);

    let fors_end = N + SIG_FORS_BYTES;
    fors_sign::<HImpl>(md, sk_seed, pk_seed, &mut adrs, &mut sig_buf[N..fors_end]);
    let pk_fors = fors_pk_from_sig::<HImpl>(&sig_buf[N..fors_end], md, pk_seed, &mut adrs);
    ht_sign::<HImpl>(
        &pk_fors,
        sk_seed,
        pk_seed,
        idx_tree,
        idx_leaf,
        &mut sig_buf[fors_end..SIG_BYTES],
    );

    let boxed: Box<[u8; SIG_BYTES]> = sig_buf
        .into_boxed_slice()
        .try_into()
        .expect("exact SIG_BYTES length");
    Signature(boxed)
}

/// FIPS 205 Algorithm 20: `slh_verify_internal`.
pub(crate) fn verify_internal<HImpl: SlhHash>(
    msg: &[u8],
    sig: &[u8],
    pk: &PublicKey,
) -> bool {
    if sig.len() != SIG_BYTES {
        return false;
    }
    let pk_seed = pk.seed();
    let pk_root = pk.root();
    let r: &[u8; N] = sig[0..N].try_into().expect("R slice");
    let fors_end = N + SIG_FORS_BYTES;
    let sig_fors = &sig[N..fors_end];
    let sig_ht = &sig[fors_end..SIG_BYTES];

    let digest = HImpl::h_msg(r, pk_seed, pk_root, msg);
    let md = &digest[0..MD_LEN];
    let idx_tree = to_int_be(&digest[MD_LEN..MD_LEN + IDX_TREE_LEN]) & ((1u64 << (H - HP)) - 1);
    #[allow(clippy::cast_possible_truncation)]
    let idx_leaf =
        (to_int_be(&digest[MD_LEN + IDX_TREE_LEN..M]) & ((1u64 << HP) - 1)) as u32;

    let mut adrs = Adrs::new();
    adrs.set_tree_address(idx_tree);
    adrs.set_type_and_clear(ADRS_FORS_TREE);
    adrs.set_key_pair_address(idx_leaf);

    let pk_fors = fors_pk_from_sig::<HImpl>(sig_fors, md, pk_seed, &mut adrs);
    ht_verify::<HImpl>(&pk_fors, sig_ht, pk_seed, idx_tree, idx_leaf, pk_root)
}

/// Signs in pure mode with explicit `opt_rand` and mandatory verify-after-sign self-check.
pub(crate) fn sign_pure_with_rand<HImpl: SlhHash>(
    sk: &SecretKey,
    ctx: &[u8],
    msg: &[u8],
    opt_rand: &[u8; N],
    fault_flip_byte: Option<usize>,
) -> Result<Signature, SignError> {
    let m_prime = encode_pure_message(ctx, msg)?;
    let mut sig = sign_internal::<HImpl>(&m_prime, sk, opt_rand);
    if let Some(pos) = fault_flip_byte
        && pos < SIG_BYTES
    {
        sig.0[pos] ^= 0x01;
    }
    let pk = sk.public_key();
    if !verify_internal::<HImpl>(&m_prime, sig.as_bytes(), &pk) {
        return Err(SignError::FaultDetected);
    }
    Ok(sig)
}

/// Verifies a signature in pure mode (`ctx.len() <= 255`).
pub(crate) fn verify_pure<HImpl: SlhHash>(
    pk: &PublicKey,
    ctx: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> bool {
    let Ok(m_prime) = encode_pure_message(ctx, msg) else {
        return false;
    };
    verify_internal::<HImpl>(&m_prime, sig, pk)
}
