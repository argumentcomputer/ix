// K4 / Self-Hosted `stark-key-validate`: pure portable Rust twin of
// StarkKeyValidate.lean / stark_key_validate.c (modeled directly on
// Ix/Cert/MultiStark/StarkKey.lean).
//
// Implements pure-Rust Protocol `v6` Multi-STARK verifying-key decoding,
// structural DAG + degree + lookup-prefix + Stage2 reachability + security-floor
// + blowup-budget + preprocessed-trailer validation, two-pass BLAKE3
// `derive_key("multi-stark/v6/vk")` verification, and raw BLAKE3 content digest
// over the exact deterministic synthetic VK stream.

use std::env;
use std::process;

// 1. BLAKE3 (hash_bytes + derive_key_bytes)

const B3_IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

const B3_SCHED: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];

const FLAG_CHUNK_START: u32 = 1;
const FLAG_CHUNK_END: u32 = 2;
const FLAG_PARENT: u32 = 4;
const FLAG_ROOT: u32 = 8;
const FLAG_DERIVE_KEY_CONTEXT: u32 = 32;
const FLAG_DERIVE_KEY_MATERIAL: u32 = 64;

const VK_CTX_BYTES: &[u8] = b"multi-stark/v6/vk";

#[inline]
fn b3_g(st: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    let mut va = st[a];
    let mut vb = st[b];
    let mut vc = st[c];
    let mut vd = st[d];
    va = va.wrapping_add(vb).wrapping_add(mx);
    vd = (vd ^ va).rotate_right(16);
    vc = vc.wrapping_add(vd);
    vb = (vb ^ vc).rotate_right(12);
    va = va.wrapping_add(vb).wrapping_add(my);
    vd = (vd ^ va).rotate_right(8);
    vc = vc.wrapping_add(vd);
    vb = (vb ^ vc).rotate_right(7);
    st[a] = va;
    st[b] = vb;
    st[c] = vc;
    st[d] = vd;
}

#[inline(always)]
fn b3_round(st: &mut [u32; 16], msg: &[u32; 16], s: &[usize; 16]) {
    b3_g(st, 0, 4, 8, 12, msg[s[0]], msg[s[1]]);
    b3_g(st, 1, 5, 9, 13, msg[s[2]], msg[s[3]]);
    b3_g(st, 2, 6, 10, 14, msg[s[4]], msg[s[5]]);
    b3_g(st, 3, 7, 11, 15, msg[s[6]], msg[s[7]]);
    b3_g(st, 0, 5, 10, 15, msg[s[8]], msg[s[9]]);
    b3_g(st, 1, 6, 11, 12, msg[s[10]], msg[s[11]]);
    b3_g(st, 2, 7, 8, 13, msg[s[12]], msg[s[13]]);
    b3_g(st, 3, 4, 9, 14, msg[s[14]], msg[s[15]]);
}

fn b3_compress(
    cv: &[u32; 8],
    msg: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 8] {
    let mut st = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        B3_IV[0],
        B3_IV[1],
        B3_IV[2],
        B3_IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];
    b3_round(&mut st, msg, &B3_SCHED[0]);
    b3_round(&mut st, msg, &B3_SCHED[1]);
    b3_round(&mut st, msg, &B3_SCHED[2]);
    b3_round(&mut st, msg, &B3_SCHED[3]);
    b3_round(&mut st, msg, &B3_SCHED[4]);
    b3_round(&mut st, msg, &B3_SCHED[5]);
    b3_round(&mut st, msg, &B3_SCHED[6]);
    [
        st[0] ^ st[8],
        st[1] ^ st[9],
        st[2] ^ st[10],
        st[3] ^ st[11],
        st[4] ^ st[12],
        st[5] ^ st[13],
        st[6] ^ st[14],
        st[7] ^ st[15],
    ]
}

#[inline]
fn b3_block_words(buf: &[u8]) -> [u32; 16] {
    let mut out = [0u32; 16];
    if buf.len() == 64 {
        for (dst, chunk) in out.iter_mut().zip(buf.chunks_exact(4)) {
            *dst = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        }
    } else {
        let mut tmp = [0u8; 64];
        tmp[..buf.len()].copy_from_slice(buf);
        for (dst, chunk) in out.iter_mut().zip(tmp.chunks_exact(4)) {
            *dst = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        }
    }
    out
}

struct B3Output {
    cv: [u32; 8],
    block: [u32; 16],
    block_len: u32,
    counter: u64,
    flags: u32,
}

fn b3_chunk_output(key: &[u32; 8], flags: u32, buf: &[u8], counter: u64) -> B3Output {
    let mut cv = *key;
    let mut is_start = true;
    let mut off = 0;
    while buf.len() - off > 64 {
        let blk = b3_block_words(&buf[off..off + 64]);
        let sf = if is_start { FLAG_CHUNK_START } else { 0 };
        cv = b3_compress(&cv, &blk, counter, 64, flags | sf);
        off += 64;
        is_start = false;
    }
    let rem = &buf[off..];
    B3Output {
        cv,
        block: b3_block_words(rem),
        block_len: rem.len() as u32,
        counter,
        flags: flags | (if is_start { FLAG_CHUNK_START } else { 0 }) | FLAG_CHUNK_END,
    }
}

#[inline]
fn largest_pow2_lt(n: usize) -> usize {
    let mut p = 1;
    while p * 2 < n {
        p *= 2;
    }
    p
}

fn b3_subtree(key: &[u32; 8], flags: u32, buf: &[u8], counter: u64) -> B3Output {
    if buf.len() <= 1024 {
        return b3_chunk_output(key, flags, buf, counter);
    }
    let split = largest_pow2_lt(buf.len());
    let left = b3_subtree(key, flags, &buf[..split], counter);
    let right = b3_subtree(key, flags, &buf[split..], counter + (split / 1024) as u64);
    let lcv = b3_compress(
        &left.cv,
        &left.block,
        left.counter,
        left.block_len,
        left.flags,
    );
    let rcv = b3_compress(
        &right.cv,
        &right.block,
        right.counter,
        right.block_len,
        right.flags,
    );
    let mut block = [0u32; 16];
    block[..8].copy_from_slice(&lcv);
    block[8..].copy_from_slice(&rcv);
    B3Output {
        cv: *key,
        block,
        block_len: 64,
        counter: 0,
        flags: flags | FLAG_PARENT,
    }
}

fn b3_digest_cv(key: &[u32; 8], flags: u32, buf: &[u8]) -> [u32; 8] {
    let out = b3_subtree(key, flags, buf, 0);
    b3_compress(&out.cv, &out.block, 0, out.block_len, out.flags | FLAG_ROOT)
}

fn cv_to_bytes(cv: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, &w) in cv.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    out
}

fn b3_hash_bytes(buf: &[u8]) -> [u8; 32] {
    cv_to_bytes(&b3_digest_cv(&B3_IV, 0, buf))
}

fn b3_derive_key_bytes(ctx: &[u8], buf: &[u8]) -> [u8; 32] {
    let ctx_cv = b3_digest_cv(&B3_IV, FLAG_DERIVE_KEY_CONTEXT, ctx);
    let mat_cv = b3_digest_cv(&ctx_cv, FLAG_DERIVE_KEY_MATERIAL, buf);
    cv_to_bytes(&mat_cv)
}

// 2. Little-Endian Push Helpers

#[inline]
fn push_u16le(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&(v as u16).to_le_bytes());
}

#[inline]
fn push_u32le(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

#[inline]
fn push_u64le(buf: &mut Vec<u8>, v: u64) {
    buf.extend_from_slice(&v.to_le_bytes());
}

// 3. Protocol v6 AST

const MAX_LOOKUP_GROUP: u32 = 8;
const LOOKUP_NUM_PUBLICS: u32 = 12;
const MAX_PROOF_OF_WORK_BITS: u32 = 32;
const NO_PREP_INDEX: u32 = 0xFFFF;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum ColSource {
    Preprocessed = 0,
    Main = 1,
    Stage2 = 2,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum RowOffset {
    Current = 0,
    Next = 1,
}

#[derive(Clone, Copy)]
enum GraphNode {
    Const(u32, u32),
    Var(ColSource, RowOffset, u32),
    Public(u32),
    FirstRow,
    LastRow,
    Transition,
    Add(u32, u32),
    Sub(u32, u32),
    Mul(u32, u32),
    Neg(u32),
}

struct CompiledLookup {
    multiplicity: u32,
    args: Vec<u32>,
}

struct SysCircuit {
    main_width: u32,
    prep_width: u32,
    prep_height: u32,
    max_constraint_degree: u32,
    lookup_group_size: u32,
    lookup_prefix_len: u32,
    nodes: Vec<GraphNode>,
    zeros: Vec<u32>,
    lookups: Vec<CompiledLookup>,
}

struct StarkParams {
    log_blowup: u32,
    cap_height: u32,
    log_final_poly_len: u32,
    max_log_arity: u32,
    num_queries: u32,
    commit_pow_bits: u32,
    query_pow_bits: u32,
}

struct StarkSystem {
    vk_digest: [u8; 32],
    params: StarkParams,
    circuits: Vec<SysCircuit>,
    prep_commit: Option<Vec<[u8; 32]>>,
    prep_indices: Vec<Option<u32>>,
}

#[inline]
fn nat_log2(mut n: u32) -> u32 {
    let mut acc = 0;
    while n > 1 {
        n >>= 1;
        acc += 1;
    }
    acc
}

#[inline]
fn is_pow2(n: u32) -> bool {
    n > 0 && (n & (n - 1)) == 0
}

impl SysCircuit {
    fn logup_group_count(&self) -> u32 {
        let k = if self.lookup_group_size == 0 {
            1
        } else {
            self.lookup_group_size
        };
        (self.lookups.len() as u32 + k - 1) / k
    }

    fn stage2_width(&self) -> u32 {
        let gc = self.logup_group_count();
        (if gc == 0 { 1 } else { gc }) * 3
    }

    fn constraint_count(&self) -> u32 {
        let gc = self.logup_group_count();
        self.zeros.len() as u32 + (if gc == 0 { 1 } else { gc }) * 3
    }

    fn respects_blowup_budget(&self, log_blowup: u32) -> bool {
        let m = if self.max_constraint_degree < 2 {
            2
        } else {
            self.max_constraint_degree
        };
        let n = m - 1;
        n <= 1 || nat_log2(n - 1) < log_blowup
    }
}

impl GraphNode {
    fn is_lookup_plain(&self) -> bool {
        match *self {
            GraphNode::Const(_, _)
            | GraphNode::Add(_, _)
            | GraphNode::Sub(_, _)
            | GraphNode::Mul(_, _)
            | GraphNode::Neg(_) => true,
            GraphNode::Var(src, _, _) => src != ColSource::Stage2,
            GraphNode::Public(_)
            | GraphNode::FirstRow
            | GraphNode::LastRow
            | GraphNode::Transition => false,
        }
    }

    fn children_lt(&self, idx: u32) -> bool {
        match *self {
            GraphNode::Add(a, b) | GraphNode::Sub(a, b) | GraphNode::Mul(a, b) => {
                a < idx && b < idx
            }
            GraphNode::Neg(a) => a < idx,
            _ => true,
        }
    }
}

// 4. Wire Decoder

struct Cursor<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    #[inline]
    fn remaining(&self) -> usize {
        self.data.len() - self.pos
    }

    #[inline]
    fn read_u8(&mut self) -> Option<u8> {
        if self.pos >= self.data.len() {
            return None;
        }
        let v = self.data[self.pos];
        self.pos += 1;
        Some(v)
    }

    #[inline]
    fn read_u16le(&mut self) -> Option<u32> {
        if self.pos + 2 > self.data.len() {
            return None;
        }
        let v = u16::from_le_bytes([self.data[self.pos], self.data[self.pos + 1]]) as u32;
        self.pos += 2;
        Some(v)
    }

    #[inline]
    fn read_u32le(&mut self) -> Option<u32> {
        if self.pos + 4 > self.data.len() {
            return None;
        }
        let v = u32::from_le_bytes([
            self.data[self.pos],
            self.data[self.pos + 1],
            self.data[self.pos + 2],
            self.data[self.pos + 3],
        ]);
        self.pos += 4;
        Some(v)
    }

    #[inline]
    fn read_bytes32(&mut self) -> Option<[u8; 32]> {
        if self.pos + 32 > self.data.len() {
            return None;
        }
        let mut out = [0u8; 32];
        out.copy_from_slice(&self.data[self.pos..self.pos + 32]);
        self.pos += 32;
        Some(out)
    }
}

fn read_graph_node(c: &mut Cursor<'_>, idx: u32) -> Option<GraphNode> {
    let tag = c.read_u8()?;
    match tag {
        0 => {
            let v = c.read_u16le()?;
            Some(GraphNode::Const(v, 0))
        }
        1 => {
            let lo = c.read_u32le()?;
            let hi = c.read_u32le()?;
            if hi == 0 && lo <= 0xFFFF {
                return None;
            }
            if hi == 0xFFFF_FFFF && lo >= 1 {
                return None;
            }
            Some(GraphNode::Const(lo, hi))
        }
        2 => {
            let pi = c.read_u8()?;
            Some(GraphNode::Public(pi as u32))
        }
        3 => Some(GraphNode::FirstRow),
        4 => Some(GraphNode::LastRow),
        5 => Some(GraphNode::Transition),
        6..=8 => {
            let a = c.read_u16le()?;
            let b = c.read_u16le()?;
            if a >= idx || b >= idx {
                return None;
            }
            match tag {
                6 => Some(GraphNode::Add(a, b)),
                7 => Some(GraphNode::Sub(a, b)),
                _ => Some(GraphNode::Mul(a, b)),
            }
        }
        9 => {
            let a = c.read_u16le()?;
            if a >= idx {
                return None;
            }
            Some(GraphNode::Neg(a))
        }
        10..=15 => {
            let col = c.read_u16le()?;
            let code = tag - 10;
            let src = match code / 2 {
                0 => ColSource::Preprocessed,
                1 => ColSource::Main,
                _ => ColSource::Stage2,
            };
            let off = if code % 2 == 0 {
                RowOffset::Current
            } else {
                RowOffset::Next
            };
            Some(GraphNode::Var(src, off, col))
        }
        _ => None,
    }
}

fn read_circuit(c: &mut Cursor<'_>) -> Option<SysCircuit> {
    let main_width = c.read_u16le()?;
    let prep_width = c.read_u16le()?;
    let prep_height = c.read_u32le()?;
    let max_constraint_degree = c.read_u16le()?;
    let lookup_group_size = c.read_u8()? as u32;
    let num_nodes = c.read_u16le()? as usize;
    let lookup_prefix_len = c.read_u16le()?;
    if (lookup_prefix_len as usize) > num_nodes || num_nodes > c.remaining() {
        return None;
    }
    let mut nodes = Vec::with_capacity(num_nodes);
    for i in 0..num_nodes {
        nodes.push(read_graph_node(c, i as u32)?);
    }
    let num_zeros = c.read_u16le()? as usize;
    if num_zeros > c.remaining() {
        return None;
    }
    let mut zeros = Vec::with_capacity(num_zeros);
    for _ in 0..num_zeros {
        zeros.push(c.read_u16le()?);
    }
    let num_lookups = c.read_u16le()? as usize;
    if num_lookups > c.remaining() {
        return None;
    }
    let mut lookups = Vec::with_capacity(num_lookups);
    for _ in 0..num_lookups {
        let multiplicity = c.read_u16le()?;
        let argc = c.read_u16le()? as usize;
        if argc > c.remaining() {
            return None;
        }
        let mut args = Vec::with_capacity(argc);
        for _ in 0..argc {
            args.push(c.read_u16le()?);
        }
        lookups.push(CompiledLookup { multiplicity, args });
    }
    Some(SysCircuit {
        main_width,
        prep_width,
        prep_height,
        max_constraint_degree,
        lookup_group_size,
        lookup_prefix_len,
        nodes,
        zeros,
        lookups,
    })
}

fn decode_raw(data: &[u8]) -> Option<StarkSystem> {
    let mut cur = Cursor::new(data);
    if cur.read_u16le()? != 6 {
        return None;
    }
    if cur.read_u16le()? != 3 {
        return None;
    }
    if cur.read_u16le()? != 1 {
        return None;
    }
    let vk_digest = cur.read_bytes32()?;
    let params = StarkParams {
        log_blowup: cur.read_u16le()?,
        cap_height: cur.read_u16le()?,
        log_final_poly_len: cur.read_u16le()?,
        max_log_arity: cur.read_u16le()?,
        num_queries: cur.read_u16le()?,
        commit_pow_bits: cur.read_u16le()?,
        query_pow_bits: cur.read_u16le()?,
    };
    let num_circuits = cur.read_u16le()? as usize;
    if num_circuits > cur.remaining() {
        return None;
    }
    let mut circuits = Vec::with_capacity(num_circuits);
    for _ in 0..num_circuits {
        circuits.push(read_circuit(&mut cur)?);
    }
    let opt = cur.read_u8()?;
    let prep_commit = match opt {
        0 => None,
        1 => {
            let cap_len = cur.read_u16le()?;
            if !is_pow2(cap_len) || (cap_len as usize) * 32 > cur.remaining() {
                return None;
            }
            let mut roots = Vec::with_capacity(cap_len as usize);
            for _ in 0..cap_len {
                roots.push(cur.read_bytes32()?);
            }
            Some(roots)
        }
        _ => return None,
    };
    let mut prep_indices = Vec::with_capacity(num_circuits);
    for _ in 0..num_circuits {
        let idx = cur.read_u16le()?;
        prep_indices.push(if idx == NO_PREP_INDEX { None } else { Some(idx) });
    }
    if cur.pos != cur.data.len() {
        return None;
    }
    Some(StarkSystem {
        vk_digest,
        params,
        circuits,
        prep_commit,
        prep_indices,
    })
}

// 5. Structural, Security-Floor & Cryptographic Validation

fn check_security_floor(p: &StarkParams) -> bool {
    if p.cap_height != 0 || p.log_final_poly_len != 0 || p.max_log_arity != 1 {
        return false;
    }
    if p.log_blowup < 1 || p.log_blowup > 4 {
        return false;
    }
    if p.commit_pow_bits > MAX_PROOF_OF_WORK_BITS || p.query_pow_bits > MAX_PROOF_OF_WORK_BITS {
        return false;
    }
    let min_q = match p.log_blowup {
        1 => 128,
        2 => 64,
        3 => 43,
        _ => 32,
    };
    p.num_queries >= min_q && (p.num_queries * p.log_blowup + p.query_pow_bits) >= 128
}

fn sweep_degrees(nodes: &[GraphNode]) -> Option<Vec<u32>> {
    let mut degs: Vec<u32> = Vec::with_capacity(nodes.len());
    for (i, &nd) in nodes.iter().enumerate() {
        let d = match nd {
            GraphNode::Const(_, _) | GraphNode::Public(_) | GraphNode::Transition => 0,
            GraphNode::Var(_, _, _) | GraphNode::FirstRow | GraphNode::LastRow => 1,
            GraphNode::Add(a, b) | GraphNode::Sub(a, b) => {
                let (a, b) = (a as usize, b as usize);
                if a >= i || b >= i {
                    return None;
                }
                degs[a].max(degs[b])
            }
            GraphNode::Mul(a, b) => {
                let (a, b) = (a as usize, b as usize);
                if a >= i || b >= i {
                    return None;
                }
                let sum = (degs[a] as u64) + (degs[b] as u64);
                if sum > 0xFFFF_FFFF {
                    return None;
                }
                sum as u32
            }
            GraphNode::Neg(a) => {
                let a = a as usize;
                if a >= i {
                    return None;
                }
                degs[a]
            }
        };
        degs.push(d);
    }
    Some(degs)
}

fn check_zeros_no_stage2(c: &SysCircuit) -> bool {
    let n = c.nodes.len();
    let mut reached = vec![false; n];
    for &z in &c.zeros {
        let z = z as usize;
        if z >= n {
            return false;
        }
        reached[z] = true;
    }
    for id in (0..n).rev() {
        if !reached[id] {
            continue;
        }
        match c.nodes[id] {
            GraphNode::Var(ColSource::Stage2, _, _) => return false,
            GraphNode::Add(a, b) | GraphNode::Sub(a, b) | GraphNode::Mul(a, b) => {
                if (a as usize) < n {
                    reached[a as usize] = true;
                }
                if (b as usize) < n {
                    reached[b as usize] = true;
                }
            }
            GraphNode::Neg(a) => {
                if (a as usize) < n {
                    reached[a as usize] = true;
                }
            }
            _ => {}
        }
    }
    true
}

fn derive_lookup_degree(degs: &[u32], c: &SysCircuit) -> u32 {
    let k = (if c.lookup_group_size == 0 {
        1
    } else {
        c.lookup_group_size
    }) as usize;
    let num_lookups = c.lookups.len();
    let num_groups = (num_lookups + k - 1) / k;
    let mut lookup_deg: u32 = 1;
    let mut m_degs = [0u32; MAX_LOOKUP_GROUP as usize];
    for g in 0..num_groups {
        let start = g * k;
        let stop = (start + k).min(num_lookups);
        let mut sum: u32 = 0;
        for (off, lk) in c.lookups[start..stop].iter().enumerate() {
            let mut md: u32 = 0;
            for &arg in &lk.args {
                let d = degs[arg as usize];
                if d > md {
                    md = d;
                }
            }
            sum += md;
            m_degs[off] = md;
        }
        if sum + 1 > lookup_deg {
            lookup_deg = sum + 1;
        }
        for (off, lk) in c.lookups[start..stop].iter().enumerate() {
            let mt = degs[lk.multiplicity as usize] + (sum - m_degs[off]);
            if mt > lookup_deg {
                lookup_deg = mt;
            }
        }
    }
    lookup_deg
}

fn validate_circuit(log_blowup: u32, c: &SysCircuit) -> u32 {
    if c.prep_height == 0 {
        if c.prep_width != 0 {
            return 2;
        }
    } else if c.prep_width == 0 || !is_pow2(c.prep_height) {
        return 2;
    }
    if c.lookup_group_size < 1 || c.lookup_group_size > MAX_LOOKUP_GROUP {
        return 2;
    }
    if (c.lookup_prefix_len as usize) > c.nodes.len() {
        return 2;
    }
    for (i, nd) in c.nodes.iter().enumerate() {
        if !nd.children_lt(i as u32) {
            return 3;
        }
    }
    let Some(degs) = sweep_degrees(&c.nodes) else {
        return 3;
    };
    let s2w = c.stage2_width();
    for &nd in &c.nodes {
        match nd {
            GraphNode::Public(idx) if idx >= LOOKUP_NUM_PUBLICS => return 4,
            GraphNode::Var(src, _, col) => {
                let w = match src {
                    ColSource::Preprocessed => c.prep_width,
                    ColSource::Main => c.main_width,
                    ColSource::Stage2 => s2w,
                };
                if col >= w {
                    return 4;
                }
            }
            _ => {}
        }
    }
    let mut user_max_deg: u32 = 0;
    for &z in &c.zeros {
        let z = z as usize;
        if z >= c.nodes.len() {
            return 4;
        }
        if degs[z] > user_max_deg {
            user_max_deg = degs[z];
        }
    }
    for nd in &c.nodes[..c.lookup_prefix_len as usize] {
        if !nd.is_lookup_plain() {
            return 5;
        }
    }
    for lk in &c.lookups {
        if lk.multiplicity >= c.lookup_prefix_len {
            return 5;
        }
        for &arg in &lk.args {
            if arg >= c.lookup_prefix_len {
                return 5;
            }
        }
    }
    if !check_zeros_no_stage2(c) {
        return 6;
    }
    let lookup_deg = derive_lookup_degree(&degs, c);
    let expected_max_deg = user_max_deg.max(lookup_deg);
    if expected_max_deg != c.max_constraint_degree {
        return 7;
    }
    if !c.respects_blowup_budget(log_blowup) {
        return 7;
    }
    0
}

fn vk_digest_preimage(circuits: &[SysCircuit]) -> Vec<u8> {
    let mut buf = Vec::with_capacity(1024);
    push_u64le(&mut buf, 3);
    buf.push(2);
    push_u64le(&mut buf, circuits.len() as u64);
    for c in circuits {
        let degs = sweep_degrees(&c.nodes).unwrap_or_default();
        let mut user_max_deg: u32 = 0;
        for &z in &c.zeros {
            let z = z as usize;
            if z < degs.len() && degs[z] > user_max_deg {
                user_max_deg = degs[z];
            }
        }
        push_u64le(&mut buf, c.main_width as u64);
        push_u64le(&mut buf, c.prep_width as u64);
        push_u64le(&mut buf, c.prep_height as u64);
        push_u64le(&mut buf, c.lookups.len() as u64);
        push_u64le(&mut buf, c.stage2_width() as u64);
        push_u64le(&mut buf, LOOKUP_NUM_PUBLICS as u64);
        push_u64le(&mut buf, c.lookup_group_size as u64);
        push_u64le(&mut buf, c.constraint_count() as u64);
        push_u64le(&mut buf, c.max_constraint_degree as u64);
        push_u64le(&mut buf, c.lookup_prefix_len as u64);
        push_u32le(&mut buf, user_max_deg);
        push_u64le(&mut buf, c.nodes.len() as u64);
        for &nd in &c.nodes {
            match nd {
                GraphNode::Const(lo, hi) => {
                    buf.push(0);
                    push_u32le(&mut buf, lo);
                    push_u32le(&mut buf, hi);
                }
                GraphNode::Var(src, off, col) => {
                    buf.push(1);
                    buf.push(src as u8);
                    buf.push(off as u8);
                    push_u32le(&mut buf, col);
                }
                GraphNode::Public(idx) => {
                    buf.push(2);
                    push_u32le(&mut buf, idx);
                }
                GraphNode::FirstRow => buf.push(3),
                GraphNode::LastRow => buf.push(4),
                GraphNode::Transition => buf.push(5),
                GraphNode::Add(a, b) => {
                    buf.push(6);
                    push_u32le(&mut buf, a);
                    push_u32le(&mut buf, b);
                }
                GraphNode::Sub(a, b) => {
                    buf.push(7);
                    push_u32le(&mut buf, a);
                    push_u32le(&mut buf, b);
                }
                GraphNode::Mul(a, b) => {
                    buf.push(8);
                    push_u32le(&mut buf, a);
                    push_u32le(&mut buf, b);
                }
                GraphNode::Neg(a) => {
                    buf.push(9);
                    push_u32le(&mut buf, a);
                }
            }
        }
        push_u64le(&mut buf, c.zeros.len() as u64);
        for &z in &c.zeros {
            push_u32le(&mut buf, z);
        }
        push_u64le(&mut buf, c.lookups.len() as u64);
        for lk in &c.lookups {
            push_u32le(&mut buf, lk.multiplicity);
            push_u64le(&mut buf, lk.args.len() as u64);
            for &arg in &lk.args {
                push_u32le(&mut buf, arg);
            }
        }
    }
    buf
}

fn check_preprocessed_trailer(sys: &StarkSystem) -> bool {
    if sys.prep_indices.len() != sys.circuits.len() {
        return false;
    }
    let mut ranked: u32 = 0;
    let mut max_prep_log: u32 = 0;
    for (c, &idx) in sys.circuits.iter().zip(sys.prep_indices.iter()) {
        let has_prep = c.prep_height > 0;
        match idx {
            None => {
                if has_prep {
                    return false;
                }
            }
            Some(v) => {
                if !has_prep || v != ranked {
                    return false;
                }
                ranked += 1;
                let lg = nat_log2(c.prep_height);
                if lg > max_prep_log {
                    max_prep_log = lg;
                }
            }
        }
    }
    match (&sys.prep_commit, ranked != 0) {
        (Some(cap), true) => {
            let cap_len = cap.len() as u32;
            if !is_pow2(cap_len) {
                return false;
            }
            let max_lde = max_prep_log + sys.params.log_blowup;
            let shift = sys.params.cap_height.min(max_lde);
            if shift >= 32 {
                return false;
            }
            cap_len == (1u32 << shift)
        }
        (None, false) => true,
        _ => false,
    }
}

fn validate_v6(raw: &[u8]) -> (bool, u32) {
    let Some(sys) = decode_raw(raw) else {
        return (false, 1);
    };
    if !check_security_floor(&sys.params) {
        return (false, 2);
    }
    for c in &sys.circuits {
        let rc = validate_circuit(sys.params.log_blowup, c);
        if rc != 0 {
            return (false, rc);
        }
    }
    if !check_preprocessed_trailer(&sys) {
        return (false, 8);
    }
    let pre = vk_digest_preimage(&sys.circuits);
    let exp_digest = b3_derive_key_bytes(VK_CTX_BYTES, &pre);
    if exp_digest != sys.vk_digest {
        return (false, 9);
    }
    let content = b3_hash_bytes(raw);
    let first_word = u32::from_le_bytes([content[0], content[1], content[2], content[3]]);
    (true, first_word)
}

// 6. Deterministic Synthetic Protocol v6 VK Stream

fn encode_node(buf: &mut Vec<u8>, nd: GraphNode) {
    match nd {
        GraphNode::Const(lo, hi) => {
            if hi == 0 && lo <= 0xFFFF {
                buf.push(0);
                push_u16le(buf, lo);
            } else {
                buf.push(1);
                push_u32le(buf, lo);
                push_u32le(buf, hi);
            }
        }
        GraphNode::Public(idx) => {
            buf.push(2);
            buf.push(idx as u8);
        }
        GraphNode::FirstRow => buf.push(3),
        GraphNode::LastRow => buf.push(4),
        GraphNode::Transition => buf.push(5),
        GraphNode::Add(a, b) => {
            buf.push(6);
            push_u16le(buf, a);
            push_u16le(buf, b);
        }
        GraphNode::Sub(a, b) => {
            buf.push(7);
            push_u16le(buf, a);
            push_u16le(buf, b);
        }
        GraphNode::Mul(a, b) => {
            buf.push(8);
            push_u16le(buf, a);
            push_u16le(buf, b);
        }
        GraphNode::Neg(a) => {
            buf.push(9);
            push_u16le(buf, a);
        }
        GraphNode::Var(src, off, col) => {
            buf.push(10 + (src as u8) * 2 + (off as u8));
            push_u16le(buf, col);
        }
    }
}

fn mk_circuit(seed: u32, ci: u32, tamper_kind: u32) -> SysCircuit {
    let main_width = 8 + (seed + ci) % 4;
    let has_prep = ci == 0;
    let prep_width = if has_prep { 4 } else { 0 };
    let prep_height = if has_prep { 64 } else { 0 };
    let extra = 8 + (seed + ci) % 5;

    let mut nodes = Vec::with_capacity((23 + extra * 4) as usize);
    nodes.push(GraphNode::Const(
        (seed.wrapping_mul(17).wrapping_add(ci * 3 + 1)) % 65_000,
        0,
    ));
    let mut big_lo = 0x10001u32 + (seed.wrapping_mul(97).wrapping_add(ci * 13) % 60_000);
    let mut big_hi = 0x1234_5600u32 + ((seed + ci) % 200);
    if tamper_kind == 3 && ci == 0 {
        big_lo = 1;
        big_hi = 0xFFFF_FFFF;
    }
    nodes.push(GraphNode::Const(big_lo, big_hi));
    for col in 0..4 {
        nodes.push(GraphNode::Var(ColSource::Main, RowOffset::Current, col));
    }
    for col in 0..4 {
        nodes.push(GraphNode::Var(ColSource::Main, RowOffset::Next, col));
    }
    if has_prep {
        nodes.push(GraphNode::Var(ColSource::Preprocessed, RowOffset::Current, 0));
        nodes.push(GraphNode::Var(ColSource::Preprocessed, RowOffset::Current, 1));
    } else {
        nodes.push(GraphNode::Var(ColSource::Main, RowOffset::Current, 4));
        nodes.push(GraphNode::Var(ColSource::Main, RowOffset::Current, 5));
    }
    nodes.push(GraphNode::Add(2, 3));
    nodes.push(GraphNode::Sub(4, 0));
    nodes.push(GraphNode::Add(5, 1));
    nodes.push(GraphNode::Neg(12));
    nodes.push(GraphNode::Add(13, 10));
    nodes.push(GraphNode::Sub(14, 11));

    nodes.push(GraphNode::Public((seed + ci) % 12));
    nodes.push(GraphNode::FirstRow);
    nodes.push(GraphNode::LastRow);
    nodes.push(GraphNode::Transition);
    nodes.push(GraphNode::Var(ColSource::Stage2, RowOffset::Current, 0));

    let mut zeros = Vec::with_capacity(extra as usize);
    for k in 0..extra {
        let base = nodes.len() as u32;
        let lhs = 2 + (k % 4);
        let rhs = 6 + (k % 4);
        let sel = match k % 3 {
            0 => 19,
            1 => 20,
            _ => 21,
        };
        let a = if tamper_kind == 2 && ci == 0 && k == 0 {
            22
        } else {
            lhs
        };
        nodes.push(GraphNode::Sub(a, rhs));
        nodes.push(GraphNode::Mul(base, 12 + (k % 4)));
        nodes.push(GraphNode::Mul(base + 1, sel));
        nodes.push(GraphNode::Sub(base + 2, 18));
        zeros.push(base + 3);
    }

    let lookups = vec![
        CompiledLookup {
            multiplicity: 0,
            args: vec![12, 13],
        },
        CompiledLookup {
            multiplicity: 1,
            args: vec![14, 15],
        },
        CompiledLookup {
            multiplicity: 0,
            args: vec![16, 17],
        },
    ];

    SysCircuit {
        main_width,
        prep_width,
        prep_height,
        max_constraint_degree: 3,
        lookup_group_size: 2,
        lookup_prefix_len: 18,
        nodes,
        zeros,
        lookups,
    }
}

fn mk_synthetic_vk(idx: u32) -> Vec<u8> {
    let tamper_kind = if idx % 5 == 4 {
        ((idx / 5) % 4) + 1
    } else {
        0
    };
    let circuits = [
        mk_circuit(idx, 0, tamper_kind),
        mk_circuit(idx, 1, tamper_kind),
        mk_circuit(idx, 2, tamper_kind),
    ];

    let pre = vk_digest_preimage(&circuits);
    let mut vk_digest = b3_derive_key_bytes(VK_CTX_BYTES, &pre);
    if tamper_kind == 1 {
        vk_digest[0] ^= 0x80;
    }

    let mut out = Vec::with_capacity(1024);
    push_u16le(&mut out, 6);
    push_u16le(&mut out, 3);
    push_u16le(&mut out, 1);
    out.extend_from_slice(&vk_digest);
    push_u16le(&mut out, 2);
    push_u16le(&mut out, 0);
    push_u16le(&mut out, 0);
    push_u16le(&mut out, 1);
    push_u16le(&mut out, 64);
    push_u16le(&mut out, 16);
    push_u16le(&mut out, 16);
    push_u16le(&mut out, 3);
    for c in &circuits {
        push_u16le(&mut out, c.main_width);
        push_u16le(&mut out, c.prep_width);
        push_u32le(&mut out, c.prep_height);
        push_u16le(&mut out, c.max_constraint_degree);
        out.push(c.lookup_group_size as u8);
        push_u16le(&mut out, c.nodes.len() as u32);
        push_u16le(&mut out, c.lookup_prefix_len);
        for &nd in &c.nodes {
            encode_node(&mut out, nd);
        }
        push_u16le(&mut out, c.zeros.len() as u32);
        for &z in &c.zeros {
            push_u16le(&mut out, z);
        }
        push_u16le(&mut out, c.lookups.len() as u32);
        for lk in &c.lookups {
            push_u16le(&mut out, lk.multiplicity);
            push_u16le(&mut out, lk.args.len() as u32);
            for &arg in &lk.args {
                push_u16le(&mut out, arg);
            }
        }
    }
    let cap_root = b3_hash_bytes(&vk_digest);
    out.push(1);
    push_u16le(&mut out, 1);
    out.extend_from_slice(&cap_root);
    push_u16le(&mut out, 0);
    push_u16le(&mut out, NO_PREP_INDEX);
    push_u16le(&mut out, NO_PREP_INDEX);
    if tamper_kind == 4 {
        out.push(0);
    }
    out
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: stark_key_validate N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: stark_key_validate N");
            process::exit(1);
        }
    };
    let count = if n == 0 { 1 } else { n };
    let mut valid_count: u64 = 0;
    let mut acc: u64 = 0;
    for idx in 0..count {
        let raw = mk_synthetic_vk(idx as u32);
        let (ok, val) = validate_v6(&raw);
        if ok {
            valid_count += 1;
        }
        acc = (acc * 131 + val as u64) % 1_000_000_007;
    }
    let ans = valid_count * 1_000_000_007 + acc;
    println!("{ans}");
}
