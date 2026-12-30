//! Pure zero-dependency FIPS 202 `Keccak-f[1600]` and `SHAKE256` (`0x1F` / `0x80` padding).

const RATE_BYTES: usize = 136; // 1088 bits = (1600 - 2*256) / 8
const DOMAIN_SHAKE: u8 = 0x1F;
const PAD_END: u8 = 0x80;

const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808A,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808B,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008A,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000A,
    0x0000_0000_8000_808B,
    0x8000_0000_0000_008B,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800A,
    0x8000_0000_8000_000A,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

const RHO_OFFSETS: [u32; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

const PI_SRC: [usize; 25] = [
    0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21,
];

/// Applies the 24-round FIPS 202 `Keccak-f[1600]` permutation in place.
pub fn keccak_f1600(a: &mut [u64; 25]) {
    for &rc in &RC {
        // Theta
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        let mut d = [0u64; 5];
        for x in 0..5 {
            d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
        }
        for y in 0..5 {
            for x in 0..5 {
                a[y * 5 + x] ^= d[x];
            }
        }

        // Rho + Pi
        let mut b = [0u64; 25];
        for dst in 0..25 {
            let src = PI_SRC[dst];
            b[dst] = a[src].rotate_left(RHO_OFFSETS[src]);
        }

        // Chi
        for y in 0..5 {
            let row = y * 5;
            let t0 = b[row];
            let t1 = b[row + 1];
            let t2 = b[row + 2];
            let t3 = b[row + 3];
            let t4 = b[row + 4];
            a[row] = t0 ^ ((!t1) & t2);
            a[row + 1] = t1 ^ ((!t2) & t3);
            a[row + 2] = t2 ^ ((!t3) & t4);
            a[row + 3] = t3 ^ ((!t4) & t0);
            a[row + 4] = t4 ^ ((!t0) & t1);
        }

        // Iota
        a[0] ^= rc;
    }
}

/// Streaming FIPS 202 `SHAKE256` sponge.
#[derive(Clone, Debug)]
pub struct Shake256 {
    state: [u64; 25],
    buf: [u8; RATE_BYTES],
    buf_len: usize,
}

impl Default for Shake256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Shake256 {
    /// Creates an empty `SHAKE256` absorbing sponge.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            state: [0u64; 25],
            buf: [0u8; RATE_BYTES],
            buf_len: 0,
        }
    }

    fn absorb_block(&mut self, block: &[u8; RATE_BYTES]) {
        for i in 0..(RATE_BYTES / 8) {
            let word = u64::from_le_bytes(block[i * 8..(i + 1) * 8].try_into().expect("8 bytes"));
            self.state[i] ^= word;
        }
        keccak_f1600(&mut self.state);
    }

    /// Absorbs `data` into the sponge.
    pub fn update(&mut self, mut data: &[u8]) {
        if self.buf_len > 0 {
            let take = (RATE_BYTES - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == RATE_BYTES {
                let block = self.buf;
                self.absorb_block(&block);
                self.buf_len = 0;
            }
        }
        while data.len() >= RATE_BYTES {
            let block: [u8; RATE_BYTES] = data[..RATE_BYTES].try_into().expect("rate bytes");
            self.absorb_block(&block);
            data = &data[RATE_BYTES..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    /// Finalizes absorbing with `0x1F` / `0x80` `pad10*1` and squeezes into `out`.
    pub fn squeeze_into(mut self, out: &mut [u8]) {
        self.buf[self.buf_len..].fill(0);
        self.buf[self.buf_len] ^= DOMAIN_SHAKE;
        self.buf[RATE_BYTES - 1] ^= PAD_END;
        let block = self.buf;
        self.absorb_block(&block);

        let mut offset = 0usize;
        while offset < out.len() {
            let chunk = (out.len() - offset).min(RATE_BYTES);
            let mut lane_idx = 0usize;
            let mut written = 0usize;
            while written < chunk {
                let bytes = self.state[lane_idx].to_le_bytes();
                let take = (chunk - written).min(8);
                out[offset + written..offset + written + take].copy_from_slice(&bytes[..take]);
                written += take;
                lane_idx += 1;
            }
            offset += chunk;
            if offset < out.len() {
                keccak_f1600(&mut self.state);
            }
        }
    }
}

/// Computes `SHAKE256(input, out_len)`.
#[must_use]
pub fn shake256(input: &[u8], out_len: usize) -> Vec<u8> {
    let mut out = vec![0u8; out_len];
    let mut sponge = Shake256::new();
    sponge.update(input);
    sponge.squeeze_into(&mut out);
    out
}

/// Computes `SHAKE256` over multiple slices and fills a fixed-size array.
#[must_use]
pub fn shake256_fixed<const OUT: usize>(parts: &[&[u8]]) -> [u8; OUT] {
    let mut out = [0u8; OUT];
    let mut sponge = Shake256::new();
    for part in parts {
        sponge.update(part);
    }
    sponge.squeeze_into(&mut out);
    out
}
