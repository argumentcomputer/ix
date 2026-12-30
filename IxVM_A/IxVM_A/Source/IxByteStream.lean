import Aiur.Modules.Function

/-! # IxVM module `IxByteStream`

Byte streams read from the host's IO channels.

Named Aiur declarations, elaborated together by `IxVM_A.Program`. -/

namespace IxVM_A

aiur_module IxByteStream where

  -- Port divergence: bytes are typed hints, checked two at a time by `UInt8::from_fields` (one
  -- lookup in the byte-pair table; odd tails pair the final byte with `0` to reuse the same
  -- lookup table with zero extra `from_field` columns). 32 bytes per row for `len >= 32`,
  -- 8 bytes per row for `8 <= len < 32`, and 0..7 byte tails inline in one row of
  -- `read_byte_stream` (single pinned `"ixvm.io.read"` reader for `io-ingress`).
def read_byte_stream := aiur_fn⟦
  fn read_byte_stream(channel: Field, idx: Field, len: Field) -> Bytes::Stream {
      match len {
        0 => {  (&(Lists::Node::Nil)) } ,
        1 => {
          let b0 = hint::<Field>("ixvm.io.read", (channel, idx));
          let (u0, u_pad) = UInt8::from_fields(b0, 0);
          (&(Lists::Node::Cons(u0, (&(Lists::Node::Nil))))) } ,
        2 => {
          let b0 = hint::<Field>("ixvm.io.read", (channel, idx));
          let b1 = hint::<Field>("ixvm.io.read", (channel, idx + 1));
          let (u0, u1) = UInt8::from_fields(b0, b1);
          (&(Lists::Node::Cons(u0, (&(Lists::Node::Cons(u1, (&(Lists::Node::Nil)))))))) } ,
        3 => {
          let b0 = hint::<Field>("ixvm.io.read", (channel, idx));
          let b1 = hint::<Field>("ixvm.io.read", (channel, idx + 1));
          let b2 = hint::<Field>("ixvm.io.read", (channel, idx + 2));
          let (u0, u1) = UInt8::from_fields(b0, b1);
          let (u2, u_pad) = UInt8::from_fields(b2, 0);
          (&(Lists::Node::Cons(u0, (&(Lists::Node::Cons(u1,
            (&(Lists::Node::Cons(u2, (&(Lists::Node::Nil))))))))))) } ,
        4 => {
          let b0 = hint::<Field>("ixvm.io.read", (channel, idx));
          let b1 = hint::<Field>("ixvm.io.read", (channel, idx + 1));
          let b2 = hint::<Field>("ixvm.io.read", (channel, idx + 2));
          let b3 = hint::<Field>("ixvm.io.read", (channel, idx + 3));
          let (u0, u1) = UInt8::from_fields(b0, b1);
          let (u2, u3) = UInt8::from_fields(b2, b3);
          (&(Lists::Node::Cons(u0, (&(Lists::Node::Cons(u1,
            (&(Lists::Node::Cons(u2, (&(Lists::Node::Cons(u3, (&(Lists::Node::Nil)))))))))))))) } ,
        5 => {
          let b0 = hint::<Field>("ixvm.io.read", (channel, idx));
          let b1 = hint::<Field>("ixvm.io.read", (channel, idx + 1));
          let b2 = hint::<Field>("ixvm.io.read", (channel, idx + 2));
          let b3 = hint::<Field>("ixvm.io.read", (channel, idx + 3));
          let b4 = hint::<Field>("ixvm.io.read", (channel, idx + 4));
          let (u0, u1) = UInt8::from_fields(b0, b1);
          let (u2, u3) = UInt8::from_fields(b2, b3);
          let (u4, u_pad) = UInt8::from_fields(b4, 0);
          (&(Lists::Node::Cons(u0, (&(Lists::Node::Cons(u1,
            (&(Lists::Node::Cons(u2, (&(Lists::Node::Cons(u3,
              (&(Lists::Node::Cons(u4, (&(Lists::Node::Nil))))))))))))))))) } ,
        6 => {
          let b0 = hint::<Field>("ixvm.io.read", (channel, idx));
          let b1 = hint::<Field>("ixvm.io.read", (channel, idx + 1));
          let b2 = hint::<Field>("ixvm.io.read", (channel, idx + 2));
          let b3 = hint::<Field>("ixvm.io.read", (channel, idx + 3));
          let b4 = hint::<Field>("ixvm.io.read", (channel, idx + 4));
          let b5 = hint::<Field>("ixvm.io.read", (channel, idx + 5));
          let (u0, u1) = UInt8::from_fields(b0, b1);
          let (u2, u3) = UInt8::from_fields(b2, b3);
          let (u4, u5) = UInt8::from_fields(b4, b5);
          (&(Lists::Node::Cons(u0, (&(Lists::Node::Cons(u1,
            (&(Lists::Node::Cons(u2, (&(Lists::Node::Cons(u3,
              (&(Lists::Node::Cons(u4, (&(Lists::Node::Cons(u5, (&(Lists::Node::Nil)))))))))))))))))))) } ,
        7 => {
          let b0 = hint::<Field>("ixvm.io.read", (channel, idx));
          let b1 = hint::<Field>("ixvm.io.read", (channel, idx + 1));
          let b2 = hint::<Field>("ixvm.io.read", (channel, idx + 2));
          let b3 = hint::<Field>("ixvm.io.read", (channel, idx + 3));
          let b4 = hint::<Field>("ixvm.io.read", (channel, idx + 4));
          let b5 = hint::<Field>("ixvm.io.read", (channel, idx + 5));
          let b6 = hint::<Field>("ixvm.io.read", (channel, idx + 6));
          let (u0, u1) = UInt8::from_fields(b0, b1);
          let (u2, u3) = UInt8::from_fields(b2, b3);
          let (u4, u5) = UInt8::from_fields(b4, b5);
          let (u6, u_pad) = UInt8::from_fields(b6, 0);
          (&(Lists::Node::Cons(u0, (&(Lists::Node::Cons(u1,
            (&(Lists::Node::Cons(u2, (&(Lists::Node::Cons(u3,
              (&(Lists::Node::Cons(u4, (&(Lists::Node::Cons(u5,
                (&(Lists::Node::Cons(u6, (&(Lists::Node::Nil))))))))))))))))))))))) } ,
        _ => {
          match UInt32::less_than_fields(len, 32) {
            1 => {
              let b0 = hint::<Field>("ixvm.io.read", (channel, idx));
              let b1 = hint::<Field>("ixvm.io.read", (channel, idx + 1));
              let b2 = hint::<Field>("ixvm.io.read", (channel, idx + 2));
              let b3 = hint::<Field>("ixvm.io.read", (channel, idx + 3));
              let b4 = hint::<Field>("ixvm.io.read", (channel, idx + 4));
              let b5 = hint::<Field>("ixvm.io.read", (channel, idx + 5));
              let b6 = hint::<Field>("ixvm.io.read", (channel, idx + 6));
              let b7 = hint::<Field>("ixvm.io.read", (channel, idx + 7));
              let (u0, u1) = UInt8::from_fields(b0, b1);
              let (u2, u3) = UInt8::from_fields(b2, b3);
              let (u4, u5) = UInt8::from_fields(b4, b5);
              let (u6, u7) = UInt8::from_fields(b6, b7);
              let tail = read_byte_stream(channel, idx + 8, len - 8);
              (&(Lists::Node::Cons(u0, (&(Lists::Node::Cons(u1,
                (&(Lists::Node::Cons(u2, (&(Lists::Node::Cons(u3,
                  (&(Lists::Node::Cons(u4, (&(Lists::Node::Cons(u5,
                    (&(Lists::Node::Cons(u6, (&(Lists::Node::Cons(u7, tail)))))))))))))))))))))))) } ,
            _ => {
              let b0 = hint::<Field>("ixvm.io.read", (channel, idx));
              let b1 = hint::<Field>("ixvm.io.read", (channel, idx + 1));
              let b2 = hint::<Field>("ixvm.io.read", (channel, idx + 2));
              let b3 = hint::<Field>("ixvm.io.read", (channel, idx + 3));
              let b4 = hint::<Field>("ixvm.io.read", (channel, idx + 4));
              let b5 = hint::<Field>("ixvm.io.read", (channel, idx + 5));
              let b6 = hint::<Field>("ixvm.io.read", (channel, idx + 6));
              let b7 = hint::<Field>("ixvm.io.read", (channel, idx + 7));
              let b8 = hint::<Field>("ixvm.io.read", (channel, idx + 8));
              let b9 = hint::<Field>("ixvm.io.read", (channel, idx + 9));
              let b10 = hint::<Field>("ixvm.io.read", (channel, idx + 10));
              let b11 = hint::<Field>("ixvm.io.read", (channel, idx + 11));
              let b12 = hint::<Field>("ixvm.io.read", (channel, idx + 12));
              let b13 = hint::<Field>("ixvm.io.read", (channel, idx + 13));
              let b14 = hint::<Field>("ixvm.io.read", (channel, idx + 14));
              let b15 = hint::<Field>("ixvm.io.read", (channel, idx + 15));
              let b16 = hint::<Field>("ixvm.io.read", (channel, idx + 16));
              let b17 = hint::<Field>("ixvm.io.read", (channel, idx + 17));
              let b18 = hint::<Field>("ixvm.io.read", (channel, idx + 18));
              let b19 = hint::<Field>("ixvm.io.read", (channel, idx + 19));
              let b20 = hint::<Field>("ixvm.io.read", (channel, idx + 20));
              let b21 = hint::<Field>("ixvm.io.read", (channel, idx + 21));
              let b22 = hint::<Field>("ixvm.io.read", (channel, idx + 22));
              let b23 = hint::<Field>("ixvm.io.read", (channel, idx + 23));
              let b24 = hint::<Field>("ixvm.io.read", (channel, idx + 24));
              let b25 = hint::<Field>("ixvm.io.read", (channel, idx + 25));
              let b26 = hint::<Field>("ixvm.io.read", (channel, idx + 26));
              let b27 = hint::<Field>("ixvm.io.read", (channel, idx + 27));
              let b28 = hint::<Field>("ixvm.io.read", (channel, idx + 28));
              let b29 = hint::<Field>("ixvm.io.read", (channel, idx + 29));
              let b30 = hint::<Field>("ixvm.io.read", (channel, idx + 30));
              let b31 = hint::<Field>("ixvm.io.read", (channel, idx + 31));
              let (u0, u1) = UInt8::from_fields(b0, b1);
              let (u2, u3) = UInt8::from_fields(b2, b3);
              let (u4, u5) = UInt8::from_fields(b4, b5);
              let (u6, u7) = UInt8::from_fields(b6, b7);
              let (u8, u9) = UInt8::from_fields(b8, b9);
              let (u10, u11) = UInt8::from_fields(b10, b11);
              let (u12, u13) = UInt8::from_fields(b12, b13);
              let (u14, u15) = UInt8::from_fields(b14, b15);
              let (u16, u17) = UInt8::from_fields(b16, b17);
              let (u18, u19) = UInt8::from_fields(b18, b19);
              let (u20, u21) = UInt8::from_fields(b20, b21);
              let (u22, u23) = UInt8::from_fields(b22, b23);
              let (u24, u25) = UInt8::from_fields(b24, b25);
              let (u26, u27) = UInt8::from_fields(b26, b27);
              let (u28, u29) = UInt8::from_fields(b28, b29);
              let (u30, u31) = UInt8::from_fields(b30, b31);
              let tail = read_byte_stream(channel, idx + 32, len - 32);
              let tail = (&(Lists::Node::Cons(u24, (&(Lists::Node::Cons(u25,
                (&(Lists::Node::Cons(u26, (&(Lists::Node::Cons(u27,
                  (&(Lists::Node::Cons(u28, (&(Lists::Node::Cons(u29,
                    (&(Lists::Node::Cons(u30, (&(Lists::Node::Cons(u31, tail))))))))))))))))))))))));
              let tail = (&(Lists::Node::Cons(u16, (&(Lists::Node::Cons(u17,
                (&(Lists::Node::Cons(u18, (&(Lists::Node::Cons(u19,
                  (&(Lists::Node::Cons(u20, (&(Lists::Node::Cons(u21,
                    (&(Lists::Node::Cons(u22, (&(Lists::Node::Cons(u23, tail))))))))))))))))))))))));
              let tail = (&(Lists::Node::Cons(u8, (&(Lists::Node::Cons(u9,
                (&(Lists::Node::Cons(u10, (&(Lists::Node::Cons(u11,
                  (&(Lists::Node::Cons(u12, (&(Lists::Node::Cons(u13,
                    (&(Lists::Node::Cons(u14, (&(Lists::Node::Cons(u15, tail))))))))))))))))))))))));
              (&(Lists::Node::Cons(u0, (&(Lists::Node::Cons(u1,
                (&(Lists::Node::Cons(u2, (&(Lists::Node::Cons(u3,
                  (&(Lists::Node::Cons(u4, (&(Lists::Node::Cons(u5,
                    (&(Lists::Node::Cons(u6, (&(Lists::Node::Cons(u7, tail)))))))))))))))))))))))) } ,
          } } ,
      }
    }
⟧

  -- A stream of fewer than 2^32 bytes. `read_byte_stream` builds exactly `len` bytes by its own
  -- recursion, so the bound is a range check of `len` (the comparison checks both operands below
  -- 2^32). This replaces a walk of the stream (`WordLists::depth_checked`, one row per byte), which
  -- was needed while the stream was unconstrained advice that could be cyclic (#648); the formal
  -- program has no unconstrained calls.

def read_finite_byte_stream := aiur_fn⟦
  fn read_finite_byte_stream(channel: Field, idx: Field, len: Field) -> Bytes::Stream {
      match UInt32::less_than_fields(0, len) {
        0 => {  (&(Lists::Node::Nil)) } ,
        _ => {  read_byte_stream(channel, idx, len) } ,
      }
    }
⟧

end

end IxVM_A
