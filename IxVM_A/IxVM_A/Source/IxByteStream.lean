import Aiur.Modules.Function

/-! # IxVM module `IxByteStream`

Byte streams read from the host's IO channels.

Named Aiur declarations, elaborated together by `IxVM_A.Program`. -/

namespace IxVM_A

aiur_module IxByteStream where

  -- Port divergence: bytes are typed hints, checked two at a time by `UInt8::from_fields` (one
  -- lookup in the byte-pair table; odd tails pair the final byte with `0` to reuse the same
  -- lookup table with zero extra `from_field` columns). Eight bytes per row on the main loop;
  -- tails of 0 to 7 bytes terminate inline in one row of `read_byte_stream`.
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
