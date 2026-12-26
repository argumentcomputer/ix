import Aiur.Modules.Function

/-! # IxVM module `IxVMCompat`

Port adapters, which replace main's unconstrained helpers: IO hints, ordinary long
division (no quotient advice; division by zero follows `Nat.div`/`Nat.mod`),
stream equality, and `audit_div`, the division probe `IxVM::check_port_cases` runs.
They were `Compatibility.aiur` and `PortCases.aiur`, which the port generator
appended.

Named Aiur declarations, elaborated together by `IxVM_A.Program`. -/

namespace IxVM_A

aiur_module IxVMCompat where

  -- The owned walk's per-constant entry, and the call a distributed proof routes to the
  -- worker that owns the constant. The constant must be claimable (not unsafe or
  -- partial, nor projected from such a block, nor an inert axiom of the binding); for
  -- a dependency of a safe constant the first always holds, since a safe constant
  -- references only safe ones.
def check_owned := aiur_fn⟦
  fn check_owned(binding: [UInt8::U8; 64], validator: Field, bytes: [UInt8::U8; 64]) -> () {
      let rc = KernelRoles::role_ctx_for_validator((&(binding)), validator);
      KernelClaim::assert_claimable(rc, (&(bytes)));
      KernelClaim::env_walk_all(rc, (&(bytes)))
    }
⟧

def io_get_info := aiur_fn⟦
  inline fn io_get_info(channel: Field, key: [UInt8::U8; 64]) -> (Field, Field) {
      hint::<(Field, Field)>("ixvm.io.info", (channel, B2M16::address_to_fields(key)))
  }
⟧

def ordinary_div_mod := aiur_fn⟦
  fn ordinary_div_mod(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> (KernelTypes::KLimbs, KernelTypes::KLimbs) {
      let a = KernelKlimbs::klimbs_normalize(a);
      let b = KernelKlimbs::klimbs_normalize(b);
      match KernelKlimbs::klimbs_is_zero(b) {
        1 => ((&(Lists::Node::Nil)), a),
        _ => divide_grow(a, b),
      }
  }
⟧

def divide_grow := aiur_fn⟦
  fn divide_grow(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> (KernelTypes::KLimbs, KernelTypes::KLimbs) {
      match KernelKlimbs::klimbs_le(b, a) {
        0 => ((&(Lists::Node::Nil)), a),
        _ => {
          let (q, r) = divide_grow(a, KernelKlimbs::klimbs_add(b, b));
          let q = KernelKlimbs::klimbs_add(q, q);
          match KernelKlimbs::klimbs_le(b, r) {
            0 => (q, r),
            _ => (KernelKlimbs::klimbs_succ(q), KernelKlimbs::klimbs_sub(r, b)),
          }
        },
      }
  }
⟧

def stream_equal := aiur_fn⟦
  fn stream_equal(a: Bytes::Stream, b: Bytes::Stream) -> Field {
      match ((*(a)), (*(b))) {
        (Lists::Node::Nil, Lists::Node::Nil) => 1,
        (Lists::Node::Cons(x, xs), Lists::Node::Cons(y, ys)) => {
          match UInt8::to_field(x) - UInt8::to_field(y) { 0 => stream_equal(xs, ys), _ => 0 }
        },
        _ => 0,
      }
  }
⟧

def default_binding_addr := aiur_fn⟦
  fn default_binding_addr() -> Bytes::AddressRef {
      (&([UInt8::BYTE_79, UInt8::BYTE_9, UInt8::BYTE_162, UInt8::BYTE_235,
             UInt8::BYTE_211, UInt8::BYTE_185, UInt8::BYTE_81, UInt8::BYTE_144,
             UInt8::BYTE_149, UInt8::BYTE_114, UInt8::BYTE_217, UInt8::BYTE_17,
             UInt8::BYTE_95, UInt8::BYTE_119, UInt8::BYTE_236, UInt8::BYTE_61,
             UInt8::BYTE_159, UInt8::BYTE_23, UInt8::BYTE_236, UInt8::BYTE_93,
             UInt8::BYTE_142, UInt8::BYTE_171, UInt8::BYTE_178, UInt8::BYTE_53,
             UInt8::BYTE_158, UInt8::BYTE_136, UInt8::BYTE_24, UInt8::BYTE_18,
             UInt8::BYTE_75, UInt8::BYTE_126, UInt8::BYTE_25, UInt8::BYTE_165,
             UInt8::BYTE_111, UInt8::BYTE_2, UInt8::BYTE_166, UInt8::BYTE_11,
             UInt8::BYTE_216, UInt8::BYTE_45, UInt8::BYTE_244, UInt8::BYTE_139,
             UInt8::BYTE_62, UInt8::BYTE_87, UInt8::BYTE_71, UInt8::BYTE_61,
             UInt8::BYTE_156, UInt8::BYTE_8, UInt8::BYTE_39, UInt8::BYTE_235,
             UInt8::BYTE_101, UInt8::BYTE_18, UInt8::BYTE_235, UInt8::BYTE_216,
             UInt8::BYTE_100, UInt8::BYTE_229, UInt8::BYTE_235, UInt8::BYTE_20,
             UInt8::BYTE_202, UInt8::BYTE_220, UInt8::BYTE_45, UInt8::BYTE_104,
             UInt8::BYTE_172, UInt8::BYTE_11, UInt8::BYTE_149, UInt8::BYTE_8]))
  }
⟧

def audit_div := aiur_fn⟦
  fn audit_div(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs, expected_q: KernelTypes::KLimbs, expected_r: KernelTypes::KLimbs) -> () {
      let (q, r) = KernelKlimbs::klimbs_div_mod(a, b);
      assert_eq!(KernelLevels::klimbs_eq(q, expected_q), 1, "audit quotient");
      assert_eq!(KernelLevels::klimbs_eq(r, expected_r), 1, "audit remainder");
      ()
  }
⟧

end

end IxVM_A
