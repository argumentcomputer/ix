import Aiur.Modules.Function

/-! # IxVM module `Bytes`

Native 64-byte `B2M16` content addresses (`Bytes::Address = [UInt8::U8; 64]`,
`Bytes::AddressRef = &Bytes::Address`) and byte streams (`Bytes::Stream`).
Address equality compares byte 0 first, then bytes 1..63 in nine exact 7-byte
Goldilocks-packed limbs (`9 * 7 = 63`, `256^7 = 2^56 < p`).

Named Aiur declarations, elaborated together by `IxVM_A.Program`. -/

namespace IxVM_A

aiur_module Bytes where

aiur_decls⟦
module Bytes {
  type Stream = Lists::List<UInt8::U8>;
  type Address = [UInt8::U8; 64];
  type AddressRef = &Address;
}
⟧

def pack7 := aiur_fn⟦
  inline fn pack7(b0: UInt8::U8, b1: UInt8::U8, b2: UInt8::U8, b3: UInt8::U8,
                  b4: UInt8::U8, b5: UInt8::U8, b6: UInt8::U8) -> Field {
      ((((((UInt8::to_field(b6) * 256) + UInt8::to_field(b5)) * 256 +
           UInt8::to_field(b4)) * 256 + UInt8::to_field(b3)) * 256 +
           UInt8::to_field(b2)) * 256 + UInt8::to_field(b1)) * 256 + UInt8::to_field(b0)
    }
⟧

def address_eq_tail := aiur_fn⟦
  fn address_eq_tail(a: AddressRef, b: AddressRef) -> Field {
      let av = (*(a));
      let bv = (*(b));
      match pack7(av[1], av[2], av[3], av[4], av[5], av[6], av[7])
          - pack7(bv[1], bv[2], bv[3], bv[4], bv[5], bv[6], bv[7]) {
        0 => {
          match pack7(av[8], av[9], av[10], av[11], av[12], av[13], av[14])
              - pack7(bv[8], bv[9], bv[10], bv[11], bv[12], bv[13], bv[14]) {
            0 => {
              match pack7(av[15], av[16], av[17], av[18], av[19], av[20], av[21])
                  - pack7(bv[15], bv[16], bv[17], bv[18], bv[19], bv[20], bv[21]) {
                0 => {
                  match pack7(av[22], av[23], av[24], av[25], av[26], av[27], av[28])
                      - pack7(bv[22], bv[23], bv[24], bv[25], bv[26], bv[27], bv[28]) {
                    0 => {
                      match pack7(av[29], av[30], av[31], av[32], av[33], av[34], av[35])
                          - pack7(bv[29], bv[30], bv[31], bv[32], bv[33], bv[34], bv[35]) {
                        0 => {
                          match pack7(av[36], av[37], av[38], av[39], av[40], av[41], av[42])
                              - pack7(bv[36], bv[37], bv[38], bv[39], bv[40], bv[41], bv[42]) {
                            0 => {
                              match pack7(av[43], av[44], av[45], av[46], av[47], av[48], av[49])
                                  - pack7(bv[43], bv[44], bv[45], bv[46], bv[47], bv[48], bv[49]) {
                                0 => {
                                  match pack7(av[50], av[51], av[52], av[53], av[54], av[55], av[56])
                                      - pack7(bv[50], bv[51], bv[52], bv[53], bv[54], bv[55], bv[56]) {
                                    0 => {
                                      match pack7(av[57], av[58], av[59], av[60], av[61], av[62], av[63])
                                          - pack7(bv[57], bv[58], bv[59], bv[60], bv[61], bv[62], bv[63]) {
                                        0 => {  1 } ,
                                        _ => {  0 } ,
                                      } } ,
                                    _ => {  0 } ,
                                  } } ,
                                _ => {  0 } ,
                              } } ,
                            _ => {  0 } ,
                          } } ,
                        _ => {  0 } ,
                      } } ,
                    _ => {  0 } ,
                  } } ,
                _ => {  0 } ,
              } } ,
            _ => {  0 } ,
          } } ,
        _ => {  0 } ,
      }
    }
⟧

def address_eq_ne := aiur_fn⟦
  fn address_eq_ne(a: AddressRef, b: AddressRef) -> Field {
      let av = (*(a));
      let bv = (*(b));
      match UInt8::to_field(av[0]) - UInt8::to_field(bv[0]) {
        0 => {  address_eq_tail(a, b) } ,
        _ => {  0 } ,
      }
    }
⟧

def address_eq := aiur_fn⟦
  fn address_eq(a: AddressRef, b: AddressRef) -> Field {
      match ptr_eq(a, b) {
        1 => {  1 } ,
        _ => {  address_eq_ne(a, b) } ,
      }
    }
⟧

end

end IxVM_A
