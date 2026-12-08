/-! The first gate's toy program for `ixcc compile --exe FILE --stdin`: is the XOR
of the input bytes zero? -/

/-- The XOR of the bytes, by structural recursion over the list. -/
def xorList : List UInt8 → UInt8 → UInt8
  | [], acc => acc
  | b :: bs, acc => xorList bs (acc ^^^ b)

/-- Is the XOR of standard input's bytes zero? -/
def entry (input : ByteArray) : Bool := xorList input.data.toList 0 == 0
