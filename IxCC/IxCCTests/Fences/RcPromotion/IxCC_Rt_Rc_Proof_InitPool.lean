import IxCC.Rt.Rc.Proof.InitPool

/-! Exact axiom inventory: the literal pool's `cx_init` (lane nat-rc, O13). -/

/-- info: 'IxCC.Rt.Rc.Pool.start_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.start_eq

/-- info: 'IxCC.Rt.Rc.Pool.wordAddr_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.wordAddr_toNat

/-- info: 'IxCC.Rt.Rc.Pool.poolMem_readable' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.poolMem_readable

/-- info: 'IxCC.Rt.Rc.Pool.poolMem_writable' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.poolMem_writable

/-- info: 'IxCC.Rt.Rc.Pool.poolMem_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.poolMem_append

/-- info: 'IxCC.Rt.Rc.Pool.execList_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.execList_stores

/-- info: 'IxCC.Rt.Rc.Pool.poolMem_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.poolMem_keep

/-- info: 'IxCC.Rt.Rc.Pool.poolMem_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.poolMem_word

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_b0' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_b0

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_b1' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_b1

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_b2' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_b2

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_b3' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_b3

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_b4' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_b4

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_b5' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_b5

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_b6' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_b6

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_b7' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_b7

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_b8' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_b8

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_params' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_params

/-- info: 'IxCC.Rt.Rc.Pool.body_noCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.body_noCall

/-- info: 'IxCC.Rt.Rc.Pool.bumpP_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.bumpP_toNat

/-- info: 'IxCC.Rt.Rc.Pool.bytes_mul' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.bytes_mul

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_cases_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_cases_exact

/-- info: 'IxCC.Rt.Rc.Pool.words_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.words_append

/-- info: 'IxCC.Rt.Rc.Pool.words_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.words_split

/-- info: 'IxCC.Rt.Rc.Pool.cellWords_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cellWords_length

/-- info: 'IxCC.Rt.Rc.Pool.wordAddr_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.wordAddr_eq

/-- info: 'IxCC.Rt.Rc.Pool.poolMem_poolAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.poolMem_poolAt

/-- info: 'IxCC.Rt.Rc.Pool.initMemoryPool_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.initMemoryPool_head

/-- info: 'IxCC.Rt.Rc.Pool.cxInitPool_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Pool.cxInitPool_ready
