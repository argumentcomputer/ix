import IxCC.Src.AddrMap

/-! Exact axiom fences for the address-keyed structural map (`IxCC.Src.AddrMap`): a lookup after
an insertion or an erasure, at the address and at another; the entries `toList` lists (every
lookup, and on a well-formed map only the lookups, with `NatMap`'s listing lemma beneath); the
maps `empty`, `insert`, `erase` and `ofList` build are well formed; lookups of `ofList`. -/

/-- info: 'IxCC.Src.AddrMap.bucketGet?_bucketSet_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.bucketGet?_bucketSet_self

/-- info: 'IxCC.Src.AddrMap.bucketGet?_bucketSet_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.bucketGet?_bucketSet_ne

/-- info: 'IxCC.Src.AddrMap.get?_insert_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.get?_insert_self

/-- info: 'IxCC.Src.AddrMap.get?_insert_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.get?_insert_ne

/-- info: 'IxCC.Src.AddrMap.getElem?_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.getElem?_eq

/-- info: 'IxCC.Src.AddrMap.get?_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.get?_empty

/-- info: 'IxCC.Src.AddrMap.bucketGet?_filter_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.bucketGet?_filter_self

/-- info: 'IxCC.Src.AddrMap.bucketGet?_filter_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.bucketGet?_filter_ne

/-- info: 'IxCC.Src.AddrMap.get?_erase_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.get?_erase_self

/-- info: 'IxCC.Src.AddrMap.get?_erase_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.get?_erase_ne

/-- info: 'IxCC.Src.AddrMap.mem_of_bucketGet?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.mem_of_bucketGet?

/-- info: 'IxCC.Src.AddrMap.mem_toList_of_get?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.mem_toList_of_get?

/-- info: 'IxCC.Src.AddrMap.bucketGet?_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.bucketGet?_of_mem

/-- info: 'IxCC.Src.AddrMap.mem_toList_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.mem_toList_iff

/-- info: 'IxCC.Src.AddrMap.mem_keys_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.mem_keys_iff

/-- info: 'IxCC.Src.AddrMap.mem_bucketSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.mem_bucketSet

/-- info: 'IxCC.Src.AddrMap.nodup_bucketSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.nodup_bucketSet

/-- info: 'IxCC.Src.AddrMap.wf_empty' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.wf_empty

/-- info: 'IxCC.Src.AddrMap.wf_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.wf_insert

/-- info: 'IxCC.Src.AddrMap.wf_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.wf_erase

/-- info: 'IxCC.Src.AddrMap.wf_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.wf_ofList

/-- info: 'IxCC.Src.AddrMap.get?_foldl_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.get?_foldl_insert

/-- info: 'IxCC.Src.AddrMap.get?_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.get?_ofList

/-- info: 'IxCC.Src.AddrMap.get?_ofList_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.AddrMap.get?_ofList_of_not_mem

/-! `NatMap`'s listing beneath `mem_toList_iff` (`IxCC.Src.Proof.NatMap`). -/

/-- info: 'IxCC.Src.NatMap.get?_zero_of_rootFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.NatMap.get?_zero_of_rootFree

/-- info: 'IxCC.Src.NatMap.rootFree_parts' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.NatMap.rootFree_parts

/-- info: 'IxCC.Src.NatMap.setF_succ' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.NatMap.setF_succ

/-- info: 'IxCC.Src.NatMap.rootFree_setF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.NatMap.rootFree_setF

/-- info: 'IxCC.Src.NatMap.inv_setF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.NatMap.inv_setF

/-- info: 'IxCC.Src.NatMap.inv_leaf' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.NatMap.inv_leaf

/-- info: 'IxCC.Src.NatMap.inv_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.NatMap.inv_insert

/-- info: 'IxCC.Src.NatMap.inv_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.NatMap.inv_erase

/-- info: 'IxCC.Src.NatMap.get?_of_mem_entriesAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.NatMap.get?_of_mem_entriesAux

/-- info: 'IxCC.Src.NatMap.get?_of_mem_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.NatMap.get?_of_mem_toList
