import IxCC.Src.NatMap

/-! # Deciding the trie invariant of a `NatMap` (`IxCC.Src.NatMap.invB`)

`toList` lists a node's value at its key and also the root value of the node's zero child at the
same key; `insert` never writes the latter. `invB` decides that no zero child holds a root value
anywhere in the trie, the invariant under which every listed entry is the value `get?` returns.
`map`, `insert`, `erase` and `ofList` keep it. -/

set_option autoImplicit false

namespace IxCC.Src.NatMap

variable {α : Type}

/-- Whether the root holds no value. -/
def rootFreeB : NatMap α → Bool
  | .leaf => true
  | .node v _ _ => v.isNone

/-- Whether no node's zero child holds a value at its root. -/
def invB : NatMap α → Bool
  | .leaf => true
  | .node _ z o => rootFreeB z && invB z && invB o

/-- `invB` of a map of maps and of every map it lists. -/
def invNestedB {β : Type} (m : NatMap (NatMap β)) : Bool :=
  invB m && m.toList.all fun e => invB e.2

end IxCC.Src.NatMap
