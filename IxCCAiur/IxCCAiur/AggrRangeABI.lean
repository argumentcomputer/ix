import IxCCAiur.AggrStreamABI

/-! # Aggregation range-leaf ABI for the production keyed STARK advice channels -/

namespace IxCC.AiurBackend.AggrRangeABI

abbrev slots := AggrStreamABI.Entry.rangeLeaf.slots
abbrev readSlot := AggrStreamABI.readSlot
abbrev bridge (d : RecursiveEntry.Layout) := AggrStreamABI.bridge .rangeLeaf ⟨d, false, false⟩
abbrev wrapper := AggrStreamABI.wrapper .rangeLeaf
abbrev functions (d : RecursiveEntry.Layout) := AggrStreamABI.functions .rangeLeaf ⟨d, false, false⟩
abbrev attach := AggrStreamABI.attach .rangeLeaf
abbrev infer := AggrStreamABI.infer .rangeLeaf

end IxCC.AiurBackend.AggrRangeABI
