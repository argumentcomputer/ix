/-
  Thin re-export of `Cryptix.Hcbpt512` (unified `Cryptix` library), with
  `Ix.TagRegistry.peekHeader` compatibility theorems for `F8 40` / `F8 41` / `F8 42`.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512
public import Cryptix.Hcbpt512

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.Hcbpt512

open Ix
open Ix.TagRegistry

export Cryptix.Hcbpt512 (
  keyWord keyByte keyBit keyBits keyLt splitPrefix word32At packBitsAux
  packBits unpackBitsAt? encodeBits decodeBitsAt? Node Trie empty WFSub WF
  wfSubBool wfBool nodeDepth emptyHash leafHash branchHash nodeHash root
  matchPrefixAt getAt get branchTwoLeaves insertSub insert insertBytes
  normalizeBranch deleteAt delete toSortedList ProofStep pathBits computePath
  validSteps InclusionProof NonInclusionWitness NonInclusionProof
  PrefixListingWitness PrefixListingProof proveInclusionAux proveInclusion
  verifyInclusion proveNonInclusionAux proveNonInclusion verifyNonInclusion
  provePrefixListingAux provePrefixListing verifyPrefixListing inclusionHeader
  nonInclusionHeader prefixListingHeader hasHeader2 encodeStep decodeStepAt?
  encodeSteps decodeStepsBodyAt? decodeStepsAt? encodeNode decodeNodeAt?
  encodeInclusionProof decodeInclusionProof? encodeNonInclusionWitness
  decodeNonInclusionWitnessAt? encodeNonInclusionProof decodeNonInclusionProof?
  encodePrefixListingWitness decodePrefixListingWitnessAt?
  encodePrefixListingProof decodePrefixListingProof? keyBits_length
  keyBits_getElem keyBits_inj get_empty insert_wf get_insert_self get_insert_ne
  verifyInclusion_proveInclusion verifyNonInclusion_proveNonInclusion
  verifyPrefixListing_provePrefixListing validNodePrefixes
  decodeInclusionProof_encodeInclusionProof
  decodeNonInclusionProof_encodeNonInclusionProof
  decodePrefixListingProof_encodePrefixListingProof
)

namespace Node
export Cryptix.Hcbpt512.Node (empty leaf branch)
end Node

namespace NonInclusionWitness
export Cryptix.Hcbpt512.NonInclusionWitness (emptyTrie divergedBranch differentLeaf)
end NonInclusionWitness

namespace PrefixListingWitness
export Cryptix.Hcbpt512.PrefixListingWitness (
  emptyTrie divergedBranch nonMatchingLeaf matchingSubtree
)
end PrefixListingWitness

namespace PrefixListingProof
export Cryptix.Hcbpt512.PrefixListingProof (entries)
end PrefixListingProof

theorem header_f8_40 :
    Ix.TagRegistry.peekHeader inclusionHeader = .ok ⟨.hcbptInclusionProof, none, 2, none⟩ := by
  rfl

theorem header_f8_41 :
    Ix.TagRegistry.peekHeader nonInclusionHeader = .ok ⟨.hcbptNonInclusionProof, none, 2, none⟩ := by
  rfl

theorem header_f8_42 :
    Ix.TagRegistry.peekHeader prefixListingHeader = .ok ⟨.hcbptPrefixListingProof, none, 2, none⟩ := by
  rfl

end Ix.Crypto.Hcbpt512
