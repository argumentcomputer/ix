import IxCCAiur.Compression.Refine.Rep.Sys
import Ix.Cert.MultiStarkSource.Obs.Names

/-! # The representations' instance names are the prepared program's (`Refine.Rep.Names`)

The node enums of `Rep/Proof.lean` and `Rep/Sys.lean` are the instance symbols the derived path
lemmas use (`MultiStarkSource.Aggregate.Obs.Names`), and a non-generic enum's constructions carry
the enum's own name. Each equation is a kernel computation on the symbols. -/

set_option autoImplicit false

namespace Refine

open Aiur.Generic.SourceSemantics (instanceName)
open MultiStarkSource.Aggregate.Obs.Names

theorem u64NodeEnum_eq : u64NodeEnum = «Lists::Node<[Field; 8]>» := by decide +kernel
theorem fieldNodeEnum_eq : fieldNodeEnum = «Lists::Node<Field>» := by decide +kernel
theorem u64ListNodeEnum_eq : u64ListNodeEnum = «Lists::Node<&Lists::Node<[Field; 8]>>» := by
  decide +kernel
theorem u64List3NodeEnum_eq :
    u64List3NodeEnum = «Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>» := by decide +kernel
theorem extNodeEnum_eq : extNodeEnum = «Lists::Node<[Field; 3]>» := by decide +kernel
theorem extListNodeEnum_eq : extListNodeEnum = «Lists::Node<&Lists::Node<[Field; 3]>>» := by
  decide +kernel
theorem roundNodeEnum_eq :
    roundNodeEnum = «Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>» := by decide +kernel
theorem digestPNodeEnum_eq : digestPNodeEnum = «Lists::Node<&[[Field; 8]; 4]>» := by
  decide +kernel
theorem capListNodeEnum_eq : capListNodeEnum = «Lists::Node<&Lists::Node<&[[Field; 8]; 4]>>» := by
  decide +kernel
theorem batchOpeningNodeEnum_eq :
    batchOpeningNodeEnum = «Lists::Node<ProofDeserialize::BatchMultiOpening>» := by decide +kernel
theorem commitStepNodeEnum_eq :
    commitStepNodeEnum = «Lists::Node<ProofDeserialize::CommitPhaseMultiStep>» := by
  decide +kernel
theorem proofNodeEnum_eq : proofNodeEnum = «Lists::Node<ProofDeserialize::Proof>» := by
  decide +kernel
theorem headerNodeEnum_eq : headerNodeEnum = «Lists::Node<ProofDeserialize::ShardHeader>» := by
  decide +kernel
theorem messageNodeEnum_eq : messageNodeEnum = «Lists::Node<ProofDeserialize::BatchMessage>» := by
  decide +kernel
theorem sysNodeNodeEnum_eq : sysNodeNodeEnum = «Lists::Node<SystemDeserialize::SysNode>» := by
  decide +kernel
theorem sysLookupNodeEnum_eq : sysLookupNodeEnum = «Lists::Node<SystemDeserialize::SysLookup>» := by
  decide +kernel
theorem sysCircuitNodeEnum_eq :
    sysCircuitNodeEnum = «Lists::Node<SystemDeserialize::SysCircuit>» := by decide +kernel
theorem optIdxNodeEnum_eq : optIdxNodeEnum = «Lists::Node<SystemDeserialize::OptIdx>» := by
  decide +kernel

/-- A construction of a non-generic enum carries the enum's name, in any type environment. -/
theorem instanceName_plain (types : List (String × Aiur.Generic.Ty)) (name : String)
    (args : Option (List Aiur.Generic.Ty)) (h : args.getD [] = []) :
    instanceName types name args = name := by
  simp [instanceName, h, Aiur.Generic.Instance.symbol]

end Refine
