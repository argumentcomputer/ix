import IxCCTests.Own.Plain.HeapTests
import IxCCTests.Own.Plain.PlainTests
import IxCCTests.Own.Plain.CheckedTests
import IxCCTests.Own.Plain.CandidateTests
import IxCCTests.Own.Plain.ArrLayoutRepairTests
import IxCCTests.Own.Plain.CheckedRawTests
import IxCCTests.Own.Plain.ContractTests
import IxCCTests.Own.Plain.UniqTests
import IxCCTests.Own.Plain.ArrayReuseTests
import IxCCTests.Own.Plain.NatRawTests
import IxCCTests.Own.Plain.SpaceBoundTests
import IxCCTests.Own.Plain.TailAssocTests
import IxCCTests.Own.Plain.UnboxReturnTests
import IxCCTests.Own.Plain.ArityRaiseTests
import IxCCTests.Own.Plain.OneGateTests
import IxCCTests.Own.Plain.CopyGateTests
import IxCCTests.Own.Plain.NatCellsOwnTests
import IxCCTests.Own.Plain.NatCtorFreeTests
import IxCCTests.Own.Plain.ModeLoweringTests

/-! Explicit aggregate of the preserved pure ownership/checker controls.
The compiled runtime has its own narrow Main → Runtime entry point. -/
