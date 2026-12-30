"""Names the hand-written Lean environment supplies, and how generated code refers to them.

Every entry here must exist in `bugfinders/KrakenSDM/Isa.lean` or `bugfinders/KrakenSDM/Env.lean`;
if one does not, the generated code fails to elaborate. Every entry is part of the trusted base (see
`TRUST.md`).
"""

from __future__ import annotations

# Architectural state read as `(← X)` and written as `X_write v` (all in `Env.lean`).
STATE = frozenset(
    [f"R{i}" for i in range(8, 32)]
    + ["RAX", "RCX", "RDX", "RBX", "RSP", "RBP", "RSI", "RDI"]
    + ["AL", "CL", "DL", "BL", "AH", "CH", "DH", "BH", "SPL", "BPL", "SIL", "DIL", "AX", "DX"]
    + ["RIP", "RFLAGS", "CR0", "CR3", "CR4", "IA32_EFER", "XCR0", "MXCSR", "CPL"]
    + ["CS", "DS", "SS", "ES", "FS", "GS", "Next_IP", "Branch_Taken", "Default_Error_Code", "SSP"]
    + ["Repeat_String_Operation"]
    + ["Config::Feature_4G_Limit_Treated_As_Flat_Segment", "Config::Feature_LAM_Moffs_Displacement", "Config::MODEP5", "CPUID_LA57", "CPUID_LAM", "CPUID_APX_F", "CPUID_LASS", "CPUID_SHA", "CPUID_ADX", "CPUID_BMI2", "CPUID_BMI1", "CPUID_LZCNT", "CPUID_AESNI", "CPUID_VAES", "CPUID_AVX512_FP16", "FEATURE_CONFIG"]
)

# Register files: read as `(← X i)`, written as `X_write i v`.
STATE_ARRAYS = frozenset(["ZMM", "IA32_CET", "K"])

# Parameterised types the environment supplies (`Env.lean`), emitted without their arguments: the
# spec's IEEE 754 library (`UFloat(E, N)`, `RoundingContext(E, N)`), which it does not publish. As
# with `Bits(N)`, the format is a run-time field of the value, checked where it matters.
PARAMETERISED_TYPES = frozenset(["UFloat", "RoundingContext"])

# Pure standard-library functions, by the name the spec calls them, to their Lean name.
PURE = {
    "Sign_Extend": "Isa.Sign_Extend",
    "Zero_Extend": "Isa.Zero_Extend",
    "Signed": "Isa.Signed",
    "Unsigned": "Isa.Unsigned",
    "Is_Zero": "Isa.Is_Zero",
    "Is_All_Ones": "Isa.Is_All_Ones",
    "Is_Parity_Even": "Isa.Is_Parity_Even",
    "All_Ones": "Isa.All_Ones",
    "Zero": "Isa.Zero",
    "Min": "Isa.Min",
    "Max": "Isa.Max",
    "Bit": "Isa.Bit",
    # `PSHUFD`/`PSHUFB`'s index width; the spec calls them on powers of two only (`Isa.Log2`).
    "Log2": "Isa.Log2",
    # The unpack operations (`PUNPCKL*`/`PUNPCKH*`): even lanes from the first source.
    "Is_Even": "Isa.Is_Even",
    "Integer::Align_Down": "Isa.Align_Down",
    # `DIV`, `IDIV`: integer division rounding towards zero, and its remainder.
    "Truncated_Divide": "Isa.Truncated_Divide",
    "Truncated_Remainder": "Isa.Truncated_Remainder",
    # The shifts and rotations (the shift family and the SHA helpers).
    "Shift_Left_Logical": "Isa.Shift_Left_Logical",
    "Shift_Right_Logical": "Isa.Shift_Right_Logical",
    "Shift_Right_Arithmetic": "Isa.Shift_Right_Arithmetic",
    "Rotate_Left": "Isa.Rotate_Left",
    "Rotate_Right": "Isa.Rotate_Right",
    # EVEX: the masked vector memory accesses (`Masked_Vector_Mem_Read`/`Write`); also `TZCNT`,
    # `LZCNT`, `BSF`, `BSR`, and `POPCNT` (`Count_Set_Bits`).
    "Count_Trailing_Zero_Bits": "Isa.Count_Trailing_Zero_Bits",
    "Count_Leading_Zero_Bits": "Isa.Count_Leading_Zero_Bits",
    "Count_Set_Bits": "Isa.Count_Set_Bits",
    # `BT*` with a memory operand and a register offset (`Calculate_Bit_Offset`).
    "Bits::Align_Down": "Isa.Bits_Align_Down",
    "Repeat": "Isa.Repeat",
    # The spec's IEEE 754 library, which it does not publish (`Env.lean`, "Floating point").
    "Rounding_Mode_RNE": "Rounding_Mode.RNE",
    "Rounding_Mode_RTN": "Rounding_Mode.RTN",
    "Rounding_Mode_RTP": "Rounding_Mode.RTP",
    "Rounding_Mode_RTZ": "Rounding_Mode.RTZ",
    "PFloatUnpack": "PFloatUnpack",
    "ContextZero": "ContextZero",
    "FP::Pack": "UFloat.pack",
    "UFloatIsNaN": "UFloatIsNaN",
    "UFloatIsSNaN": "UFloatIsSNaN",
    "UFloatIsInfinite": "UFloatIsInfinite",
    "UFloatIsZero": "UFloatIsZero",
    "UFloatIsSubnormal": "UFloatIsSubnormal",
    "UFloatIsInexact": "UFloatIsInexact",
}

# Spec functions replaced by hand-written Lean (in `Env.lean`); generated code calls them like any
# other monadic function. The spec's own definitions of these are not translated.
OVERRIDES = {
    # The memory cut: the spec's `Logical_Mem_Read`/`Write` and
    # `Translate_Logical_To_Linear` are translated; paging and physical memory are not.
    "Translate_Linear_To_Physical": "Translate_Linear_To_Physical",
    "Physical_Mem_Read": "Physical_Mem_Read",
    "Physical_Mem_Write": "Physical_Mem_Write",
    # Data breakpoints are not modelled; these fail if a breakpoint is enabled.
    "Check_Data_Read_Breakpoint": "Check_Data_Read_Breakpoint",
    "Check_Data_Write_Breakpoint": "Check_Data_Write_Breakpoint",
    "Unimplemented_Feature": "Unimplemented_Feature",
    # Locked accesses (GAP-3) are not modelled; these fail.
    "Check_UC_Lock": "Check_UC_Lock",
    "Check_Split_Lock": "Check_Split_Lock",
    "Check_Bus_Lock_Trap": "Check_Bus_Lock_Trap",
    "Mem_Fetch": "Mem_Fetch",
    "Unreachable": "Isa.unreachable",
    # CET (shadow stacks, indirect-branch tracking), reached only when `CR4.CET` is set: the
    # environment does not model it, and these fail.
    "CET::Check_Return_RIP": "cet_Check_Return_RIP",
    "CET::Shadow_Stack_Push": "cet_Shadow_Stack_Push",
    "CET::Set_Tracker_Status": "cet_Set_Tracker_Status",
    # Debug-trap state is not modelled. `FP::Check_Exceptions` clears it only on the way to raising
    # an unmasked SIMD floating-point exception; this fails.
    "Clear_Debug_Traps": "Clear_Debug_Traps",
    # The spec's IEEE 754 library, which it does not publish (`Env.lean`, "Floating point"): binary32
    # with round-to-nearest-even and no flushing; anything else fails, and so do `UFloatMul` and
    # `UFloatDiv`.
    "IEEE754Context": "IEEE754Context",
    "PFloat": "pfloatOf",
    "UFloatRound": "UFloatRound",
    "UFloatAdd": "UFloatAdd",
    "UFloatSub": "UFloatSub",
    "UFloatMul": "UFloatMul",
    "UFloatDiv": "UFloatDiv",
    # The spec's own code, except that the half-precision bits `MXCSR.DAZ16`/`FTZ16`, whose
    # positions it does not publish, fail.
    "FP::Get_DAZ": "FP_Get_DAZ",
    "FP::Get_FTZ": "FP_Get_FTZ",
    # Published as a signature only: how many iterations of a `rep` string instruction one step runs.
    "Get_Repeat_String_Stride": "Get_Repeat_String_Stride",
}

# What the unpublished code of an override uses, from its `<definition>` metadata, so that a form's
# metadata naming them is accounted for (`check_metadata`).
OVERRIDE_USES = {
    "Get_Repeat_String_Stride": {"Unimplemented_Feature", "RDI", "RSI", "RIP", "RFLAGS", "IA32_MISC_ENABLE",
                                 "Repeat_String_RF_Pending", "Repeat_String_RF_Pending_RIP",
                                 "Repeat_String_Operation"},
}

# Variables a form's code may use without defining them: the decoder's outputs. Each is bound at
# the start of a form from the `Decode` argument via `Decode.v_<name>` in `Env.lean`.
FORM_VARS = ("ip", "context", "mod", "reg", "rm", "opcode", "operand_size", "address_size", "stack_address_size")

# Forms whose operand size in 64-bit mode is 64 without REX.W: the SDM's "d64" (push, pop) and "f64"
# (near branches) opcode attributes (Volume 2, Appendix A.2.5), which the spec's metadata does not
# carry. The decoder gives such a form 64 where the prefixes would give 32. The forms with a fixed
# `encoding-size` of 64 (`CALL_NEAR_RELBRd`, `JMP_RELBRd`, ...) need no entry.
DEFAULT64 = frozenset(["PUSH_IMMb", "PUSH_IMMz", "PUSH_GPRv_50_0", "PUSH_GPRv_50_1", "PUSH_GPRv_FFr6",
                       "PUSH_MEMv", "POP_GPRv_58_0", "POP_GPRv_58_1", "POP_GPRv_8F", "POP_MEMv",
                       "CALL_NEAR_GPRv", "CALL_NEAR_MEMv", "JMP_GPRv", "JMP_MEMv", "RET_NEAR"])

# The `<exception_condition>` names a form may list. Each maps to `cond_<name>` in `Env.lean`, a
# monadic function of the instruction context returning whether the fault is raised. The spec does
# not publish their code, but a form's `<callee>` and `<var-used>` metadata covers it; each entry
# lists the functions and variables that code uses, and the translator checks that every name in
# the metadata is used by the form's own code or by one of its conditions (`check_metadata`).
EXCEPTION_CONDITIONS = {
    "LockPrefix": ({"Report_Invalid_Opcode"}, set()),
    "REP_Not0": ({"Report_Invalid_Opcode"}, set()),
    "CR4_OSFXSR_0": ({"Report_Invalid_Opcode"}, {"CR4"}),
    "CR0_EM_1": ({"Report_Invalid_Opcode"}, {"CR0"}),
    "CR0_TS_1": ({"Report_Not_Available_Exception"}, {"CR0"}),
    # Form selectors: the `MOVSX`/`MOVZX` word forms are split by operand size, each raising #UD when
    # REX.W (named after XED's VEX_W) or the operand-size prefix says another form applies.
    "VEX_W_0": ({"Report_Invalid_Opcode"}, set()),
    "VEX_W_1": ({"Report_Invalid_Opcode"}, set()),
    # `MULX` raises #UD when `VEX.L` is 1, as its decode check does.
    "VEX_L_1": ({"Report_Invalid_Opcode"}, set()),
    "OSZ_Prefix": ({"Report_Invalid_Opcode"}, set()),
    # Processor features: #UD without the extension.
    "CPUID(ADX)": ({"Report_Invalid_Opcode"}, {"CPUID_ADX"}),
    "CPUID(SHA)": ({"Report_Invalid_Opcode"}, {"CPUID_SHA"}),
    "CPUID(BMI2)": ({"Report_Invalid_Opcode"}, {"CPUID_BMI2"}),
    "CPUID(AESNI)": ({"Report_Invalid_Opcode"}, {"CPUID_AESNI"}),
    "CPUID(VAES)": ({"Report_Invalid_Opcode"}, {"CPUID_VAES"}),
    "AES_Disabled_In_MSR": ({"Report_Invalid_Opcode"}, {"FEATURE_CONFIG"}),
    # VEX forms: #UD in real-address or virtual-8086 mode, and unless the operating system has
    # enabled XSAVE (`CR4.OSXSAVE`) and the AVX state (`XCR0.AVX`, and `XCR0.SSE` with it).
    "ModeRealOrVirtual": ({"Report_Invalid_Opcode", "Current_Mode"}, {"Real_Address_Mode", "Virtual_8086_Mode"}),
    "CR4_OSXSAVE_0": ({"Report_Invalid_Opcode"}, {"CR4"}),
    "XCR0_AVX_0": ({"Report_Invalid_Opcode"}, {"XCR0"}),
}

# Fault mnemonics used in `<exception_fault>`, to exception vectors.
FAULT_VECTORS = {"#UD": 6, "#NM": 7, "#SS": 12, "#GP": 13, "#PF": 14, "#AC": 17}

# Types that the environment uses directly, so they are generated even if no code reaches them.
# Spec functions translated even if no form reaches them: the parts of instruction decoding the
# spec publishes, which `Statement.lean` runs before the form.
ROOT_FUNCTIONS = ("Decode_Prefixes",)

ROOT_TYPES = ("Segment", "Instruction_Context", "Exception_Info", "Memory_Access_Type",
              "Memory_Alignment_Type", "Memory_Type")
