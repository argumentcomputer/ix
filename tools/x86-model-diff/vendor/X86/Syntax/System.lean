-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.General

/-! Saved state and system instructions. -/

@[expose] public section
namespace X86.Insn

/-! ## Managing x87 and vector state -/

/-- All but `xsave` may skip state that is initial. `xsaveopt` may skip state unchanged since it
was restored, `xsavec` packs the area, and `xsaves`, for the kernel, does both. -/
inductive SaveOp | xsave | xsaveopt | xsavec | xsaves
  deriving DecidableEq

inductive RestoreOp | xrstor | xrstors
  deriving DecidableEq

/-- `pointers` is the width of the two x87 pointers in memory. EDX:EAX selects the groups of
registers that `xsave` and `xrstor` act on. -/
inductive StateInstr
  | ldmxcsr (src : Address)
  | vldmxcsr (src : Address)
  | stmxcsr (dst : Address)
  | vstmxcsr (dst : Address)
  | vzeroupper | vzeroall | emms
  | fxsave (pointers : Size32Up) (dst : Address)
  | fxrstor (pointers : Size32Up) (src : Address)
  | xsave (op : SaveOp) (pointers : Size32Up) (dst : Address)
  | xrstor (op : RestoreOp) (pointers : Size32Up) (src : Address)
  | xgetbv | xsetbv

/-! ## System instructions that user code may be allowed to run, and RSM -/

inductive RandomOp | rdrand | rdseed

inductive SystemInstr
  | cpuid | rdtsc | rdtscp | rdpmc | rdpru | rdpkru | wrpkru
  | rdpid (dst : Gpr)
  | random (op : RandomOp) (size : Size16Up) (dst : Gpr)
  | smsw (dst : RegMem16)
  | sgdt (size : Size16Up) (dst : Address)
  | sidt (size : Size16Up) (dst : Address)
  | sldt (dst : RegMem16)
  | str (dst : RegMem16)
  | urdmsr (dst : Gpr) (index : RegImm .b64)
  | uwrmsr (index : RegImm .b64) (src : Gpr)
  | ptwrite (size : Size32Up) (src : RegMem size.size)
  | rsm

/-! ## Instructions that run only at privilege level 0 -/

inductive Privileged
  | sysret (size : Size32Up)
  | sysexit (size : Size32Up)
  | erets | eretu | swapgs | clac | stac | hlt
  | movToCr (cr : ControlReg) (src : Gpr)
  | movFromCr (dst : Gpr) (cr : ControlReg)
  | movToDr (dr : Bits 3) (src : Gpr)
  | movFromDr (dst : Gpr) (dr : Bits 3)
  | lmsw (src : RegMem .b16)
  | clts | rdmsr | wrmsr | wrmsrns | rdmsrlist | wrmsrlist
  | rdmsrImm (dst : Gpr) (index : Bits 32)
  | wrmsrnsImm (index : Bits 32) (src : Gpr)
  | lgdt (size : Size16Up) (src : Address)
  | lidt (size : Size16Up) (src : Address)
  | lldt (selector : RegMem .b16)
  | ltr (selector : RegMem .b16)
  | lkgs (selector : RegMem .b16)
  | invlpg (target : Address)
  | invlpga (addressSize : Size16Up)
  | invlpgb (addressSize : Size16Up)
  | tlbsync
  | invpcid (kind : Gpr) (descriptor : Address)
  | invd | wbinvd | wbnoinvd | repneWbinvd | hreset

/-! ## Waiting -/

inductive WaitInstr
  | monitor (seg : Seg) (addressSize : Size16Up)
  | monitorx (seg : Seg) (addressSize : Size16Up)
  | umonitor (seg : Seg) (addressSize : Size16Up) (address : Gpr)
  | mwait | mwaitx
  | tpause (control : Gpr)
  | umwait (control : Gpr)

/-! ## Transactions -/

inductive TsxInstr
  | xbegin (offset : Bits 64)
  | xabort (reason : Bits 8)
  | xend | xtest | xsusldtrk | xresldtrk

/-! ## Control-flow enforcement -/

inductive CetInstr
  | endbr32 | endbr64
  | rdssp (size : Size32Up) (dst : Gpr)
  | incssp (size : Size32Up) (count : Gpr)
  | rstorssp (token : Address)
  | saveprevssp
  | wrss (size : Size32Up) (dst : Address) (src : Gpr)
  | wruss (size : Size32Up) (dst : Address) (src : Gpr)
  | setssbsy
  | clrssbsy (token : Address)

/-! ## User interrupts -/

inductive UintrInstr
  | clui | stui | testui | uiret
  | senduipi (index : Gpr)

/-! ## Virtual machines -/

/-- A `pointer` holds the physical address of a page. -/
inductive VmxOp
  | vmxon (pointer : Address)
  | vmclear (pointer : Address)
  | vmptrld (pointer : Address)
  | vmptrst (dst : Address)
  | vmread (size : Size32Up) (dst : RegMem size.size) (field : Gpr)
  | vmwrite (size : Size32Up) (field : Gpr) (src : RegMem size.size)
  | invept (kind : Gpr) (descriptor : Address)
  | invvpid (kind : Gpr) (descriptor : Address)
  | vmxoff | vmlaunch | vmresume | vmcall | vmfunc | enclv | seamcall | seamops | seamret

/-- VMRUN, VMLOAD and VMSAVE find the VMCB's physical address in RAX. -/
inductive SvmOp
  | vmrun (addressSize : Size16Up)
  | vmload (addressSize : Size16Up)
  | vmsave (addressSize : Size16Up)
  | vmmcall | stgi | clgi | skinit

/-! ## Enclaves, trusted launch, memory encryption and wrapped keys -/

/-- Instructions on the table of page owners. -/
inductive SnpOp | rmpadjust | rmpquery | rmpread | rmpupdate | psmash

inductive KeyLockerOp
  | loadiwkey (first second : VReg)
  | encodekey128 | encodekey256
  | aesenc128kl | aesdec128kl | aesenc256kl | aesdec256kl
  | aesencwide128kl | aesdecwide128kl | aesencwide256kl | aesdecwide256kl

/-- `snp` and `keyLocker` omit the operands that are never used. -/
inductive Confidential
  | encls | enclu | getsec | pconfig | pbndkb | tdcall
  | snp (op : SnpOp)
  | pvalidate (seg : Seg) (addressSize : Size16Up)
  | keyLocker (op : KeyLockerOp)

end X86.Insn
