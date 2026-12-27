/*
 * IxOS Stage 1 x86-64 Coroutine & Runtime-Stub Trampoline (`trampoline.S`)
 *
 * The SOLE indirect control-transfer boundary in the living runtime:
 *   1. `ixos_trampoline_stub_0 .. 8`: entered via direct `call rel32` from SIP `.text`
 *      through the 16-byte RX trampoline slots at `[windowBase .. windowBase + 4 KiB)`.
 *      Saves all 14 SIP GPRs onto the SIP stack (`SipFrame`, 128 bytes), reads the
 *      worker-private TLS `ixos_tls_worker` pointer (NEVER from SIP-writable memory!),
 *      switches to the worker's monitor stack, and returns `stub_id` to `worker_loop`.
 *   2. `ixos_ctx_enter(WorkerCtx *worker, uint64_t sip_rsp)`: saves worker callee-saved
 *      registers on the worker stack, switches to `sip_rsp`, restores the SIP's `SipFrame`
 *      + return `rax`, and resumes the SIP with `ret`.
 *   3. `ixos_sip_bootstrap_trampoline`: first-time entry wrapper for newly spawned SIPs;
 *      runs optional `cx_init`, invokes `entry`, and exits via `ixos_trampoline_stub_8`.
 *
 * WorkerCtx prefix layout (must match `tender.c`):
 *   offset 0: uint64_t saved_sip_rsp
 *   offset 8: uint64_t monitor_rsp
 */

    .text
    .align 16

    .macro DEFINE_STUB idx
    .globl ixos_trampoline_stub_\idx
    .type  ixos_trampoline_stub_\idx, @function
ixos_trampoline_stub_\idx:
    pushq $\idx
    jmp ixos_stub_common
    .size ixos_trampoline_stub_\idx, . - ixos_trampoline_stub_\idx
    .endm

    DEFINE_STUB 0
    DEFINE_STUB 1
    DEFINE_STUB 2
    DEFINE_STUB 3
    DEFINE_STUB 4
    DEFINE_STUB 5
    DEFINE_STUB 6
    DEFINE_STUB 7
    DEFINE_STUB 8
    DEFINE_STUB 9
    DEFINE_STUB 10
    DEFINE_STUB 11
    DEFINE_STUB 12
    DEFINE_STUB 13
    DEFINE_STUB 14
    DEFINE_STUB 15
    DEFINE_STUB 16

    .align 16
    .type ixos_stub_common, @function
ixos_stub_common:
    /* Save all 16 XMM registers (256B, unaligned-safe movdqu) + 14 GPRs (112B);
     * + stub_id + ret_rip = 384B (`SipFrame` in `tender.c`). */
    subq $256, %rsp
    movdqu %xmm0,    0(%rsp)
    movdqu %xmm1,   16(%rsp)
    movdqu %xmm2,   32(%rsp)
    movdqu %xmm3,   48(%rsp)
    movdqu %xmm4,   64(%rsp)
    movdqu %xmm5,   80(%rsp)
    movdqu %xmm6,   96(%rsp)
    movdqu %xmm7,  112(%rsp)
    movdqu %xmm8,  128(%rsp)
    movdqu %xmm9,  144(%rsp)
    movdqu %xmm10, 160(%rsp)
    movdqu %xmm11, 176(%rsp)
    movdqu %xmm12, 192(%rsp)
    movdqu %xmm13, 208(%rsp)
    movdqu %xmm14, 224(%rsp)
    movdqu %xmm15, 240(%rsp)

    pushq %r15
    pushq %r14
    pushq %r13
    pushq %r12
    pushq %rbp
    pushq %rbx
    pushq %r11
    pushq %r10
    pushq %r9
    pushq %r8
    pushq %rcx
    pushq %rdx
    pushq %rsi
    pushq %rdi

    /* Load `stub_id` into %rax before switching stacks (112 + 256 = 368). */
    movq 368(%rsp), %rax

#ifdef IXOS_NOLIBC
    /* Direct Variant-II TCB slot at %fs:16 (set via arch_prctl / CLONE_SETTLS). */
    movq %fs:16, %rcx
#else
    /* Fetch worker-private TLS `WorkerCtx *ixos_tls_worker` (PIE-safe initial-exec TLS). */
    movq ixos_tls_worker@GOTTPOFF(%rip), %rcx
    movq %fs:(%rcx), %rcx
#endif

    /* Save SIP stack pointer (`SipFrame *`) into `worker->saved_sip_rsp` (offset 0). */
    movq %rsp, 0(%rcx)

    /* Switch back to worker's monitor stack (`worker->monitor_rsp`, offset 8). */
    movq 8(%rcx), %rsp

    /* Restore worker callee-saved registers and return `stub_id` in %rax. */
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbx
    popq %rbp
    ret
    .size ixos_stub_common, . - ixos_stub_common

    .align 16
    .globl ixos_ctx_enter
    .type  ixos_ctx_enter, @function
/* uint64_t ixos_ctx_enter(WorkerCtx *worker [%rdi], uint64_t sip_rsp [%rsi]) */
ixos_ctx_enter:
    pushq %rbp
    pushq %rbx
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15

    /* Save worker monitor stack pointer at `worker->monitor_rsp` (offset 8). */
    movq %rsp, 8(%rdi)

    /* Switch onto SIP stack (`SipFrame *`). */
    movq %rsi, %rsp

    /* Restore SIP GPRs, XMM0..15, and return value (`stub_or_ret` -> %rax), then `ret`. */
    popq %rdi
    popq %rsi
    popq %rdx
    popq %rcx
    popq %r8
    popq %r9
    popq %r10
    popq %r11
    popq %rbx
    popq %rbp
    popq %r12
    popq %r13
    popq %r14
    popq %r15

    movdqu   0(%rsp), %xmm0
    movdqu  16(%rsp), %xmm1
    movdqu  32(%rsp), %xmm2
    movdqu  48(%rsp), %xmm3
    movdqu  64(%rsp), %xmm4
    movdqu  80(%rsp), %xmm5
    movdqu  96(%rsp), %xmm6
    movdqu 112(%rsp), %xmm7
    movdqu 128(%rsp), %xmm8
    movdqu 144(%rsp), %xmm9
    movdqu 160(%rsp), %xmm10
    movdqu 176(%rsp), %xmm11
    movdqu 192(%rsp), %xmm12
    movdqu 208(%rsp), %xmm13
    movdqu 224(%rsp), %xmm14
    movdqu 240(%rsp), %xmm15
    addq $256, %rsp

    popq %rax
    ret
    .size ixos_ctx_enter, . - ixos_ctx_enter

    .align 16
    .globl ixos_sip_bootstrap_trampoline
    .type  ixos_sip_bootstrap_trampoline, @function
/*
 * Initial entry point for a newly spawned SIP (`rsp` is 16-byte aligned here).
 *   %r12 = entry_addr
 *   %r13 = init_addr (0 if none)
 *   %r14 = region_base
 *   %r15 = region_base + 64 (`ctx`, exact IxCC.Rt.Layout)
 *   %rdi = region_base, %rsi..%r9 = initial spawn args a0..a4
 */
ixos_sip_bootstrap_trampoline:
    testq %r13, %r13
    jz .Lcall_entry

    /* Preserve entry arguments & initial `fuelRemaining` across `cx_init` (which zeroes `[r15-16]`). */
    pushq %rdi
    pushq %rsi
    pushq %rdx
    pushq %rcx
    pushq %r8
    pushq %r9
    movq -16(%r15), %rax
    pushq %rax
    subq $8, %rsp
    movq %r14, %rdi
    movq $65536, %rsi
    movq $65536, %rdx
    call *%r13
    addq $8, %rsp
    popq %rax
    movq %rax, -16(%r15)
    popq %r9
    popq %r8
    popq %rcx
    popq %rdx
    popq %rsi
    popq %rdi

.Lcall_entry:
    /* Call SIP entrypoint (rsp is 16-byte aligned -> callee enters with rsp % 16 == 8). */
    call *%r12

    /* Clean return from entrypoint -> invoke `ixos_exit(rax)`. */
    movq %rax, %rdi
    call ixos_trampoline_stub_8
    ud2
    .size ixos_sip_bootstrap_trampoline, . - ixos_sip_bootstrap_trampoline

    .align 16
    .globl ixos_call_ixcc_init
    .type  ixos_call_ixcc_init, @function
/* uint64_t ixos_call_ixcc_init(uint64_t fn [%rdi], uint64_t region [%rsi],
 *                              uint64_t size [%rdx], uint64_t budget [%rcx]) */
ixos_call_ixcc_init:
    pushq %rbx
    movq %rdi, %r10
    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    xorl %ecx, %ecx
    xorl %r8d, %r8d
    xorl %r9d, %r9d
    call *%r10
    popq %rbx
    ret
    .size ixos_call_ixcc_init, . - ixos_call_ixcc_init

    .align 16
    .globl ixos_call_ixcc_step
    .type  ixos_call_ixcc_step, @function
/* uint64_t ixos_call_ixcc_step(uint64_t fn [%rdi], uint64_t region [%rsi],
 *                              uint64_t state [%rdx], uint64_t event [%rcx],
 *                              uint64_t *out_word [%r8])
 * Invokes an IxCC-compiled `step : Nat -> Nat -> Nat` root with exact Driver ABI
 * (`rdi=region, rsi=state, rdx=event, rcx=r8=r9=0`), stores returned `%rdx` into
 * `*out_word`, and returns `%rax` (wrapper status: 0 = ok). */
ixos_call_ixcc_step:
    pushq %rbx
    movq %r8, %rbx
    movq %rdi, %r10
    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    xorl %ecx, %ecx
    xorl %r8d, %r8d
    xorl %r9d, %r9d
    call *%r10
    movq %rdx, 0(%rbx)
    popq %rbx
    ret
    .size ixos_call_ixcc_step, . - ixos_call_ixcc_step

    .align 16
    .globl ixos_call_ixcc_pure
    .type  ixos_call_ixcc_pure, @function
/* uint64_t ixos_call_ixcc_pure(uint64_t fn [%rdi], uint64_t region [%rsi],
 *                              const uint64_t args[4] [%rdx], uint64_t *out_word [%rcx])
 * Invokes an IxCC-compiled `.placed` root with up to 4 placed/tagged arguments in
 * `rsi, rdx, rcx, r8` (and `rdi = region`), writes returned `%rdx` (raw Lean tagged word
 * or heap pointer inside `region`) to `*out_word`, and returns `%rax` (0 = ok). */
ixos_call_ixcc_pure:
    pushq %rbx
    movq %rcx, %rbx
    movq %rdi, %r10
    movq %rdx, %r11
    movq %rsi, %rdi
    movq 0(%r11), %rsi
    movq 8(%r11), %rdx
    movq 16(%r11), %rcx
    movq 24(%r11), %r8
    xorl %r9d, %r9d
    call *%r10
    movq %rdx, 0(%rbx)
    popq %rbx
    ret
    .size ixos_call_ixcc_pure, . - ixos_call_ixcc_pure

    .section .note.GNU-stack,"",@progbits
