/*
 * Minimal x86-64 SysV ABI trampoline for self-hosted IxCC pure stage entrypoints.
 *
 * Exposes `ixos_call_ixcc_init` and `ixos_call_ixcc_pure` matching the exact IxCC
 * Driver calling convention (`rdi = region`, `rsi..r8 = args`, return status in `rax`,
 * output word in `rdx`).
 */

    .text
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
    .globl ixos_call_ixcc_pure
    .type  ixos_call_ixcc_pure, @function
/* uint64_t ixos_call_ixcc_pure(uint64_t fn [%rdi], uint64_t region [%rsi],
 *                              const uint64_t args[4] [%rdx], uint64_t *out_word [%rcx]) */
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
