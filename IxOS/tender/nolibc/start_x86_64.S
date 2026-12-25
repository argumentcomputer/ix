/*
 * Zero-libc Linux x86-64 ELF entry point (`_start`) and thread creation
 * trampoline (`ixos_nolibc_clone_thread`) for static `ixosd-native`.
 */

    .text
    .align 16
    .globl _start
    .type  _start, @function
_start:
    /* Mark deepest stack frame per SysV AMD64 ABI. */
    xorl %ebp, %ebp

    /* Linux ELF entry stack: 0(%rsp) = argc, 8(%rsp) = argv[0..]. */
    movq 0(%rsp), %r12
    leaq 8(%rsp), %r13

    /* Align stack to 16 bytes before C calls. */
    andq $-16, %rsp

    /* Initialize main thread's Variant-II TCB (%fs:0) before any C code uses errno/TLS. */
    call ixos_nolibc_init_main_tls

    /* Invoke main(argc [%rdi], argv [%rsi]). */
    movq %r12, %rdi
    movq %r13, %rsi
    call main

    /* Exit entire thread group with main's return code via SYS_exit_group(231). */
    movslq %eax, %rdi
    movl $231, %eax
    syscall
    ud2
    .size _start, . - _start

    .align 16
    .globl ixos_nolibc_clone_thread
    .type  ixos_nolibc_clone_thread, @function
/*
 * long ixos_nolibc_clone_thread(uint64_t flags,        %rdi
 *                               void    *child_stack,  %rsi
 *                               int32_t *ptid,         %rdx
 *                               int32_t *ctid,         %rcx -> %r10 for SYS_clone
 *                               void    *newtls,       %r8
 *                               void (*tramp)(void *), %r9
 *                               void    *arg);         8(%rsp)
 */
ixos_nolibc_clone_thread:
    /* Read 7th argument (`arg`) from caller's stack frame. */
    movq 8(%rsp), %r11

    /* Align `child_stack` down to 16 bytes and spill (tramp, arg) for the child. */
    andq $-16, %rsi
    subq $16, %rsi
    movq %r9,  0(%rsi)
    movq %r11, 8(%rsi)

    /* Linux x86-64 SYS_clone(56): flags=%rdi, newsp=%rsi, ptid=%rdx, ctid=%r10, tls=%r8. */
    movq %rcx, %r10
    movl $56, %eax
    syscall

    testq %rax, %rax
    jnz .Lclone_parent

    /* Child thread starts here (%rax == 0, %rsp == child_stack, 16-byte aligned). */
    xorl %ebp, %ebp
    popq %rax
    popq %rdi
    /* %rsp is 16-byte aligned prior to calling tramp(arg). */
    call *%rax

    /* Fallback if tramp ever returns: SYS_exit(60) with status 0. */
    movl $60, %eax
    xorl %edi, %edi
    syscall
    ud2

.Lclone_parent:
    ret
    .size ixos_nolibc_clone_thread, . - ixos_nolibc_clone_thread

    .section .note.GNU-stack,"",@progbits
