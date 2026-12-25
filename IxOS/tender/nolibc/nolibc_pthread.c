/*
 * Zero-libc freestanding Linux x86-64 threading, TLS, futex synchronization,
 * CPU affinity, and `sysconf` implementation for static `ixosd-native`.
 */

/* Prevent GCC's freestanding <limits.h> from #include_next'ing glibc under -nostdinc. */
#ifndef _LIBC_LIMITS_H_
#define _LIBC_LIMITS_H_ 1
#endif

#include "nolibc_sys.h"

#define IXOS_DEFAULT_STACK_SIZE ((size_t)(2u * 1024u * 1024u))
#define IXOS_MIN_STACK_SIZE     ((size_t)(64u * 1024u))
#define IXOS_PAGE_SIZE          ((size_t)4096u)

extern long ixos_nolibc_clone_thread(uint64_t flags,
                                     void    *child_stack,
                                     int32_t *ptid,
                                     int32_t *ctid,
                                     void    *newtls,
                                     void   (*tramp)(void *),
                                     void    *arg);

void ixos_nolibc_init_main_tls(void);

static _Alignas(64) NolibcTcb g_main_tcb;

void ixos_nolibc_init_main_tls(void) {
    g_main_tcb.self        = &g_main_tcb;
    g_main_tcb.errno_val   = 0;
    g_main_tcb._pad0       = 0;
    g_main_tcb.worker_slot = NULL;
    g_main_tcb.tid         = (int32_t)ixos_sys0(SYS_gettid);
    g_main_tcb.tid_futex   = 1;
    g_main_tcb.stack_base  = NULL;
    g_main_tcb.stack_len   = 0;
    g_main_tcb.ret_val     = NULL;
    g_main_tcb._pad1       = 0;
    (void)ixos_sys2(SYS_arch_prctl, ARCH_SET_FS, (long)&g_main_tcb);
}

/* ===================== Futex Mutex (Drepper 3-state) ===================== */

int pthread_mutex_init(pthread_mutex_t *m, const pthread_mutexattr_t *attr) {
    (void)attr;
    if (!m) {
        return EINVAL;
    }
    __atomic_store_n(&m->state, 0, __ATOMIC_RELAXED);
    return 0;
}

int pthread_mutex_lock(pthread_mutex_t *m) {
    if (!m) {
        return EINVAL;
    }
    int32_t expected = 0;
    if (__atomic_compare_exchange_n(&m->state, &expected, 1, false,
                                    __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {
        return 0;
    }
    int32_t prev = expected;
    if (prev != 2) {
        prev = __atomic_exchange_n(&m->state, 2, __ATOMIC_ACQUIRE);
    }
    while (prev != 0) {
        (void)ixos_sys4(SYS_futex, (long)&m->state, FUTEX_WAIT_PRIVATE, 2, 0);
        prev = __atomic_exchange_n(&m->state, 2, __ATOMIC_ACQUIRE);
    }
    return 0;
}

int pthread_mutex_unlock(pthread_mutex_t *m) {
    if (!m) {
        return EINVAL;
    }
    if (__atomic_fetch_sub(&m->state, 1, __ATOMIC_RELEASE) != 1) {
        __atomic_store_n(&m->state, 0, __ATOMIC_RELEASE);
        (void)ixos_sys4(SYS_futex, (long)&m->state, FUTEX_WAKE_PRIVATE, 1, 0);
    }
    return 0;
}

/* ===================== Futex Condition Variable ===================== */

int pthread_cond_init(pthread_cond_t *cv, const pthread_condattr_t *attr) {
    (void)attr;
    if (!cv) {
        return EINVAL;
    }
    __atomic_store_n(&cv->seq, 0u, __ATOMIC_RELAXED);
    return 0;
}

int pthread_cond_wait(pthread_cond_t *cv, pthread_mutex_t *m) {
    if (!cv || !m) {
        return EINVAL;
    }
    uint32_t seq = __atomic_load_n(&cv->seq, __ATOMIC_ACQUIRE);
    pthread_mutex_unlock(m);
    (void)ixos_sys4(SYS_futex, (long)&cv->seq, FUTEX_WAIT_PRIVATE, (long)(unsigned long)seq, 0);
    pthread_mutex_lock(m);
    return 0;
}

int pthread_cond_signal(pthread_cond_t *cv) {
    if (!cv) {
        return EINVAL;
    }
    __atomic_fetch_add(&cv->seq, 1u, __ATOMIC_RELEASE);
    (void)ixos_sys4(SYS_futex, (long)&cv->seq, FUTEX_WAKE_PRIVATE, 1, 0);
    return 0;
}

int pthread_cond_broadcast(pthread_cond_t *cv) {
    if (!cv) {
        return EINVAL;
    }
    __atomic_fetch_add(&cv->seq, 1u, __ATOMIC_RELEASE);
    (void)ixos_sys4(SYS_futex, (long)&cv->seq, FUTEX_WAKE_PRIVATE, 0x7fffffffL, 0);
    return 0;
}

/* ===================== Thread Attributes ===================== */

static int normalize_stack_size(size_t requested, size_t *out) {
    if (requested > (SIZE_MAX - (2u * IXOS_PAGE_SIZE))) {
        return EINVAL;
    }
    size_t sz = requested;
    if (sz < IXOS_MIN_STACK_SIZE) {
        sz = IXOS_MIN_STACK_SIZE;
    }
    sz = (sz + (IXOS_PAGE_SIZE - 1u)) & ~(IXOS_PAGE_SIZE - 1u);
    *out = sz;
    return 0;
}

int pthread_attr_init(pthread_attr_t *attr) {
    if (!attr) {
        return EINVAL;
    }
    attr->stack_size = IXOS_DEFAULT_STACK_SIZE;
    return 0;
}

int pthread_attr_destroy(pthread_attr_t *attr) {
    if (!attr) {
        return EINVAL;
    }
    attr->stack_size = 0;
    return 0;
}

int pthread_attr_setstacksize(pthread_attr_t *attr, size_t stacksize) {
    if (!attr) {
        return EINVAL;
    }
    size_t normalized = 0;
    int err = normalize_stack_size(stacksize, &normalized);
    if (err != 0) {
        return err;
    }
    attr->stack_size = normalized;
    return 0;
}

/* ===================== Thread Creation, Join & Self ===================== */

typedef struct {
    void     *(*fn)(void *);
    void       *arg;
    NolibcTcb  *tcb;
} ThreadStartArgs;

static void thread_trampoline(void *raw_arg) {
    ThreadStartArgs *sa = (ThreadStartArgs *)raw_arg;
    void *(*fn)(void *) = sa->fn;
    void *fn_arg        = sa->arg;
    NolibcTcb *tcb      = sa->tcb;

    void *rv = fn(fn_arg);
    __atomic_store_n(&tcb->ret_val, rv, __ATOMIC_RELEASE);

    ixos_sys1(SYS_exit, 0);
    for (;;) {
        __asm__ volatile("ud2");
    }
}

int pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                   void *(*start_routine)(void *), void *arg) {
    if (!thread || !start_routine) {
        return EINVAL;
    }

    size_t stack_size = IXOS_DEFAULT_STACK_SIZE;
    if (attr) {
        int err = normalize_stack_size(attr->stack_size, &stack_size);
        if (err != 0) {
            return err;
        }
    }

    size_t total = stack_size + IXOS_PAGE_SIZE;
    long map_ret = ixos_sys6(SYS_mmap, 0, (long)total,
                             PROT_READ | PROT_WRITE,
                             MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if ((unsigned long)map_ret >= (unsigned long)-4095L) {
        return (int)(-map_ret);
    }
    void *mem = (void *)map_ret;

    long mp_ret = ixos_sys3(SYS_mprotect, (long)mem, (long)IXOS_PAGE_SIZE, PROT_NONE);
    if (mp_ret < 0 && mp_ret >= -4095L) {
        (void)ixos_sys2(SYS_munmap, (long)mem, (long)total);
        return (int)(-mp_ret);
    }

    /* Layout at top of mapping:
     *   [mem, mem + 4096)          : PROT_NONE guard page
     *   [mem + 4096, child_stack)  : usable thread stack (16-byte aligned top)
     *   [start_args, tcb)          : ThreadStartArgs (16-byte aligned)
     *   [tcb, mem + total)         : 64-byte aligned NolibcTcb
     */
    uintptr_t top       = (uintptr_t)mem + total;
    uintptr_t tcb_addr  = (top - sizeof(NolibcTcb)) & ~(uintptr_t)63u;
    uintptr_t args_addr = (tcb_addr - sizeof(ThreadStartArgs)) & ~(uintptr_t)15u;

    NolibcTcb *tcb              = (NolibcTcb *)tcb_addr;
    ThreadStartArgs *start_args = (ThreadStartArgs *)args_addr;
    void *child_stack           = (void *)args_addr;

    tcb->self        = tcb;
    tcb->errno_val   = 0;
    tcb->_pad0       = 0;
    tcb->worker_slot = NULL;
    tcb->tid         = 0;
    tcb->tid_futex   = 1;
    tcb->stack_base  = mem;
    tcb->stack_len   = total;
    tcb->ret_val     = NULL;
    tcb->_pad1       = 0;

    start_args->fn  = start_routine;
    start_args->arg = arg;
    start_args->tcb = tcb;

    *thread = tcb;

    uint64_t clone_flags = CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND |
                           CLONE_THREAD | CLONE_SYSVSEM | CLONE_SETTLS |
                           CLONE_PARENT_SETTID | CLONE_CHILD_CLEARTID;

    long rc = ixos_nolibc_clone_thread(clone_flags,
                                       child_stack,
                                       &tcb->tid,
                                       &tcb->tid_futex,
                                       tcb,
                                       thread_trampoline,
                                       start_args);
    if (rc < 0) {
        *thread = NULL;
        (void)ixos_sys2(SYS_munmap, (long)mem, (long)total);
        return (rc >= -4095L) ? (int)(-rc) : EAGAIN;
    }

    return 0;
}

int pthread_join(pthread_t thread, void **retval) {
    if (!thread) {
        return EINVAL;
    }
    int32_t v;
    /* CLONE_CHILD_CLEARTID wakes using non-private FUTEX_WAKE, so wait with FUTEX_WAIT. */
    while ((v = __atomic_load_n(&thread->tid_futex, __ATOMIC_ACQUIRE)) != 0) {
        (void)ixos_sys4(SYS_futex, (long)&thread->tid_futex, FUTEX_WAIT, (long)v, 0);
    }
    if (retval) {
        *retval = __atomic_load_n(&thread->ret_val, __ATOMIC_ACQUIRE);
    }
    if (thread->stack_base && thread->stack_len) {
        (void)ixos_sys2(SYS_munmap, (long)thread->stack_base, (long)thread->stack_len);
    }
    return 0;
}

pthread_t pthread_self(void) {
    return ixos_nolibc_tcb_self();
}

/* ===================== CPU Affinity & sysconf ===================== */

int pthread_setaffinity_np(pthread_t thread, size_t cpusetsize, const cpu_set_t *cpuset) {
    if (!thread) {
        return ESRCH;
    }
    if (!cpuset || cpusetsize == 0) {
        return EINVAL;
    }
    int32_t tid = __atomic_load_n(&thread->tid, __ATOMIC_ACQUIRE);
    long r = ixos_sys3(SYS_sched_setaffinity, (long)tid, (long)cpusetsize, (long)cpuset);
    if (r < 0) {
        return (r >= -4095L) ? (int)(-r) : EINVAL;
    }
    return 0;
}

static long popcount_u64(uint64_t x) {
#ifdef __POPCNT__
    return (long)__builtin_popcountll(x);
#else
    x = x - ((x >> 1) & 0x5555555555555555ULL);
    x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
    x = (x + (x >> 4)) & 0x0f0f0f0f0f0f0f0fULL;
    return (long)((x * 0x0101010101010101ULL) >> 56);
#endif
}

long sysconf(int name) {
    if (name == _SC_NPROCESSORS_ONLN) {
        cpu_set_t set;
        CPU_ZERO(&set);
        long r = ixos_sys3(SYS_sched_getaffinity, 0, (long)sizeof(cpu_set_t), (long)&set);
        if (r < 0) {
            return 1;
        }
        long count = 0;
        for (size_t i = 0; i < 16; i++) {
            count += popcount_u64(set.bits[i]);
        }
        return count > 0 ? count : 1;
    }
    errno = EINVAL;
    return -1;
}
