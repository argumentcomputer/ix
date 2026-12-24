#ifndef IXOS_ABI_H
#define IXOS_ABI_H

#include <stdint.h>

/*
 * IxOS Living-Runtime SIP ABI (Stage 1)
 *
 * Every SIP executes with:
 *   - rdi = region_base (initial 64 KiB ctx slab)
 *   - r15 = ctx = region_base + 64 (exact IxCC.Rt.Layout compatibility)
 *   - rsi..r9 = up to 5 initial u64 spawn arguments
 *   - zero `syscall` instructions and zero indirect calls inside SIP `.text`;
 *     all runtime interactions go through direct `call rel32` to the 9 stubs below.
 */

#define IXOS_MSG_INLINE_WORD 0ULL
#define IXOS_MSG_FROZEN      1ULL
#define IXOS_MSG_OWNED       2ULL

#define IXOS_IO_READ       0ULL
#define IXOS_IO_WRITE      1ULL
#define IXOS_IO_CLOCK      2ULL
#define IXOS_IO_WRITE_RAW  3ULL
#define IXOS_IO_READ_STORE 4ULL

#define IXOS_SPAWN_ARG_WORD      0ULL
#define IXOS_SPAWN_ARG_FROZEN    1ULL
#define IXOS_SPAWN_ARG_OWNED     2ULL
#define IXOS_SPAWN_ARG_CHAN_SEND 3ULL
#define IXOS_SPAWN_ARG_CHAN_RECV 4ULL

struct ixos_msg {
    uint64_t kind;   /* IXOS_MSG_INLINE_WORD / FROZEN / OWNED */
    uint64_t value;  /* inline word OR zero-copy pointer (base + offset) */
    uint64_t handle; /* 0 for inline, arena_id for frozen, slab_id for owned */
};

/* Flat 64-byte typed spawn argument matching IxOS.SpawnArg (MonitorState.step .spawnEntry). */
struct ixos_spawn_arg {
    uint64_t kind;         /* IXOS_SPAWN_ARG_* (0..4) */
    uint64_t arg0;         /* value / arena_id / slab_base / chan_id */
    uint64_t offset;       /* byte offset (frozen / owned) */
    uint64_t cls;          /* receiver size class (owned) */
    uint64_t type_addr[4]; /* 256-bit Ixon typeAddr */
};

/* The 15 fixed runtime service stubs (StubId 0..14 in IxOS.Format). */
extern void    ixos_yield(void);
extern void   *ixos_slab_alloc(uint64_t size_class);
extern int64_t ixos_slab_free(void *slab_base);
extern int64_t ixos_ipc_send(uint64_t chan_id, uint64_t kind, uint64_t arg0,
                             uint64_t offset, const uint64_t type_addr[4]);
extern int64_t ixos_ipc_recv(uint64_t chan_id, uint64_t recv_cls,
                             struct ixos_msg *out_msg);
extern int64_t ixos_freeze_arena(void *slab_base, const uint64_t type_addr[4]);
extern int64_t ixos_drop_arena(uint64_t arena_id);
extern int64_t ixos_io(uint64_t op, uint64_t fd, const void *buf, uint64_t len);
extern void    ixos_exit(uint64_t code) __attribute__((noreturn));
extern int64_t ixos_lookup_entry(const uint64_t target_addr[4]);
extern int64_t ixos_spawn(uint64_t account, const uint64_t target_addr[4],
                          uint64_t a0, uint64_t a1, uint64_t a2);
extern int64_t ixos_kill(uint64_t target_sip_id);
extern int64_t ixos_load_code(const void *ixsip_bytes, uint64_t len);
extern int64_t ixos_open_chan(uint64_t receiver_sip, const uint64_t type_addr[4], uint64_t cap);
extern int64_t ixos_spawn_typed(uint64_t account, const uint64_t target_addr[4],
                                const struct ixos_spawn_arg *args, uint64_t nargs);

#endif /* IXOS_ABI_H */
