#ifndef IXOS_TENDER_CORE_H
#define IXOS_TENDER_CORE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Request kind constants matching `IxOSDaemon/TenderFfi.lean` and `IxOS/NativeMonitor.lean`. */
#define REQ_DISPATCH       1u
#define REQ_YIELD          2u
#define REQ_SLAB_ALLOC     3u
#define REQ_SLAB_FREE      4u
#define REQ_IPC_SEND       5u
#define REQ_IPC_RECV       6u
#define REQ_FREEZE_ARENA   7u
#define REQ_DROP_ARENA     8u
#define REQ_EXIT_SIP       9u
#define REQ_LOOKUP_ENTRY   10u
#define REQ_SPAWN          11u
#define REQ_KILL_SIP       12u
#define REQ_LOAD_CODE      13u
#define REQ_OPEN_CHAN      14u
#define REQ_SPAWN_TYPED    15u
#define REQ_IPC_RECV_ANY   16u
#define REQ_OPEN_CHAN_PEER 17u
#define REQ_DROP_CAPS      18u
#define REQ_MONITOR_STATS  19u
#define REQ_GPU_PIN_SLAB   20u
#define REQ_GPU_UNPIN_SLAB 21u
#define REQ_NET_PIN_SLAB   22u
#define REQ_NET_UNPIN_SLAB 23u
#define REQ_CTL_LINE       100u
#define REQ_SHUTDOWN       255u

#define IXOS_PROT_NONE     0ULL
#define IXOS_PROT_READ     1ULL
#define IXOS_PROT_RW       2ULL
#define IXOS_SLAB_BYTES    65536ULL

typedef struct {
    uint64_t req_id;
    uint32_t kind;
    uint64_t core_id;
    uint64_t sip_id;
    uint64_t a0, a1, a2, a3, a4, a5;
    uint8_t *payload;      /* malloc'd copy when payload_len > 0; caller must free(payload) */
    size_t   payload_len;
} IxosTenderReq;

uint64_t ixos_tender_nproc_c(void);
bool     ixos_tender_start_c(uint64_t num_cores, uint64_t num_slabs,
                             const char *sock_path, const char *store_dir,
                             uint64_t *out_window_base, uint64_t *out_pool_base);
void     ixos_tender_set_fuel_quantum_c(uint64_t quantum);
bool     ixos_tender_set_mount_c(const char *mount_dir, bool read_only);
void     ixos_tender_set_fs_holder_c(bool has_holder, uint64_t sip_id);
bool     ixos_tender_set_net_config_c(bool enabled, bool allow_external,
                                      uint64_t port_min, uint64_t port_max);
void     ixos_tender_set_net_holder_c(bool has_holder, uint64_t sip_id);
int      ixos_tender_set_gpu_dev_c(const char *dev_path);
void     ixos_tender_set_gpu_holder_c(int has_holder, uint64_t sip_id);
void     ixos_tender_next_req_c(IxosTenderReq *out);
void     ixos_tender_reply_c(uint64_t req_id, int64_t status,
                             uint64_t r0, uint64_t r1, uint64_t r2,
                             const char *text, bool wake_workers);
uint64_t ixos_tender_next_load_base_c(void);
bool     ixos_tender_map_module_c(uint64_t load_base,
                                  const uint8_t *text, size_t text_len,
                                  const uint8_t *rodata, size_t rodata_len);
void     ixos_tender_slab_protect_c(uint64_t slab_idx, uint64_t prot_mode, bool scrub);
uint64_t ixos_tender_prepare_sip_c(uint64_t sip_id, uint64_t entry_addr,
                                   uint64_t init_addr, uint64_t region_base,
                                   uint64_t stack_size,
                                   uint64_t a0, uint64_t a1, uint64_t a2,
                                   uint64_t a3, uint64_t a4,
                                   uint64_t entry_kind, const char *arg_blob);
void     ixos_tender_destroy_sip_c(uint64_t sip_id);
void     ixos_tender_stop_c(void);

#endif /* IXOS_TENDER_CORE_H */
