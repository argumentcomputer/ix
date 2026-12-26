#ifndef IXOS_GPU_HW_H
#define IXOS_GPU_HW_H

/*
 * Freestanding Linux x86-64 DRM / Vendor GPU Hardware UAPI Header (`ixos_gpu_hw.h`)
 *
 * 100% freestanding zero-libc safe: includes ONLY `<stdint.h>`.
 *
 * Defines verified Linux x86-64 ioctl command numbers, exact minimum argument sizes,
 * the `ixos_gpu_mmap_req` BO-mapping descriptor, and the fail-closed vendor-gated
 * allowlist helper `ixos_gpu_drm_ioctl_expected_size`.
 *
 * All ioctl numbers and struct/union sizes are cross-checked against Linux x86-64
 * UAPI headers `/usr/include/drm/{drm,amdgpu_drm,nouveau_drm,xe_drm,virtgpu_drm}.h`.
 */

#include <stdint.h>

/* ===================== 1. Backend Kind Constants (Standalone-Safe) ===================== */

#ifndef IXOS_GPU_BACKEND_NONE
#define IXOS_GPU_BACKEND_NONE                0ULL
#define IXOS_GPU_BACKEND_SW                  1ULL
#define IXOS_GPU_BACKEND_DRM_GENERIC         2ULL
#define IXOS_GPU_BACKEND_DRM_AMDGPU          3ULL
#define IXOS_GPU_BACKEND_DRM_NOUVEAU_OR_NOVA 4ULL
#define IXOS_GPU_BACKEND_DRM_XE_OR_I915      5ULL
#define IXOS_GPU_BACKEND_DRM_VIRTGPU         6ULL
#endif

/* ===================== 2. Core DRM Ioctls (`drm.h`, x86-64 Linux) ===================== */

#ifndef IXOS_DRM_IOCTL_VERSION
#define IXOS_DRM_IOCTL_VERSION           0xc0406400UL /* struct drm_version (64 B) */
#endif
#ifndef IXOS_DRM_IOCTL_GET_CAP
#define IXOS_DRM_IOCTL_GET_CAP           0xc010640cUL /* struct drm_get_cap (16 B) */
#endif

#define IXOS_DRM_IOCTL_GEM_CLOSE               0x40086409UL /* struct drm_gem_close (8 B) */
#define IXOS_DRM_IOCTL_SYNCOBJ_CREATE          0xc00864bfUL /* struct drm_syncobj_create (8 B) */
#define IXOS_DRM_IOCTL_SYNCOBJ_DESTROY         0xc00864c0UL /* struct drm_syncobj_destroy (8 B) */
#define IXOS_DRM_IOCTL_SYNCOBJ_WAIT            0xc02864c3UL /* struct drm_syncobj_wait (40 B) */
#define IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_WAIT   0xc03064caUL /* struct drm_syncobj_timeline_wait (48 B) */
#define IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_SIGNAL 0xc01864cdUL /* struct drm_syncobj_timeline_array (24 B) */
#define IXOS_DRM_IOCTL_SYNCOBJ_QUERY           0xc01864cbUL /* struct drm_syncobj_timeline_array (24 B) */
#define IXOS_DRM_IOCTL_MODE_CREATE_DUMB        0xc02064b2UL /* struct drm_mode_create_dumb (32 B) */
#define IXOS_DRM_IOCTL_MODE_MAP_DUMB           0xc01064b3UL /* struct drm_mode_map_dumb (16 B) */
#define IXOS_DRM_IOCTL_MODE_DESTROY_DUMB       0xc00464b4UL /* struct drm_mode_destroy_dumb (4 B) */

#define IXOS_DRM_IOCTL_VERSION_SIZE                 64ULL
#define IXOS_DRM_IOCTL_GET_CAP_SIZE                 16ULL
#define IXOS_DRM_IOCTL_GEM_CLOSE_SIZE               8ULL
#define IXOS_DRM_IOCTL_SYNCOBJ_CREATE_SIZE          8ULL
#define IXOS_DRM_IOCTL_SYNCOBJ_DESTROY_SIZE         8ULL
#define IXOS_DRM_IOCTL_SYNCOBJ_WAIT_SIZE            40ULL
#define IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_WAIT_SIZE   48ULL
#define IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_SIGNAL_SIZE 24ULL
#define IXOS_DRM_IOCTL_SYNCOBJ_QUERY_SIZE           24ULL
#define IXOS_DRM_IOCTL_MODE_CREATE_DUMB_SIZE        32ULL
#define IXOS_DRM_IOCTL_MODE_MAP_DUMB_SIZE           16ULL
#define IXOS_DRM_IOCTL_MODE_DESTROY_DUMB_SIZE       4ULL

/* ===================== 3. AMD AMDGPU Ioctls (`amdgpu_drm.h`, x86-64 Linux) ===================== */

#define IXOS_DRM_IOCTL_AMDGPU_INFO       0x40206445UL /* struct drm_amdgpu_info (32 B) */
#define IXOS_DRM_IOCTL_AMDGPU_GEM_CREATE 0xc0206440UL /* union drm_amdgpu_gem_create (32 B) */
#define IXOS_DRM_IOCTL_AMDGPU_GEM_MMAP   0xc0086441UL /* union drm_amdgpu_gem_mmap (8 B) */
#define IXOS_DRM_IOCTL_AMDGPU_CTX        0xc0106442UL /* union drm_amdgpu_ctx (16 B) */
#define IXOS_DRM_IOCTL_AMDGPU_BO_LIST    0xc0186443UL /* union drm_amdgpu_bo_list (24 B) */
#define IXOS_DRM_IOCTL_AMDGPU_CS         0xc0186444UL /* union drm_amdgpu_cs (24 B) */
#define IXOS_DRM_IOCTL_AMDGPU_WAIT_CS    0xc0206449UL /* union drm_amdgpu_wait_cs (32 B) */

#define IXOS_DRM_IOCTL_AMDGPU_INFO_SIZE       32ULL
#define IXOS_DRM_IOCTL_AMDGPU_GEM_CREATE_SIZE 32ULL
#define IXOS_DRM_IOCTL_AMDGPU_GEM_MMAP_SIZE   8ULL
#define IXOS_DRM_IOCTL_AMDGPU_CTX_SIZE        16ULL
#define IXOS_DRM_IOCTL_AMDGPU_BO_LIST_SIZE    24ULL
#define IXOS_DRM_IOCTL_AMDGPU_CS_SIZE         24ULL
#define IXOS_DRM_IOCTL_AMDGPU_WAIT_CS_SIZE    32ULL

/* ===================== 4. NVIDIA Nouveau Ioctls (`nouveau_drm.h`, x86-64 Linux) ===================== */

#define IXOS_DRM_IOCTL_NOUVEAU_GETPARAM    0xc0106440UL /* struct drm_nouveau_getparam (16 B) */
#define IXOS_DRM_IOCTL_NOUVEAU_GEM_NEW     0xc0306480UL /* struct drm_nouveau_gem_new (48 B) */
#define IXOS_DRM_IOCTL_NOUVEAU_GEM_PUSHBUF 0xc0406481UL /* struct drm_nouveau_gem_pushbuf (64 B) */

#define IXOS_DRM_IOCTL_NOUVEAU_GETPARAM_SIZE    16ULL
#define IXOS_DRM_IOCTL_NOUVEAU_GEM_NEW_SIZE     48ULL
#define IXOS_DRM_IOCTL_NOUVEAU_GEM_PUSHBUF_SIZE 64ULL

/* ===================== 5. Intel Xe Ioctls (`xe_drm.h`, x86-64 Linux) ===================== */

#define IXOS_DRM_IOCTL_XE_DEVICE_QUERY    0xc0286440UL /* struct drm_xe_device_query (40 B) */
#define IXOS_DRM_IOCTL_XE_GEM_CREATE      0xc0386441UL /* struct drm_xe_gem_create (56 B) */
#define IXOS_DRM_IOCTL_XE_GEM_MMAP_OFFSET 0xc0286442UL /* struct drm_xe_gem_mmap_offset (40 B) */
#define IXOS_DRM_IOCTL_XE_EXEC            0x40386449UL /* struct drm_xe_exec (56 B) */

#define IXOS_DRM_IOCTL_XE_DEVICE_QUERY_SIZE    40ULL
#define IXOS_DRM_IOCTL_XE_GEM_CREATE_SIZE      56ULL
#define IXOS_DRM_IOCTL_XE_GEM_MMAP_OFFSET_SIZE 40ULL
#define IXOS_DRM_IOCTL_XE_EXEC_SIZE            56ULL

/* ===================== 6. VirtIO-GPU Ioctls (`virtgpu_drm.h`, x86-64 Linux) ===================== */

#define IXOS_DRM_IOCTL_VIRTGPU_GETPARAM             0xc0106443UL /* struct drm_virtgpu_getparam (16 B) */
#define IXOS_DRM_IOCTL_VIRTGPU_RESOURCE_CREATE_BLOB 0xc030644aUL /* struct drm_virtgpu_resource_create_blob (48 B) */
#define IXOS_DRM_IOCTL_VIRTGPU_EXECBUFFER           0xc0406442UL /* struct drm_virtgpu_execbuffer (64 B) */

#define IXOS_DRM_IOCTL_VIRTGPU_GETPARAM_SIZE             16ULL
#define IXOS_DRM_IOCTL_VIRTGPU_RESOURCE_CREATE_BLOB_SIZE 48ULL
#define IXOS_DRM_IOCTL_VIRTGPU_EXECBUFFER_SIZE           64ULL

/* Compile-time consistency check: every *_SIZE matches Linux x86-64 _IOC_SIZE(cmd). */
#define IXOS_DRM_IOC_SIZE(cmd) ((((uint64_t)(cmd)) >> 16) & 0x3FFFULL)

_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_VERSION) == IXOS_DRM_IOCTL_VERSION_SIZE, "VERSION size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_GET_CAP) == IXOS_DRM_IOCTL_GET_CAP_SIZE, "GET_CAP size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_GEM_CLOSE) == IXOS_DRM_IOCTL_GEM_CLOSE_SIZE, "GEM_CLOSE size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_SYNCOBJ_CREATE) == IXOS_DRM_IOCTL_SYNCOBJ_CREATE_SIZE, "SYNCOBJ_CREATE size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_SYNCOBJ_DESTROY) == IXOS_DRM_IOCTL_SYNCOBJ_DESTROY_SIZE, "SYNCOBJ_DESTROY size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_SYNCOBJ_WAIT) == IXOS_DRM_IOCTL_SYNCOBJ_WAIT_SIZE, "SYNCOBJ_WAIT size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_WAIT) == IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_WAIT_SIZE, "SYNCOBJ_TIMELINE_WAIT size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_SIGNAL) == IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_SIGNAL_SIZE, "SYNCOBJ_TIMELINE_SIGNAL size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_SYNCOBJ_QUERY) == IXOS_DRM_IOCTL_SYNCOBJ_QUERY_SIZE, "SYNCOBJ_QUERY size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_MODE_CREATE_DUMB) == IXOS_DRM_IOCTL_MODE_CREATE_DUMB_SIZE, "MODE_CREATE_DUMB size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_MODE_MAP_DUMB) == IXOS_DRM_IOCTL_MODE_MAP_DUMB_SIZE, "MODE_MAP_DUMB size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_MODE_DESTROY_DUMB) == IXOS_DRM_IOCTL_MODE_DESTROY_DUMB_SIZE, "MODE_DESTROY_DUMB size");

_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_AMDGPU_INFO) == IXOS_DRM_IOCTL_AMDGPU_INFO_SIZE, "AMDGPU_INFO size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_AMDGPU_GEM_CREATE) == IXOS_DRM_IOCTL_AMDGPU_GEM_CREATE_SIZE, "AMDGPU_GEM_CREATE size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_AMDGPU_GEM_MMAP) == IXOS_DRM_IOCTL_AMDGPU_GEM_MMAP_SIZE, "AMDGPU_GEM_MMAP size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_AMDGPU_CTX) == IXOS_DRM_IOCTL_AMDGPU_CTX_SIZE, "AMDGPU_CTX size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_AMDGPU_BO_LIST) == IXOS_DRM_IOCTL_AMDGPU_BO_LIST_SIZE, "AMDGPU_BO_LIST size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_AMDGPU_CS) == IXOS_DRM_IOCTL_AMDGPU_CS_SIZE, "AMDGPU_CS size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_AMDGPU_WAIT_CS) == IXOS_DRM_IOCTL_AMDGPU_WAIT_CS_SIZE, "AMDGPU_WAIT_CS size");

_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_NOUVEAU_GETPARAM) == IXOS_DRM_IOCTL_NOUVEAU_GETPARAM_SIZE, "NOUVEAU_GETPARAM size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_NOUVEAU_GEM_NEW) == IXOS_DRM_IOCTL_NOUVEAU_GEM_NEW_SIZE, "NOUVEAU_GEM_NEW size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_NOUVEAU_GEM_PUSHBUF) == IXOS_DRM_IOCTL_NOUVEAU_GEM_PUSHBUF_SIZE, "NOUVEAU_GEM_PUSHBUF size");

_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_XE_DEVICE_QUERY) == IXOS_DRM_IOCTL_XE_DEVICE_QUERY_SIZE, "XE_DEVICE_QUERY size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_XE_GEM_CREATE) == IXOS_DRM_IOCTL_XE_GEM_CREATE_SIZE, "XE_GEM_CREATE size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_XE_GEM_MMAP_OFFSET) == IXOS_DRM_IOCTL_XE_GEM_MMAP_OFFSET_SIZE, "XE_GEM_MMAP_OFFSET size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_XE_EXEC) == IXOS_DRM_IOCTL_XE_EXEC_SIZE, "XE_EXEC size");

_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_VIRTGPU_GETPARAM) == IXOS_DRM_IOCTL_VIRTGPU_GETPARAM_SIZE, "VIRTGPU_GETPARAM size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_VIRTGPU_RESOURCE_CREATE_BLOB) == IXOS_DRM_IOCTL_VIRTGPU_RESOURCE_CREATE_BLOB_SIZE, "VIRTGPU_RESOURCE_CREATE_BLOB size");
_Static_assert(IXOS_DRM_IOC_SIZE(IXOS_DRM_IOCTL_VIRTGPU_EXECBUFFER) == IXOS_DRM_IOCTL_VIRTGPU_EXECBUFFER_SIZE, "VIRTGPU_EXECBUFFER size");

/* ===================== 7. Capability-Gated GPU BO mmap Request ===================== */

#define IXOS_GPU_MMAP_PROT_READ  1ULL /* matches Linux PROT_READ */
#define IXOS_GPU_MMAP_PROT_WRITE 2ULL /* matches Linux PROT_WRITE */
#define IXOS_GPU_MMAP_MAX_BYTES  (64ULL * 1024ULL * 1024ULL) /* 64 MiB cap per BO mapping */

struct ixos_gpu_mmap_req {
    uint64_t offset;
    uint64_t length;
    uint64_t prot;
    uint64_t out_addr;
};

_Static_assert(sizeof(struct ixos_gpu_mmap_req) == 32,
               "ixos_gpu_mmap_req must be 32 bytes");

/* ===================== 8. Vendor-Gated DRM Ioctl Allowlist ===================== */

/*
 * Returns the exact minimum argument byte size for an allowlisted DRM ioctl `cmd`
 * on the detected `backend_kind`, or `0` to fail closed with `-EPERM`:
 *   - Core DRM ioctls are allowed on any real DRM backend (`DRM_GENERIC` .. `DRM_VIRTGPU`).
 *   - Vendor ioctls are allowed ONLY when `backend_kind` matches that exact vendor
 *     (preventing cross-driver ioctl number collisions in `DRM_COMMAND_BASE` space).
 *   - SW (`IXOS_GPU_BACKEND_SW`), NONE, and unknown backends always return `0`.
 */
static inline uint64_t ixos_gpu_drm_ioctl_expected_size(uint64_t cmd,
                                                        uint64_t backend_kind) {
    if (backend_kind != IXOS_GPU_BACKEND_DRM_GENERIC &&
        backend_kind != IXOS_GPU_BACKEND_DRM_AMDGPU &&
        backend_kind != IXOS_GPU_BACKEND_DRM_NOUVEAU_OR_NOVA &&
        backend_kind != IXOS_GPU_BACKEND_DRM_XE_OR_I915 &&
        backend_kind != IXOS_GPU_BACKEND_DRM_VIRTGPU) {
        return 0ULL;
    }

    switch (cmd) {
        case (uint64_t)IXOS_DRM_IOCTL_VERSION:
            return IXOS_DRM_IOCTL_VERSION_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_GET_CAP:
            return IXOS_DRM_IOCTL_GET_CAP_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_GEM_CLOSE:
            return IXOS_DRM_IOCTL_GEM_CLOSE_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_SYNCOBJ_CREATE:
            return IXOS_DRM_IOCTL_SYNCOBJ_CREATE_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_SYNCOBJ_DESTROY:
            return IXOS_DRM_IOCTL_SYNCOBJ_DESTROY_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_SYNCOBJ_WAIT:
            return IXOS_DRM_IOCTL_SYNCOBJ_WAIT_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_WAIT:
            return IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_WAIT_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_SIGNAL:
            return IXOS_DRM_IOCTL_SYNCOBJ_TIMELINE_SIGNAL_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_SYNCOBJ_QUERY:
            return IXOS_DRM_IOCTL_SYNCOBJ_QUERY_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_MODE_CREATE_DUMB:
            return IXOS_DRM_IOCTL_MODE_CREATE_DUMB_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_MODE_MAP_DUMB:
            return IXOS_DRM_IOCTL_MODE_MAP_DUMB_SIZE;
        case (uint64_t)IXOS_DRM_IOCTL_MODE_DESTROY_DUMB:
            return IXOS_DRM_IOCTL_MODE_DESTROY_DUMB_SIZE;
        default:
            break;
    }

    if (backend_kind == IXOS_GPU_BACKEND_DRM_AMDGPU) {
        switch (cmd) {
            case (uint64_t)IXOS_DRM_IOCTL_AMDGPU_INFO:
                return IXOS_DRM_IOCTL_AMDGPU_INFO_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_AMDGPU_GEM_CREATE:
                return IXOS_DRM_IOCTL_AMDGPU_GEM_CREATE_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_AMDGPU_GEM_MMAP:
                return IXOS_DRM_IOCTL_AMDGPU_GEM_MMAP_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_AMDGPU_CTX:
                return IXOS_DRM_IOCTL_AMDGPU_CTX_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_AMDGPU_BO_LIST:
                return IXOS_DRM_IOCTL_AMDGPU_BO_LIST_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_AMDGPU_CS:
                return IXOS_DRM_IOCTL_AMDGPU_CS_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_AMDGPU_WAIT_CS:
                return IXOS_DRM_IOCTL_AMDGPU_WAIT_CS_SIZE;
            default:
                return 0ULL;
        }
    }

    if (backend_kind == IXOS_GPU_BACKEND_DRM_NOUVEAU_OR_NOVA) {
        switch (cmd) {
            case (uint64_t)IXOS_DRM_IOCTL_NOUVEAU_GETPARAM:
                return IXOS_DRM_IOCTL_NOUVEAU_GETPARAM_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_NOUVEAU_GEM_NEW:
                return IXOS_DRM_IOCTL_NOUVEAU_GEM_NEW_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_NOUVEAU_GEM_PUSHBUF:
                return IXOS_DRM_IOCTL_NOUVEAU_GEM_PUSHBUF_SIZE;
            default:
                return 0ULL;
        }
    }

    if (backend_kind == IXOS_GPU_BACKEND_DRM_XE_OR_I915) {
        switch (cmd) {
            case (uint64_t)IXOS_DRM_IOCTL_XE_DEVICE_QUERY:
                return IXOS_DRM_IOCTL_XE_DEVICE_QUERY_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_XE_GEM_CREATE:
                return IXOS_DRM_IOCTL_XE_GEM_CREATE_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_XE_GEM_MMAP_OFFSET:
                return IXOS_DRM_IOCTL_XE_GEM_MMAP_OFFSET_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_XE_EXEC:
                return IXOS_DRM_IOCTL_XE_EXEC_SIZE;
            default:
                return 0ULL;
        }
    }

    if (backend_kind == IXOS_GPU_BACKEND_DRM_VIRTGPU) {
        switch (cmd) {
            case (uint64_t)IXOS_DRM_IOCTL_VIRTGPU_GETPARAM:
                return IXOS_DRM_IOCTL_VIRTGPU_GETPARAM_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_VIRTGPU_RESOURCE_CREATE_BLOB:
                return IXOS_DRM_IOCTL_VIRTGPU_RESOURCE_CREATE_BLOB_SIZE;
            case (uint64_t)IXOS_DRM_IOCTL_VIRTGPU_EXECBUFFER:
                return IXOS_DRM_IOCTL_VIRTGPU_EXECBUFFER_SIZE;
            default:
                return 0ULL;
        }
    }

    return 0ULL;
}

#endif /* IXOS_GPU_HW_H */
