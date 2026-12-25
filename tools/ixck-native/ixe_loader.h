/*
 * Streaming `.ixe` (Ixon v4/v5) and chunked `CFK1`/`CFKC`/`IXK1`/`IXKC` batch
 * loader for the IxCC-x86 (`--nat-cells`) Native C/pthread harness.
 *
 * All input chunks are marshaled into 64-byte-aligned immortal IxCC RC array
 * cells (`rc = INT32_MIN`) outside the IxCC heap region, supporting both
 * `.boxed` (`0x800000007F0100FF`, default for `--nat-cells` export params)
 * and `.packed .w32` (`0x800000007F040000`) layouts.
 */

#ifndef IXCK_NATIVE_IXE_LOADER_H
#define IXCK_NATIVE_IXE_LOADER_H

#include <stddef.h>
#include <stdint.h>

/* Immortal RC Array headers matching `IxCC.Rt.Rc.Array.ElemKind.staticHeader`:
 *   boxed:       scan=0xFF, cls=0, tag=0x7F01, rc=INT32_MIN -> 0x800000007F0100FF
 *   packed .w8:  scan=0x00, cls=0, tag=0x7F02, rc=INT32_MIN -> 0x800000007F020000
 *   packed .w64: scan=0x00, cls=0, tag=0x7F03, rc=INT32_MIN -> 0x800000007F030000
 *   packed .w32: scan=0x00, cls=0, tag=0x7F04, rc=INT32_MIN -> 0x800000007F040000
 *   packed .w16: scan=0x00, cls=0, tag=0x7F05, rc=INT32_MIN -> 0x800000007F050000
 */
#define IXCC_HDR_IMMORTAL_BOXED_ARR  0x800000007F0100FFULL
#define IXCC_HDR_IMMORTAL_U8_ARR     0x800000007F020000ULL
#define IXCC_HDR_IMMORTAL_U64_ARR    0x800000007F030000ULL
#define IXCC_HDR_IMMORTAL_U32_ARR    0x800000007F040000ULL
#define IXCC_HDR_IMMORTAL_U16_ARR    0x800000007F050000ULL
#define IXCC_RC_IMMORTAL_MASK        0x8000000000000000ULL

/* Wire format magics (little-endian 4-byte tags). */
#define CFK1_MAGIC 0x314B4643u /* "CFK1": Native single chunk */
#define CFKC_MAGIC 0x434B4643u /* "CFKC": Native multi-chunk container */
#define IXK1_MAGIC 0x314B5849u /* "IXK1": IxCK-x86 single chunk */
#define IXKC_MAGIC 0x434B5849u /* "IXKC": IxCK-x86 multi-chunk container */
#define IXEB_MAGIC 0x42455849u /* "IXEB": Framed raw `.ixe` record batch */

/* IXEB chunk flags. */
#define IXEB_FLAG_BINDING 0x01u
#define IXEB_FLAG_BLOBS   0x02u
#define IXEB_FLAG_CONSTS  0x04u

/* Safety cap: 64 MiB raw = 128 MiB boxed Array UInt32 cell (< 512 MiB IxCC cell cap). */
#define CF_MAX_CHUNK_RAW_BYTES (64ULL << 20)
#define CF_DEFAULT_IXE_CHUNK_BYTES (16ULL << 20)

typedef enum {
  CF_FMT_UNKNOWN = 0,
  CF_FMT_CFK1 = 1,
  CF_FMT_CFKC = 2,
  CF_FMT_IXK1 = 3,
  CF_FMT_IXKC = 4,
  CF_FMT_IXE  = 5
} cf_file_format;

#define IXE_ADDR_BYTES 64u

typedef struct {
  uint64_t version;           /* 4 or 5 */
  uint8_t  stored_root[IXE_ADDR_BYTES];
  int      has_main;
  uint8_t  main_addr[IXE_ADDR_BYTES];
  uint64_t num_assumptions;
  int      has_binding;
  uint8_t  binding_addr[IXE_ADDR_BYTES];
  uint64_t binding_bytes;
  uint64_t num_blobs;
  uint64_t total_blob_bytes;
  uint64_t num_consts;
  uint64_t total_const_bytes;
  uint64_t num_anon_hints;
  uint64_t num_names;
  uint64_t num_named;
  uint64_t num_comms;
  int      has_circuit_meta;
  uint64_t circuit_meta_bytes;
  uint64_t file_bytes;
} ixe_summary;

typedef struct {
  uint64_t *cell;       /* 64-byte-aligned immortal Array UInt32 cell */
  size_t    byte_len;   /* valid byte length of chunk payload */
  uint32_t  decl_count; /* declarations carried by this chunk */
  uint32_t  task_count; /* Phase-B checkable tasks added by this chunk */
} cf_chunk;

typedef struct {
  cf_chunk       *items;
  size_t          count;
  uint64_t        file_bytes;
  uint64_t        total_bytes;
  uint64_t        total_decls;
  uint64_t        total_tasks;
  cf_file_format  format;
  ixe_summary     ixe; /* populated when format == CF_FMT_IXE */
} cf_chunk_list;

/* Allocate an immortal 64-byte-aligned IxCC `Array UInt32` cell outside the
 * IxCC region, packing `raw[0..byte_len)` in little-endian 32-bit words. */
uint64_t *cf_alloc_immortal_u32_cell(const uint8_t *raw, size_t byte_len, int packed_w32);

/* Inspect and strictly frame-validate an `.ixe` (Ixon v4/v5) binary file from
 * header through §1..§6, optional §7 `circuit_meta`, and exact EOF.
 * Returns 0 on success, -1 on error (diagnostic printed to stderr). */
int ixe_inspect_file(const char *path, ixe_summary *out);

/* Load a `.cfk1`, `.cfkc`, `.ixk1`, `.ixkc`, or `.ixe` file into a list of
 * bounded immortal `Array UInt32` chunks. For `.ixe` inputs, `max_chunk_bytes`
 * bounds each raw `IXEB` batch (clamped to [64 KiB, CF_MAX_CHUNK_RAW_BYTES]).
 * If `max_chunks > 0`, stops after loading at most `max_chunks` chunks.
 * Returns 0 on success, -1 on error. */
int cf_load_chunks_file(const char *path, int packed_w32, size_t max_chunk_bytes,
                        uint64_t max_chunks, cf_chunk_list *out);

/* Release all memory owned by a chunk list. */
void cf_free_chunk_list(cf_chunk_list *list);

/* Build a genuine self-contained `CFK1` chunk for `--verify-mprotect` (64 B B2M16 addrs):
 *   valid != 0 -> 208-byte (52-word) mode=2 polyId (∀ (A : Prop), A → A := λ A x, x)
 *   valid == 0 -> 136-byte (34-word) mode=1 ill-typed Prop : Prop := Prop */
cf_chunk cf_make_builtin_verify_chunk(int valid, int packed_w32);

/* Format name string helper. */
const char *cf_format_name(cf_file_format fmt);

#endif /* IXCK_NATIVE_IXE_LOADER_H */
