#define _GNU_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

/*
 * Hardened POSIX transport, CSPRNG & crash-recovery shim for `IxDE.Server.Unix`:
 * - Embedded-NUL validation on every Lean String path argument (no silent truncation)
 * - SOCK_CLOEXEC / O_CLOEXEC / O_NOFOLLOW across all descriptors
 * - AF_UNIX SOCK_STREAM listener bound under umask(0177) (atomic 0o600, no chmod TOCTOU)
 *   with pre-unlink S_ISSOCK verification (refuses to unlink regular files or symlinks)
 * - SO_RCVTIMEO / SO_SNDTIMEO enforcement on accepted & connected sockets
 * - Incremental read-buffer growth (initial cap <= 64 KiB, growing only as bytes arrive,
 *   strictly enforcing len <= max_bytes to prevent upfront-allocation OOM DoS)
 * - Strict `(int)fd >= 0` validation on all FD syscalls
 * - OS CSPRNG (`/dev/urandom` with O_NOFOLLOW | O_CLOEXEC) for >=256-bit tokens/nonces
 * - Exclusive atomic temp-file creation (`O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`)
 * - Strict `fsync` error propagation (only documenting/exempting EINVAL on non-syncable pseudo-FS)
 */

#define IXDE_READ_INITIAL_CAP ((size_t)65536u)
#define IXDE_DEFAULT_SOCKET_TIMEOUT_MS ((uint32_t)30000u)

static lean_obj_res mk_errno_err(const char *ctx, int err) {
    char buf[256];
    snprintf(buf, sizeof(buf), "ixde-unix: %s: %s (errno=%d)", ctx, strerror(err), err);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(buf)));
}

static lean_obj_res mk_msg_err(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

/* Reject embedded NUL bytes: `lean_string_size(s) - 1` must equal `strlen(cstr)`. */
static int validate_lean_cstr(b_lean_obj_arg s_obj, const char **out_ptr, size_t *out_len) {
    size_t sz = lean_string_size(s_obj);
    if (sz == 0) return -1;
    size_t byte_len = sz - 1;
    const char *cstr = lean_string_cstr(s_obj);
    if (strlen(cstr) != byte_len) {
        return -1;
    }
    *out_ptr = cstr;
    if (out_len != NULL) *out_len = byte_len;
    return 0;
}

static int validate_fd(uint32_t fd_u32, int *out_fd) {
    int fd = (int)fd_u32;
    if (fd < 0) return -1;
    *out_fd = fd;
    return 0;
}

static int apply_socket_timeouts(int fd, uint32_t timeout_ms) {
    struct timeval tv;
    tv.tv_sec = (time_t)(timeout_ms / 1000u);
    tv.tv_usec = (suseconds_t)((timeout_ms % 1000u) * 1000u);
    if (setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv)) < 0) {
        return -1;
    }
    if (setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv)) < 0) {
        return -1;
    }
    return 0;
}

static int write_all_fd(int fd, const uint8_t *buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t n;
#ifdef MSG_NOSIGNAL
        /* Try send with MSG_NOSIGNAL for sockets; fall back to write for pipes/files. */
        n = send(fd, buf + off, len - off, MSG_NOSIGNAL);
        if (n < 0 && errno == ENOTSOCK) {
            n = write(fd, buf + off, len - off);
        }
#else
        n = write(fd, buf + off, len - off);
#endif
        if (n < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (n == 0) {
            errno = EPIPE;
            return -1;
        }
        off += (size_t)n;
    }
    return 0;
}

static int read_exact_fd(int fd, uint8_t *buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = read(fd, buf + off, len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (n == 0) {
            errno = EPIPE;
            return -1;
        }
        off += (size_t)n;
    }
    return 0;
}

LEAN_EXPORT lean_obj_res ixde_unix_listen(b_lean_obj_arg path_obj, lean_obj_arg world) {
    (void)world;
    const char *path = NULL;
    size_t path_len = 0;
    if (validate_lean_cstr(path_obj, &path, &path_len) < 0) {
        return mk_msg_err("ixde-unix: embedded NUL byte forbidden in socket path");
    }
    struct sockaddr_un addr;
    if (path_len == 0 || path_len >= sizeof(addr.sun_path)) {
        return mk_msg_err("ixde-unix: socket path empty or exceeds sun_path limit");
    }

    int sock_flags = SOCK_STREAM;
#ifdef SOCK_CLOEXEC
    sock_flags |= SOCK_CLOEXEC;
#endif
    int fd = socket(AF_UNIX, sock_flags, 0);
    if (fd < 0) return mk_errno_err("socket", errno);
#ifndef SOCK_CLOEXEC
    (void)fcntl(fd, F_SETFD, FD_CLOEXEC);
#endif

    /* Refuse to unlink anything that is not an existing Unix domain socket (prevents symlink/file clobber). */
    struct stat st;
    if (lstat(path, &st) == 0) {
        if (!S_ISSOCK(st.st_mode)) {
            close(fd);
            return mk_msg_err("ixde-unix: refusing to unlink non-socket path before bind");
        }
        if (unlink(path) < 0 && errno != ENOENT) {
            int u_err = errno;
            close(fd);
            return mk_errno_err("unlink(stale socket)", u_err);
        }
    } else if (errno != ENOENT) {
        int s_err = errno;
        close(fd);
        return mk_errno_err("lstat(socket path)", s_err);
    }

    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    memcpy(addr.sun_path, path, path_len + 1);

    /*
     * Bind under restrictive 0177 umask (0777 & ~0177 = 0600 on Linux AF_UNIX,
     * owner read/write only) eliminating any post-bind chmod(path, 0600) TOCTOU window!
     */
    mode_t old_mask = umask(0177);
    int rc = bind(fd, (struct sockaddr *)&addr, sizeof(addr));
    int bind_err = errno;
    umask(old_mask);
    if (rc < 0) {
        close(fd);
        return mk_errno_err("bind", bind_err);
    }

    /* Verify atomically via lstat (no symlink following) that created node is a 0600 socket. */
    if (lstat(path, &st) < 0 || !S_ISSOCK(st.st_mode) || ((st.st_mode & 0077) != 0)) {
        int v_err = errno;
        close(fd);
        unlink(path);
        return mk_errno_err("verify(0600 socket)", v_err ? v_err : EPERM);
    }

    if (listen(fd, 64) < 0) {
        int l_err = errno;
        close(fd);
        unlink(path);
        return mk_errno_err("listen", l_err);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res ixde_unix_accept(uint32_t listen_fd_u32, lean_obj_arg world) {
    (void)world;
    int listen_fd = -1;
    if (validate_fd(listen_fd_u32, &listen_fd) < 0) {
        return mk_errno_err("accept", EBADF);
    }
    for (;;) {
#ifdef SOCK_CLOEXEC
        int cfd = accept4(listen_fd, NULL, NULL, SOCK_CLOEXEC);
#else
        int cfd = accept(listen_fd, NULL, NULL);
#endif
        if (cfd < 0) {
            if (errno == EINTR) continue;
            return mk_errno_err("accept", errno);
        }
#ifndef SOCK_CLOEXEC
        (void)fcntl(cfd, F_SETFD, FD_CLOEXEC);
#endif
        if (apply_socket_timeouts(cfd, IXDE_DEFAULT_SOCKET_TIMEOUT_MS) < 0) {
            int t_err = errno;
            close(cfd);
            return mk_errno_err("setsockopt(SO_RCVTIMEO/SO_SNDTIMEO)", t_err);
        }
        return lean_io_result_mk_ok(lean_box_uint32((uint32_t)cfd));
    }
}

LEAN_EXPORT lean_obj_res ixde_unix_connect(b_lean_obj_arg path_obj, lean_obj_arg world) {
    (void)world;
    const char *path = NULL;
    size_t path_len = 0;
    if (validate_lean_cstr(path_obj, &path, &path_len) < 0) {
        return mk_msg_err("ixde-unix: embedded NUL byte forbidden in socket path");
    }
    struct sockaddr_un addr;
    if (path_len == 0 || path_len >= sizeof(addr.sun_path)) {
        return mk_msg_err("ixde-unix: socket path empty or exceeds sun_path limit");
    }
    int sock_flags = SOCK_STREAM;
#ifdef SOCK_CLOEXEC
    sock_flags |= SOCK_CLOEXEC;
#endif
    int fd = socket(AF_UNIX, sock_flags, 0);
    if (fd < 0) return mk_errno_err("socket", errno);
#ifndef SOCK_CLOEXEC
    (void)fcntl(fd, F_SETFD, FD_CLOEXEC);
#endif
    if (apply_socket_timeouts(fd, IXDE_DEFAULT_SOCKET_TIMEOUT_MS) < 0) {
        int t_err = errno;
        close(fd);
        return mk_errno_err("setsockopt(SO_RCVTIMEO/SO_SNDTIMEO)", t_err);
    }

    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    memcpy(addr.sun_path, path, path_len + 1);

    for (;;) {
        if (connect(fd, (struct sockaddr *)&addr, sizeof(addr)) == 0) {
            return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
        }
        if (errno == EINTR) continue;
        int c_err = errno;
        close(fd);
        return mk_errno_err("connect", c_err);
    }
}

LEAN_EXPORT lean_obj_res ixde_unix_set_timeout(uint32_t fd_u32, uint32_t timeout_ms, lean_obj_arg world) {
    (void)world;
    int fd = -1;
    if (validate_fd(fd_u32, &fd) < 0) {
        return mk_errno_err("set_timeout", EBADF);
    }
    if (apply_socket_timeouts(fd, timeout_ms) < 0) {
        return mk_errno_err("set_timeout", errno);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixde_unix_close(uint32_t fd_u32, lean_obj_arg world) {
    (void)world;
    int fd = -1;
    if (validate_fd(fd_u32, &fd) == 0) {
        close(fd);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixde_unix_write_frame(uint32_t fd_u32, b_lean_obj_arg payload_obj, lean_obj_arg world) {
    (void)world;
    int fd = -1;
    if (validate_fd(fd_u32, &fd) < 0) {
        return mk_errno_err("write_frame", EBADF);
    }
    size_t sz = lean_sarray_size(payload_obj);
    if (sz > 0xFFFFFFFFu) {
        return mk_msg_err("ixde-unix: frame exceeds 4 GiB length header");
    }
    uint8_t hdr[4];
    uint32_t len = (uint32_t)sz;
    hdr[0] = (uint8_t)(len & 0xFFu);
    hdr[1] = (uint8_t)((len >> 8) & 0xFFu);
    hdr[2] = (uint8_t)((len >> 16) & 0xFFu);
    hdr[3] = (uint8_t)((len >> 24) & 0xFFu);

    if (write_all_fd(fd, hdr, 4) < 0) {
        return mk_errno_err("write_frame(hdr)", errno);
    }
    if (sz > 0) {
        const uint8_t *data = lean_sarray_cptr(payload_obj);
        if (write_all_fd(fd, data, sz) < 0) {
            return mk_errno_err("write_frame(body)", errno);
        }
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/*
 * Hardened length-prefixed frame reader:
 * - Enforces `(int)fd >= 0` and `len <= max_bytes`.
 * - NEVER allocates `len` bytes upfront: starts at `min(len, 64 KiB)` and grows
 *   incrementally ONLY as bytes actually arrive on the socket, preventing slow/stalling
 *   header-only OOM DoS!
 */
LEAN_EXPORT lean_obj_res ixde_unix_read_frame(uint32_t fd_u32, uint32_t max_bytes, lean_obj_arg world) {
    (void)world;
    int fd = -1;
    if (validate_fd(fd_u32, &fd) < 0) {
        return mk_errno_err("read_frame", EBADF);
    }
    uint8_t hdr[4];
    if (read_exact_fd(fd, hdr, 4) < 0) {
        return mk_errno_err("read_frame(hdr)", errno);
    }
    uint32_t len = ((uint32_t)hdr[0]) |
                   (((uint32_t)hdr[1]) << 8) |
                   (((uint32_t)hdr[2]) << 16) |
                   (((uint32_t)hdr[3]) << 24);
    if (len > max_bytes) {
        return mk_msg_err("ixde-unix: incoming frame length exceeds max_bytes limit");
    }
    if (len == 0) {
        return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
    }

    size_t target = (size_t)len;
    size_t cap = target < IXDE_READ_INITIAL_CAP ? target : IXDE_READ_INITIAL_CAP;
    uint8_t *buf = (uint8_t *)malloc(cap);
    if (buf == NULL) {
        return mk_errno_err("read_frame(malloc)", ENOMEM);
    }
    size_t off = 0;
    while (off < target) {
        if (off == cap) {
            size_t next_cap = cap <= (target / 2) ? (cap * 2) : target;
            if (next_cap > target) next_cap = target;
            uint8_t *grown = (uint8_t *)realloc(buf, next_cap);
            if (grown == NULL) {
                free(buf);
                return mk_errno_err("read_frame(realloc)", ENOMEM);
            }
            buf = grown;
            cap = next_cap;
        }
        ssize_t n = read(fd, buf + off, cap - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            int r_err = errno;
            free(buf);
            return mk_errno_err("read_frame(body)", r_err);
        }
        if (n == 0) {
            free(buf);
            return mk_errno_err("read_frame(body)", EPIPE);
        }
        off += (size_t)n;
    }

    lean_obj_res arr = lean_alloc_sarray(1, target, target);
    memcpy(lean_sarray_cptr(arr), buf, target);
    free(buf);
    return lean_io_result_mk_ok(arr);
}

/*
 * FD hygiene (leap pattern):
 * Duplicate fd 1 (original protocol stdout) to a fresh CLOEXEC FD, then redirect fd 1 -> fd 2 (stderr)
 * via dup2(2, 1) so any stray diagnostic stdout output never corrupts binary frames!
 */
LEAN_EXPORT lean_obj_res ixde_unix_dup_stdout_to_stderr(lean_obj_arg world) {
    (void)world;
    fflush(stdout);
    fflush(stderr);
#ifdef F_DUPFD_CLOEXEC
    int saved = fcntl(STDOUT_FILENO, F_DUPFD_CLOEXEC, 3);
#else
    int saved = dup(STDOUT_FILENO);
    if (saved >= 0) (void)fcntl(saved, F_SETFD, FD_CLOEXEC);
#endif
    if (saved < 0) return mk_errno_err("dup(stdout)", errno);
    if (dup2(STDERR_FILENO, STDOUT_FILENO) < 0) {
        int err = errno;
        close(saved);
        return mk_errno_err("dup2(2, 1)", err);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)saved));
}

LEAN_EXPORT lean_obj_res ixde_unix_restore_stdout(uint32_t saved_fd_u32, lean_obj_arg world) {
    (void)world;
    int saved_fd = -1;
    if (validate_fd(saved_fd_u32, &saved_fd) < 0) {
        return mk_errno_err("restore_stdout", EBADF);
    }
    fflush(stdout);
    if (dup2(saved_fd, STDOUT_FILENO) < 0) {
        return mk_errno_err("dup2(saved, 1)", errno);
    }
    close(saved_fd);
    return lean_io_result_mk_ok(lean_box(0));
}

/*
 * Flush file or directory to durable storage via `fsync`.
 * Opens with `O_RDONLY | O_CLOEXEC | O_NOFOLLOW` to refuse symlinks and avoid FD leaks.
 * Propagates ALL fsync errors (including `EROFS`, `EIO`, `ENOSPC`, `EDQUOT`), documenting
 * only `EINVAL` specifically on non-syncable pseudo-FS nodes (e.g. FIFO/pipe/special files).
 */
LEAN_EXPORT lean_obj_res ixde_unix_sync_path(b_lean_obj_arg path_obj, lean_obj_arg world) {
    (void)world;
    const char *path = NULL;
    if (validate_lean_cstr(path_obj, &path, NULL) < 0) {
        return mk_msg_err("ixde-unix: embedded NUL byte forbidden in syncPath");
    }
    int fd = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0) return mk_errno_err("open(sync)", errno);
    struct stat st;
    int stat_ok = (fstat(fd, &st) == 0);
    int rc = fsync(fd);
    int err = errno;
    close(fd);
    if (rc < 0) {
        /* Only allow EINVAL when target is explicitly a non-regular, non-directory special/pseudo-FS node. */
        if (err == EINVAL && stat_ok && !S_ISREG(st.st_mode) && !S_ISDIR(st.st_mode)) {
            return lean_io_result_mk_ok(lean_box(0));
        }
        return mk_errno_err("fsync", err);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/*
 * Create and durably write a brand-new file exclusively with `O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`,
 * enforcing `0600` permissions and `fsync` before closing. Fails closed on symlink or pre-existing file!
 */
LEAN_EXPORT lean_obj_res ixde_unix_write_file_excl(b_lean_obj_arg path_obj, b_lean_obj_arg bytes_obj, lean_obj_arg world) {
    (void)world;
    const char *path = NULL;
    if (validate_lean_cstr(path_obj, &path, NULL) < 0) {
        return mk_msg_err("ixde-unix: embedded NUL byte forbidden in writeFileExcl path");
    }
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, (mode_t)0600);
    if (fd < 0) {
        return mk_errno_err("open(O_CREAT|O_EXCL|O_NOFOLLOW)", errno);
    }
    size_t sz = lean_sarray_size(bytes_obj);
    if (sz > 0) {
        const uint8_t *data = lean_sarray_cptr(bytes_obj);
        if (write_all_fd(fd, data, sz) < 0) {
            int w_err = errno;
            close(fd);
            unlink(path);
            return mk_errno_err("write(excl)", w_err);
        }
    }
    if (fsync(fd) < 0) {
        int s_err = errno;
        close(fd);
        unlink(path);
        return mk_errno_err("fsync(excl)", s_err);
    }
    if (close(fd) < 0) {
        int c_err = errno;
        unlink(path);
        return mk_errno_err("close(excl)", c_err);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/*
 * Read exact `count` cryptographically secure random bytes directly from OS CSPRNG (`/dev/urandom`).
 * Fails closed on any short read or OS error; never falls back to PRNG/timestamps/counters.
 */
LEAN_EXPORT lean_obj_res ixde_unix_csprng_bytes(uint32_t count, lean_obj_arg world) {
    (void)world;
    if (count > 4096u) {
        return mk_msg_err("ixde-unix: csprng_bytes request exceeds 4096-byte cap");
    }
    lean_obj_res arr = lean_alloc_sarray(1, (size_t)count, (size_t)count);
    if (count == 0) {
        return lean_io_result_mk_ok(arr);
    }
    int fd = open("/dev/urandom", O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0) {
        int o_err = errno;
        lean_dec_ref(arr);
        return mk_errno_err("open(/dev/urandom)", o_err);
    }
    uint8_t *dst = lean_sarray_cptr(arr);
    if (read_exact_fd(fd, dst, (size_t)count) < 0) {
        int r_err = errno;
        close(fd);
        lean_dec_ref(arr);
        return mk_errno_err("read(/dev/urandom)", r_err);
    }
    close(fd);
    return lean_io_result_mk_ok(arr);
}

LEAN_EXPORT lean_obj_res ixde_unix_is_symlink(b_lean_obj_arg path_obj, lean_obj_arg world) {
    (void)world;
    const char *path = NULL;
    if (validate_lean_cstr(path_obj, &path, NULL) < 0) {
        return mk_msg_err("ixde-unix: embedded NUL byte forbidden in isSymlink path");
    }
    struct stat st;
    if (lstat(path, &st) < 0) {
        if (errno == ENOENT || errno == ENOTDIR) {
            return lean_io_result_mk_ok(lean_box(0)); /* false */
        }
        return mk_errno_err("lstat", errno);
    }
    return lean_io_result_mk_ok(lean_box(S_ISLNK(st.st_mode) ? 1 : 0));
}

LEAN_EXPORT lean_obj_res ixde_unix_stat_mode(b_lean_obj_arg path_obj, lean_obj_arg world) {
    (void)world;
    const char *path = NULL;
    if (validate_lean_cstr(path_obj, &path, NULL) < 0) {
        return mk_msg_err("ixde-unix: embedded NUL byte forbidden in statMode path");
    }
    struct stat st;
    if (stat(path, &st) < 0) {
        return mk_errno_err("stat", errno);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)(st.st_mode & 07777)));
}

LEAN_EXPORT lean_obj_res ixde_unix_symlink(b_lean_obj_arg target_obj, b_lean_obj_arg link_obj, lean_obj_arg world) {
    (void)world;
    const char *target = NULL;
    const char *link_path = NULL;
    if (validate_lean_cstr(target_obj, &target, NULL) < 0 ||
        validate_lean_cstr(link_obj, &link_path, NULL) < 0) {
        return mk_msg_err("ixde-unix: embedded NUL byte forbidden in symlink path");
    }
    if (symlink(target, link_path) < 0) {
        return mk_errno_err("symlink", errno);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixde_unix_time_sec(lean_obj_arg world) {
    (void)world;
    time_t now = time(NULL);
    uint64_t val = now > 0 ? (uint64_t)now : 0;
    return lean_io_result_mk_ok(lean_uint64_to_nat(val));
}

LEAN_EXPORT lean_obj_res ixde_unix_pipe_pair(lean_obj_arg world) {
    (void)world;
    int fds[2];
#ifdef O_CLOEXEC
    if (pipe2(fds, O_CLOEXEC) < 0) {
        return mk_errno_err("pipe2", errno);
    }
#else
    if (pipe(fds) < 0) {
        return mk_errno_err("pipe", errno);
    }
    (void)fcntl(fds[0], F_SETFD, FD_CLOEXEC);
    (void)fcntl(fds[1], F_SETFD, FD_CLOEXEC);
#endif
    lean_obj_res pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint32((uint32_t)fds[0]));
    lean_ctor_set(pair, 1, lean_box_uint32((uint32_t)fds[1]));
    return lean_io_result_mk_ok(pair);
}
