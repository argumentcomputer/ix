#define _GNU_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

/*
 * Hardened POSIX transport, CSPRNG, strict-regular-file I/O & crash-recovery shim for `IxDE.Server.Unix`:
 * - Embedded-NUL validation on every Lean String path argument (no silent truncation)
 * - SOCK_CLOEXEC / O_CLOEXEC / O_NOFOLLOW across all descriptors
 * - ZERO process-wide `umask()` mutation (thread-safe in multi-threaded Lean runtime, P1-1)
 * - AF_UNIX SOCK_STREAM listener strictly pinned to an owner-only `0700` parent directory
 *   opened with `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC` and verified via `fstat(dirfd)`
 *   (`st_uid == geteuid()` and `(st_mode & 0077) == 0`), using `fstatat(dirfd, ...)` /
 *   `unlinkat(dirfd, ...)` and post-bind `fchmodat(dirfd, base, 0600, 0)` + re-verification
 *   (Linux ignores pre-bind `fchmod(fd, 0600)` on unbound AF_UNIX sockets; eliminating P1-1/P1-2/P2-1)
 * - Monotonic per-frame deadline (`CLOCK_MONOTONIC` + `poll()`) defeating slow-drip DoS (P2-10)
 * - Incremental direct-`lean_alloc_sarray` read growth (no 2x-target final copy spike, P2-10)
 * - Strict `(int)fd >= 0` validation on all FD syscalls & leak-free `restore_stdout` (P2-10)
 * - Strict `O_NOFOLLOW | O_NONBLOCK | S_ISREG` + exact-size/cap `pread` chunk reader (P1-6)
 * - OS CSPRNG (`/dev/urandom` with O_NOFOLLOW | O_CLOEXEC) for >=256-bit tokens/nonces
 * - Exclusive atomic temp-file creation (`O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`)
 * - Strict `fsync` error propagation (only exempting EINVAL on non-regular/non-dir pseudo-FS)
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

static uint64_t monotonic_now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0;
    }
    if (ts.tv_sec < 0) return 0;
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t effective_recv_timeout_ms(int fd) {
    struct timeval tv;
    socklen_t len = sizeof(tv);
    if (getsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, &len) == 0 && len == sizeof(tv)) {
        if (tv.tv_sec > 0 || tv.tv_usec > 0) {
            uint64_t ms = (uint64_t)tv.tv_sec * 1000ULL + (uint64_t)((tv.tv_usec + 999) / 1000);
            if (ms == 0) ms = 1;
            if (ms > UINT32_MAX) ms = UINT32_MAX;
            return (uint32_t)ms;
        }
    }
    return IXDE_DEFAULT_SOCKET_TIMEOUT_MS;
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

/*
 * Wait for `fd` to become readable without exceeding `deadline_ns` (monotonic clock),
 * then perform a single `read()`. Eliminates slow-drip per-read SO_RCVTIMEO resets (P2-10).
 */
static ssize_t read_some_deadline(int fd, uint8_t *buf, size_t max_len, uint64_t deadline_ns) {
    for (;;) {
        uint64_t now = monotonic_now_ns();
        if (deadline_ns > 0 && now >= deadline_ns) {
            errno = ETIMEDOUT;
            return -1;
        }
        int wait_ms = -1;
        if (deadline_ns > 0) {
            uint64_t rem_ns = deadline_ns - now;
            uint64_t rem_ms = (rem_ns + 999999ULL) / 1000000ULL;
            if (rem_ms == 0) rem_ms = 1;
            wait_ms = rem_ms > (uint64_t)INT_MAX ? INT_MAX : (int)rem_ms;
        }
        struct pollfd pfd;
        pfd.fd = fd;
        pfd.events = POLLIN;
        pfd.revents = 0;
        int prc = poll(&pfd, 1, wait_ms);
        if (prc < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (prc == 0) {
            errno = ETIMEDOUT;
            return -1;
        }
        if (pfd.revents & POLLNVAL) {
            errno = EBADF;
            return -1;
        }
        ssize_t n = read(fd, buf, max_len);
        if (n < 0) {
            if (errno == EINTR) continue;
            if (errno == EAGAIN || errno == EWOULDBLOCK) {
                /* Re-check monotonic deadline before retrying poll. */
                continue;
            }
            return -1;
        }
        return n;
    }
}

static int read_exact_deadline(int fd, uint8_t *buf, size_t len, uint64_t deadline_ns) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = read_some_deadline(fd, buf + off, len - off, deadline_ns);
        if (n < 0) return -1;
        if (n == 0) {
            errno = EPIPE;
            return -1;
        }
        off += (size_t)n;
    }
    return 0;
}

static int split_parent_and_base(const char *path, size_t path_len,
                                 char *parent_out, size_t parent_sz,
                                 const char **base_out) {
    if (path_len == 0 || path[path_len - 1] == '/') {
        return -1;
    }
    const char *slash = strrchr(path, '/');
    const char *base = NULL;
    if (slash == NULL) {
        if (parent_sz < 2) return -1;
        parent_out[0] = '.';
        parent_out[1] = '\0';
        base = path;
    } else if (slash == path) {
        if (parent_sz < 2) return -1;
        parent_out[0] = '/';
        parent_out[1] = '\0';
        base = slash + 1;
    } else {
        size_t plen = (size_t)(slash - path);
        if (plen >= parent_sz) return -1;
        memcpy(parent_out, path, plen);
        parent_out[plen] = '\0';
        base = slash + 1;
    }
    if (base[0] == '\0' || strcmp(base, ".") == 0 || strcmp(base, "..") == 0) {
        return -1;
    }
    *base_out = base;
    return 0;
}

/*
 * Open and authenticate a parent directory via `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC` and
 * `fstat(dirfd)` without touching process-wide `umask()` (P1-1, P1-2):
 * - Verifies `S_ISDIR(st_mode)` and `st_uid == geteuid()`.
 * - When `auto_chmod_owner != 0`, atomically tightens owned directory permissions via
 *   `fchmod(dirfd, 0700)`.
 * - Enforces `(st_mode & 0077) == 0` and `(st_mode & 0700) == 0700` fail-closed.
 */
static int open_verified_private_dir(const char *dir_path, int create_if_missing,
                                     int auto_chmod_owner, int *out_dirfd,
                                     int *out_errno, const char **out_msg) {
    *out_dirfd = -1;
    *out_errno = 0;
    *out_msg = NULL;

    int flags = O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC;
    int dirfd = open(dir_path, flags);
    if (dirfd < 0 && errno == ENOENT && create_if_missing) {
        if (mkdir(dir_path, (mode_t)0700) < 0 && errno != EEXIST) {
            *out_errno = errno;
            return -1;
        }
        dirfd = open(dir_path, flags);
    }
    if (dirfd < 0) {
        *out_errno = errno;
        return -1;
    }

    struct stat dst;
    if (fstat(dirfd, &dst) < 0) {
        *out_errno = errno;
        close(dirfd);
        return -1;
    }
    if (!S_ISDIR(dst.st_mode)) {
        close(dirfd);
        *out_msg = "ixde-unix: socket parent path is not a directory";
        return -1;
    }
    uid_t euid = geteuid();
    if (dst.st_uid != euid) {
        close(dirfd);
        *out_msg = "ixde-unix: socket parent directory must be owned by current euid (refusing shared directory)";
        return -1;
    }
    if (auto_chmod_owner && ((dst.st_mode & 07777) != 0700)) {
        if (fchmod(dirfd, (mode_t)0700) < 0) {
            *out_errno = errno;
            close(dirfd);
            return -1;
        }
        if (fstat(dirfd, &dst) < 0) {
            *out_errno = errno;
            close(dirfd);
            return -1;
        }
    }
    if (((dst.st_mode & 0077) != 0) || ((dst.st_mode & 0700) != 0700)) {
        close(dirfd);
        *out_msg = "ixde-unix: socket parent directory must be owner-only 0700 (group/other bits forbidden)";
        return -1;
    }

    *out_dirfd = dirfd;
    return 0;
}

LEAN_EXPORT lean_obj_res ixde_unix_ensure_private_dir(b_lean_obj_arg path_obj, lean_obj_arg world) {
    (void)world;
    const char *path = NULL;
    size_t path_len = 0;
    if (validate_lean_cstr(path_obj, &path, &path_len) < 0 || path_len == 0) {
        return mk_msg_err("ixde-unix: invalid or embedded-NUL path in ensurePrivateDir");
    }
    int dirfd = -1;
    int err = 0;
    const char *msg = NULL;
    if (open_verified_private_dir(path, 1, 1, &dirfd, &err, &msg) < 0) {
        if (msg != NULL) return mk_msg_err(msg);
        return mk_errno_err("ensurePrivateDir", err);
    }
    close(dirfd);
    return lean_io_result_mk_ok(lean_box(0));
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

    char parent_dir[sizeof(addr.sun_path) + 4];
    const char *base_name = NULL;
    if (split_parent_and_base(path, path_len, parent_dir, sizeof(parent_dir), &base_name) < 0) {
        return mk_msg_err("ixde-unix: invalid socket path parent/basename");
    }

    /*
     * P1-1 & P1-2: Open/verify parent directory via `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`
     * + `fstat(dirfd)` enforcing `st_uid == geteuid()` and strict `0700` permissions, WITHOUT
     * mutating process-wide `umask()`. Missing leaf parent directories are created `0700`.
     */
    int dirfd = -1;
    int dir_err = 0;
    const char *dir_msg = NULL;
    if (open_verified_private_dir(parent_dir, 1, 0, &dirfd, &dir_err, &dir_msg) < 0) {
        if (dir_msg != NULL) return mk_msg_err(dir_msg);
        return mk_errno_err("open(0700 socket parent dir)", dir_err);
    }

    int sock_flags = SOCK_STREAM;
#ifdef SOCK_CLOEXEC
    sock_flags |= SOCK_CLOEXEC;
#endif
    int fd = socket(AF_UNIX, sock_flags, 0);
    if (fd < 0) {
        int s_err = errno;
        close(dirfd);
        return mk_errno_err("socket", s_err);
    }
#ifndef SOCK_CLOEXEC
    (void)fcntl(fd, F_SETFD, FD_CLOEXEC);
#endif

    /*
     * Refuse to unlink anything that is not an existing Unix domain socket owned by euid,
     * anchored strictly to `dirfd` (`fstatat`/`unlinkat`, eliminating P1-2 path-walk races).
     */
    uid_t euid = geteuid();
    struct stat st;
    errno = 0;
    if (fstatat(dirfd, base_name, &st, AT_SYMLINK_NOFOLLOW) == 0) {
        if (!S_ISSOCK(st.st_mode)) {
            close(fd);
            close(dirfd);
            return mk_msg_err("ixde-unix: refusing to unlink non-socket path before bind");
        }
        if (st.st_uid != euid) {
            close(fd);
            close(dirfd);
            return mk_msg_err("ixde-unix: refusing to unlink socket owned by another user");
        }
        if (unlinkat(dirfd, base_name, 0) < 0 && errno != ENOENT) {
            int u_err = errno;
            close(fd);
            close(dirfd);
            return mk_errno_err("unlinkat(stale socket)", u_err);
        }
    } else if (errno != ENOENT) {
        int s_err = errno;
        close(fd);
        close(dirfd);
        return mk_errno_err("fstatat(socket path)", s_err);
    }

    /*
     * P1-1 / P2-1: Never touch process-wide `umask()`. Note that Linux ignores pre-bind
     * `fchmod(fd, 0600)` on unbound `AF_UNIX` sockets (it modifies only the anonymous sockfs
     * inode, not the newly created filesystem socket node). Instead, `dirfd` is already
     * verified owner-only `0700` (`O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`), so no other user
     * can traverse `parent_dir` or race `bind()` -> `fchmodat(dirfd, base_name, 0600, 0)`.
     */
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    memcpy(addr.sun_path, path, path_len + 1);

    if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
        int bind_err = errno;
        close(fd);
        close(dirfd);
        return mk_errno_err("bind", bind_err);
    }

    /*
     * Verify post-bind node relative to `dirfd` (resetting `errno = 0`, P1-2), then
     * unconditionally apply post-bind `fchmodat(dirfd, base_name, 0600, 0)` (P2-1) and
     * re-verify exact owner-only `0600` socket permissions via `AT_SYMLINK_NOFOLLOW`.
     */
    errno = 0;
    if (fstatat(dirfd, base_name, &st, AT_SYMLINK_NOFOLLOW) < 0) {
        int v_err = errno;
        close(fd);
        close(dirfd);
        return mk_errno_err("fstatat(post-bind socket)", v_err);
    }
    if (!S_ISSOCK(st.st_mode) || st.st_uid != euid) {
        close(fd);
        close(dirfd);
        return mk_msg_err("ixde-unix: post-bind verification failed (non-socket or foreign owner)");
    }
    if (fchmodat(dirfd, base_name, (mode_t)0600, 0) < 0) {
        int c_err = errno;
        (void)unlinkat(dirfd, base_name, 0);
        close(fd);
        close(dirfd);
        return mk_errno_err("fchmodat(0600 socket)", c_err);
    }
    errno = 0;
    if (fstatat(dirfd, base_name, &st, AT_SYMLINK_NOFOLLOW) < 0) {
        int v_err = errno;
        (void)unlinkat(dirfd, base_name, 0);
        close(fd);
        close(dirfd);
        return mk_errno_err("fstatat(re-verify socket)", v_err);
    }
    if (!S_ISSOCK(st.st_mode) || st.st_uid != euid || ((st.st_mode & 0777) != 0600)) {
        if (S_ISSOCK(st.st_mode) && st.st_uid == euid) {
            (void)unlinkat(dirfd, base_name, 0);
        }
        close(fd);
        close(dirfd);
        return mk_msg_err("ixde-unix: socket failed 0600 owner-only verification");
    }

    if (listen(fd, 64) < 0) {
        int l_err = errno;
        (void)unlinkat(dirfd, base_name, 0);
        close(fd);
        close(dirfd);
        return mk_errno_err("listen", l_err);
    }
    close(dirfd);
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
 * Hardened length-prefixed frame reader (P2-10):
 * - Enforces `(int)fd >= 0` and `len <= max_bytes`.
 * - Enforces a monotonic per-frame deadline via `CLOCK_MONOTONIC` + `poll()` so slow-drip
 *   clients cannot hold a handler thread indefinitely.
 * - Allocates directly into a Lean `ByteArray` (`lean_alloc_sarray`), starting at
 *   `min(len, 64 KiB)` and growing incrementally ONLY as bytes arrive — eliminating both
 *   upfront OOM DoS and the final `2x target` copy spike!
 */
LEAN_EXPORT lean_obj_res ixde_unix_read_frame(uint32_t fd_u32, uint32_t max_bytes, lean_obj_arg world) {
    (void)world;
    int fd = -1;
    if (validate_fd(fd_u32, &fd) < 0) {
        return mk_errno_err("read_frame", EBADF);
    }
    uint32_t timeout_ms = effective_recv_timeout_ms(fd);
    uint64_t now_ns = monotonic_now_ns();
    uint64_t deadline_ns = now_ns > 0 ? (now_ns + (uint64_t)timeout_ms * 1000000ULL) : 0;

    uint8_t hdr[4];
    if (read_exact_deadline(fd, hdr, 4, deadline_ns) < 0) {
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
    lean_obj_res arr = lean_alloc_sarray(1, 0, cap);
    size_t off = 0;
    while (off < target) {
        if (off == cap) {
            size_t next_cap = cap <= (target / 2) ? (cap * 2) : target;
            if (next_cap > target) next_cap = target;
            lean_obj_res grown = lean_alloc_sarray(1, off, next_cap);
            memcpy(lean_sarray_cptr(grown), lean_sarray_cptr(arr), off);
            lean_dec_ref(arr);
            arr = grown;
            cap = next_cap;
        }
        ssize_t n = read_some_deadline(fd, lean_sarray_cptr(arr) + off, cap - off, deadline_ns);
        if (n < 0) {
            int r_err = errno;
            lean_dec_ref(arr);
            return mk_errno_err("read_frame(body)", r_err);
        }
        if (n == 0) {
            lean_dec_ref(arr);
            return mk_errno_err("read_frame(body)", EPIPE);
        }
        off += (size_t)n;
        lean_sarray_set_size(arr, off);
    }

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
        int err = errno;
        /* P2-10: Never leak `saved_fd` even if `dup2` fails! */
        close(saved_fd);
        return mk_errno_err("dup2(saved, 1)", err);
    }
    close(saved_fd);
    return lean_io_result_mk_ok(lean_box(0));
}

/*
 * Flush file or directory to durable storage via `fsync`.
 * Opens with `O_RDONLY | O_CLOEXEC | O_NOFOLLOW` to refuse symlinks and avoid FD leaks.
 * Propagates ALL fsync errors (including `EROFS`, `EIO`, `ENOSPC`, `EDQUOT`), exempting
 * only `EINVAL` specifically on non-regular, non-directory special/pseudo-FS nodes.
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
 * Strict regular-file range reader (`pread`) for O(N) LocalV10Hydrator chunk hydration (P1-6):
 * - Opens with `O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK` (refuses symlinks & never blocks on FIFOs)
 * - Verifies `fstat(fd)`: `S_ISREG(st_mode)`, `st_size <= max_total_size` (when non-zero), and
 *   `st_size == expected_total_size` (when `expected_total_size != UINT64_MAX`)
 * - Reads ONLY exact `[offset, offset + len)` bytes via `pread()`!
 */
static int pread_exact_fd(int fd, uint8_t *buf, size_t len, uint64_t offset) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = pread(fd, buf + off, len - off, (off_t)(offset + (uint64_t)off));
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

LEAN_EXPORT lean_obj_res ixde_unix_read_file_range_strict(
    b_lean_obj_arg path_obj,
    uint64_t offset,
    uint64_t len,
    uint64_t expected_total_size,
    uint64_t max_total_size,
    lean_obj_arg world) {
    (void)world;
    const char *path = NULL;
    if (validate_lean_cstr(path_obj, &path, NULL) < 0) {
        return mk_msg_err("ixde-unix: embedded NUL byte forbidden in readFileRangeStrict path");
    }
    int fd = open(path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) {
        return mk_errno_err("open(O_NOFOLLOW|O_NONBLOCK)", errno);
    }
    struct stat st;
    if (fstat(fd, &st) < 0) {
        int s_err = errno;
        close(fd);
        return mk_errno_err("fstat(readFileRangeStrict)", s_err);
    }
    if (!S_ISREG(st.st_mode)) {
        close(fd);
        return mk_msg_err("ixde-unix: refusing non-regular file (S_ISREG required)");
    }
    if (st.st_size < 0) {
        close(fd);
        return mk_msg_err("ixde-unix: negative file size");
    }
    uint64_t fsize = (uint64_t)st.st_size;
    if (max_total_size > 0 && fsize > max_total_size) {
        close(fd);
        return mk_msg_err("ixde-unix: file size exceeds max_total_size cap");
    }
    if (expected_total_size != UINT64_MAX && fsize != expected_total_size) {
        close(fd);
        return mk_msg_err("ixde-unix: file size mismatch vs expected_total_size");
    }
    if (offset > fsize || len > fsize - offset) {
        close(fd);
        return mk_msg_err("ixde-unix: requested byte range exceeds file size");
    }
    if (len > (uint64_t)SIZE_MAX) {
        close(fd);
        return mk_msg_err("ixde-unix: requested range length exceeds SIZE_MAX");
    }
    size_t req_len = (size_t)len;
    lean_obj_res arr = lean_alloc_sarray(1, req_len, req_len);
    if (req_len > 0) {
        if (pread_exact_fd(fd, lean_sarray_cptr(arr), req_len, offset) < 0) {
            int r_err = errno;
            close(fd);
            lean_dec_ref(arr);
            return mk_errno_err("pread(readFileRangeStrict)", r_err);
        }
    }
    close(fd);
    return lean_io_result_mk_ok(arr);
}

LEAN_EXPORT lean_obj_res ixde_unix_read_file_strict(
    b_lean_obj_arg path_obj,
    uint64_t expected_total_size,
    uint64_t max_total_size,
    lean_obj_arg world) {
    (void)world;
    const char *path = NULL;
    if (validate_lean_cstr(path_obj, &path, NULL) < 0) {
        return mk_msg_err("ixde-unix: embedded NUL byte forbidden in readFileStrict path");
    }
    int fd = open(path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) {
        return mk_errno_err("open(O_NOFOLLOW|O_NONBLOCK)", errno);
    }
    struct stat st;
    if (fstat(fd, &st) < 0) {
        int s_err = errno;
        close(fd);
        return mk_errno_err("fstat(readFileStrict)", s_err);
    }
    if (!S_ISREG(st.st_mode)) {
        close(fd);
        return mk_msg_err("ixde-unix: refusing non-regular file (S_ISREG required)");
    }
    if (st.st_size < 0) {
        close(fd);
        return mk_msg_err("ixde-unix: negative file size");
    }
    uint64_t fsize = (uint64_t)st.st_size;
    if (max_total_size > 0 && fsize > max_total_size) {
        close(fd);
        return mk_msg_err("ixde-unix: file size exceeds max_total_size cap");
    }
    if (expected_total_size != UINT64_MAX && fsize != expected_total_size) {
        close(fd);
        return mk_msg_err("ixde-unix: file size mismatch vs expected_total_size");
    }
    if (fsize > (uint64_t)SIZE_MAX) {
        close(fd);
        return mk_msg_err("ixde-unix: file size exceeds SIZE_MAX");
    }
    size_t req_len = (size_t)fsize;
    lean_obj_res arr = lean_alloc_sarray(1, req_len, req_len);
    if (req_len > 0) {
        if (pread_exact_fd(fd, lean_sarray_cptr(arr), req_len, 0) < 0) {
            int r_err = errno;
            close(fd);
            lean_dec_ref(arr);
            return mk_errno_err("pread(readFileStrict)", r_err);
        }
    }
    close(fd);
    return lean_io_result_mk_ok(arr);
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

/*
 * Bind and listen on TCP strictly on IPv4 loopback `127.0.0.1` (`INADDR_LOOPBACK`).
 * Physically refuses external interfaces by hardcoding `htonl(INADDR_LOOPBACK)`.
 * If `port == 0`, the kernel assigns an ephemeral port, returned in `(fd, actualPort)`.
 */
LEAN_EXPORT lean_obj_res ixde_unix_tcp_listen_loopback(uint16_t port, lean_obj_arg world) {
    (void)world;
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) {
        return mk_errno_err("socket(AF_INET)", errno);
    }
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = htons(port);

    if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
        int b_err = errno;
        close(fd);
        return mk_errno_err("bind(127.0.0.1)", b_err);
    }
    if (listen(fd, 64) < 0) {
        int l_err = errno;
        close(fd);
        return mk_errno_err("listen(127.0.0.1)", l_err);
    }
    struct sockaddr_in bound;
    socklen_t blen = sizeof(bound);
    if (getsockname(fd, (struct sockaddr *)&bound, &blen) < 0) {
        int g_err = errno;
        close(fd);
        return mk_errno_err("getsockname(127.0.0.1)", g_err);
    }
    uint16_t actual_port = ntohs(bound.sin_port);
    lean_obj_res pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint32((uint32_t)fd));
    lean_ctor_set(pair, 1, lean_box_uint32((uint32_t)actual_port));
    return lean_io_result_mk_ok(pair);
}

/*
 * Read a bounded HTTP request header block (up to `\r\n\r\n` or `max_bytes`, capped at 64 KiB)
 * under monotonic per-request deadline (`read_some_deadline`, defeating slow-drip DoS).
 */
LEAN_EXPORT lean_obj_res ixde_unix_read_http_request(uint32_t fd_u32, uint32_t max_bytes, lean_obj_arg world) {
    (void)world;
    int fd = -1;
    if (validate_fd(fd_u32, &fd) < 0) {
        return mk_msg_err("ixde-unix: invalid fd in readHttpRequest");
    }
    size_t cap = (size_t)(max_bytes == 0u ? 16384u : max_bytes);
    if (cap > 65536u) cap = 65536u;
    uint8_t *tmp = (uint8_t *)malloc(cap);
    if (tmp == NULL) {
        return mk_errno_err("malloc(readHttpRequest)", ENOMEM);
    }
    uint32_t timeout_ms = effective_recv_timeout_ms(fd);
    uint64_t now_ns = monotonic_now_ns();
    uint64_t deadline_ns = now_ns > 0 ? now_ns + (uint64_t)timeout_ms * 1000000ULL : 0ULL;
    size_t len = 0;
    while (len < cap) {
        ssize_t n = read_some_deadline(fd, tmp + len, cap - len, deadline_ns);
        if (n < 0) {
            int r_err = errno;
            free(tmp);
            return mk_errno_err("read(readHttpRequest)", r_err);
        }
        if (n == 0) break;
        len += (size_t)n;
        if (len >= 4) {
            int found = 0;
            for (size_t i = 0; i + 3 < len; i++) {
                if (tmp[i] == '\r' && tmp[i + 1] == '\n' && tmp[i + 2] == '\r' && tmp[i + 3] == '\n') {
                    found = 1;
                    break;
                }
            }
            if (found) break;
        }
    }
    lean_obj_res arr = lean_alloc_sarray(1, len, len);
    if (len > 0) {
        memcpy(lean_sarray_cptr(arr), tmp, len);
    }
    free(tmp);
    return lean_io_result_mk_ok(arr);
}

/* Write all raw bytes to `fd` (used for read-only loopback HTTP/1.1 responses). */
LEAN_EXPORT lean_obj_res ixde_unix_write_all(uint32_t fd_u32, b_lean_obj_arg payload_obj, lean_obj_arg world) {
    (void)world;
    int fd = -1;
    if (validate_fd(fd_u32, &fd) < 0) {
        return mk_msg_err("ixde-unix: invalid fd in writeAll");
    }
    size_t len = lean_sarray_size(payload_obj);
    if (len > 0) {
        const uint8_t *ptr = lean_sarray_cptr(payload_obj);
        if (write_all_fd(fd, ptr, len) < 0) {
            return mk_errno_err("writeAll", errno);
        }
    }
    return lean_io_result_mk_ok(lean_box(0));
}
