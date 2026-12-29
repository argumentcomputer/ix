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
#include <sys/types.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

/*
 * Minimal POSIX transport & hygiene shim for `IxDE.Server.Unix`:
 * - AF_UNIX SOCK_STREAM listener with strict 0o600 permissions
 * - Binary u32-LE length-prefixed framing with strict max-frame enforcement
 * - dup2(2, 1) stdout-to-stderr isolation returning saved protocol FD
 * - fsync(path) for crash-safe binary journals
 * - lstat symlink detection and stat mode inspection
 */

static lean_obj_res mk_errno_err(const char *ctx, int err) {
    char buf[256];
    snprintf(buf, sizeof(buf), "ixde-unix: %s: %s (errno=%d)", ctx, strerror(err), err);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(buf)));
}

static lean_obj_res mk_msg_err(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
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
    const char *path = lean_string_cstr(path_obj);
    size_t path_len = strlen(path);
    struct sockaddr_un addr;
    if (path_len == 0 || path_len >= sizeof(addr.sun_path)) {
        return mk_msg_err("ixde-unix: socket path empty or exceeds sun_path limit");
    }

    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return mk_errno_err("socket", errno);

    /* Remove stale socket file if present. */
    unlink(path);

    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    memcpy(addr.sun_path, path, path_len + 1);

    /* Bind under restrictive 0177 umask and explicitly chmod 0600 (owner-only). */
    mode_t old_mask = umask(0177);
    int rc = bind(fd, (struct sockaddr *)&addr, sizeof(addr));
    int bind_err = errno;
    umask(old_mask);
    if (rc < 0) {
        close(fd);
        return mk_errno_err("bind", bind_err);
    }
    if (chmod(path, 0600) < 0) {
        int ch_err = errno;
        close(fd);
        unlink(path);
        return mk_errno_err("chmod(0600)", ch_err);
    }
    if (listen(fd, 64) < 0) {
        int l_err = errno;
        close(fd);
        unlink(path);
        return mk_errno_err("listen", l_err);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res ixde_unix_accept(uint32_t listen_fd, lean_obj_arg world) {
    (void)world;
    for (;;) {
        int cfd = accept((int)listen_fd, NULL, NULL);
        if (cfd < 0) {
            if (errno == EINTR) continue;
            return mk_errno_err("accept", errno);
        }
        return lean_io_result_mk_ok(lean_box_uint32((uint32_t)cfd));
    }
}

LEAN_EXPORT lean_obj_res ixde_unix_connect(b_lean_obj_arg path_obj, lean_obj_arg world) {
    (void)world;
    const char *path = lean_string_cstr(path_obj);
    size_t path_len = strlen(path);
    struct sockaddr_un addr;
    if (path_len == 0 || path_len >= sizeof(addr.sun_path)) {
        return mk_msg_err("ixde-unix: socket path empty or exceeds sun_path limit");
    }
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return mk_errno_err("socket", errno);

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

LEAN_EXPORT lean_obj_res ixde_unix_close(uint32_t fd, lean_obj_arg world) {
    (void)world;
    if ((int)fd >= 0) {
        close((int)fd);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixde_unix_write_frame(uint32_t fd, b_lean_obj_arg payload_obj, lean_obj_arg world) {
    (void)world;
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

    if (write_all_fd((int)fd, hdr, 4) < 0) {
        return mk_errno_err("write_frame(hdr)", errno);
    }
    if (sz > 0) {
        const uint8_t *data = lean_sarray_cptr(payload_obj);
        if (write_all_fd((int)fd, data, sz) < 0) {
            return mk_errno_err("write_frame(body)", errno);
        }
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixde_unix_read_frame(uint32_t fd, uint32_t max_bytes, lean_obj_arg world) {
    (void)world;
    uint8_t hdr[4];
    if (read_exact_fd((int)fd, hdr, 4) < 0) {
        return mk_errno_err("read_frame(hdr)", errno);
    }
    uint32_t len = ((uint32_t)hdr[0]) |
                   (((uint32_t)hdr[1]) << 8) |
                   (((uint32_t)hdr[2]) << 16) |
                   (((uint32_t)hdr[3]) << 24);
    if (len > max_bytes) {
        return mk_msg_err("ixde-unix: incoming frame length exceeds max_bytes limit");
    }
    lean_obj_res arr = lean_alloc_sarray(1, (size_t)len, (size_t)len);
    if (len > 0) {
        uint8_t *dst = lean_sarray_cptr(arr);
        if (read_exact_fd((int)fd, dst, (size_t)len) < 0) {
            int err = errno;
            lean_dec_ref(arr);
            return mk_errno_err("read_frame(body)", err);
        }
    }
    return lean_io_result_mk_ok(arr);
}

/*
 * FD hygiene (leap pattern):
 * Duplicate fd 1 (original protocol stdout) to a fresh FD, then redirect fd 1 -> fd 2 (stderr)
 * via dup2(2, 1) so any stray diagnostic stdout output never corrupts binary frames!
 */
LEAN_EXPORT lean_obj_res ixde_unix_dup_stdout_to_stderr(lean_obj_arg world) {
    (void)world;
    fflush(stdout);
    fflush(stderr);
    int saved = dup(STDOUT_FILENO);
    if (saved < 0) return mk_errno_err("dup(stdout)", errno);
    if (dup2(STDERR_FILENO, STDOUT_FILENO) < 0) {
        int err = errno;
        close(saved);
        return mk_errno_err("dup2(2, 1)", err);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)saved));
}

LEAN_EXPORT lean_obj_res ixde_unix_restore_stdout(uint32_t saved_fd, lean_obj_arg world) {
    (void)world;
    fflush(stdout);
    if (dup2((int)saved_fd, STDOUT_FILENO) < 0) {
        return mk_errno_err("dup2(saved, 1)", errno);
    }
    close((int)saved_fd);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixde_unix_sync_path(b_lean_obj_arg path_obj, lean_obj_arg world) {
    (void)world;
    const char *path = lean_string_cstr(path_obj);
    int fd = open(path, O_RDONLY);
    if (fd < 0) return mk_errno_err("open(sync)", errno);
    int rc = fsync(fd);
    int err = errno;
    close(fd);
    if (rc < 0 && err != EINVAL && err != EROFS) {
        return mk_errno_err("fsync", err);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixde_unix_is_symlink(b_lean_obj_arg path_obj, lean_obj_arg world) {
    (void)world;
    const char *path = lean_string_cstr(path_obj);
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
    const char *path = lean_string_cstr(path_obj);
    struct stat st;
    if (stat(path, &st) < 0) {
        return mk_errno_err("stat", errno);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)(st.st_mode & 07777)));
}

LEAN_EXPORT lean_obj_res ixde_unix_symlink(b_lean_obj_arg target_obj, b_lean_obj_arg link_obj, lean_obj_arg world) {
    (void)world;
    const char *target = lean_string_cstr(target_obj);
    const char *link_path = lean_string_cstr(link_obj);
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
    if (pipe(fds) < 0) {
        return mk_errno_err("pipe", errno);
    }
    lean_obj_res pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint32((uint32_t)fds[0]));
    lean_ctor_set(pair, 1, lean_box_uint32((uint32_t)fds[1]));
    return lean_io_result_mk_ok(pair);
}
