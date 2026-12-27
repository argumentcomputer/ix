/*
 * Freestanding Zero-Libc Implementation for Static `ixosd-native`
 *
 * Provides raw Linux x86-64 syscall wrappers, `getdents64` directory iteration,
 * a thread-safe segregated-list + `mmap` allocator, freestanding memory/string/
 * sort primitives, and minimal unbuffered `stdio` + C99 `vsnprintf`.
 *
 * Compiled with:
 *   -nostdinc -isystem <gcc-include> -ffreestanding -fno-stack-protector
 *   -fno-builtin -O2 -Wall -Wextra -Werror -DIXOS_NOLIBC
 *
 * External symbols referenced: ONLY `pthread_mutex_lock` and `pthread_mutex_unlock`.
 */

#ifndef _LIBC_LIMITS_H_
#define _LIBC_LIMITS_H_ 1
#endif
#include "nolibc_sys.h"

typedef uint64_t __attribute__((aligned(1), may_alias)) ixos_u64_ua;

/* ===================== 1. Raw Linux x86-64 Syscall Wrappers ===================== */

ssize_t read(int fd, void *buf, size_t count) {
    return (ssize_t)ixos_set_errno_ret(
        ixos_sys3(SYS_read, (long)fd, (long)(uintptr_t)buf, (long)count));
}

ssize_t write(int fd, const void *buf, size_t count) {
    return (ssize_t)ixos_set_errno_ret(
        ixos_sys3(SYS_write, (long)fd, (long)(uintptr_t)buf, (long)count));
}

ssize_t pread(int fd, void *buf, size_t count, off_t offset) {
    return (ssize_t)ixos_set_errno_ret(
        ixos_sys4(SYS_pread64, (long)fd, (long)(uintptr_t)buf, (long)count, (long)offset));
}

ssize_t pwrite(int fd, const void *buf, size_t count, off_t offset) {
    return (ssize_t)ixos_set_errno_ret(
        ixos_sys4(SYS_pwrite64, (long)fd, (long)(uintptr_t)buf, (long)count, (long)offset));
}

int open(const char *pathname, int flags, ...) {
    mode_t mode = 0u;
    if ((flags & O_CREAT) != 0) {
        va_list ap;
        va_start(ap, flags);
        mode = (mode_t)va_arg(ap, unsigned int);
        va_end(ap);
    }
    return (int)ixos_set_errno_ret(
        ixos_sys4(SYS_openat, (long)AT_FDCWD, (long)(uintptr_t)pathname, (long)flags, (long)mode));
}

int close(int fd) {
    return (int)ixos_set_errno_ret(ixos_sys1(SYS_close, (long)fd));
}

int fstat(int fd, struct stat *statbuf) {
    return (int)ixos_set_errno_ret(
        ixos_sys2(SYS_fstat, (long)fd, (long)(uintptr_t)statbuf));
}

int fstatat(int dirfd, const char *pathname, struct stat *statbuf, int flags) {
    return (int)ixos_set_errno_ret(
        ixos_sys4(SYS_newfstatat, (long)dirfd, (long)(uintptr_t)pathname,
                  (long)(uintptr_t)statbuf, (long)flags));
}

int mkdirat(int dirfd, const char *pathname, mode_t mode) {
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_mkdirat, (long)dirfd, (long)(uintptr_t)pathname, (long)mode));
}

int unlink(const char *pathname) {
    return (int)ixos_set_errno_ret(ixos_sys1(SYS_unlink, (long)(uintptr_t)pathname));
}

int unlinkat(int dirfd, const char *pathname, int flags) {
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_unlinkat, (long)dirfd, (long)(uintptr_t)pathname, (long)flags));
}

int renameat(int olddirfd, const char *oldpath, int newdirfd, const char *newpath) {
    return (int)ixos_set_errno_ret(
        ixos_sys4(SYS_renameat, (long)olddirfd, (long)(uintptr_t)oldpath,
                  (long)newdirfd, (long)(uintptr_t)newpath));
}

void *mmap(void *addr, size_t length, int prot, int flags, int fd, off_t offset) {
    long r = ixos_sys6(SYS_mmap, (long)(uintptr_t)addr, (long)length, (long)prot,
                       (long)flags, (long)fd, (long)offset);
    if ((unsigned long)r > (unsigned long)-4096L) {
        errno = (int)(-r);
        return MAP_FAILED;
    }
    return (void *)(uintptr_t)r;
}

int munmap(void *addr, size_t length) {
    return (int)ixos_set_errno_ret(
        ixos_sys2(SYS_munmap, (long)(uintptr_t)addr, (long)length));
}

int mprotect(void *addr, size_t len, int prot) {
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_mprotect, (long)(uintptr_t)addr, (long)len, (long)prot));
}

int ioctl(int fd, unsigned long request, ...) {
    va_list ap;
    va_start(ap, request);
    unsigned long arg = va_arg(ap, unsigned long);
    va_end(ap);
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_ioctl, (long)fd, (long)request, (long)arg));
}

int poll(struct pollfd *fds, nfds_t nfds, int timeout) {
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_poll, (long)(uintptr_t)fds, (long)nfds, (long)timeout));
}

int epoll_create1(int flags) {
    return (int)ixos_set_errno_ret(ixos_sys1(SYS_epoll_create1, (long)flags));
}

int epoll_ctl(int epfd, int op, int fd, struct epoll_event *event) {
    return (int)ixos_set_errno_ret(
        ixos_sys4(SYS_epoll_ctl, (long)epfd, (long)op, (long)fd, (long)(uintptr_t)event));
}

int epoll_wait(int epfd, struct epoll_event *events, int maxevents, int timeout) {
    return (int)ixos_set_errno_ret(
        ixos_sys6(SYS_epoll_pwait, (long)epfd, (long)(uintptr_t)events,
                  (long)maxevents, (long)timeout, 0L, 8L));
}

int socket(int domain, int type, int protocol) {
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_socket, (long)domain, (long)type, (long)protocol));
}

int connect(int sockfd, const struct sockaddr *addr, socklen_t addrlen) {
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_connect, (long)sockfd, (long)(uintptr_t)addr, (long)addrlen));
}

int bind(int sockfd, const struct sockaddr *addr, socklen_t addrlen) {
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_bind, (long)sockfd, (long)(uintptr_t)addr, (long)addrlen));
}

int listen(int sockfd, int backlog) {
    return (int)ixos_set_errno_ret(ixos_sys2(SYS_listen, (long)sockfd, (long)backlog));
}

int accept(int sockfd, struct sockaddr *addr, socklen_t *addrlen) {
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_accept, (long)sockfd, (long)(uintptr_t)addr, (long)(uintptr_t)addrlen));
}

int accept4(int sockfd, struct sockaddr *addr, socklen_t *addrlen, int flags) {
    return (int)ixos_set_errno_ret(
        ixos_sys4(SYS_accept4, (long)sockfd, (long)(uintptr_t)addr,
                  (long)(uintptr_t)addrlen, (long)flags));
}

ssize_t sendto(int sockfd, const void *buf, size_t len, int flags,
               const struct sockaddr *dest_addr, socklen_t addrlen) {
    return (ssize_t)ixos_set_errno_ret(
        ixos_sys6(SYS_sendto, (long)sockfd, (long)(uintptr_t)buf, (long)len,
                  (long)flags, (long)(uintptr_t)dest_addr, (long)addrlen));
}

ssize_t recvfrom(int sockfd, void *buf, size_t len, int flags,
                 struct sockaddr *src_addr, socklen_t *addrlen) {
    return (ssize_t)ixos_set_errno_ret(
        ixos_sys6(SYS_recvfrom, (long)sockfd, (long)(uintptr_t)buf, (long)len,
                  (long)flags, (long)(uintptr_t)src_addr, (long)(uintptr_t)addrlen));
}

int getsockname(int sockfd, struct sockaddr *addr, socklen_t *addrlen) {
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_getsockname, (long)sockfd, (long)(uintptr_t)addr,
                  (long)(uintptr_t)addrlen));
}

int getpeername(int sockfd, struct sockaddr *addr, socklen_t *addrlen) {
    return (int)ixos_set_errno_ret(
        ixos_sys3(SYS_getpeername, (long)sockfd, (long)(uintptr_t)addr,
                  (long)(uintptr_t)addrlen));
}

int setsockopt(int sockfd, int level, int optname,
               const void *optval, socklen_t optlen) {
    return (int)ixos_set_errno_ret(
        ixos_sys5(SYS_setsockopt, (long)sockfd, (long)level, (long)optname,
                  (long)(uintptr_t)optval, (long)optlen));
}

int getsockopt(int sockfd, int level, int optname,
               void *optval, socklen_t *optlen) {
    return (int)ixos_set_errno_ret(
        ixos_sys5(SYS_getsockopt, (long)sockfd, (long)level, (long)optname,
                  (long)(uintptr_t)optval, (long)(uintptr_t)optlen));
}

int shutdown(int sockfd, int how) {
    return (int)ixos_set_errno_ret(ixos_sys2(SYS_shutdown, (long)sockfd, (long)how));
}

int clock_gettime(clockid_t clk_id, struct timespec *tp) {
    return (int)ixos_set_errno_ret(
        ixos_sys2(SYS_clock_gettime, (long)clk_id, (long)(uintptr_t)tp));
}

sighandler_t signal(int signum, sighandler_t handler) {
    struct k_sigaction {
        void         (*sa_handler)(int);
        unsigned long  sa_flags;
        void         (*sa_restorer)(void);
        uint64_t       sa_mask;
    };
    struct k_sigaction act;
    struct k_sigaction old;
    memset(&act, 0, sizeof(act));
    memset(&old, 0, sizeof(old));
    act.sa_handler = handler;
    long r = ixos_sys4(SYS_rt_sigaction, (long)signum,
                       (long)(uintptr_t)&act, (long)(uintptr_t)&old, 8L);
    if (r < 0 && r >= -4095L) {
        errno = (int)(-r);
        return SIG_ERR;
    }
    return old.sa_handler;
}

long syscall(long number, ...) {
    va_list ap;
    va_start(ap, number);
    long a1 = va_arg(ap, long);
    long a2 = va_arg(ap, long);
    long a3 = va_arg(ap, long);
    long a4 = va_arg(ap, long);
    long a5 = va_arg(ap, long);
    long a6 = va_arg(ap, long);
    va_end(ap);
    return ixos_set_errno_ret(ixos_sys6(number, a1, a2, a3, a4, a5, a6));
}

/* ===================== 2. Directory Iteration (`getdents64`) ===================== */

struct _IxosDir {
    int           fd;
    size_t        pos;
    size_t        len;
    struct dirent cur;
    uint8_t       buf[4096];
};

DIR *fdopendir(int fd) {
    if (fd < 0) {
        errno = EBADF;
        return NULL;
    }
    DIR *d = (DIR *)malloc(sizeof(struct _IxosDir));
    if (!d) {
        errno = ENOMEM;
        return NULL;
    }
    memset(d, 0, sizeof(struct _IxosDir));
    d->fd = fd;
    return d;
}

struct dirent *readdir(DIR *d) {
    if (!d) {
        errno = EBADF;
        return NULL;
    }
    if (d->pos >= d->len) {
        long r;
        do {
            r = ixos_sys3(SYS_getdents64, (long)d->fd,
                          (long)(uintptr_t)d->buf, (long)sizeof(d->buf));
        } while (r == -EINTR);
        if (r <= 0) {
            if (r < 0 && r >= -4095L) {
                errno = (int)(-r);
            }
            d->pos = 0u;
            d->len = 0u;
            return NULL;
        }
        d->pos = 0u;
        d->len = (size_t)r;
    }

    size_t rem = d->len - d->pos;
    if (rem < 19u) {
        d->pos = d->len;
        return NULL;
    }

    const uint8_t *p = d->buf + d->pos;
    uint64_t d_ino = 0ULL;
    int64_t  d_off = 0LL;
    uint16_t d_reclen = 0u;
    memcpy(&d_ino, p + 0u, 8u);
    memcpy(&d_off, p + 8u, 8u);
    memcpy(&d_reclen, p + 16u, 2u);
    uint8_t d_type = p[18u];

    if (d_reclen < 19u || (size_t)d_reclen > rem) {
        d->pos = d->len;
        return NULL;
    }

    size_t max_name = (size_t)d_reclen - 19u;
    size_t nlen = 0u;
    while (nlen < max_name && p[19u + nlen] != 0u) {
        nlen++;
    }
    if (nlen > sizeof(d->cur.d_name) - 1u) {
        nlen = sizeof(d->cur.d_name) - 1u;
    }

    d->cur.d_ino    = (ino_t)d_ino;
    d->cur.d_off    = (off_t)d_off;
    d->cur.d_reclen = (unsigned short)d_reclen;
    d->cur.d_type   = (unsigned char)d_type;
    memcpy(d->cur.d_name, p + 19u, nlen);
    d->cur.d_name[nlen] = '\0';

    d->pos += (size_t)d_reclen;
    return &d->cur;
}

int dirfd(DIR *d) {
    if (!d) {
        errno = EINVAL;
        return -1;
    }
    return d->fd;
}

int closedir(DIR *d) {
    if (!d) {
        errno = EBADF;
        return -1;
    }
    int fd = d->fd;
    free(d);
    return close(fd);
}

/* ===================== 3. Thread-Safe Allocator ===================== */

#define ALLOC_NUM_CLASSES 11u
#define ALLOC_MAX_SMALL   16384u
#define ALLOC_CHUNK_BYTES 65536u
#define ALLOC_LARGE_MARK  0xFFFFFFFFULL

typedef struct {
    size_t   size;
    uint64_t cls_or_large;
} AllocHdr;

_Static_assert(sizeof(AllocHdr) == 16u, "AllocHdr must be 16 bytes");

typedef union AllocBlock {
    AllocHdr          hdr;
    union AllocBlock *next;
} AllocBlock;

static pthread_mutex_t g_alloc_lock = PTHREAD_MUTEX_INITIALIZER;
static AllocBlock     *g_free_lists[ALLOC_NUM_CLASSES];

static inline size_t alloc_page_align(size_t n) {
    return (n + 4095u) & ~(size_t)4095u;
}

void *malloc(size_t size) {
    size_t req = (size == 0u) ? 1u : size;
    if (req > SIZE_MAX - sizeof(AllocHdr) - 4095u) {
        errno = ENOMEM;
        return NULL;
    }
    size_t total = req + sizeof(AllocHdr);

    if (total > ALLOC_MAX_SMALL) {
        size_t map_len = alloc_page_align(total);
        void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (mem == MAP_FAILED) {
            errno = ENOMEM;
            return NULL;
        }
        AllocHdr *hdr = (AllocHdr *)mem;
        hdr->size         = size;
        hdr->cls_or_large = ALLOC_LARGE_MARK;
        return (void *)(hdr + 1);
    }

    unsigned cls = 1u;
    size_t blk_sz = 32u; /* 16u << 1; class 0 is 16B, class 1..10 are 32B..16384B */
    while (blk_sz < total) {
        blk_sz <<= 1u;
        cls++;
    }

    pthread_mutex_lock(&g_alloc_lock);
    if (!g_free_lists[cls]) {
        void *chunk = mmap(NULL, ALLOC_CHUNK_BYTES, PROT_READ | PROT_WRITE,
                           MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (chunk == MAP_FAILED) {
            pthread_mutex_unlock(&g_alloc_lock);
            errno = ENOMEM;
            return NULL;
        }
        uint8_t *base = (uint8_t *)chunk;
        size_t count = ALLOC_CHUNK_BYTES / blk_sz;
        AllocBlock *head = NULL;
        for (size_t i = count; i > 0u; i--) {
            AllocBlock *node = (AllocBlock *)(base + (i - 1u) * blk_sz);
            node->next = head;
            head = node;
        }
        g_free_lists[cls] = head;
    }
    AllocBlock *blk = g_free_lists[cls];
    g_free_lists[cls] = blk->next;
    pthread_mutex_unlock(&g_alloc_lock);

    blk->hdr.size         = size;
    blk->hdr.cls_or_large = (uint64_t)cls;
    return (void *)(&blk->hdr + 1);
}

void free(void *ptr) {
    if (!ptr) return;
    AllocHdr *hdr = ((AllocHdr *)ptr) - 1;
    uint64_t cls = hdr->cls_or_large;
    if (cls == ALLOC_LARGE_MARK) {
        size_t map_len = alloc_page_align(hdr->size + sizeof(AllocHdr));
        (void)munmap((void *)hdr, map_len);
        return;
    }
    if (cls < ALLOC_NUM_CLASSES) {
        AllocBlock *blk = (AllocBlock *)hdr;
        pthread_mutex_lock(&g_alloc_lock);
        blk->next = g_free_lists[cls];
        g_free_lists[cls] = blk;
        pthread_mutex_unlock(&g_alloc_lock);
    }
}

void *calloc(size_t nmemb, size_t size) {
    if (nmemb != 0u && size > SIZE_MAX / nmemb) {
        errno = ENOMEM;
        return NULL;
    }
    size_t total = nmemb * size;
    void *p = malloc(total);
    if (!p) return NULL;
    if (total > 0u) {
        AllocHdr *hdr = ((AllocHdr *)p) - 1;
        /* Fresh MAP_ANONYMOUS large mappings are already zero-filled by the kernel. */
        if (hdr->cls_or_large != ALLOC_LARGE_MARK) {
            memset(p, 0, total);
        }
    }
    return p;
}

void *realloc(void *ptr, size_t new_size) {
    if (!ptr) return malloc(new_size);
    if (new_size == 0u) {
        free(ptr);
        return NULL;
    }
    if (new_size > SIZE_MAX - sizeof(AllocHdr) - 4095u) {
        errno = ENOMEM;
        return NULL;
    }

    AllocHdr *hdr = ((AllocHdr *)ptr) - 1;
    size_t old_size = hdr->size;
    uint64_t cls = hdr->cls_or_large;

    if (cls == ALLOC_LARGE_MARK) {
        size_t old_map_len = alloc_page_align(old_size + sizeof(AllocHdr));
        size_t new_total   = new_size + sizeof(AllocHdr);
        size_t new_map_len = alloc_page_align(new_total);
        if (new_total > ALLOC_MAX_SMALL && new_map_len == old_map_len) {
            hdr->size = new_size;
            return ptr;
        }
    } else if (cls < ALLOC_NUM_CLASSES) {
        size_t blk_cap = ((size_t)16u << cls) - sizeof(AllocHdr);
        if (new_size <= blk_cap) {
            hdr->size = new_size;
            return ptr;
        }
    }

    void *np = malloc(new_size);
    if (!np) return NULL;
    size_t copy_n = (old_size < new_size) ? old_size : new_size;
    if (copy_n > 0u) {
        memcpy(np, ptr, copy_n);
    }
    free(ptr);
    return np;
}

/* ===================== 4. Memory, String & Sort Primitives ===================== */

void *memcpy(void *dest, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dest;
    const uint8_t *s = (const uint8_t *)src;
    while (n >= 8u) {
        *(ixos_u64_ua *)d = *(const ixos_u64_ua *)s;
        d += 8u;
        s += 8u;
        n -= 8u;
    }
    while (n > 0u) {
        *d++ = *s++;
        n--;
    }
    return dest;
}

void *memmove(void *dest, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dest;
    const uint8_t *s = (const uint8_t *)src;
    if (d == s || n == 0u) return dest;

    uintptr_t du = (uintptr_t)d;
    uintptr_t su = (uintptr_t)s;
    if (du < su) {
        if (su - du >= 8u) {
            while (n >= 8u) {
                *(ixos_u64_ua *)d = *(const ixos_u64_ua *)s;
                d += 8u;
                s += 8u;
                n -= 8u;
            }
        }
        while (n > 0u) {
            *d++ = *s++;
            n--;
        }
    } else {
        d += n;
        s += n;
        if (du - su >= 8u) {
            while (n >= 8u) {
                d -= 8u;
                s -= 8u;
                *(ixos_u64_ua *)d = *(const ixos_u64_ua *)s;
                n -= 8u;
            }
        }
        while (n > 0u) {
            *--d = *--s;
            n--;
        }
    }
    return dest;
}

void *memset(void *s, int c, size_t n) {
    uint8_t *p = (uint8_t *)s;
    uint8_t b = (uint8_t)c;
    uint64_t w = (uint64_t)b * 0x0101010101010101ULL;
    while (n >= 8u) {
        *(ixos_u64_ua *)p = w;
        p += 8u;
        n -= 8u;
    }
    while (n > 0u) {
        *p++ = b;
        n--;
    }
    return s;
}

int memcmp(const void *s1, const void *s2, size_t n) {
    const unsigned char *a = (const unsigned char *)s1;
    const unsigned char *b = (const unsigned char *)s2;
    for (size_t i = 0u; i < n; i++) {
        if (a[i] != b[i]) {
            return (int)a[i] - (int)b[i];
        }
    }
    return 0;
}

void *memchr(const void *s, int c, size_t n) {
    const unsigned char *p = (const unsigned char *)s;
    unsigned char target = (unsigned char)c;
    for (size_t i = 0u; i < n; i++) {
        if (p[i] == target) {
            return (void *)(uintptr_t)(p + i);
        }
    }
    return NULL;
}

size_t strlen(const char *s) {
    size_t n = 0u;
    while (s[n] != '\0') n++;
    return n;
}

int strcmp(const char *s1, const char *s2) {
    const unsigned char *a = (const unsigned char *)s1;
    const unsigned char *b = (const unsigned char *)s2;
    while (*a != 0u && *a == *b) {
        a++;
        b++;
    }
    return (int)*a - (int)*b;
}

int strncmp(const char *s1, const char *s2, size_t n) {
    const unsigned char *a = (const unsigned char *)s1;
    const unsigned char *b = (const unsigned char *)s2;
    while (n > 0u) {
        if (*a != *b) return (int)*a - (int)*b;
        if (*a == 0u) return 0;
        a++;
        b++;
        n--;
    }
    return 0;
}

char *strchr(const char *s, int c) {
    char target = (char)c;
    for (;; s++) {
        if (*s == target) return (char *)(uintptr_t)s;
        if (*s == '\0') return NULL;
    }
}

char *strrchr(const char *s, int c) {
    char target = (char)c;
    const char *last = NULL;
    for (;; s++) {
        if (*s == target) last = s;
        if (*s == '\0') return (char *)(uintptr_t)last;
    }
}

char *strstr(const char *haystack, const char *needle) {
    if (*needle == '\0') return (char *)(uintptr_t)haystack;
    size_t nlen = strlen(needle);
    for (const char *h = haystack; *h != '\0'; h++) {
        if (*h == *needle && strncmp(h, needle, nlen) == 0) {
            return (char *)(uintptr_t)h;
        }
    }
    return NULL;
}

char *strdup(const char *s) {
    size_t len = strlen(s) + 1u;
    char *copy = (char *)malloc(len);
    if (copy) {
        memcpy(copy, s, len);
    }
    return copy;
}

char *strerror(int errnum) {
    const char *msg;
    switch (errnum) {
        case 0:            msg = "Success"; break;
        case EPERM:        msg = "Operation not permitted"; break;
        case ENOENT:       msg = "No such file or directory"; break;
        case ESRCH:        msg = "No such process"; break;
        case EINTR:        msg = "Interrupted system call"; break;
        case EIO:          msg = "Input/output error"; break;
        case EBADF:        msg = "Bad file descriptor"; break;
        case EAGAIN:       msg = "Resource temporarily unavailable"; break;
        case ENOMEM:       msg = "Cannot allocate memory"; break;
        case EACCES:       msg = "Permission denied"; break;
        case EFAULT:       msg = "Bad address"; break;
        case EEXIST:       msg = "File exists"; break;
        case EXDEV:        msg = "Invalid cross-device link"; break;
        case ENOTDIR:      msg = "Not a directory"; break;
        case EISDIR:       msg = "Is a directory"; break;
        case EINVAL:       msg = "Invalid argument"; break;
        case EMFILE:        msg = "Too many open files"; break;
        case EFBIG:         msg = "File too large"; break;
        case ENOSPC:        msg = "No space left on device"; break;
        case EROFS:         msg = "Read-only file system"; break;
        case EPIPE:         msg = "Broken pipe"; break;
        case ERANGE:        msg = "Numerical result out of range"; break;
        case ENAMETOOLONG:  msg = "File name too long"; break;
        case ENOSYS:        msg = "Function not implemented"; break;
        case ENOTEMPTY:     msg = "Directory not empty"; break;
        case ELOOP:         msg = "Too many levels of symbolic links"; break;
        case EMSGSIZE:      msg = "Message too long"; break;
        case EPROTOTYPE:    msg = "Protocol wrong type for socket"; break;
        case ENOPROTOOPT:   msg = "Protocol not available"; break;
        case EAFNOSUPPORT:  msg = "Address family not supported by protocol"; break;
        case EADDRINUSE:    msg = "Address already in use"; break;
        case EADDRNOTAVAIL: msg = "Cannot assign requested address"; break;
        case ENETUNREACH:   msg = "Network is unreachable"; break;
        case ECONNABORTED:  msg = "Software caused connection abort"; break;
        case ECONNRESET:    msg = "Connection reset by peer"; break;
        case ENOBUFS:       msg = "No buffer space available"; break;
        case EISCONN:       msg = "Transport endpoint is already connected"; break;
        case ENOTCONN:      msg = "Transport endpoint is not connected"; break;
        case ETIMEDOUT:     msg = "Connection timed out"; break;
        case ECONNREFUSED:  msg = "Connection refused"; break;
        case EINPROGRESS:   msg = "Operation now in progress"; break;
        default:            msg = "unknown error"; break;
    }
    return (char *)(uintptr_t)msg;
}

static int ixos_digit_val(char c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'z') return (int)(c - 'a') + 10;
    if (c >= 'A' && c <= 'Z') return (int)(c - 'A') + 10;
    return -1;
}

static bool ixos_isspace(char c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\v' || c == '\f';
}

unsigned long long strtoull(const char *nptr, char **endptr, int base) {
    const char *p = nptr;
    while (ixos_isspace(*p)) p++;

    bool neg = false;
    if (*p == '-') {
        neg = true;
        p++;
    } else if (*p == '+') {
        p++;
    }

    if (base != 0 && (base < 2 || base > 36)) {
        errno = EINVAL;
        if (endptr) *endptr = (char *)(uintptr_t)nptr;
        return 0ULL;
    }

    if (base == 0) {
        if (p[0] == '0' && (p[1] == 'x' || p[1] == 'X') &&
            ixos_digit_val(p[2]) >= 0 && ixos_digit_val(p[2]) < 16) {
            base = 16;
            p += 2;
        } else if (p[0] == '0') {
            base = 8;
        } else {
            base = 10;
        }
    } else if (base == 16) {
        if (p[0] == '0' && (p[1] == 'x' || p[1] == 'X') &&
            ixos_digit_val(p[2]) >= 0 && ixos_digit_val(p[2]) < 16) {
            p += 2;
        }
    }

    unsigned long long ubase  = (unsigned long long)base;
    unsigned long long cutoff = ULLONG_MAX / ubase;
    unsigned long long cutlim = ULLONG_MAX % ubase;
    unsigned long long acc    = 0ULL;
    bool any      = false;
    bool overflow = false;

    for (;; p++) {
        int d = ixos_digit_val(*p);
        if (d < 0 || d >= base) break;
        any = true;
        if (!overflow) {
            unsigned long long ud = (unsigned long long)d;
            if (acc > cutoff || (acc == cutoff && ud > cutlim)) {
                overflow = true;
                acc = ULLONG_MAX;
            } else {
                acc = acc * ubase + ud;
            }
        }
    }

    if (!any) {
        if (endptr) *endptr = (char *)(uintptr_t)nptr;
        return 0ULL;
    }
    if (endptr) *endptr = (char *)(uintptr_t)p;
    if (overflow) {
        errno = ERANGE;
        return ULLONG_MAX;
    }
    return neg ? (0ULL - acc) : acc;
}

static void qsort_swap(uint8_t *a, uint8_t *b, size_t size) {
    if (a == b) return;
    while (size >= 8u) {
        ixos_u64_ua t = *(ixos_u64_ua *)a;
        *(ixos_u64_ua *)a = *(ixos_u64_ua *)b;
        *(ixos_u64_ua *)b = t;
        a += 8u;
        b += 8u;
        size -= 8u;
    }
    while (size > 0u) {
        uint8_t t = *a;
        *a++ = *b;
        *b++ = t;
        size--;
    }
}

static void qsort_sift_down(uint8_t *arr, size_t start, size_t end, size_t size,
                            int (*compar)(const void *, const void *)) {
    size_t root = start;
    for (;;) {
        size_t child = root * 2u + 1u;
        if (child >= end) break;
        if (child + 1u < end &&
            compar(arr + child * size, arr + (child + 1u) * size) < 0) {
            child++;
        }
        if (compar(arr + root * size, arr + child * size) < 0) {
            qsort_swap(arr + root * size, arr + child * size, size);
            root = child;
        } else {
            break;
        }
    }
}

void qsort(void *base, size_t nmemb, size_t size, int (*compar)(const void *, const void *)) {
    if (!base || nmemb < 2u || size == 0u || !compar) return;
    uint8_t *arr = (uint8_t *)base;

    /* Floyd bottom-up max-heap construction */
    for (size_t i = nmemb / 2u; i > 0u; i--) {
        qsort_sift_down(arr, i - 1u, nmemb, size, compar);
    }
    /* Extract max elements in-place */
    for (size_t end = nmemb - 1u; end > 0u; end--) {
        qsort_swap(arr, arr + end * size, size);
        qsort_sift_down(arr, 0u, end, size, compar);
    }
}

/* ===================== 5. Minimal `stdio` & C99 `vsnprintf` ===================== */

struct _IxosFile {
    int             fd;
    pthread_mutex_t lock;
};

static struct _IxosFile g_stdout = { 1, PTHREAD_MUTEX_INITIALIZER };
static struct _IxosFile g_stderr = { 2, PTHREAD_MUTEX_INITIALIZER };

FILE *stdout = &g_stdout;
FILE *stderr = &g_stderr;

size_t fwrite(const void *ptr, size_t size, size_t nmemb, FILE *stream) {
    if (!stream || !ptr || size == 0u || nmemb == 0u) return 0u;
    if (nmemb > SIZE_MAX / size) return 0u;

    const uint8_t *p = (const uint8_t *)ptr;
    size_t total = size * nmemb;
    size_t written = 0u;
    while (written < total) {
        long r = ixos_sys3(SYS_write, (long)stream->fd,
                           (long)(uintptr_t)(p + written), (long)(total - written));
        if (r == -EINTR) continue;
        if (r < 0) {
            if (r >= -4095L) errno = (int)(-r);
            break;
        }
        if (r == 0) break;
        written += (size_t)r;
    }
    return written / size;
}

int fflush(FILE *stream) {
    (void)stream;
    return 0;
}

void flockfile(FILE *stream) {
    if (stream) pthread_mutex_lock(&stream->lock);
}

void funlockfile(FILE *stream) {
    if (stream) pthread_mutex_unlock(&stream->lock);
}

int puts(const char *s) {
    if (!s) return -1;
    size_t len = strlen(s);
    if (len < 4095u) {
        char buf[4096];
        memcpy(buf, s, len);
        buf[len] = '\n';
        return (fwrite(buf, 1u, len + 1u, stdout) == len + 1u) ? 0 : -1;
    }
    if (fwrite(s, 1u, len, stdout) != len) return -1;
    char nl = '\n';
    return (fwrite(&nl, 1u, 1u, stdout) == 1u) ? 0 : -1;
}

typedef struct {
    char  *buf;
    size_t cap;
    size_t pos;
} FmtOut;

static void fmt_putc(FmtOut *o, char c) {
    if (o->buf && o->cap > 0u && o->pos < o->cap - 1u) {
        o->buf[o->pos] = c;
    }
    o->pos++;
}

static void fmt_pad(FmtOut *o, char c, size_t n) {
    for (size_t i = 0u; i < n; i++) fmt_putc(o, c);
}

static void fmt_puts(FmtOut *o, const char *s, size_t n) {
    for (size_t i = 0u; i < n; i++) fmt_putc(o, s[i]);
}

static void fmt_uint(FmtOut *o, uint64_t val, unsigned base, bool upper,
                     const char *prefix, size_t pfx_len,
                     bool flag_left, bool flag_zero, size_t width,
                     bool has_prec, size_t prec) {
    static const char digits_lo[] = "0123456789abcdef";
    static const char digits_hi[] = "0123456789ABCDEF";
    const char *digits = upper ? digits_hi : digits_lo;

    char tmp[32];
    size_t ndig = 0u;
    if (val == 0ULL) {
        if (!has_prec || prec > 0u) {
            tmp[ndig++] = '0';
        }
    } else {
        while (val != 0ULL) {
            tmp[ndig++] = digits[val % (uint64_t)base];
            val /= (uint64_t)base;
        }
    }

    size_t zero_pad = (has_prec && prec > ndig) ? (prec - ndig) : 0u;
    size_t content_len = pfx_len + zero_pad + ndig;
    size_t space_pad = (width > content_len) ? (width - content_len) : 0u;

    if (!flag_left && flag_zero && !has_prec) {
        zero_pad += space_pad;
        space_pad = 0u;
    }

    if (!flag_left) fmt_pad(o, ' ', space_pad);
    if (pfx_len > 0u) fmt_puts(o, prefix, pfx_len);
    fmt_pad(o, '0', zero_pad);
    while (ndig > 0u) {
        fmt_putc(o, tmp[--ndig]);
    }
    if (flag_left) fmt_pad(o, ' ', space_pad);
}

int vsnprintf(char *str, size_t size, const char *format, va_list ap) {
    FmtOut o;
    o.buf = str;
    o.cap = size;
    o.pos = 0u;

    if (!format) {
        if (str && size > 0u) str[0] = '\0';
        return 0;
    }

    const char *f = format;
    while (*f != '\0') {
        if (*f != '%') {
            fmt_putc(&o, *f++);
            continue;
        }
        f++; /* skip '%' */
        if (*f == '\0') break;
        if (*f == '%') {
            fmt_putc(&o, '%');
            f++;
            continue;
        }

        /* 1. Flags */
        bool flag_left  = false;
        bool flag_zero  = false;
        bool flag_plus  = false;
        bool flag_space = false;
        bool flag_alt   = false;
        for (;;) {
            if (*f == '-')      { flag_left  = true; f++; }
            else if (*f == '0') { flag_zero  = true; f++; }
            else if (*f == '+') { flag_plus  = true; f++; }
            else if (*f == ' ') { flag_space = true; f++; }
            else if (*f == '#') { flag_alt   = true; f++; }
            else break;
        }

        /* 2. Width */
        size_t width = 0u;
        if (*f == '*') {
            f++;
            int w = va_arg(ap, int);
            if (w < 0) {
                flag_left = true;
                width = (size_t)(-(int64_t)w);
            } else {
                width = (size_t)w;
            }
        } else {
            while (*f >= '0' && *f <= '9') {
                size_t d = (size_t)(*f - '0');
                if (width <= (SIZE_MAX - d) / 10u) {
                    width = width * 10u + d;
                }
                f++;
            }
        }

        /* 3. Precision */
        bool has_prec = false;
        size_t prec = 0u;
        if (*f == '.') {
            f++;
            has_prec = true;
            if (*f == '*') {
                f++;
                int p = va_arg(ap, int);
                if (p < 0) {
                    has_prec = false;
                    prec = 0u;
                } else {
                    prec = (size_t)p;
                }
            } else {
                while (*f >= '0' && *f <= '9') {
                    size_t d = (size_t)(*f - '0');
                    if (prec <= (SIZE_MAX - d) / 10u) {
                        prec = prec * 10u + d;
                    }
                    f++;
                }
            }
        }

        /* 4. Length modifier */
        enum {
            LEN_NONE,
            LEN_HH,
            LEN_H,
            LEN_L,
            LEN_LL,
            LEN_Z
        } len_mod = LEN_NONE;

        if (*f == 'h') {
            f++;
            if (*f == 'h') { len_mod = LEN_HH; f++; }
            else           { len_mod = LEN_H; }
        } else if (*f == 'l') {
            f++;
            if (*f == 'l') { len_mod = LEN_LL; f++; }
            else           { len_mod = LEN_L; }
        } else if (*f == 'z') {
            len_mod = LEN_Z;
            f++;
        } else if (*f == 'j') {
            len_mod = LEN_LL;
            f++;
        } else if (*f == 't') {
            len_mod = LEN_L;
            f++;
        }

        /* 5. Conversion specifier */
        char spec = *f;
        if (spec == '\0') break;
        f++;

        switch (spec) {
            case 'd':
            case 'i': {
                int64_t sval;
                switch (len_mod) {
                    case LEN_HH:   sval = (signed char)va_arg(ap, int); break;
                    case LEN_H:    sval = (short)va_arg(ap, int); break;
                    case LEN_L:    sval = (int64_t)va_arg(ap, long); break;
                    case LEN_LL:   sval = (int64_t)va_arg(ap, long long); break;
                    case LEN_Z:    sval = (int64_t)va_arg(ap, ssize_t); break;
                    case LEN_NONE:
                    default:       sval = (int64_t)va_arg(ap, int); break;
                }
                char pfx[2];
                size_t pfx_len = 0u;
                uint64_t uval;
                if (sval < 0) {
                    pfx[0] = '-';
                    pfx_len = 1u;
                    uval = (uint64_t)(-(sval + 1)) + 1ULL;
                } else {
                    uval = (uint64_t)sval;
                    if (flag_plus) {
                        pfx[0] = '+';
                        pfx_len = 1u;
                    } else if (flag_space) {
                        pfx[0] = ' ';
                        pfx_len = 1u;
                    }
                }
                fmt_uint(&o, uval, 10u, false, pfx, pfx_len,
                         flag_left, flag_zero, width, has_prec, prec);
                break;
            }
            case 'u':
            case 'x':
            case 'X':
            case 'o': {
                uint64_t uval;
                switch (len_mod) {
                    case LEN_HH:   uval = (unsigned char)va_arg(ap, unsigned int); break;
                    case LEN_H:    uval = (unsigned short)va_arg(ap, unsigned int); break;
                    case LEN_L:    uval = (uint64_t)va_arg(ap, unsigned long); break;
                    case LEN_LL:   uval = (uint64_t)va_arg(ap, unsigned long long); break;
                    case LEN_Z:    uval = (uint64_t)va_arg(ap, size_t); break;
                    case LEN_NONE:
                    default:       uval = (uint64_t)va_arg(ap, unsigned int); break;
                }
                unsigned base = 10u;
                bool upper = false;
                const char *pfx = "";
                size_t pfx_len = 0u;
                if (spec == 'x') {
                    base = 16u;
                    if (flag_alt && uval != 0ULL) { pfx = "0x"; pfx_len = 2u; }
                } else if (spec == 'X') {
                    base = 16u;
                    upper = true;
                    if (flag_alt && uval != 0ULL) { pfx = "0X"; pfx_len = 2u; }
                } else if (spec == 'o') {
                    base = 8u;
                    if (flag_alt && (uval != 0ULL || (has_prec && prec == 0u))) {
                        pfx = "0";
                        pfx_len = 1u;
                    }
                }
                fmt_uint(&o, uval, base, upper, pfx, pfx_len,
                         flag_left, flag_zero, width, has_prec, prec);
                break;
            }
            case 'p': {
                void *ptr = va_arg(ap, void *);
                if (!ptr) {
                    const char *nil_str = "(nil)";
                    size_t slen = 5u;
                    size_t pad = (width > slen) ? (width - slen) : 0u;
                    if (!flag_left) fmt_pad(&o, ' ', pad);
                    fmt_puts(&o, nil_str, slen);
                    if (flag_left) fmt_pad(&o, ' ', pad);
                } else {
                    fmt_uint(&o, (uint64_t)(uintptr_t)ptr, 16u, false, "0x", 2u,
                             flag_left, flag_zero, width, has_prec, prec);
                }
                break;
            }
            case 's': {
                const char *s = va_arg(ap, const char *);
                if (!s) s = "(null)";
                size_t slen = 0u;
                if (has_prec) {
                    while (slen < prec && s[slen] != '\0') slen++;
                } else {
                    slen = strlen(s);
                }
                size_t pad = (width > slen) ? (width - slen) : 0u;
                if (!flag_left) fmt_pad(&o, ' ', pad);
                fmt_puts(&o, s, slen);
                if (flag_left) fmt_pad(&o, ' ', pad);
                break;
            }
            case 'c': {
                char ch = (char)va_arg(ap, int);
                size_t pad = (width > 1u) ? (width - 1u) : 0u;
                if (!flag_left) fmt_pad(&o, ' ', pad);
                fmt_putc(&o, ch);
                if (flag_left) fmt_pad(&o, ' ', pad);
                break;
            }
            default: {
                fmt_putc(&o, '%');
                fmt_putc(&o, spec);
                break;
            }
        }
    }

    if (str && size > 0u) {
        size_t nul_pos = (o.pos < size - 1u) ? o.pos : (size - 1u);
        str[nul_pos] = '\0';
    }
    return (o.pos > (size_t)INT_MAX) ? INT_MAX : (int)o.pos;
}

int snprintf(char *str, size_t size, const char *format, ...) {
    va_list ap;
    va_start(ap, format);
    int r = vsnprintf(str, size, format, ap);
    va_end(ap);
    return r;
}

static int vfprintf_impl(FILE *stream, const char *format, va_list ap) {
    if (!stream || !format) return -1;

    char stack_buf[4096];
    va_list ap_copy;
    va_copy(ap_copy, ap);
    int n = vsnprintf(stack_buf, sizeof(stack_buf), format, ap);
    if (n < 0) {
        va_end(ap_copy);
        return -1;
    }
    if ((size_t)n < sizeof(stack_buf)) {
        va_end(ap_copy);
        size_t w = fwrite(stack_buf, 1u, (size_t)n, stream);
        return (w == (size_t)n) ? n : -1;
    }

    char *heap_buf = (char *)malloc((size_t)n + 1u);
    if (!heap_buf) {
        va_end(ap_copy);
        (void)fwrite(stack_buf, 1u, sizeof(stack_buf) - 1u, stream);
        return -1;
    }
    int n2 = vsnprintf(heap_buf, (size_t)n + 1u, format, ap_copy);
    va_end(ap_copy);

    size_t to_write = (n2 > 0) ? (size_t)n2 : 0u;
    if (to_write > (size_t)n) to_write = (size_t)n;
    size_t w = fwrite(heap_buf, 1u, to_write, stream);
    free(heap_buf);
    return (w == to_write) ? n2 : -1;
}

int fprintf(FILE *stream, const char *format, ...) {
    va_list ap;
    va_start(ap, format);
    int r = vfprintf_impl(stream, format, ap);
    va_end(ap);
    return r;
}

int printf(const char *format, ...) {
    va_list ap;
    va_start(ap, format);
    int r = vfprintf_impl(stdout, format, ap);
    va_end(ap);
    return r;
}
