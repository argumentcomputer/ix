#ifndef IXOS_NOLIBC_SYS_H
#define IXOS_NOLIBC_SYS_H

/*
 * Single-source-of-truth Linux x86-64 ABI, raw syscall primitives, TCB layout,
 * and freestanding POSIX declarations for zero-libc static `ixosd-native`.
 *
 * Compiled ONLY when `-DIXOS_NOLIBC` is set (zero glibc / pthread / crt linkage).
 */

#include <limits.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* ===================== Basic POSIX Integer Types ===================== */

typedef int64_t  ssize_t;
typedef int64_t  off_t;
typedef uint32_t mode_t;
typedef uint32_t uid_t;
typedef uint32_t gid_t;
typedef uint64_t dev_t;
typedef uint64_t ino_t;
typedef uint64_t nlink_t;
typedef int64_t  blksize_t;
typedef int64_t  blkcnt_t;
typedef int64_t  time_t;
typedef uint32_t socklen_t;
typedef uint16_t sa_family_t;
typedef uint64_t nfds_t;
typedef int32_t  clockid_t;
typedef int32_t  pid_t;

/* ===================== Linux x86-64 Syscall Numbers ===================== */

#define SYS_read              0
#define SYS_write             1
#define SYS_open              2
#define SYS_close             3
#define SYS_fstat             5
#define SYS_poll              7
#define SYS_mmap              9
#define SYS_mprotect          10
#define SYS_munmap            11
#define SYS_rt_sigaction      13
#define SYS_ioctl             16
#define SYS_pread64           17
#define SYS_pwrite64          18
#define SYS_socket            41
#define SYS_connect           42
#define SYS_accept            43
#define SYS_sendto            44
#define SYS_recvfrom          45
#define SYS_shutdown          48
#define SYS_bind              49
#define SYS_listen            50
#define SYS_getsockname       51
#define SYS_getpeername       52
#define SYS_setsockopt        54
#define SYS_getsockopt        55
#define SYS_clone             56
#define SYS_exit              60
#define SYS_unlink            87
#define SYS_arch_prctl        158
#define SYS_gettid            186
#define SYS_futex             202
#define SYS_sched_setaffinity 203
#define SYS_sched_getaffinity 204
#define SYS_getdents64        217
#define SYS_clock_gettime     228
#define SYS_exit_group        231
#define SYS_epoll_ctl         233
#define SYS_openat            257
#define SYS_mkdirat           258
#define SYS_newfstatat        262
#define SYS_unlinkat          263
#define SYS_renameat          264
#define SYS_epoll_pwait       281
#define SYS_accept4           288
#define SYS_epoll_create1     291
#define SYS_openat2           437

/* ===================== Raw x86-64 Syscall Helpers ===================== */

static inline long ixos_sys0(long n) {
    long r;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n) : "rcx", "r11", "memory");
    return r;
}

static inline long ixos_sys1(long n, long a1) {
    long r;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a1) : "rcx", "r11", "memory");
    return r;
}

static inline long ixos_sys2(long n, long a1, long a2) {
    long r;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a1), "S"(a2) : "rcx", "r11", "memory");
    return r;
}

static inline long ixos_sys3(long n, long a1, long a2, long a3) {
    long r;
    __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a1), "S"(a2), "d"(a3) : "rcx", "r11", "memory");
    return r;
}

static inline long ixos_sys4(long n, long a1, long a2, long a3, long a4) {
    long r;
    register long r10 __asm__("r10") = a4;
    __asm__ volatile("syscall"
                     : "=a"(r)
                     : "a"(n), "D"(a1), "S"(a2), "d"(a3), "r"(r10)
                     : "rcx", "r11", "memory");
    return r;
}

static inline long ixos_sys5(long n, long a1, long a2, long a3, long a4, long a5) {
    long r;
    register long r10 __asm__("r10") = a4;
    register long r8  __asm__("r8")  = a5;
    __asm__ volatile("syscall"
                     : "=a"(r)
                     : "a"(n), "D"(a1), "S"(a2), "d"(a3), "r"(r10), "r"(r8)
                     : "rcx", "r11", "memory");
    return r;
}

static inline long ixos_sys6(long n, long a1, long a2, long a3, long a4, long a5, long a6) {
    long r;
    register long r10 __asm__("r10") = a4;
    register long r8  __asm__("r8")  = a5;
    register long r9  __asm__("r9")  = a6;
    __asm__ volatile("syscall"
                     : "=a"(r)
                     : "a"(n), "D"(a1), "S"(a2), "d"(a3), "r"(r10), "r"(r8), "r"(r9)
                     : "rcx", "r11", "memory");
    return r;
}

/* ===================== Thread Control Block (%fs:0) ===================== */

/*
 * Exact Variant-II x86-64 TCB layout pointed to by %fs:
 *   %fs:0  = self pointer
 *   %fs:8  = per-thread errno
 *   %fs:16 = worker_slot (`WorkerCtx *` read directly by `trampoline.S`!)
 */
typedef struct NolibcTcb {
    struct NolibcTcb *self;
    int32_t           errno_val;
    uint32_t          _pad0;
    void             *worker_slot;
    int32_t           tid;
    int32_t           tid_futex;
    void             *stack_base;
    size_t            stack_len;
    void             *ret_val;
    uint64_t          _pad1;
} NolibcTcb;

_Static_assert(offsetof(NolibcTcb, self) == 0, "TCB self must be at offset 0");
_Static_assert(offsetof(NolibcTcb, errno_val) == 8, "TCB errno_val must be at offset 8");
_Static_assert(offsetof(NolibcTcb, worker_slot) == 16, "trampoline.S expects worker_slot at %fs:16");
_Static_assert(sizeof(NolibcTcb) == 64, "NolibcTcb must be 64 bytes");

static inline NolibcTcb *ixos_nolibc_tcb_self(void) {
    NolibcTcb *p;
    __asm__("movq %%fs:0, %0" : "=r"(p));
    return p;
}

static inline int *ixos_nolibc_errno_ptr(void) {
    return (int *)&ixos_nolibc_tcb_self()->errno_val;
}

static inline void **ixos_nolibc_worker_slot_ptr(void) {
    return &ixos_nolibc_tcb_self()->worker_slot;
}

#define errno (*ixos_nolibc_errno_ptr())

static inline long ixos_set_errno_ret(long r) {
    if (r < 0 && r >= -4095L) {
        errno = (int)(-r);
        return -1L;
    }
    return r;
}

/* ===================== Linux Constants ===================== */

/* errno */
#define EPERM        1
#define ENOENT       2
#define ESRCH        3
#define EINTR        4
#define EIO          5
#define EBADF        9
#define EAGAIN       11
#define EWOULDBLOCK  EAGAIN
#define ENOMEM       12
#define EACCES       13
#define EFAULT       14
#define EEXIST       17
#define EXDEV        18
#define ENOTDIR      20
#define EISDIR       21
#define EINVAL       22
#define EMFILE        24
#define EFBIG         27
#define ENOSPC        28
#define EROFS         30
#define EPIPE         32
#define ERANGE        34
#define ENAMETOOLONG  36
#define ENOSYS        38
#define ENOTEMPTY     39
#define ELOOP         40
#define EMSGSIZE      90
#define EPROTOTYPE    91
#define ENOPROTOOPT   92
#define EAFNOSUPPORT  97
#define EADDRINUSE    98
#define EADDRNOTAVAIL 99
#define ENETUNREACH   101
#define ECONNABORTED  103
#define ECONNRESET    104
#define ENOBUFS       105
#define EISCONN       106
#define ENOTCONN      107
#define ETIMEDOUT     110
#define ECONNREFUSED  111
#define EINPROGRESS   115

/* fcntl / open / openat2 */
#define O_RDONLY    0x0
#define O_WRONLY    0x1
#define O_RDWR      0x2
#define O_CREAT     0x40
#define O_EXCL      0x80
#define O_TRUNC     0x200
#define O_APPEND    0x400
#define O_NONBLOCK  0x800
#define O_DIRECTORY 0x10000
#define O_CLOEXEC   0x80000
#define O_PATH      0x200000

#define AT_FDCWD            (-100)
#define AT_SYMLINK_NOFOLLOW 0x100
#define AT_REMOVEDIR        0x200
#define AT_EMPTY_PATH       0x1000

#define RESOLVE_NO_XDEV       0x01ULL
#define RESOLVE_NO_MAGICLINKS 0x02ULL
#define RESOLVE_NO_SYMLINKS   0x04ULL
#define RESOLVE_BENEATH       0x08ULL

/* mman */
#define PROT_NONE  0x0
#define PROT_READ  0x1
#define PROT_WRITE 0x2
#define PROT_EXEC  0x4

#define MAP_SHARED    0x01
#define MAP_PRIVATE   0x02
#define MAP_ANONYMOUS 0x20
#define MAP_NORESERVE 0x4000
#define MAP_FAILED    ((void *)-1)

/* stat */
#define S_IFMT   0170000u
#define S_IFDIR  0040000u
#define S_IFREG  0100000u
#define S_IFLNK  0120000u
#define S_ISDIR(m) (((m) & S_IFMT) == S_IFDIR)
#define S_ISREG(m) (((m) & S_IFMT) == S_IFREG)
#define S_ISLNK(m) (((m) & S_IFMT) == S_IFLNK)

/* dirent */
#define DT_UNKNOWN 0
#define DT_DIR     4
#define DT_REG     8
#define DT_LNK     10

/* socket */
#define AF_UNIX         1
#define AF_INET         2
#define AF_INET6        10
#define SOCK_STREAM     1
#define SOCK_DGRAM      2
#define SOCK_NONBLOCK   0x800
#define SOCK_CLOEXEC    0x80000
#define IPPROTO_TCP     6
#define IPPROTO_UDP     17
#define IPPROTO_IPV6    41
#define SOL_SOCKET      1
#define SO_REUSEADDR    2
#define SO_ERROR        4
#define TCP_NODELAY     1
#define IPV6_V6ONLY     26
#define MSG_DONTWAIT    0x40
#define MSG_NOSIGNAL    0x4000
#define SHUT_RD         0
#define SHUT_WR         1
#define SHUT_RDWR       2
#define INADDR_ANY      0u
#define INADDR_LOOPBACK 0x7f000001u

/* poll / epoll / clock / signal / sysconf */
#define POLLIN          0x0001
#define POLLOUT         0x0004
#define POLLERR         0x0008
#define POLLHUP         0x0010
#define POLLNVAL        0x0020
#define POLLRDHUP       0x2000

#define EPOLL_CLOEXEC   0x80000
#define EPOLL_CTL_ADD   1
#define EPOLL_CTL_DEL   2
#define EPOLL_CTL_MOD   3
#define EPOLLIN         0x001
#define EPOLLOUT        0x004
#define EPOLLERR        0x008
#define EPOLLHUP        0x010
#define EPOLLRDHUP      0x2000

#define CLOCK_MONOTONIC 1

#define SIGPIPE 13
#define SIG_DFL ((sighandler_t)0)
#define SIG_IGN ((sighandler_t)1)
#define SIG_ERR ((sighandler_t)-1)

#define _SC_NPROCESSORS_ONLN 84

/* arch_prctl / futex / clone */
#define ARCH_SET_FS          0x1002
#define FUTEX_WAIT           0
#define FUTEX_WAKE           1
#define FUTEX_PRIVATE_FLAG   0x80
#define FUTEX_WAIT_PRIVATE   (FUTEX_WAIT | FUTEX_PRIVATE_FLAG)
#define FUTEX_WAKE_PRIVATE   (FUTEX_WAKE | FUTEX_PRIVATE_FLAG)

#define CLONE_VM             0x00000100ULL
#define CLONE_FS             0x00000200ULL
#define CLONE_FILES          0x00000400ULL
#define CLONE_SIGHAND        0x00000800ULL
#define CLONE_THREAD         0x00010000ULL
#define CLONE_SYSVSEM        0x00040000ULL
#define CLONE_SETTLS         0x00080000ULL
#define CLONE_PARENT_SETTID  0x00100000ULL
#define CLONE_CHILD_CLEARTID 0x00200000ULL

/* ===================== Linux x86-64 Kernel Structs ===================== */

struct timespec {
    time_t tv_sec;
    long   tv_nsec;
};

struct stat {
    dev_t           st_dev;
    ino_t           st_ino;
    nlink_t         st_nlink;
    mode_t          st_mode;
    uid_t           st_uid;
    gid_t           st_gid;
    unsigned int    __pad0;
    dev_t           st_rdev;
    off_t           st_size;
    blksize_t       st_blksize;
    blkcnt_t        st_blocks;
    struct timespec st_atim;
    struct timespec st_mtim;
    struct timespec st_ctim;
    long            __unused[3];
};

_Static_assert(sizeof(struct stat) == 144, "x86-64 struct stat must be 144 bytes");
_Static_assert(offsetof(struct stat, st_mode) == 24, "st_mode offset");
_Static_assert(offsetof(struct stat, st_size) == 48, "st_size offset");
_Static_assert(offsetof(struct stat, st_mtim) == 88, "st_mtim offset");

struct open_how {
    uint64_t flags;
    uint64_t mode;
    uint64_t resolve;
};

_Static_assert(sizeof(struct open_how) == 24, "struct open_how must be 24 bytes");

struct pollfd {
    int   fd;
    short events;
    short revents;
};

typedef union epoll_data {
    void    *ptr;
    int      fd;
    uint32_t u32;
    uint64_t u64;
} epoll_data_t;

struct epoll_event {
    uint32_t     events;
    epoll_data_t data;
} __attribute__((__packed__));

_Static_assert(sizeof(struct epoll_event) == 12, "x86-64 struct epoll_event must be 12 bytes");

struct sockaddr {
    sa_family_t sa_family;
    char        sa_data[14];
};

struct sockaddr_un {
    sa_family_t sun_family;
    char        sun_path[108];
};

_Static_assert(sizeof(struct sockaddr_un) == 110, "struct sockaddr_un must be 110 bytes");

typedef uint32_t in_addr_t;
typedef uint16_t in_port_t;

struct in_addr {
    in_addr_t s_addr;
};

struct sockaddr_in {
    sa_family_t    sin_family;
    in_port_t      sin_port;
    struct in_addr sin_addr;
    uint8_t        sin_zero[8];
};

_Static_assert(sizeof(struct sockaddr_in) == 16, "struct sockaddr_in must be 16 bytes");

struct in6_addr {
    uint8_t s6_addr[16];
};

struct sockaddr_in6 {
    sa_family_t     sin6_family;
    in_port_t       sin6_port;
    uint32_t        sin6_flowinfo;
    struct in6_addr sin6_addr;
    uint32_t        sin6_scope_id;
};

_Static_assert(sizeof(struct in6_addr) == 16, "struct in6_addr must be 16 bytes");
_Static_assert(sizeof(struct sockaddr_in6) == 28, "struct sockaddr_in6 must be 28 bytes");

static inline uint16_t htons(uint16_t x) { return __builtin_bswap16(x); }
static inline uint16_t ntohs(uint16_t x) { return __builtin_bswap16(x); }
static inline uint32_t htonl(uint32_t x) { return __builtin_bswap32(x); }
static inline uint32_t ntohl(uint32_t x) { return __builtin_bswap32(x); }

struct dirent {
    ino_t          d_ino;
    off_t          d_off;
    unsigned short d_reclen;
    unsigned char  d_type;
    char           d_name[256];
};

typedef struct _IxosDir DIR;
typedef struct _IxosFile FILE;
typedef void (*sighandler_t)(int);

/* CPU affinity set (up to 1024 CPUs) */
typedef struct {
    uint64_t bits[16];
} cpu_set_t;

static inline void ixos_cpu_zero(cpu_set_t *set) {
    for (size_t i = 0; i < 16; i++) set->bits[i] = 0ULL;
}

static inline void ixos_cpu_set(int cpu, cpu_set_t *set) {
    if (cpu >= 0 && cpu < 1024) {
        set->bits[(unsigned)cpu / 64u] |= (1ULL << ((unsigned)cpu % 64u));
    }
}

#define CPU_ZERO(setp)      ixos_cpu_zero(setp)
#define CPU_SET(cpu, setp)  ixos_cpu_set((cpu), (setp))

/* ===================== Pthread Subset Types ===================== */

typedef NolibcTcb *pthread_t;

typedef struct {
    size_t stack_size;
} pthread_attr_t;

typedef struct {
    int32_t state; /* 0=unlocked, 1=locked uncontended, 2=locked contended */
} pthread_mutex_t;

typedef struct {
    uint32_t seq;
} pthread_cond_t;

typedef int pthread_mutexattr_t;
typedef int pthread_condattr_t;

#define PTHREAD_MUTEX_INITIALIZER { 0 }
#define PTHREAD_COND_INITIALIZER  { 0 }

/* ===================== Pthread & Threading Declarations ===================== */

int       pthread_mutex_init(pthread_mutex_t *m, const pthread_mutexattr_t *attr);
int       pthread_mutex_lock(pthread_mutex_t *m);
int       pthread_mutex_unlock(pthread_mutex_t *m);
int       pthread_cond_init(pthread_cond_t *cv, const pthread_condattr_t *attr);
int       pthread_cond_wait(pthread_cond_t *cv, pthread_mutex_t *m);
int       pthread_cond_signal(pthread_cond_t *cv);
int       pthread_cond_broadcast(pthread_cond_t *cv);
int       pthread_attr_init(pthread_attr_t *attr);
int       pthread_attr_destroy(pthread_attr_t *attr);
int       pthread_attr_setstacksize(pthread_attr_t *attr, size_t stacksize);
int       pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                         void *(*start_routine)(void *), void *arg);
int       pthread_join(pthread_t thread, void **retval);
pthread_t pthread_self(void);
int       pthread_setaffinity_np(pthread_t thread, size_t cpusetsize, const cpu_set_t *cpuset);
long      sysconf(int name);

/* ===================== Syscall, Allocator, String & Stdio Declarations ===================== */

extern FILE *stdout;
extern FILE *stderr;

ssize_t read(int fd, void *buf, size_t count);
ssize_t write(int fd, const void *buf, size_t count);
ssize_t pread(int fd, void *buf, size_t count, off_t offset);
ssize_t pwrite(int fd, const void *buf, size_t count, off_t offset);
int     open(const char *pathname, int flags, ...);
int     close(int fd);
int     fstat(int fd, struct stat *statbuf);
int     fstatat(int dirfd, const char *pathname, struct stat *statbuf, int flags);
int     mkdirat(int dirfd, const char *pathname, mode_t mode);
int     unlink(const char *pathname);
int     unlinkat(int dirfd, const char *pathname, int flags);
int     renameat(int olddirfd, const char *oldpath, int newdirfd, const char *newpath);
void   *mmap(void *addr, size_t length, int prot, int flags, int fd, off_t offset);
int     munmap(void *addr, size_t length);
int     mprotect(void *addr, size_t len, int prot);
int     ioctl(int fd, unsigned long request, ...);
int     poll(struct pollfd *fds, nfds_t nfds, int timeout);
int     epoll_create1(int flags);
int     epoll_ctl(int epfd, int op, int fd, struct epoll_event *event);
int     epoll_wait(int epfd, struct epoll_event *events, int maxevents, int timeout);
int     socket(int domain, int type, int protocol);
int     connect(int sockfd, const struct sockaddr *addr, socklen_t addrlen);
int     bind(int sockfd, const struct sockaddr *addr, socklen_t addrlen);
int     listen(int sockfd, int backlog);
int     accept(int sockfd, struct sockaddr *addr, socklen_t *addrlen);
int     accept4(int sockfd, struct sockaddr *addr, socklen_t *addrlen, int flags);
ssize_t sendto(int sockfd, const void *buf, size_t len, int flags,
               const struct sockaddr *dest_addr, socklen_t addrlen);
ssize_t recvfrom(int sockfd, void *buf, size_t len, int flags,
                 struct sockaddr *src_addr, socklen_t *addrlen);
int     getsockname(int sockfd, struct sockaddr *addr, socklen_t *addrlen);
int     getpeername(int sockfd, struct sockaddr *addr, socklen_t *addrlen);
int     setsockopt(int sockfd, int level, int optname,
                   const void *optval, socklen_t optlen);
int     getsockopt(int sockfd, int level, int optname,
                   void *optval, socklen_t *optlen);
int     shutdown(int sockfd, int how);
int     clock_gettime(clockid_t clk_id, struct timespec *tp);
sighandler_t signal(int signum, sighandler_t handler);
long    syscall(long number, ...);

DIR           *fdopendir(int fd);
struct dirent *readdir(DIR *dirp);
int            closedir(DIR *dirp);
int            dirfd(DIR *dirp);

void *malloc(size_t size);
void *calloc(size_t nmemb, size_t size);
void *realloc(void *ptr, size_t size);
void  free(void *ptr);

void  *memcpy(void *dest, const void *src, size_t n);
void  *memmove(void *dest, const void *src, size_t n);
void  *memset(void *s, int c, size_t n);
int    memcmp(const void *s1, const void *s2, size_t n);
void  *memchr(const void *s, int c, size_t n);
size_t strlen(const char *s);
int    strcmp(const char *s1, const char *s2);
int    strncmp(const char *s1, const char *s2, size_t n);
char  *strchr(const char *s, int c);
char  *strrchr(const char *s, int c);
char  *strstr(const char *haystack, const char *needle);
char  *strdup(const char *s);
char  *strerror(int errnum);
unsigned long long strtoull(const char *nptr, char **endptr, int base);
void   qsort(void *base, size_t nmemb, size_t size, int (*compar)(const void *, const void *));

size_t fwrite(const void *ptr, size_t size, size_t nmemb, FILE *stream);
int    fflush(FILE *stream);
void   flockfile(FILE *stream);
void   funlockfile(FILE *stream);
int    puts(const char *s);
int    vsnprintf(char *str, size_t size, const char *format, va_list ap);
int    snprintf(char *str, size_t size, const char *format, ...);
int    fprintf(FILE *stream, const char *format, ...);
int    printf(const char *format, ...);

#endif /* IXOS_NOLIBC_SYS_H */
