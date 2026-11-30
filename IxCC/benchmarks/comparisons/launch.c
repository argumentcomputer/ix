/*
 * The peer comparison's process launcher (untrusted measurement code).
 *
 *     launch CPU TIMEOUT_S STDOUT_FILE PROGRAM [ARGS...]
 *
 * runs PROGRAM pinned to CPU, with an unlimited stack soft limit (as Lean's
 * benchmark harness and `set_stack_size_to_maximum` give every row; the hard
 * limit must allow it), its standard output written to STDOUT_FILE and its
 * standard error inherited. It waits for the child with wait4 and prints one
 * JSON line on its own standard output:
 *
 *     {"exit":E,"signal":S,"timeout":T,"wall_ns":W,"user_ns":U,"sys_ns":Y,
 *      "maxrss_kib":R,"minflt":F,"majflt":J,"nvcsw":V,"nivcsw":I}
 *
 * The wall time runs from immediately before fork to the return of wait4,
 * on CLOCK_MONOTONIC: it covers exec, the loader, the runtime's start-up,
 * the program and its exit, the same boundary for every row. The child
 * sets its affinity before exec, so the program never runs on another CPU.
 * The environment is inherited unchanged (the runner sets each row's
 * runtime variables, such as CakeML's heap size, on the launcher).
 *
 * TIMEOUT_S > 0 kills the child with SIGKILL after that many seconds and
 * reports "timeout":1. The exit status is 0 when the launch worked,
 * whatever the child did; 2 for a usage error, 3 when fork, exec or wait4
 * failed.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static uint64_t now_ns(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}

static uint64_t tv_ns(struct timeval tv) {
  return (uint64_t)tv.tv_sec * 1000000000ULL + (uint64_t)tv.tv_usec * 1000ULL;
}

static volatile pid_t child = 0;
static volatile sig_atomic_t timed_out = 0;

static void on_alarm(int sig) {
  (void)sig;
  timed_out = 1;
  if (child > 0) kill(child, SIGKILL);
}

int main(int argc, char **argv) {
  if (argc < 5) {
    fprintf(stderr, "usage: %s CPU TIMEOUT_S STDOUT_FILE PROGRAM [ARGS...]\n", argv[0]);
    return 2;
  }
  char *end;
  long cpu = strtol(argv[1], &end, 10);
  if (*end != 0 || cpu < 0 || cpu >= CPU_SETSIZE) {
    fprintf(stderr, "launch: bad CPU %s\n", argv[1]);
    return 2;
  }
  long timeout = strtol(argv[2], &end, 10);
  if (*end != 0 || timeout < 0) {
    fprintf(stderr, "launch: bad timeout %s\n", argv[2]);
    return 2;
  }
  int out = open(argv[3], O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0644);
  if (out < 0) {
    perror("launch: open stdout file");
    return 2;
  }
  struct rlimit stack;
  if (getrlimit(RLIMIT_STACK, &stack) == 0) {
    stack.rlim_cur = stack.rlim_max;
    if (setrlimit(RLIMIT_STACK, &stack) != 0) perror("launch: raise stack limit");
  }
  cpu_set_t set;
  CPU_ZERO(&set);
  CPU_SET((int)cpu, &set);

  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_alarm;
  sigaction(SIGALRM, &sa, NULL);

  uint64_t t0 = now_ns();
  pid_t pid = fork();
  if (pid < 0) {
    perror("launch: fork");
    return 3;
  }
  if (pid == 0) {
    if (sched_setaffinity(0, sizeof set, &set) != 0) {
      perror("launch: sched_setaffinity");
      _exit(126);
    }
    if (dup2(out, STDOUT_FILENO) < 0) _exit(126);
    execv(argv[4], &argv[4]);
    perror("launch: exec");
    _exit(127);
  }
  child = pid;
  if (timeout > 0) alarm((unsigned)timeout);
  int status = 0;
  struct rusage ru;
  pid_t r;
  do {
    r = wait4(pid, &status, 0, &ru);
  } while (r < 0 && errno == EINTR);
  uint64_t t1 = now_ns();
  alarm(0);
  if (r < 0) {
    perror("launch: wait4");
    return 3;
  }
  close(out);
  int code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
  int sig = WIFSIGNALED(status) ? WTERMSIG(status) : 0;
  printf("{\"exit\":%d,\"signal\":%d,\"timeout\":%d,\"wall_ns\":%" PRIu64 ",\"user_ns\":%" PRIu64
         ",\"sys_ns\":%" PRIu64 ",\"maxrss_kib\":%ld,\"minflt\":%ld,\"majflt\":%ld,\"nvcsw\":%ld,"
         "\"nivcsw\":%ld}\n",
         code, sig, timed_out ? 1 : 0, t1 - t0, tv_ns(ru.ru_utime), tv_ns(ru.ru_stime), ru.ru_maxrss,
         ru.ru_minflt, ru.ru_majflt, ru.ru_nvcsw, ru.ru_nivcsw);
  return 0;
}
