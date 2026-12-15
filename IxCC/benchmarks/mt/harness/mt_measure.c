#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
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
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: mt_measure CMD [ARGS...]\n");
    return 2;
  }
  int pipefd[2];
  if (pipe(pipefd) != 0) { perror("pipe"); return 2; }

  uint64_t t0 = now_ns();
  pid_t pid = fork();
  if (pid < 0) { perror("fork"); return 2; }
  if (pid == 0) {
    close(pipefd[0]);
    dup2(pipefd[1], STDOUT_FILENO);
    close(pipefd[1]);
    struct rlimit rl;
    if (getrlimit(RLIMIT_STACK, &rl) == 0 && rl.rlim_cur < rl.rlim_max) {
      rl.rlim_cur = rl.rlim_max;
      setrlimit(RLIMIT_STACK, &rl);
    }
    execv(argv[1], &argv[1]);
    perror("execv");
    _exit(127);
  }
  close(pipefd[1]);
  char buf[4096];
  size_t total = 0;
  ssize_t n;
  while (total + 1 < sizeof(buf) && (n = read(pipefd[0], buf + total, sizeof(buf) - 1 - total)) > 0) {
    total += (size_t)n;
  }
  close(pipefd[0]);
  buf[total] = '\0';
  while (total > 0 && (buf[total - 1] == '\n' || buf[total - 1] == '\r')) buf[--total] = '\0';

  int status = 0;
  struct rusage ru;
  if (wait4(pid, &status, 0, &ru) < 0) { perror("wait4"); return 2; }
  uint64_t t1 = now_ns();

  int exit_code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
  double wall_ms = (double)(t1 - t0) / 1e6;
  double user_ms = (double)ru.ru_utime.tv_sec * 1e3 + (double)ru.ru_utime.tv_usec / 1e3;
  double sys_ms  = (double)ru.ru_stime.tv_sec * 1e3 + (double)ru.ru_stime.tv_usec / 1e3;
  long rss_kb = ru.ru_maxrss;

  printf("exit=%d wall_ms=%.3f user_ms=%.3f sys_ms=%.3f rss_kb=%ld out=%s\n",
         exit_code, wall_ms, user_ms, sys_ms, rss_kb, buf);
  return exit_code == 0 ? 0 : 1;
}
