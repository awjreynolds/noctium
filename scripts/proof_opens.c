#include "record_opens.c"
#include <mach-o/dyld.h>
#include <sys/stat.h>
#include <spawn.h>
#include <errno.h>

__attribute__((constructor)) static void executable(void) {
  char path[PATH_MAX];
  uint32_t size = sizeof path;
  if (_NSGetExecutablePath(path, &size) == 0) {
    note('p', path);
  } else {
    line("unknown\n");
  }
}

static void invoked(const char *path, char *const argv[]) {
  int saved = errno;
  if (access(path, X_OK) != 0) {
    errno = saved;
    return;
  }
  if (record >= 0 && fcntl(record, F_GETFD) < 0) {
    record = open(getenv("NOCTIUM_OPENED_FILES"), O_WRONLY | O_APPEND | O_CLOEXEC);
    if (record < 0) {
      abort();
    }
  }
  note('x', path);
  for (int i = 1; argv[i]; i++) {
    struct stat info;
    if (stat(argv[i], &info) == 0 && S_ISREG(info.st_mode)) {
      note('r', argv[i]);
    }
  }
  errno = saved;
}

DEFINE(int, execve, const char *path, char *const argv[], char *const envp[]) {
  invoked(path, argv);
  return ORIGINAL(execve)(path, argv, envp);
}

REPLACE(opened_execve, execve);

DEFINE(int, posix_spawn, pid_t *pid, const char *path, const posix_spawn_file_actions_t *actions,
       const posix_spawnattr_t *attr, char *const argv[], char *const envp[]) {
  invoked(path, argv);
  return ORIGINAL(posix_spawn)(pid, path, actions, attr, argv, envp);
}

REPLACE(opened_posix_spawn, posix_spawn);

DEFINE(int, openat, int dir, const char *path, int flags, ...) {
  MODE(flags)
  int file = ORIGINAL(openat)(dir, path, flags, mode);
  if (dir == AT_FDCWD || path[0] == '/') {
    return noted(file, path, flags);
  }
  char base[PATH_MAX], full[2 * PATH_MAX];
  if (fcntl(dir, F_GETPATH, base) || snprintf(full, sizeof full, "%s/%s", base, path) >= (int)sizeof full) {
    line("unknown\n");
    return file;
  }
  return noted(file, full, flags);
}

REPLACE(opened_openat, openat);
