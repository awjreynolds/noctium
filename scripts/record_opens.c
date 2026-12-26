/* Write the path of every file and directory that a program opens to $NOCTIUM_OPENED_FILES.
 *
 * scripts/replay-native-220.py loads this library into a Rust test program, through
 * DYLD_INSERT_LIBRARIES on macOS and LD_PRELOAD on Linux. Each line starts with r for a file that
 * is read, w for a file that is written, - for a file that cannot be opened and d for a directory.
 * The line "start" shows that the library was loaded.
 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <dirent.h>
#include <fcntl.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int record = -1;

static void line(const char *text) {
  size_t length = strlen(text);
  if (record >= 0 && write(record, text, length) != (ssize_t)length) {
    abort();
  }
}

static void note(char kind, const char *path) {
  char text[2 * PATH_MAX + 4], here[PATH_MAX];
  if (record < 0 || path == NULL) {
    return;
  }
  if (path[0] == '/' || getcwd(here, sizeof here) == NULL) {
    here[0] = '\0';
  }
  snprintf(text, sizeof text, "%c %s/%s\n", kind, here, path);
  line(text);
}

static int noted(int file, const char *path, int flags) {
  note(file < 0 ? '-' : (flags & O_ACCMODE) == O_RDONLY && !(flags & O_CREAT) ? 'r' : 'w', path);
  return file;
}

#define MODE(flags)                                                                               \
  mode_t mode = 0;                                                                                \
  if ((flags) & O_CREAT) {                                                                        \
    va_list rest;                                                                                 \
    va_start(rest, flags);                                                                        \
    mode = (mode_t)va_arg(rest, int);                                                             \
    va_end(rest);                                                                                 \
  }

#ifdef __APPLE__
/* A call from this library to the replaced function reaches the original. */
#define REPLACE(name, original)                                                                   \
  __attribute__((used, section("__DATA,__interpose"))) static const void *const pair_##name[] = { \
      (const void *)name, (const void *)original}
#define DEFINE(result, name, ...) static result opened_##name(__VA_ARGS__)
#define ORIGINAL(name) name
#else
#include <dlfcn.h>
#define DEFINE(result, name, ...) result name(__VA_ARGS__)
#define ORIGINAL(name) ((__typeof__(&name))dlsym(RTLD_NEXT, #name))
#endif

DEFINE(int, open, const char *path, int flags, ...) {
  MODE(flags)
  return noted(ORIGINAL(open)(path, flags, mode), path, flags);
}

DEFINE(DIR *, opendir, const char *path) {
  DIR *found = ORIGINAL(opendir)(path);
  note(found ? 'd' : '-', path);
  return found;
}

DEFINE(FILE *, fopen, const char *path, const char *mode) {
  FILE *file = ORIGINAL(fopen)(path, mode);
  note(!file ? '-' : strcspn(mode, "wa+") == strlen(mode) ? 'r' : 'w', path);
  return file;
}

#ifdef __APPLE__
REPLACE(opened_open, open);
REPLACE(opened_opendir, opendir);
REPLACE(opened_fopen, fopen);
#else
int open64(const char *path, int flags, ...) {
  MODE(flags)
  return noted(ORIGINAL(open64)(path, flags, mode), path, flags);
}

FILE *fopen64(const char *path, const char *mode) {
  FILE *file = ORIGINAL(fopen64)(path, mode);
  note(!file ? '-' : strcspn(mode, "wa+") == strlen(mode) ? 'r' : 'w', path);
  return file;
}
#endif

__attribute__((constructor)) static void start(void) {
  const char *name = getenv("NOCTIUM_OPENED_FILES");
  if (name != NULL) {
    record = open(name, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0600);
    if (record < 0) {
      abort();
    }
    line("start\n");
  }
}
