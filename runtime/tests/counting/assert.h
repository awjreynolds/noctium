/* scripts/run-c-programs.py puts this directory first on the include path of the C and C++
 * programs in runtime/tests. It replaces assert, writes the number of assertions that held to
 * NOCTIUM_ASSERTIONS when the program ends, and ignores NDEBUG. */
#ifndef NOCTIUM_COUNTING_ASSERT_H
#define NOCTIUM_COUNTING_ASSERT_H

#include <stdio.h>
#include <stdlib.h>

static unsigned long noctium_assertions_held;

static void noctium_report_assertions(void) {
  FILE *report = fopen(getenv("NOCTIUM_ASSERTIONS"), "w");
  if (report == NULL || fprintf(report, "%lu", noctium_assertions_held) < 1 ||
      fclose(report) != 0) {
    abort();
  }
}

static void noctium_assert(int held, const char *condition, const char *file, int line) {
  if (!held) {
    fprintf(stderr, "%s:%d: assertion failed: %s\n", file, line, condition);
    abort();
  }
  if (noctium_assertions_held++ == 0 && atexit(noctium_report_assertions) != 0) {
    abort();
  }
}

#endif

#define assert(condition) noctium_assert((condition) ? 1 : 0, #condition, __FILE__, __LINE__)
#if !defined(__cplusplus) && !defined(static_assert)
#define static_assert _Static_assert
#endif
