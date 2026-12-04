#include "../include/noctium_control.h"
#include <assert.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(NOCTIUM_CONTROL_INVALID_ARGUMENT == 1, "unexpected Control admission status");

static const char INPUT_MAX[] = "21267647932558653966460912964485513215";
static const char INPUT_OUTSIDE[] = "21267647932558653966460912964485513216";
static const char SQUARE[] =
    "452312848583266388373324160190187140009300581735041145346209361601939636225";
static const char PREDECESSOR[] =
    "452312848583266388373324160190187139988032933802482491379748448637454123010";
static const char HOST_CONTEXT[] =
    "{\"protocolVersion\":1,\"namespace\":\"test\",\"baseRevision\":\"r0\","
    "\"attemptId\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\","
    "\"capabilities\":[{\"id\":\"store\",\"namespace\":\"test\",\"keyPrefix\":\"local/\","
    "\"operations\":[\"private_state.compare_exchange.v1\"]}],"
    "\"operations\":[],\"providers\":[],\"commitCapability\":\"store\","
    "\"limits\":{\"requests\":64,\"writes\":64,\"privateBytes\":65536}}";

static char *format(const char *pattern, ...) {
  va_list arguments;
  va_start(arguments, pattern);
  va_list copy;
  va_copy(copy, arguments);
  int length = vsnprintf(NULL, 0, pattern, copy);
  va_end(copy);
  assert(length >= 0);
  char *result = malloc((size_t)length + 1);
  assert(result != NULL);
  assert(vsnprintf(result, (size_t)length + 1, pattern, arguments) == length);
  va_end(arguments);
  return result;
}

static char *read_file(const char *path) {
  FILE *file = fopen(path, "rb");
  assert(file != NULL);
  assert(fseek(file, 0, SEEK_END) == 0);
  long length = ftell(file);
  assert(length > 0);
  assert(fseek(file, 0, SEEK_SET) == 0);
  char *bytes = malloc((size_t)length + 1);
  assert(bytes != NULL);
  assert(fread(bytes, 1, (size_t)length, file) == (size_t)length);
  bytes[length] = '\0';
  assert(fclose(file) == 0);
  return bytes;
}

static char *begin_json(const char *plan, const char *left, const char *right) {
  return format(
      "{\"abiVersion\":1,\"plan\":%s,\"inputs\":{"
      "\"left\":\"%s\",\"right\":\"%s\"},"
      "\"hostContext\":%s}",
      plan, left, right, HOST_CONTEXT);
}

static char *take(uint64_t token) {
  size_t length = 0, written = 0;
  assert(noctium_control_result_length(token, &length) == NOCTIUM_CONTROL_OK);
  char *bytes = malloc(length + 1);
  assert(bytes != NULL);
  assert(noctium_control_result_copy(token, (uint8_t *)bytes, length, &written)
         == NOCTIUM_CONTROL_OK);
  assert(written == length);
  bytes[length] = '\0';
  assert(noctium_control_result_free(token) == NOCTIUM_CONTROL_OK);
  return bytes;
}

static void equal(const char *actual, const char *expected) {
  if (strcmp(actual, expected) != 0) {
    fprintf(stderr, "expected: %s\nactual:   %s\n", expected, actual);
    abort();
  }
}

static void accepted(const char *plan, const char *left, const char *right,
                     const char *product) {
  char *input = begin_json(plan, left, right);
  uint64_t session = UINT64_MAX;
  assert(noctium_control_begin((const uint8_t *)input, strlen(input), &session)
         == NOCTIUM_CONTROL_OK);
  assert(session != 0);
  uint64_t token = UINT64_MAX;
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  assert(token != 0);
  char *response = take(token);
  char *expected = format(
      "{\"abiVersion\":1,\"result\":\"%s\",\"status\":\"completed\"}", product);
  equal(response, expected);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
  free(expected);
  free(response);
  free(input);
}

static void rejected(const char *plan, const char *left, const char *right) {
  char *input = begin_json(plan, left, right);
  uint64_t session = UINT64_MAX;
  assert(noctium_control_begin((const uint8_t *)input, strlen(input), &session)
         == NOCTIUM_CONTROL_INVALID_ARGUMENT);
  assert(session == 0);
  free(input);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char *plan = read_file(argv[1]);
  accepted(plan, INPUT_MAX, INPUT_MAX, SQUARE);
  accepted(plan, INPUT_MAX, "21267647932558653966460912964485513214", PREDECESSOR);
  rejected(plan, INPUT_OUTSIDE, INPUT_MAX);
  rejected(plan, INPUT_MAX, INPUT_OUTSIDE);
  free(plan);
  puts("{\"adapter\":\"C control ABI\","
       "\"products\":[\"452312848583266388373324160190187140009300581735041145346209361601939636225\","
       "\"452312848583266388373324160190187139988032933802482491379748448637454123010\"],"
       "\"leftOutsideRejectedAt\":\"begin\",\"rightOutsideRejectedAt\":\"begin\","
       "\"rejectedSessionTokensZeroed\":true,\"successfulHandlesFreed\":true}");
  return 0;
}
