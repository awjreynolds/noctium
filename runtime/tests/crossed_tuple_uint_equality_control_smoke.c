#include "noctium_control.h"
#include <assert.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(NOCTIUM_CONTROL_INVALID_ARGUMENT == 1, "unexpected Control admission status code");

static const char HOST_CONTEXT[] =
    "{\"protocolVersion\":1,\"namespace\":\"test\",\"baseRevision\":\"r0\","
    "\"attemptId\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\","
    "\"capabilities\":[{\"id\":\"store\",\"namespace\":\"test\",\"keyPrefix\":\"local/\","
    "\"operations\":[\"private_state.compare_exchange.v1\"]}],"
    "\"operations\":[],\"providers\":[],\"commitCapability\":\"store\","
    "\"limits\":{\"requests\":64,\"writes\":64,\"privateBytes\":65536}}";

static char *read_plan(const char *path) {
  FILE *file = fopen(path, "rb");
  assert(file != NULL);
  assert(fseek(file, 0, SEEK_END) == 0);
  const long length = ftell(file);
  assert(length > 0);
  assert(fseek(file, 0, SEEK_SET) == 0);
  char *plan = malloc((size_t)length + 1);
  assert(plan != NULL);
  assert(fread(plan, 1, (size_t)length, file) == (size_t)length);
  assert(fclose(file) == 0);
  plan[length] = '\0';
  return plan;
}

static int32_t begin_case(const char *plan, const char *left_max, const char *left_value,
                          const char *right_max, const char *right_value, uint64_t *session) {
  const char format[] =
      "{\"abiVersion\":1,\"plan\":%s,\"inputs\":{"
      "\"left\":{\"kind\":\"tuple\",\"items\":[{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"7\"},"
      "{\"kind\":\"uint\",\"maximum\":\"%s\",\"value\":\"%s\"}]},"
      "\"right\":{\"kind\":\"tuple\",\"items\":[{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"7\"},"
      "{\"kind\":\"uint\",\"maximum\":\"%s\",\"value\":\"%s\"}]}},\"hostContext\":%s}";
  const int length = snprintf(NULL, 0, format, plan, left_max, left_value, right_max, right_value,
                              HOST_CONTEXT);
  assert(length > 0);
  char *input = malloc((size_t)length + 1);
  assert(input != NULL);
  assert(snprintf(input, (size_t)length + 1, format, plan, left_max, left_value, right_max,
                  right_value, HOST_CONTEXT) == length);
  const int32_t status = noctium_control_begin((const uint8_t *)input, (size_t)length, session);
  free(input);
  return status;
}

static void check_completed(const char *plan, const char *left_max, const char *left_value,
                            const char *right_max, const char *right_value, bool equal) {
  const char *expected = equal
      ? "{\"abiVersion\":1,\"result\":true,\"status\":\"completed\"}"
      : "{\"abiVersion\":1,\"result\":false,\"status\":\"completed\"}";
  uint64_t session = 0;
  assert(begin_case(plan, left_max, left_value, right_max, right_value, &session) == NOCTIUM_CONTROL_OK);
  assert(session != 0);
  uint64_t token = 0;
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  assert(token != 0);
  size_t length = 0;
  size_t written = 0;
  assert(noctium_control_result_length(token, &length) == NOCTIUM_CONTROL_OK);
  assert(length == strlen(expected));
  uint8_t *result = malloc(length);
  assert(result != NULL);
  assert(noctium_control_result_copy(token, result, length, &written) == NOCTIUM_CONTROL_OK);
  assert(written == length);
  assert(memcmp(result, expected, length) == 0);
  free(result);
  assert(noctium_control_result_free(token) == NOCTIUM_CONTROL_OK);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
}

static void check_rejected(const char *plan, const char *left_max, const char *left_value,
                           const char *right_max, const char *right_value) {
  uint64_t session = UINT64_MAX;
  assert(begin_case(plan, left_max, left_value, right_max, right_value, &session)
         == NOCTIUM_CONTROL_INVALID_ARGUMENT);
  assert(session == 0);
}

int main(int argc, char **argv) {
  assert(argc == 3);
  char *narrow_first = read_plan(argv[1]);
  char *wide_first = read_plan(argv[2]);
  check_completed(narrow_first, "255", "255", "65535", "255", true);
  check_completed(narrow_first, "255", "255", "65535", "256", false);
  check_completed(wide_first, "65535", "255", "255", "255", true);
  check_completed(wide_first, "65535", "256", "255", "255", false);
  check_rejected(narrow_first, "255", "256", "65535", "255");
  check_rejected(wide_first, "65535", "255", "255", "256");
  free(narrow_first);
  free(wide_first);
  puts("tuple equality C Control ABI: 4 completed Booleans and 2 admission rejections");
  return 0;
}
