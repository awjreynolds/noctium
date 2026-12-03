#include "noctium_control.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(NOCTIUM_CONTROL_INVALID_ARGUMENT == 1, "unexpected Control admission status");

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
  long length = ftell(file);
  assert(length > 0);
  assert(fseek(file, 0, SEEK_SET) == 0);
  char *plan = malloc((size_t)length + 1);
  assert(plan != NULL);
  assert(fread(plan, 1, (size_t)length, file) == (size_t)length);
  assert(fclose(file) == 0);
  plan[length] = '\0';
  return plan;
}

static int32_t begin_case(const char *plan, const char *items, uint64_t *session) {
  const char format[] =
      "{\"abiVersion\":1,\"plan\":%s,\"inputs\":{\"payload\":{\"kind\":\"vector\",\"items\":%s}},"
      "\"hostContext\":%s}";
  int length = snprintf(NULL, 0, format, plan, items, HOST_CONTEXT);
  assert(length > 0);
  char *input = malloc((size_t)length + 1);
  assert(input != NULL);
  assert(snprintf(input, (size_t)length + 1, format, plan, items, HOST_CONTEXT) == length);
  int32_t status = noctium_control_begin((const uint8_t *)input, (size_t)length, session);
  free(input);
  return status;
}

static void check_completed(const char *plan) {
  const char items[] =
      "[{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"1\"},"
      "{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"255\"}]";
  const char expected[] =
      "{\"abiVersion\":1,\"result\":{\"items\":[],\"kind\":\"vector\"},\"status\":\"completed\"}";
  uint64_t session = 0;
  assert(begin_case(plan, items, &session) == NOCTIUM_CONTROL_OK);
  assert(session != 0);
  uint64_t token = 0;
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  assert(token != 0);
  size_t length = 0, written = 0;
  assert(noctium_control_result_length(token, &length) == NOCTIUM_CONTROL_OK);
  assert(length == strlen(expected));
  char *result = malloc(length);
  assert(result != NULL);
  assert(noctium_control_result_copy(token, (uint8_t *)result, length, &written) == NOCTIUM_CONTROL_OK);
  assert(written == length);
  assert(memcmp(result, expected, length) == 0);
  free(result);
  assert(noctium_control_result_free(token) == NOCTIUM_CONTROL_OK);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
}

static void check_rejected(const char *plan, const char *items) {
  uint64_t session = UINT64_MAX;
  assert(begin_case(plan, items, &session) == NOCTIUM_CONTROL_INVALID_ARGUMENT);
  assert(session == 0);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char *plan = read_plan(argv[1]);
  check_completed(plan);
  check_rejected(plan, "[{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"1\"},"
                       "{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"256\"}]");
  check_rejected(plan, "[{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"1\"}]");
  check_rejected(plan, "[{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"1\"},"
                       "{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"255\"},"
                       "{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"1\"}]");
  free(plan);
  puts("terminal empty vector C Control ABI: 1 completed result, 3 begin rejections");
  return 0;
}
