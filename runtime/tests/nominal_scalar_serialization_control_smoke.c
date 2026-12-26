#include "../include/noctium_control.h"
#include <assert.h>
#include <stdarg.h>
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

static char *wire(size_t width, unsigned version, unsigned first) {
  char *bytes = malloc(width * 4 + 3);
  assert(bytes != NULL);
  size_t used = 0;
  for (size_t index = 0; index < width; ++index) {
    int count = snprintf(bytes + used, width * 4 + 3 - used,
                         "%s%u", index == 0 ? "[" : ",",
                         index == 1 ? version : index == 2 ? first : 0);
    assert(count > 0);
    used += (size_t)count;
  }
  assert(snprintf(bytes + used, width * 4 + 3 - used, "]") == 1);
  return bytes;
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

static char *begin_json(const char *plan, const char *commitment, const char *quantity) {
  return format(
      "{\"abiVersion\":1,\"plan\":%s,\"inputs\":{"
      "\"commitmentWire\":{\"kind\":\"bytes\",\"values\":%s},"
      "\"quantityWire\":{\"kind\":\"bytes\",\"values\":%s}},"
      "\"hostContext\":%s}", plan, commitment, quantity, HOST_CONTEXT);
}

static void equal(const char *actual, const char *expected) {
  if (strcmp(actual, expected) != 0) {
    fprintf(stderr, "expected: %s\nactual:   %s\n", expected, actual);
    abort();
  }
}

static void run_accepted(const char *plan, const char *commitment,
                         const char *quantity, const char *expected) {
  char *begin = begin_json(plan, commitment, quantity);
  uint64_t session = UINT64_MAX;
  assert(noctium_control_begin((const uint8_t *)begin, strlen(begin), &session)
         == NOCTIUM_CONTROL_OK);
  assert(session != 0);
  uint64_t result_token = UINT64_MAX;
  assert(noctium_control_advance(session, &result_token) == NOCTIUM_CONTROL_OK);
  assert(result_token != 0);
  char *response = take(result_token);
  equal(response, expected);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
  free(response);
  free(begin);
}

static void run_rejected(const char *plan, const char *commitment, const char *quantity) {
  char *begin = begin_json(plan, commitment, quantity);
  uint64_t session = UINT64_MAX;
  assert(noctium_control_begin((const uint8_t *)begin, strlen(begin), &session)
         == NOCTIUM_CONTROL_INVALID_ARGUMENT);
  assert(session == 0);
  free(begin);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char *plan = read_file(argv[1]);
  char *commitment = wire(34, 0, 42);
  char *quantity = wire(3, 0, 42);
  char *expected = format(
      "{\"abiVersion\":1,\"result\":{\"fields\":["
      "{\"name\":\"commitmentEncoding\",\"value\":{\"kind\":\"bytes\",\"values\":%s}},"
      "{\"name\":\"quantityEncoding\",\"value\":{\"kind\":\"bytes\",\"values\":%s}}],"
      "\"id\":\"ReadableNominalScalarSerialization.transcode.Output\","
      "\"kind\":\"struct\"},\"status\":\"completed\"}", commitment, quantity);
  run_accepted(plan, commitment, quantity, expected);

  char *too_large = wire(3, 0, 128);
  run_accepted(plan, commitment, too_large,
               "{\"abiVersion\":1,\"error\":{\"code\":\"execution_rejected\"},"
               "\"status\":\"failed\"}");
  char *other_version = wire(3, 1, 42);
  run_accepted(plan, commitment, other_version,
               "{\"abiVersion\":1,\"error\":{\"code\":\"execution_rejected\"},"
               "\"status\":\"failed\"}");
  char *short_commitment = wire(33, 0, 42);
  char *long_quantity = wire(4, 0, 42);
  run_rejected(plan, short_commitment, quantity);
  run_rejected(plan, commitment, long_quantity);

  free(plan);
  free(commitment);
  free(quantity);
  free(expected);
  free(too_large);
  free(other_version);
  free(short_commitment);
  free(long_quantity);
  puts("{\"adapter\":\"C control ABI\",\"roundTrip\":42,"
       "\"orderedEncodingsUnchanged\":true,\"uint7At128RejectedAt\":\"advance\","
       "\"otherVersionRejectedAt\":\"advance\","
       "\"shortCommitmentRejectedAt\":\"begin\",\"longQuantityRejectedAt\":\"begin\","
       "\"rejectedSessionTokensZeroed\":true,\"successfulHandlesFreed\":true}");
  return 0;
}
