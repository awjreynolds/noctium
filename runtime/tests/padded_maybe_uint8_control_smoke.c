#include "../include/noctium_control.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char HOST_CONTEXT[] =
    "{\"protocolVersion\":1,\"namespace\":\"test\",\"baseRevision\":\"r0\","
    "\"attemptId\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\","
    "\"capabilities\":[{\"id\":\"store\",\"namespace\":\"test\",\"keyPrefix\":\"local/\","
    "\"operations\":[\"private_state.compare_exchange.v1\"]}],"
    "\"operations\":[],\"providers\":[],\"commitCapability\":\"store\","
    "\"limits\":{\"requests\":64,\"writes\":64,\"privateBytes\":65536}}";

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

static char *take(uint64_t token) {
  size_t length = 0, written = 0;
  assert(noctium_control_result_length(token, &length) == NOCTIUM_CONTROL_OK);
  char *bytes = malloc(length + 1);
  assert(bytes != NULL);
  assert(noctium_control_result_copy(token, (uint8_t *)bytes, length, &written) == NOCTIUM_CONTROL_OK);
  assert(written == length);
  bytes[length] = '\0';
  assert(noctium_control_result_free(token) == NOCTIUM_CONTROL_OK);
  return bytes;
}

static char *run(const char *plan, const char *frame) {
  size_t capacity = strlen(plan) + strlen(HOST_CONTEXT) + strlen(frame) + 128;
  char *begin = malloc(capacity);
  assert(begin != NULL);
  int length = snprintf(begin, capacity,
      "{\"abiVersion\":1,\"plan\":%s,\"inputs\":{\"frame\":{\"kind\":\"bytes\",\"values\":%s}},\"hostContext\":%s}",
      plan, frame, HOST_CONTEXT);
  assert(length > 0 && (size_t)length < capacity);
  uint64_t session = UINT64_MAX;
  int32_t code = noctium_control_begin((const uint8_t *)begin, (size_t)length, &session);
  free(begin);
  if (code != NOCTIUM_CONTROL_OK) {
    assert(code == NOCTIUM_CONTROL_INVALID_ARGUMENT);
    assert(session == 0);
    return NULL;
  }
  assert(session != 0);
  uint64_t token = 0;
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  assert(token != 0);
  char *status = take(token);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
  return status;
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char *plan = read_file(argv[1]);
  const char ABSENT_RESULT[] =
      "{\"abiVersion\":1,\"result\":{\"fields\":["
      "{\"name\":\"is_some\",\"value\":{\"kind\":\"bool\",\"value\":false}},"
      "{\"name\":\"value\",\"value\":{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"17\"}}],"
      "\"id\":\"PaddedMaybeUInt8Codec.MaybeUInt8\",\"kind\":\"struct\"},\"status\":\"completed\"}";
  const char PRESENT_RESULT[] =
      "{\"abiVersion\":1,\"result\":{\"fields\":["
      "{\"name\":\"is_some\",\"value\":{\"kind\":\"bool\",\"value\":true}},"
      "{\"name\":\"value\",\"value\":{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"17\"}}],"
      "\"id\":\"PaddedMaybeUInt8Codec.MaybeUInt8\",\"kind\":\"struct\"},\"status\":\"completed\"}";
  const char REJECTED_RESULT[] =
      "{\"abiVersion\":1,\"error\":{\"code\":\"execution_rejected\"},\"status\":\"failed\"}";
  const char *frames[] = {
      "[0,0,0,17,255]", "[0,0,1,17,255]", "[0,0,2,17,0]",
      "[0,1,1,17,0]", "[0,0,0,17]", "[0,0,0,17,0,0]",
  };
  const char *expected[] = {
      ABSENT_RESULT, PRESENT_RESULT, REJECTED_RESULT, REJECTED_RESULT, NULL, NULL,
  };
  for (size_t i = 0; i < sizeof(frames) / sizeof(frames[0]); ++i) {
    char *status = run(plan, frames[i]);
    if (expected[i] == NULL) {
      assert(status == NULL);
    } else {
      assert(status != NULL && strcmp(status, expected[i]) == 0);
    }
    free(status);
  }
  free(plan);
  puts("{\"adapter\":\"C control ABI\",\"decoded\":[{\"is_some\":false,\"value\":\"17\"},"
       "{\"is_some\":true,\"value\":\"17\"}],\"padding255Same\":true,"
       "\"invalidTagRejectedAt\":\"advance\",\"otherVersionRejectedAt\":\"advance\","
       "\"rejectedReturnedValue\":false,"
       "\"shortRejectedAt\":\"begin\",\"longRejectedAt\":\"begin\","
       "\"invalidWidthSessionToken\":0}");
  return 0;
}
