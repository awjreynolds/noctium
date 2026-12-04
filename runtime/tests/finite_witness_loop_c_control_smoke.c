#include "../include/noctium_control.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ATTEMPT "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"
#define OPERATION "noctium.witness.visitValue.v1"
#define PROVIDER "visitValue"

static char *format(const char *pattern, const char *a, const char *b) {
  int length = snprintf(NULL, 0, pattern, a, b);
  assert(length >= 0);
  char *bytes = malloc((size_t)length + 1);
  assert(bytes != NULL);
  assert(snprintf(bytes, (size_t)length + 1, pattern, a, b) == length);
  return bytes;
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

static char *take(uint64_t token, int private_token) {
  assert(token != 0);
  size_t length = 0, written = 0;
  if (private_token) {
    assert(noctium_control_private_length(token, &length) == NOCTIUM_CONTROL_OK);
  } else {
    assert(noctium_control_result_length(token, &length) == NOCTIUM_CONTROL_OK);
  }
  char *bytes = malloc(length + 1);
  assert(bytes != NULL);
  if (private_token) {
    assert(noctium_control_private_copy(token, (uint8_t *)bytes, length, &written)
           == NOCTIUM_CONTROL_OK);
    assert(noctium_control_private_free(token) == NOCTIUM_CONTROL_OK);
  } else {
    assert(noctium_control_result_copy(token, (uint8_t *)bytes, length, &written)
           == NOCTIUM_CONTROL_OK);
    assert(noctium_control_result_free(token) == NOCTIUM_CONTROL_OK);
  }
  assert(written == length);
  bytes[length] = '\0';
  return bytes;
}

static char *request_id(const char *pending) {
  const char *start = strstr(pending, "\"requestId\":\"");
  assert(start != NULL);
  start += strlen("\"requestId\":\"");
  const char *end = strchr(start, '"');
  assert(end != NULL && end > start);
  size_t length = (size_t)(end - start);
  char *id = malloc(length + 1);
  assert(id != NULL);
  memcpy(id, start, length);
  id[length] = '\0';
  return id;
}

static uint64_t begin(const char *plan, int budget) {
  char count[24];
  assert(snprintf(count, sizeof(count), "%d", budget) > 0);
  const char *context_pattern =
      "{\"protocolVersion\":1,\"namespace\":\"noctium\",\"baseRevision\":\"r0\","
      "\"attemptId\":\"" ATTEMPT "\","
      "\"capabilities\":[{\"id\":\"commit\",\"namespace\":\"noctium\","
      "\"keyPrefix\":\"claims/\",\"operations\":[\"private_state.compare_exchange.v1\"]},"
      "{\"id\":\"" PROVIDER "\",\"namespace\":\"noctium\",\"keyPrefix\":\"lookup/\","
      "\"operations\":[\"" OPERATION "\"]}],"
      "\"operations\":[{\"operation\":\"" OPERATION "\","
      "\"argumentSchema\":{\"index\":\"UIntRange<256>\"},\"resultSchema\":\"Native\"}],"
      "\"providers\":[{\"input\":\"" PROVIDER "\",\"operation\":\"" OPERATION "\","
      "\"capability\":\"" PROVIDER "\",\"arguments\":{}}],"
      "\"commitCapability\":\"commit\","
      "\"limits\":{\"requests\":%s,\"writes\":64,\"privateBytes\":65536}}";
  char *context = format(context_pattern, count, "");
  char *input = format("{\"abiVersion\":1,\"plan\":%s,\"inputs\":{},\"hostContext\":%s}",
                       plan, context);
  uint64_t session = 0;
  assert(noctium_control_begin((const uint8_t *)input, strlen(input), &session)
         == NOCTIUM_CONTROL_OK);
  assert(session != 0);
  free(input);
  free(context);
  return session;
}

static void callback(uint64_t session, unsigned expected) {
  uint64_t token = 0;
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  char *pending = take(token, 0);
  assert(strstr(pending, "\"status\":\"need_host\"") != NULL);
  assert(strstr(pending, "\"schema\":\"Native\"") != NULL);
  assert(strstr(pending, "\"name\":\"" PROVIDER "\"") != NULL);
  assert(strstr(pending, "\"operation\":\"" OPERATION "\"") != NULL);
  char *id = request_id(pending);
  free(pending);

  token = 0;
  assert(noctium_control_private_request(session, &token) == NOCTIUM_CONTROL_OK);
  char *private_request = take(token, 1);
  char expected_index[64];
  assert(snprintf(expected_index, sizeof(expected_index), "\"index\":\"%u\"", expected) > 0);
  assert(strstr(private_request, expected_index) != NULL);
  free(private_request);

  char *response = format(
      "{\"protocolVersion\":2,\"requestId\":\"%s\",\"attemptId\":\"" ATTEMPT "\","
      "\"outcome\":\"value\",\"operation\":\"" OPERATION "\","
      "\"capability\":\"" PROVIDER "\",\"schema\":\"Native\",\"value\":\"0\"}",
      id, "");
  token = 0;
  assert(noctium_control_resume_typed(session, (const uint8_t *)response,
                                      strlen(response), &token) == NOCTIUM_CONTROL_OK);
  char *ready = take(token, 0);
  assert(strstr(ready, "\"status\":\"ready\"") != NULL);
  free(ready);
  free(response);
  free(id);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char *plan = read_file(argv[1]);

  uint64_t session = begin(plan, 33);
  for (unsigned index = 0; index < 32; ++index) {
    callback(session, index);
  }
  uint64_t token = 0;
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  char *completed = take(token, 0);
  assert(strstr(completed, "\"status\":\"completed\"") != NULL);
  assert(strstr(completed, "\"result\":\"0\"") != NULL);
  assert(strstr(completed, "\"request\"") == NULL);
  free(completed);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);

  session = begin(plan, 2);
  callback(session, 0);
  callback(session, 1);
  token = 0;
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  char *failed = take(token, 0);
  assert(strstr(failed, "\"status\":\"failed\"") != NULL);
  assert(strstr(failed, "\"code\":\"execution_rejected\"") != NULL);
  assert(strstr(failed, "\"result\"") == NULL);
  assert(strstr(failed, "\"request\"") == NULL);
  assert(strstr(failed, "\"index\":\"2\"") == NULL);
  free(failed);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
  free(plan);

  puts("{\"adapter\":\"C control ABI\","
       "\"orderedIndices\":[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],"
       "\"result\":\"0\",\"limitedIndices\":[0,1],"
       "\"exhaustionCode\":\"execution_rejected\","
       "\"noThirdRequest\":true,\"noFailureResult\":true,"
       "\"copiedAndFreedTokens\":true}");
  return 0;
}
