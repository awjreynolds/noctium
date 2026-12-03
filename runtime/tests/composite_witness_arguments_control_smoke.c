#include "../include/noctium_control.h"
#include <assert.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ATTEMPT "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"
#define NAME "CompositeWitnessArguments.inspect"
#define OPERATION "noctium.witness.CompositeWitnessArguments.inspect.v1"

static const char HOST_CONTEXT[] =
    "{\"protocolVersion\":1,\"namespace\":\"noctium\",\"baseRevision\":\"r0\","
    "\"attemptId\":\"" ATTEMPT "\","
    "\"capabilities\":[{\"id\":\"commit\",\"namespace\":\"noctium\",\"keyPrefix\":\"claims/\","
    "\"operations\":[\"private_state.compare_exchange.v1\"]},"
    "{\"id\":\"" NAME "\",\"namespace\":\"noctium\",\"keyPrefix\":\"lookup/\","
    "\"operations\":[\"" OPERATION "\"]}],"
    "\"operations\":[{\"operation\":\"" OPERATION "\","
    "\"argumentSchema\":{\"payload\":\"Aggregate:t0\",\"amount\":\"UIntRange<256>\"},"
    "\"resultSchema\":\"Bool\"}],"
    "\"providers\":[{\"input\":\"" NAME "\",\"operation\":\"" OPERATION "\","
    "\"capability\":\"" NAME "\",\"arguments\":{}}],"
    "\"commitCapability\":\"commit\",\"limits\":{\"requests\":64,\"writes\":64,\"privateBytes\":65536}}";

static const char PAYLOAD_FORMAT[] =
    "{\"kind\":\"struct\",\"id\":\"CompositeWitnessArguments.Limits\",\"fields\":["
    "{\"name\":\"count\",\"value\":{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"17\"}},"
    "{\"name\":\"enabled\",\"value\":{\"kind\":\"bool\",\"value\":true}},"
    "{\"name\":\"memo\",\"value\":{\"kind\":\"bytes\",\"values\":%s}}]}";

static char *format(const char *pattern, ...) {
  va_list arguments;
  va_start(arguments, pattern);
  va_list copy;
  va_copy(copy, arguments);
  int length = vsnprintf(NULL, 0, pattern, copy);
  va_end(copy);
  assert(length >= 0);
  char *bytes = malloc((size_t)length + 1);
  assert(bytes != NULL);
  assert(vsnprintf(bytes, (size_t)length + 1, pattern, arguments) == length);
  va_end(arguments);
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

static char *take(uint64_t token, int is_private) {
  assert(token != 0);
  size_t length = 0, written = 0;
  if (is_private) {
    assert(noctium_control_private_length(token, &length) == NOCTIUM_CONTROL_OK);
  } else {
    assert(noctium_control_result_length(token, &length) == NOCTIUM_CONTROL_OK);
  }
  char *bytes = malloc(length + 1);
  assert(bytes != NULL);
  if (is_private) {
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

static void equal(const char *actual, const char *expected) {
  if (strcmp(actual, expected) != 0) {
    fprintf(stderr, "expected: %s\nactual:   %s\n", expected, actual);
    abort();
  }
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

static char *begin_json(const char *plan, const char *memo) {
  char *payload = format(PAYLOAD_FORMAT, memo);
  char *begin = format(
      "{\"abiVersion\":1,\"plan\":%s,\"inputs\":{\"payload\":%s,\"amount\":\"5\"},"
      "\"hostContext\":%s}", plan, payload, HOST_CONTEXT);
  free(payload);
  return begin;
}

static char *reply(const char *id, const char *value) {
  return format(
      "{\"protocolVersion\":2,\"requestId\":\"%s\",\"attemptId\":\"" ATTEMPT "\","
      "\"outcome\":\"value\",\"operation\":\"" OPERATION "\","
      "\"capability\":\"" NAME "\",\"schema\":\"Bool\",\"value\":%s}", id, value);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char *plan = read_file(argv[1]);
  char *begin = begin_json(plan, "[0,1,2,255]");
  uint64_t session = 123;
  assert(noctium_control_begin((const uint8_t *)begin, strlen(begin), &session)
         == NOCTIUM_CONTROL_OK);
  assert(session != 0);
  free(begin);

  uint64_t token = 0;
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  char *pending = take(token, 0);
  char *id = request_id(pending);
  char *expected_pending = format(
      "{\"abiVersion\":1,\"request\":{\"arguments\":["
      "{\"name\":\"payload\",\"type\":\"Aggregate:t0\"},"
      "{\"name\":\"amount\",\"type\":\"UIntRange<256>\"}],"
      "\"attemptId\":\"" ATTEMPT "\",\"capability\":\"" NAME "\","
      "\"name\":\"" NAME "\",\"operation\":\"" OPERATION "\","
      "\"protocolVersion\":2,\"requestId\":\"%s\",\"schema\":\"Bool\"},"
      "\"status\":\"need_host\"}", id);
  equal(pending, expected_pending);

  token = 0;
  assert(noctium_control_private_request(session, &token) == NOCTIUM_CONTROL_OK);
  char *private_request = take(token, 1);
  char *expected_private = format(
      "{\"arguments\":{\"amount\":\"5\",\"payload\":{\"fields\":["
      "{\"name\":\"count\",\"value\":{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"17\"}},"
      "{\"name\":\"enabled\",\"value\":{\"kind\":\"bool\",\"value\":true}},"
      "{\"name\":\"memo\",\"value\":{\"kind\":\"bytes\",\"values\":[0,1,2,255]}}],"
      "\"id\":\"CompositeWitnessArguments.Limits\",\"kind\":\"struct\"}},"
      "\"attemptId\":\"" ATTEMPT "\",\"capability\":\"" NAME "\","
      "\"invocationWrites\":{},\"name\":\"" NAME "\",\"namespace\":\"noctium\","
      "\"operation\":\"" OPERATION "\",\"protocolVersion\":2,\"requestId\":\"%s\"}", id);
  equal(private_request, expected_private);

  char *wrong = reply(id, "\"true\"");
  token = 123;
  assert(noctium_control_resume_typed(session, (const uint8_t *)wrong, strlen(wrong), &token)
         == NOCTIUM_CONTROL_INVALID_RESPONSE);
  assert(token == 0);
  free(wrong);
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  char *same = take(token, 0);
  equal(same, pending);
  free(same);

  char *correct = reply(id, "true");
  assert(noctium_control_resume_typed(session, (const uint8_t *)correct, strlen(correct), &token)
         == NOCTIUM_CONTROL_OK);
  char *ready = take(token, 0);
  equal(ready, "{\"abiVersion\":2,\"status\":\"ready\"}");
  free(ready);
  free(correct);
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  char *completed = take(token, 0);
  equal(completed,
        "{\"abiVersion\":1,\"result\":true,\"status\":\"completed\"}");
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);

  char *short_begin = begin_json(plan, "[0,1,2]");
  session = 123;
  assert(noctium_control_begin((const uint8_t *)short_begin, strlen(short_begin), &session)
         == NOCTIUM_CONTROL_INVALID_ARGUMENT);
  assert(session == 0);
  free(short_begin);
  free(plan);
  free(pending);
  free(id);
  free(expected_pending);
  free(private_request);
  free(expected_private);
  free(completed);
  puts("{\"adapter\":\"C control ABI\",\"orderedArguments\":[\"payload:Aggregate:t0\","
       "\"amount:UIntRange<256>\"],\"nominalPayload\":\"CompositeWitnessArguments.Limits\","
       "\"amount\":\"5\",\"boolResult\":true,\"invalidResponseStatus\":4,"
       "\"invalidMemoStatus\":1,\"rejectedTokensZeroed\":true,\"pendingRetained\":true,"
       "\"matchingHandlesFreed\":true}");
  return 0;
}
