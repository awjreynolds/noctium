#include "../include/noctium_control.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char HOST_CONTEXT[] =
    "{\"protocolVersion\":1,\"namespace\":\"noctium\",\"baseRevision\":\"0\","
    "\"attemptId\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\","
    "\"capabilities\":[{\"id\":\"commit\",\"namespace\":\"noctium\",\"keyPrefix\":\"lookup/\","
    "\"operations\":[\"private_state.compare_exchange.v1\"]},{\"id\":\"OpaqueWitnessDisclosure.readPrivateLabel\","
    "\"namespace\":\"noctium\",\"keyPrefix\":\"lookup/\","
    "\"operations\":[\"noctium.witness.OpaqueWitnessDisclosure.readPrivateLabel.v1\"]}],"
    "\"operations\":[{\"operation\":\"noctium.witness.OpaqueWitnessDisclosure.readPrivateLabel.v1\","
    "\"argumentSchema\":{},\"resultSchema\":\"OpaqueString\"}],"
    "\"providers\":[{\"input\":\"OpaqueWitnessDisclosure.readPrivateLabel\","
    "\"operation\":\"noctium.witness.OpaqueWitnessDisclosure.readPrivateLabel.v1\","
    "\"capability\":\"OpaqueWitnessDisclosure.readPrivateLabel\",\"arguments\":{}}],"
    "\"commitCapability\":\"commit\",\"limits\":{\"requests\":64,\"writes\":64,\"privateBytes\":65536}}";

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
  assert(token != 0);
  assert(noctium_control_result_length(token, &length) == NOCTIUM_CONTROL_OK);
  char *bytes = malloc(length + 1);
  assert(bytes != NULL);
  assert(noctium_control_result_copy(token, (uint8_t *)bytes, length, &written) == NOCTIUM_CONTROL_OK);
  assert(written == length);
  bytes[length] = '\0';
  assert(noctium_control_result_free(token) == NOCTIUM_CONTROL_OK);
  return bytes;
}

static char *formatted(const char *format, const char *a, const char *b) {
  int length = snprintf(NULL, 0, format, a, b);
  assert(length > 0);
  char *bytes = malloc((size_t)length + 1);
  assert(bytes != NULL);
  assert(snprintf(bytes, (size_t)length + 1, format, a, b) == length);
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

static char *reply(const char *id, const char *value) {
  return formatted(
      "{\"protocolVersion\":2,\"requestId\":\"%s\","
      "\"attemptId\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\","
      "\"outcome\":\"value\",\"operation\":\"noctium.witness.OpaqueWitnessDisclosure.readPrivateLabel.v1\","
      "\"capability\":\"OpaqueWitnessDisclosure.readPrivateLabel\",\"schema\":\"OpaqueString\",\"value\":%s}",
      id, value);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char *plan = read_file(argv[1]);
  char *begin = formatted("{\"abiVersion\":1,\"plan\":%s,\"inputs\":{},\"hostContext\":%s}",
                          plan, HOST_CONTEXT);
  uint64_t session = 0, token = 0;
  assert(noctium_control_begin((const uint8_t *)begin, strlen(begin), &session) == NOCTIUM_CONTROL_OK);
  assert(session != 0);
  free(begin);
  free(plan);

  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  char *pending = take(token);
  assert(strstr(pending, "\"status\":\"need_host\"") != NULL);
  assert(strstr(pending, "\"schema\":\"OpaqueString\"") != NULL);
  assert(strstr(pending, "\"name\":\"OpaqueWitnessDisclosure.readPrivateLabel\"") != NULL);
  assert(strstr(pending, "\"capability\":\"OpaqueWitnessDisclosure.readPrivateLabel\"") != NULL);
  assert(strstr(pending, "\"operation\":\"noctium.witness.OpaqueWitnessDisclosure.readPrivateLabel.v1\"") != NULL);
  char *id = request_id(pending);

  const char *invalid[] = {
      "{\"kind\":\"opaqueBytes\",\"values\":[65,0,66]}",
      "{\"kind\":\"opaqueString\",\"value\":\"trailing\\u0000\"}"};
  for (size_t i = 0; i < 2; ++i) {
    char *response = reply(id, invalid[i]);
    token = 123;
    assert(noctium_control_resume_typed(session, (const uint8_t *)response, strlen(response), &token)
           == NOCTIUM_CONTROL_INVALID_RESPONSE);
    assert(token == 0);
    free(response);
    assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
    char *same = take(token);
    assert(strcmp(same, pending) == 0);
    free(same);
  }

  char *response = reply(id, "{\"kind\":\"opaqueString\",\"value\":\"A\\u0000夜\\u0000B\"}");
  assert(noctium_control_resume_typed(session, (const uint8_t *)response, strlen(response), &token)
         == NOCTIUM_CONTROL_OK);
  free(take(token));
  free(response);
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  char *completed = take(token);
  assert(strstr(completed, "\"status\":\"completed\"") != NULL);
  assert(strstr(completed, "\"result\":{\"kind\":\"opaqueString\",\"value\":\"A\\u0000夜\\u0000B\"}") != NULL);
  assert(strstr(completed, "\"need_host\"") == NULL);

  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
  free(completed);
  free(pending);
  free(id);
  puts("{\"adapter\":\"C control ABI\",\"wrongTypeRejected\":true,\"trailingNulRejected\":true,"
       "\"pendingRetained\":true,\"interiorNulsPreserved\":true,\"noNewRequest\":true}");
  return 0;
}
