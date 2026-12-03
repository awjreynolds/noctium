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

static char *begin_json(const char *plan, const char *physical) {
  const char *format =
      "{\"abiVersion\":1,\"plan\":%s,\"inputs\":{\"value\":{\"kind\":\"struct\","
      "\"id\":\"InactiveEitherMaybeTransientHash.BoolOrMaybeUInt8\",\"fields\":["
      "{\"name\":\"is_left\",\"value\":{\"kind\":\"bool\",\"value\":true}},"
      "{\"name\":\"left\",\"value\":{\"kind\":\"bool\",\"value\":false}},"
      "{\"name\":\"right\",\"value\":{\"kind\":\"struct\","
      "\"id\":\"InactiveEitherMaybeTransientHash.MaybeUInt8\",\"fields\":["
      "{\"name\":\"is_some\",\"value\":{\"kind\":\"bool\",\"value\":false}},"
      "{\"name\":\"value\",\"value\":{\"kind\":\"uint\",\"maximum\":\"255\","
      "\"value\":\"%s\"}}]}}]}},\"hostContext\":%s}";
  int length = snprintf(NULL, 0, format, plan, physical, HOST_CONTEXT);
  assert(length > 0);
  char *bytes = malloc((size_t)length + 1);
  assert(bytes != NULL);
  assert(snprintf(bytes, (size_t)length + 1, format, plan, physical, HOST_CONTEXT) == length);
  return bytes;
}

static void accepted(const char *plan, const char *physical, const char *digest) {
  char *begin = begin_json(plan, physical);
  uint64_t session = 0, token = 0;
  assert(noctium_control_begin((const uint8_t *)begin, strlen(begin), &session) == NOCTIUM_CONTROL_OK);
  assert(session != 0);
  free(begin);
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  assert(token != 0);
  char *status = take(token);
  const char *format =
      "{\"abiVersion\":1,\"result\":\"%s\",\"status\":\"completed\"}";
  int length = snprintf(NULL, 0, format, digest);
  assert(length > 0);
  char *expected = malloc((size_t)length + 1);
  assert(expected != NULL);
  assert(snprintf(expected, (size_t)length + 1, format, digest) == length);
  assert(strcmp(status, expected) == 0);
  assert(strstr(status, "\"request\"") == NULL);
  assert(strstr(status, "\"debug\"") == NULL);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
  free(status);
  free(expected);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char *plan = read_file(argv[1]);
  const char *physical[] = {"0", "17", "255"};
  const char *digests[] = {
      "19584868895050131298296772012854336096394368780182814542264274115202489259739",
      "31340569602648673116460048105597893991040094570635035070439033090037165333142",
      "43144654258392424463911494820057113209035019984891679995849406473162262758164",
  };
  for (size_t i = 0; i < sizeof(physical) / sizeof(physical[0]); ++i) {
    accepted(plan, physical[i], digests[i]);
  }
  char *invalid = begin_json(plan, "256");
  uint64_t session = 99;
  assert(noctium_control_begin((const uint8_t *)invalid, strlen(invalid), &session)
         == NOCTIUM_CONTROL_INVALID_ARGUMENT);
  assert(session == 0);
  free(invalid);
  free(plan);
  puts("{\"adapter\":\"C control ABI\",\"physicalInner\":[0,17,255],"
       "\"digests\":[\"19584868895050131298296772012854336096394368780182814542264274115202489259739\","
       "\"31340569602648673116460048105597893991040094570635035070439033090037165333142\","
       "\"43144654258392424463911494820057113209035019984891679995849406473162262758164\"],"
       "\"invalid256RejectedAt\":\"begin\",\"invalidSessionToken\":0,"
       "\"providerRequest\":false,\"debugTranscript\":false}");
  return 0;
}
