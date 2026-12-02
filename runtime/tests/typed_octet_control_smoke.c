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

static const char EXPECTED[] =
    "{\"abiVersion\":1,\"result\":{\"fields\":["
    "{\"name\":\"octets\",\"value\":{\"items\":["
    "{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"0\"},"
    "{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"128\"},"
    "{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"255\"}],\"kind\":\"vector\"}},"
    "{\"name\":\"numeric\",\"value\":{\"items\":["
    "{\"kind\":\"native\",\"value\":\"0\"},"
    "{\"kind\":\"uint\",\"maximum\":\"65535\",\"value\":\"128\"},"
    "{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"255\"}],\"kind\":\"tuple\"}},"
    "{\"name\":\"roundTrip\",\"value\":{\"kind\":\"bytes\",\"values\":[0,128,255]}}],"
    "\"id\":\"typedOctetCast.Output\",\"kind\":\"struct\"},\"status\":\"completed\"}";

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

static char *begin_json(const char *plan, const char *values) {
  const char *format =
      "{\"abiVersion\":1,\"plan\":%s,\"inputs\":{\"value\":{\"kind\":\"bytes\","
      "\"values\":%s}},\"hostContext\":%s}";
  int length = snprintf(NULL, 0, format, plan, values, HOST_CONTEXT);
  assert(length > 0);
  char *bytes = malloc((size_t)length + 1);
  assert(bytes != NULL);
  assert(snprintf(bytes, (size_t)length + 1, format, plan, values, HOST_CONTEXT) == length);
  return bytes;
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char *plan = read_file(argv[1]);
  char *accepted = begin_json(plan, "[0,128,255]");
  uint64_t session = 0, result_token = 0;
  assert(noctium_control_begin((const uint8_t *)accepted, strlen(accepted), &session)
         == NOCTIUM_CONTROL_OK);
  assert(session != 0);
  assert(noctium_control_advance(session, &result_token) == NOCTIUM_CONTROL_OK);
  assert(result_token != 0);
  char *status = take(result_token);
  assert(strcmp(status, EXPECTED) == 0);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
  free(status);
  free(accepted);

  char *short_input = begin_json(plan, "[0,128]");
  session = 7;
  result_token = 9;
  assert(noctium_control_begin((const uint8_t *)short_input, strlen(short_input), &session)
         == NOCTIUM_CONTROL_INVALID_ARGUMENT);
  assert(session == 0);
  assert(noctium_control_advance(session, &result_token) == NOCTIUM_CONTROL_INVALID_HANDLE);
  assert(result_token == 0);
  free(short_input);
  free(plan);
  puts("{\"adapter\":\"C control ABI\",\"vector\":[\"0\",\"128\",\"255\"],"
       "\"tuple\":[\"0\",\"128\",\"255\"],\"roundTrip\":[0,128,255],"
       "\"shortRejectedAt\":\"begin\",\"shortSessionReturned\":false,"
       "\"shortResultTokenReturned\":false}");
  return 0;
}
