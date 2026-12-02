#include "../include/noctium_control.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char HOST_CONTEXT[] =
    "{\"protocolVersion\":1,\"namespace\":\"noctium\",\"baseRevision\":\"0\","
    "\"attemptId\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\","
    "\"capabilities\":[{\"id\":\"commit\",\"namespace\":\"noctium\",\"keyPrefix\":\"lookup/\","
    "\"operations\":[\"private_state.compare_exchange.v1\"]},{\"id\":\"PublicAddressProvider.loadAddress\","
    "\"namespace\":\"noctium\",\"keyPrefix\":\"lookup/\","
    "\"operations\":[\"noctium.witness.PublicAddressProvider.loadAddress.v1\"]}],"
    "\"operations\":[{\"operation\":\"noctium.witness.PublicAddressProvider.loadAddress.v1\","
    "\"argumentSchema\":{},\"resultSchema\":\"Aggregate:t0\"}],"
    "\"providers\":[{\"input\":\"PublicAddressProvider.loadAddress\","
    "\"operation\":\"noctium.witness.PublicAddressProvider.loadAddress.v1\","
    "\"capability\":\"PublicAddressProvider.loadAddress\",\"arguments\":{}}],"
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
  assert(noctium_control_result_length(token, &length) == NOCTIUM_CONTROL_OK);
  char *bytes = malloc(length + 1);
  assert(bytes != NULL);
  assert(noctium_control_result_copy(token, (uint8_t *)bytes, length, &written) == NOCTIUM_CONTROL_OK);
  assert(written == length);
  bytes[length] = '\0';
  assert(noctium_control_result_free(token) == NOCTIUM_CONTROL_OK);
  return bytes;
}

static char *formatted(const char *format, const char *a, const char *b, const char *c) {
  int length = snprintf(NULL, 0, format, a, b, c);
  assert(length > 0);
  char *bytes = malloc((size_t)length + 1);
  assert(bytes != NULL);
  assert(snprintf(bytes, (size_t)length + 1, format, a, b, c) == length);
  return bytes;
}

static char *json_string(const char *json, const char *key) {
  char pattern[80];
  assert(snprintf(pattern, sizeof(pattern), "\"%s\":\"", key) > 0);
  const char *start = strstr(json, pattern);
  assert(start != NULL);
  start += strlen(pattern);
  const char *end = strchr(start, '"');
  assert(end != NULL);
  size_t length = (size_t)(end - start);
  char *value = malloc(length + 1);
  assert(value != NULL);
  memcpy(value, start, length);
  value[length] = '\0';
  return value;
}

static void byte_array(char *out, size_t capacity, int count, int value) {
  size_t used = 0;
  out[used++] = '[';
  for (int i = 0; i < count; ++i) {
    int written = snprintf(out + used, capacity - used, "%s%d", i ? "," : "", value);
    assert(written > 0 && (size_t)written < capacity - used);
    used += (size_t)written;
  }
  assert(used + 2 <= capacity);
  out[used++] = ']';
  out[used] = '\0';
}

static char *address_value(int is_left, const char *left_id, const char *left_bytes,
                           const char *right_bytes) {
  const char *format =
      "{\"kind\":\"struct\",\"id\":\"Noctium.Midnight.PublicAddress\",\"fields\":["
      "{\"name\":\"is_left\",\"value\":{\"kind\":\"bool\",\"value\":%s}},"
      "{\"name\":\"left\",\"value\":{\"kind\":\"struct\",\"id\":\"%s\",\"fields\":["
      "{\"name\":\"bytes\",\"value\":{\"kind\":\"bytes\",\"values\":%s}}]}},"
      "{\"name\":\"right\",\"value\":{\"kind\":\"struct\","
      "\"id\":\"Noctium.Midnight.UserAddress\",\"fields\":["
      "{\"name\":\"bytes\",\"value\":{\"kind\":\"bytes\",\"values\":%s}}]}}]}";
  int length = snprintf(NULL, 0, format, is_left ? "true" : "false", left_id,
                        left_bytes, right_bytes);
  assert(length > 0);
  char *value = malloc((size_t)length + 1);
  assert(value != NULL);
  assert(snprintf(value, (size_t)length + 1, format, is_left ? "true" : "false",
                  left_id, left_bytes, right_bytes) == length);
  return value;
}

static char *reply(const char *request_id, const char *value) {
  const char *format =
      "{\"protocolVersion\":2,\"requestId\":\"%s\","
      "\"attemptId\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\","
      "\"outcome\":\"value\",\"operation\":\"noctium.witness.PublicAddressProvider.loadAddress.v1\","
      "\"capability\":\"PublicAddressProvider.loadAddress\",\"schema\":\"Aggregate:t0\",\"value\":%s}";
  return formatted(format, request_id, value, "");
}

static void run(const char *plan, int is_left) {
  const char *format = "{\"abiVersion\":1,\"plan\":%s,\"inputs\":{},\"hostContext\":%s}";
  char *begin = formatted(format, plan, HOST_CONTEXT, "");
  uint64_t session = 0, token = 0;
  assert(noctium_control_begin((const uint8_t *)begin, strlen(begin), &session) == NOCTIUM_CONTROL_OK);
  free(begin);
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  char *pending = take(token);
  assert(strstr(pending, "\"status\":\"need_host\"") != NULL);
  assert(strstr(pending, "\"name\":\"PublicAddressProvider.loadAddress\"") != NULL);
  assert(strstr(pending, "\"schema\":\"Aggregate:t0\"") != NULL);
  char *request_id = json_string(pending, "requestId");
  char left[100], short_left[100], right[100];
  byte_array(left, sizeof(left), 32, 1);
  byte_array(short_left, sizeof(short_left), 31, 1);
  byte_array(right, sizeof(right), 32, 2);
  char *wrong_value = address_value(is_left, "Noctium.Midnight.UserAddress", left, right);
  char *short_value = address_value(is_left, "Noctium.Midnight.ContractAddress", short_left, right);
  char *correct_value = address_value(is_left, "Noctium.Midnight.ContractAddress", left, right);
  const char *invalid[] = {wrong_value, short_value};
  for (size_t i = 0; i < 2; ++i) {
    char *response = reply(request_id, invalid[i]);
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
  char *response = reply(request_id, correct_value);
  assert(noctium_control_resume_typed(session, (const uint8_t *)response, strlen(response), &token)
         == NOCTIUM_CONTROL_OK);
  free(take(token));
  free(response);
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  char *completed = take(token);
  assert(strstr(completed, "\"status\":\"completed\"") != NULL);
  assert(strstr(completed, "\"id\":\"Noctium.Midnight.PublicAddress\"") != NULL);
  assert(strstr(completed, "\"id\":\"Noctium.Midnight.ContractAddress\"") != NULL);
  assert(strstr(completed, "\"id\":\"Noctium.Midnight.UserAddress\"") != NULL);
  const char *tag = is_left
      ? "\"name\":\"is_left\",\"value\":{\"kind\":\"bool\",\"value\":true}"
      : "\"name\":\"is_left\",\"value\":{\"kind\":\"bool\",\"value\":false}";
  const char *tag_field = strstr(completed, tag);
  const char *left_field = strstr(completed, "\"name\":\"left\"");
  const char *right_field = strstr(completed, "\"name\":\"right\"");
  assert(tag_field != NULL && left_field != NULL && right_field != NULL);
  assert(tag_field < left_field && left_field < right_field);
  const char *left_id = strstr(left_field, "\"id\":\"Noctium.Midnight.ContractAddress\"");
  const char *right_id = strstr(right_field, "\"id\":\"Noctium.Midnight.UserAddress\"");
  const char *left_payload = strstr(left_field, left);
  const char *right_payload = strstr(right_field, right);
  assert(left_id != NULL && left_id < right_field);
  assert(right_id != NULL && right_payload != NULL && right_payload < right_id);
  assert(left_payload != NULL && left_payload < right_field);
  assert(right_payload != NULL);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
  free(completed);
  free(pending);
  free(request_id);
  free(wrong_value);
  free(short_value);
  free(correct_value);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  char *plan = read_file(argv[1]);
  run(plan, 1);
  run(plan, 0);
  free(plan);
  puts("{\"adapter\":\"C control ABI\",\"leftTag\":true,\"rightTag\":false,"
       "\"bothArmsPreserved\":true,\"wrongNominalRejected\":true,"
       "\"shortLeftRejected\":true,\"pendingRetained\":true,\"invalidResultToken\":false}");
  return 0;
}
