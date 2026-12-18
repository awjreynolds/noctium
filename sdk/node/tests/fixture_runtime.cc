#include "noctium_native.h"
#include <string.h>

static const char metadata[] = "{\"target\":\"ready\"}";
static const char pending[] =
    R"({"abiVersion":1,"status":"need_host","requestId":"123","operation":"approval.sign.v1",)"
    R"("capability":"dev.approval","schema":"native.sealed-transaction.v1",)"
    R"("profile":"midnight-ledger-9-zkir-3.2.1","hasPrivateArguments":true,)"
    R"("attemptId":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",)"
    R"("contractAddress":"cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc",)"
    R"("event":"Deploy"})";
static const char accepted[] = "{\"status\":\"accepted\"}";
static const char witness_pending[] = "{\"status\":\"need_host\"}";
static const char witness_done[] = "{\"status\":\"complete\"}";
static const char private_bytes[] = "private-test";
static int detach_attempts = 0;
static int request_live = 0;
static int reply_live = 0;
static int reply_reject = 0;
static int contains(const uint8_t *haystack, size_t length, const char *needle) {
  size_t needed = strlen(needle);
  if (length < needed) return 0;
  for (size_t i = 0; i <= length - needed; ++i)
    if (memcmp(haystack + i, needle, needed) == 0) return 1;
  return 0;
}

static const char *ordinary(uint64_t token) {
  switch (token) {
    case 42: return metadata;
    case 43: return pending;
    case 44: return accepted;
    case 45: return witness_pending;
    case 46: return witness_done;
    case 51: return "final-state";
    default: return 0;
  }
}
int32_t noctium_native_result_length(uint64_t token, size_t *length) {
  const char *value = ordinary(token);
  if (!value || !length) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *length = strlen(value);
  return 0;
}
int32_t noctium_native_result_copy(uint64_t token, uint8_t *target, size_t capacity, size_t *written) {
  const char *value = ordinary(token);
  if (!value || !target || !written || capacity < strlen(value)) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *written = strlen(value);
  memcpy(target, value, *written);
  return 0;
}
int32_t noctium_native_result_free(uint64_t token) { return ordinary(token) ? 0 : NOCTIUM_NATIVE_INVALID_HANDLE; }
int32_t noctium_native_private_length(uint64_t token, size_t *length) {
  if (token != 50 && token != 52) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *length = strlen(private_bytes);
  return 0;
}
int32_t noctium_native_private_copy(uint64_t token, uint8_t *target, size_t capacity, size_t *written) {
  if ((token != 50 && token != 52) || capacity < strlen(private_bytes)) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *written = strlen(private_bytes);
  memcpy(target, private_bytes, *written);
  return 0;
}
int32_t noctium_native_private_free(uint64_t token) {
  return token == 50 || token == 52 ? 0 : NOCTIUM_NATIVE_INVALID_HANDLE;
}
int32_t noctium_native_contract_target_begin(const uint8_t *d, size_t dl, const uint8_t *s,
  size_t sl, const uint8_t *c, size_t cl, uint64_t *target, uint64_t *result) {
  (void)d; (void)s; (void)c;
  if (!dl || !sl || cl != 32) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *target = 11; *result = 42; return 0;
}
int32_t noctium_native_contract_target_free(uint64_t target) {
  return target == 11 ? 0 : NOCTIUM_NATIVE_INVALID_HANDLE;
}
int32_t noctium_client_contract_deployment_start(uint64_t target, const uint8_t *op, size_t ol,
  const uint8_t *d, size_t dl, const uint8_t *s, size_t sl, uint64_t *client) {
  (void)op; (void)d; (void)s;
  if (target != 11 || !ol || !dl || !sl) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *client = 99; return 0;
}
int32_t noctium_client_detach(uint64_t client) {
  if (client != 99) return NOCTIUM_NATIVE_INVALID_HANDLE;
  return ++detach_attempts == 1 ? NOCTIUM_NATIVE_INVALID_STATE : 0;
}
int32_t noctium_client_advance(uint64_t client, uint64_t *result) {
  if (client != 99) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *result = 43; return 0;
}
int32_t noctium_client_request(uint64_t client, uint64_t *request) {
  if (client != 99) return NOCTIUM_NATIVE_INVALID_HANDLE;
  request_live = 1;
  *request = 77; return 0;
}
int32_t noctium_client_resume(uint64_t client, const uint8_t *meta, size_t length,
  uint64_t reply, uint64_t *result) {
  if (client != 99 || !request_live || !reply_live || reply_reject ||
      (reply != 88 && reply != 89) ||
      !contains(meta, length, "\"requestId\":\"123\"")) return NOCTIUM_NATIVE_INVALID_RESPONSE;
  request_live = 0;
  reply_live = 0;
  reply_reject = 0;
  *result = 44; return 0;
}
int32_t noctium_client_service_free(uint64_t token) {
  if (token == 77 && request_live) { request_live = 0; return 0; }
  if ((token == 88 || token == 89) && reply_live) {
    reply_live = 0; reply_reject = 0; return 0;
  }
  return NOCTIUM_NATIVE_INVALID_HANDLE;
}
int32_t noctium_client_service_failure(uint64_t request, uint64_t *reply) {
  if (request != 77 || !request_live) return NOCTIUM_NATIVE_INVALID_HANDLE;
  reply_live = 1;
  reply_reject = 0;
  *reply = 89; return 0;
}
int32_t noctium_client_recovery_context(uint64_t client, uint64_t *result) {
  if (client != 99) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *result = 50; return 0;
}
int32_t noctium_client_receipt_state(uint64_t client, uint64_t *result) {
  if (client != 99) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *result = 51; return 0;
}
int32_t noctium_native_contract_state_take(uint64_t client, uint64_t *state) {
  if (client != 99) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *state = 66; return 0;
}
int32_t noctium_native_contract_state_free(uint64_t state) {
  return state == 66 || state == 67 ? 0 : NOCTIUM_NATIVE_INVALID_HANDLE;
}
int32_t noctium_native_contract_witness_begin(uint64_t target, uint64_t state,
  const uint8_t *d, size_t dl, const uint8_t *i, size_t il,
  const uint8_t *h, size_t hl, const uint8_t *s, size_t sl,
  const uint8_t *c, size_t cl, uint64_t *witness) {
  (void)d; (void)i; (void)h; (void)s; (void)c;
  if (target != 11 || state != 66 || !dl || !il || !hl || !sl || cl != 32)
    return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *witness = 12; return 0;
}
int32_t noctium_native_contract_witness_advance(uint64_t witness, uint64_t *result) {
  if (witness != 12) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *result = 45; return 0;
}
int32_t noctium_native_contract_witness_private_request(uint64_t witness, uint64_t *result) {
  if (witness != 12) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *result = 52; return 0;
}
int32_t noctium_native_contract_witness_resume(uint64_t witness, const uint8_t *response,
  size_t length, uint64_t *result) {
  (void)response;
  if (witness != 12 || !length) return NOCTIUM_NATIVE_INVALID_RESPONSE;
  *result = 46; return 0;
}
int32_t noctium_native_contract_witness_cancel(uint64_t witness, uint64_t *state) {
  if (witness != 12) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *state = 67; return 0;
}
int32_t noctium_native_contract_witness_free(uint64_t witness) {
  return witness == 12 ? 0 : NOCTIUM_NATIVE_INVALID_HANDLE;
}
int32_t noctium_localnet_open(const uint8_t *config, size_t length, const uint8_t *seed,
  size_t seed_length, uint64_t *adapter) {
  (void)config; (void)seed; (void)seed_length;
  if (!length) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *adapter = 55; return 0;
}
int32_t noctium_localnet_free(uint64_t adapter) {
  return adapter == 55 ? 0 : NOCTIUM_NATIVE_INVALID_HANDLE;
}
int32_t noctium_localnet_resolve(uint64_t adapter, uint64_t request, uint32_t approve,
  const uint8_t *coins, size_t length, uint64_t *reply) {
  if (adapter != 55 || request != 77 || !request_live || (approve && length != 32))
    return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  reply_live = 1;
  reply_reject = length == 32 && coins[0] == 8;
  *reply = 88; return 0;
}
