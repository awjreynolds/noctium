#include "noctium_native.h"
#include <string.h>

static const char metadata[] = "{\"target\":\"ready\"}";
static const char pending[] =
    R"({"abiVersion":1,"status":"need_host","requestId":"123","operation":"approval.sign.v1",)"
    R"("capability":"dev.approval","schema":"native.sealed-transaction.v1",)"
    R"("profile":"midnight-ledger-10-zkir-4.0.0-rc.2","hasPrivateArguments":true,)"
    R"("attemptId":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",)"
    R"("contractAddress":"cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc",)"
    R"("intentSha256":"9999999999999999999999999999999999999999999999999999999999999999",)"
    R"("event":"Deploy"})";
static const char accepted[] = "{\"status\":\"accepted\"}";
static const char maintenance_accepted[] = R"({"status":"accepted","event":"Maintain"})";
static const char maintenance_reload[] =
    R"({"status":"need_host","event":"Maintain","operation":"journal.load.v1"})";
static const char maintenance_proposal[] =
    R"({"abiVersion":1,"profile":"midnight-ledger-10-zkir-4.0.0-rc.2",)"
    R"("contractAddress":"cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc",)"
    R"("counter":3,"ttl":"1800","authorityKeyHex":"0a0b",)"
    R"("currentStateSha256":"3333333333333333333333333333333333333333333333333333333333333333",)"
    R"("expectedStateSha256":"4444444444444444444444444444444444444444444444444444444444444444",)"
    R"("verifierChanges":[],"locksContract":true,"signingBytesHex":"00ff10",)"
    R"("signingBytesSha256":"5555555555555555555555555555555555555555555555555555555555555555"})";
static const char witness_pending[] = "{\"status\":\"need_host\"}";
static const char witness_done[] = "{\"status\":\"complete\"}";
static const char private_bytes[] = "private-test";
static const char proved_bytes[] = "{\"amount\":\"14\"}";
enum class WitnessPhase { Pending, Complete, Proved };
static WitnessPhase witness_phase = WitnessPhase::Pending;
static bool proved_live = false;
static int detach_attempts = 0;
static int request_live = 0;
static int reply_live = 0;
static int reply_reject = 0;
static bool receipt_ready = false;
static uint64_t map_result = 0;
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
    case 47: return maintenance_accepted;
    case 48: return maintenance_reload;
    case 51: return "final-state";
    case 57: return R"({"abiVersion":1,"height":7,"block":"b","calls":1})";
    case 55: return maintenance_proposal;
    case 53: return map_result == token ?
      R"({"abiVersion":1,"kind":"mapLookup","found":true,"value":"9"})" : nullptr;
    case 54: return map_result == token ?
      R"({"abiVersion":1,"kind":"mapLookup","found":false,"value":null})" : nullptr;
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
int32_t noctium_native_result_free(uint64_t token) {
  if (!ordinary(token)) return NOCTIUM_NATIVE_INVALID_HANDLE;
  if (token == map_result) map_result = 0;
  return 0;
}
int32_t noctium_native_private_length(uint64_t token, size_t *length) {
  if (token == 56 && proved_live) { *length = strlen(proved_bytes); return 0; }
  if (token != 50 && token != 52) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *length = strlen(private_bytes);
  return 0;
}
int32_t noctium_native_private_copy(uint64_t token, uint8_t *target, size_t capacity, size_t *written) {
  if (token == 56 && proved_live) {
    if (!target || !written || capacity < strlen(proved_bytes)) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
    *written = strlen(proved_bytes);
    memcpy(target, proved_bytes, *written);
    return 0;
  }
  if ((token != 50 && token != 52) || capacity < strlen(private_bytes)) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *written = strlen(private_bytes);
  memcpy(target, private_bytes, *written);
  return 0;
}
int32_t noctium_native_private_free(uint64_t token) {
  if (token == 56 && proved_live) { proved_live = false; return 0; }
  return token == 50 || token == 52 ? 0 : NOCTIUM_NATIVE_INVALID_HANDLE;
}
int32_t noctium_native_prepare_call(const uint8_t *, size_t descriptor, const uint8_t *, size_t inputs,
  const uint8_t *, size_t caller, const uint8_t *, size_t, uint64_t *session) {
  if (!descriptor || !inputs || !caller) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *session = 58;
  return 0;
}
int32_t noctium_native_advance(uint64_t session, uint64_t *result) {
  if (session != 58) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *result = 57;
  return 0;
}
int32_t noctium_native_private_request(uint64_t session, uint64_t *result) {
  if (session != 58) return NOCTIUM_NATIVE_INVALID_HANDLE;
  proved_live = true;
  *result = 56;
  return 0;
}
int32_t noctium_native_free(uint64_t session) {
  return session == 58 ? 0 : NOCTIUM_NATIVE_INVALID_HANDLE;
}
int32_t noctium_native_contract_target_begin(const uint8_t *d, size_t dl, const uint8_t *s,
  size_t sl, const uint8_t *c, size_t cl, uint64_t *target, uint64_t *result) {
  (void)d; (void)s; (void)c;
  if (!dl || !sl || cl != 32) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *target = 11; *result = 42; return 0;
}
int32_t noctium_native_contract_target_restore(const uint8_t *d, size_t dl, const uint8_t *s,
  size_t sl, const uint8_t *c, size_t cl, const uint8_t *attempt, size_t al,
  uint64_t *target, uint64_t *result) {
  (void)d; (void)s; (void)c;
  if (!dl || !sl || cl != 32 || al != 6 || memcmp(attempt, "deploy", 6) != 0)
    return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *target = 21; *result = 42; return 0;
}
int32_t noctium_native_contract_target_free(uint64_t target) {
  return target == 11 || target == 21 ? 0 : NOCTIUM_NATIVE_INVALID_HANDLE;
}
static bool keys_checked = false;
int32_t noctium_native_contract_target_check_keys(uint64_t target, const uint8_t *d, size_t dl,
  const uint8_t *p, size_t pl) {
  (void)d; (void)p;
  if (target != 11 || !dl || !pl) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  keys_checked = true; return 0;
}
int32_t noctium_client_contract_deployment_start(uint64_t target, const uint8_t *op, size_t ol,
  const uint8_t *d, size_t dl, const uint8_t *s, size_t sl, uint64_t *client) {
  (void)op; (void)d; (void)s;
  if (target == 11 && !keys_checked) return NOCTIUM_NATIVE_INVALID_STATE;
  if (target != 11 || !ol || !dl || !sl) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *client = 99; return 0;
}
static bool recovered_client_live = false;
static bool recovered_observed = false;
static bool recovered_state_issued = false;
static uint64_t maintenance_client = 0;
static const char call_transaction[] =
  "1111111111111111111111111111111111111111111111111111111111111111";
static const char deploy_transaction[] =
  "2222222222222222222222222222222222222222222222222222222222222222";
static const char deploy_context[] = "private-deploy-test";
static const char maintenance_transaction[] =
  "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
static const char maintenance_context[] = "private-maintenance-test";
int32_t noctium_native_contract_call_recover_checked(uint64_t target,
  const uint8_t *attempt, size_t al, const uint8_t *transaction, size_t tl,
  const uint8_t *d, size_t dl, const uint8_t *ctx, size_t cl, uint64_t *client) {
  if (target != 21 || recovered_client_live) return NOCTIUM_NATIVE_INVALID_STATE;
  if (tl != sizeof(call_transaction) - 1) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  const bool matching_call = al == 4 && memcmp(attempt, "call", 4) == 0 &&
    memcmp(transaction, call_transaction, tl) == 0 &&
    cl == sizeof(private_bytes) - 1 && memcmp(ctx, private_bytes, cl) == 0;
  const bool matching_deploy = al == 6 && memcmp(attempt, "deploy", 6) == 0 &&
    memcmp(transaction, deploy_transaction, tl) == 0 &&
    cl == sizeof(deploy_context) - 1 && memcmp(ctx, deploy_context, cl) == 0;
  if ((!matching_call && !matching_deploy) || dl != 2 || memcmp(d, "{}", 2) != 0)
    return NOCTIUM_NATIVE_INVALID_RESPONSE;
  if (matching_deploy) return NOCTIUM_NATIVE_INVALID_RESPONSE;
  recovered_client_live = true;
  recovered_observed = false;
  recovered_state_issued = false;
  *client = 109; return 0;
}
static int32_t open_maintenance(uint64_t target,
  const uint8_t *attempt, size_t al, const uint8_t *transaction, size_t tl,
  const uint8_t *d, size_t dl, const uint8_t *ctx, size_t cl, uint64_t handle, uint64_t *client) {
  if (target != 21 || maintenance_client) return NOCTIUM_NATIVE_INVALID_STATE;
  if (tl != sizeof(maintenance_transaction) - 1) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  if (al != 8 || memcmp(attempt, "maintain", al) != 0 ||
      memcmp(transaction, maintenance_transaction, tl) != 0 ||
      dl != 2 || memcmp(d, "{}", dl) != 0 ||
      cl != sizeof(maintenance_context) - 1 || memcmp(ctx, maintenance_context, cl) != 0)
    return NOCTIUM_NATIVE_INVALID_RESPONSE;
  maintenance_client = handle;
  *client = handle; return 0;
}
int32_t noctium_native_contract_maintenance_recover_checked(uint64_t target,
  const uint8_t *attempt, size_t al, const uint8_t *transaction, size_t tl,
  const uint8_t *d, size_t dl, const uint8_t *ctx, size_t cl, uint64_t *client) {
  return open_maintenance(target, attempt, al, transaction, tl, d, dl, ctx, cl, 111, client);
}
int32_t noctium_native_contract_maintenance_submit_prepared_checked(uint64_t target,
  const uint8_t *attempt, size_t al, const uint8_t *transaction, size_t tl,
  const uint8_t *d, size_t dl, const uint8_t *ctx, size_t cl, uint64_t *client) {
  return open_maintenance(target, attempt, al, transaction, tl, d, dl, ctx, cl, 112, client);
}
int32_t noctium_client_detach(uint64_t client) {
  if (client == 110) return 0;
  if (client == 109 && recovered_client_live) {
    recovered_client_live = false;
    return 0;
  }
  if (maintenance_client && client == maintenance_client) {
    maintenance_client = 0;
    return 0;
  }
  if (client != 99) return NOCTIUM_NATIVE_INVALID_HANDLE;
  return ++detach_attempts == 1 ? NOCTIUM_NATIVE_INVALID_STATE : 0;
}
int32_t noctium_client_advance(uint64_t client, uint64_t *result) {
  if (client == 109 && recovered_client_live) {
    recovered_observed = true;
    *result = 44; return 0;
  }
  if (maintenance_client && client == maintenance_client) {
    *result = client == 111 ? 47 : 48; return 0;
  }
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
      !contains(meta, length, "\"intentSha256\":\"9999999999999999999999999999999999999999999999999999999999999999\"") ||
      !contains(meta, length, "\"requestId\":\"123\"")) return NOCTIUM_NATIVE_INVALID_RESPONSE;
  request_live = 0;
  reply_live = 0;
  reply_reject = 0;
  receipt_ready = true;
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
  if (!receipt_ready) return NOCTIUM_NATIVE_INVALID_STATE;
  *result = 51; return 0;
}
int32_t noctium_ledger_map_lookup(
  const uint8_t *request, size_t rl, const uint8_t *plan, size_t pl,
  const uint8_t *state, size_t sl, uint64_t *result) {
  if (map_result) return NOCTIUM_NATIVE_INVALID_STATE;
  if (pl != 13 || memcmp(plan, "reviewed-plan", pl) != 0 ||
      sl != 11 || memcmp(state, "final-state", sl) != 0)
    return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  if (rl != 11) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  if (memcmp(request, "present-key", rl) == 0) map_result = 53;
  else if (memcmp(request, "missing-key", rl) == 0) map_result = 54;
  else return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *result = map_result;
  return 0;
}
int32_t noctium_native_contract_state_take(uint64_t client, uint64_t *state) {
  if (client == 109 && recovered_client_live) {
    if (!recovered_observed || recovered_state_issued) return NOCTIUM_NATIVE_INVALID_STATE;
    recovered_state_issued = true;
    *state = 68; return 0;
  }
  if (client != 99) return NOCTIUM_NATIVE_INVALID_HANDLE;
  *state = 66; return 0;
}
int32_t noctium_native_contract_state_free(uint64_t state) {
  return state == 66 || state == 67 || state == 68 ? 0 : NOCTIUM_NATIVE_INVALID_HANDLE;
}
static const char maintenance_request[] =
  R"({"abiVersion":1,"ttl":1800,"action":{"kind":"lock"}})";
static bool matches(const uint8_t *data, size_t length, const char *expected) {
  return length == strlen(expected) && memcmp(data, expected, length) == 0;
}
int32_t noctium_native_contract_maintenance_propose(uint64_t target, uint64_t state,
  const uint8_t *request, size_t rl, uint64_t *result) {
  if (target != 21 || state != 68) return NOCTIUM_NATIVE_INVALID_HANDLE;
  if (!matches(request, rl, maintenance_request)) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *result = 55; return 0;
}
int32_t noctium_client_contract_maintenance_start(uint64_t target, uint64_t state,
  const uint8_t *request, size_t rl, const uint8_t *signature, size_t gl,
  const uint8_t *d, size_t dl, const uint8_t *setup, size_t sl,
  const uint8_t *entropy, size_t el, uint64_t *client) {
  if (target != 21 || state != 68) return NOCTIUM_NATIVE_INVALID_HANDLE;
  if (!matches(request, rl, maintenance_request) || el != 32) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  // Unfilled entropy means the host wiped it early or never generated it.
  static const uint8_t unfilled[32] = {};
  if (memcmp(entropy, unfilled, el) == 0) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  if (!matches(signature, gl, "owner-signature") || !matches(d, dl, "{}") ||
      !matches(setup, sl, "maintenance-setup")) return NOCTIUM_NATIVE_INVALID_RESPONSE;
  if (maintenance_client) return NOCTIUM_NATIVE_INVALID_STATE;
  maintenance_client = 113;
  *client = 113; return 0;
}
int32_t noctium_native_contract_witness_begin(uint64_t target, uint64_t state,
  const uint8_t *d, size_t dl, const uint8_t *i, size_t il,
  const uint8_t *h, size_t hl, const uint8_t *p, size_t pl, const uint8_t *s, size_t sl,
  const uint8_t *c, size_t cl, uint64_t *witness) {
  (void)d; (void)i; (void)h; (void)c;
  if (!matches(p, pl, "chain-parameters")) return NOCTIUM_NATIVE_INVALID_CHAIN_PARAMETERS;
  const bool bound = (target == 11 && state == 66) || (target == 21 && state == 68);
  if (!bound || !dl || !il || !hl || !matches(s, sl, "srs") || cl != 32)
    return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  witness_phase = WitnessPhase::Pending;
  *witness = 12; return 0;
}
int32_t noctium_native_check_chain_parameters(const uint8_t *p, size_t pl) {
  return matches(p, pl, "chain-parameters") ? NOCTIUM_NATIVE_OK : NOCTIUM_NATIVE_INVALID_CHAIN_PARAMETERS;
}
int32_t noctium_native_begin_from_witness(const uint8_t *d, size_t dl,
  uint64_t target, uint64_t control, const uint8_t *p, size_t pl,
  const uint8_t *s, size_t sl, const uint8_t *c, size_t cl, uint64_t *session) {
  (void)c;
  if (!matches(p, pl, "chain-parameters")) return NOCTIUM_NATIVE_INVALID_CHAIN_PARAMETERS;
  if (!matches(d, dl, "{}") || target != 71 || control != 72 ||
      !matches(s, sl, "srs") || cl != 32) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *session = 73; return 0;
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
  witness_phase = WitnessPhase::Complete;
  *result = 46; return 0;
}
int32_t noctium_native_contract_witness_prove_result(uint64_t witness,
  const uint8_t *coins, size_t coins_len, uint64_t *out_private) {
  if (witness != 12) return NOCTIUM_NATIVE_INVALID_HANDLE;
  if (!coins || coins_len != 32 || !out_private || proved_live)
    return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  if (witness_phase == WitnessPhase::Pending) return NOCTIUM_NATIVE_INVALID_STATE;
  witness_phase = WitnessPhase::Proved;
  proved_live = true;
  *out_private = 56;
  return 0;
}
int32_t noctium_client_contract_witness_start(uint64_t witness, const uint8_t *descriptor,
  size_t descriptor_len, const uint8_t *coins, size_t coins_len, uint64_t *client) {
  if (witness != 12 || !descriptor || !descriptor_len || !coins || coins_len != 32 || !client)
    return NOCTIUM_NATIVE_INVALID_ARGUMENT;
  *client = 110;
  return 0;
}
int32_t noctium_native_contract_witness_cancel(uint64_t witness, uint64_t *state) {
  if (witness != 12) return NOCTIUM_NATIVE_INVALID_HANDLE;
  if (witness_phase == WitnessPhase::Proved) return NOCTIUM_NATIVE_INVALID_STATE;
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
