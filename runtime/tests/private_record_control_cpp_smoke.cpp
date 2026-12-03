#include "noctium_control.h"
#include "noctium_native.h"

#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>

#ifdef NDEBUG
#error This smoke requires enabled assertions.
#endif

static const uint8_t *bytes(const std::string &value) {
  return reinterpret_cast<const uint8_t *>(value.data());
}

static std::string read(const char *path) {
  std::ifstream file(path, std::ios::binary);
  assert(file.good());
  return {std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()};
}

static std::string take(uint64_t token, bool private_result = false) {
  size_t length = 0, written = 99;
  assert((private_result ? noctium_control_private_length(token, &length)
                         : noctium_control_result_length(token, &length)) == NOCTIUM_CONTROL_OK);
  std::string result(length, '\0');
  assert((private_result ? noctium_control_private_copy(token, reinterpret_cast<uint8_t *>(result.data()), length, &written)
                         : noctium_control_result_copy(token, reinterpret_cast<uint8_t *>(result.data()), length, &written)) == NOCTIUM_CONTROL_OK);
  assert(written == length);
  assert((private_result ? noctium_control_private_free(token)
                         : noctium_control_result_free(token)) == NOCTIUM_CONTROL_OK);
  return result;
}

static std::string copy_private(uint64_t token) {
  size_t length = 0, written = 99;
  assert(noctium_control_private_length(token, &length) == NOCTIUM_CONTROL_OK);
  std::string result(length, '\0');
  assert(noctium_control_private_copy(token, reinterpret_cast<uint8_t *>(result.data()), length, &written) == NOCTIUM_CONTROL_OK);
  assert(written == length);
  return result;
}

static std::string take_native(uint64_t token) {
  size_t length = 0, written = 99;
  assert(noctium_native_result_length(token, &length) == NOCTIUM_NATIVE_OK);
  std::string result(length, '\0');
  assert(noctium_native_result_copy(token, reinterpret_cast<uint8_t *>(result.data()), length, &written) == NOCTIUM_NATIVE_OK);
  assert(written == length);
  assert(noctium_native_result_free(token) == NOCTIUM_NATIVE_OK);
  return result;
}

static std::string string_field(const std::string &json, const std::string &name) {
  const auto key = "\"" + name + "\":\"";
  const auto start = json.find(key);
  assert(start != std::string::npos);
  const auto value = start + key.size();
  const auto end = json.find('"', value);
  assert(end != std::string::npos);
  return json.substr(value, end - value);
}

static std::string object_at(const std::string &json, size_t start) {
  assert(start < json.size() && json[start] == '{');
  unsigned depth = 0;
  bool quoted = false, escaped = false;
  for (size_t end = start; end < json.size(); ++end) {
    const char c = json[end];
    if (quoted) {
      if (escaped) escaped = false;
      else if (c == '\\') escaped = true;
      else if (c == '"') quoted = false;
    } else if (c == '"') quoted = true;
    else if (c == '{') ++depth;
    else if (c == '}' && --depth == 0) return json.substr(start, end - start + 1);
  }
  assert(false && "unterminated JSON object");
  return {};
}

static std::string receipt(unsigned amount, bool okay) {
  return "{\"fields\":[{\"name\":\"amount\",\"value\":{\"kind\":\"uint\",\"maximum\":\"255\",\"value\":\"" +
         std::to_string(amount) + "\"}},{\"name\":\"okay\",\"value\":{\"kind\":\"bool\",\"value\":" +
         (okay ? "true" : "false") + "}}],\"id\":\"MeterReceipt\",\"kind\":\"struct\"}";
}

static std::string staged_value(const std::string &private_request) {
  const auto writes = private_request.find("\"invocationWrites\":{");
  assert(writes != std::string::npos);
  const auto key = private_request.find("\"noctium/PrivateStateMixed.Wallet/receipt\":{", writes);
  assert(key != std::string::npos);
  const auto value = private_request.find("\"value\":{", key);
  assert(value != std::string::npos);
  return object_at(private_request, value + sizeof("\"value\":") - 1);
}

static std::string host_context(const std::string &attempt) {
  return "{\"protocolVersion\":1,\"namespace\":\"noctium\",\"baseRevision\":\"preview-r0\",\"attemptId\":\"" + attempt +
         "\",\"capabilities\":[{\"id\":\"private_state:PrivateStateMixed.Wallet\",\"namespace\":\"noctium\","
         "\"keyPrefix\":\"noctium/PrivateStateMixed.Wallet/\",\"operations\":[\"private_state.read.v1\",\"private_state.stage.v1\"]},"
         "{\"id\":\"private\",\"namespace\":\"noctium\",\"keyPrefix\":\"cache/\",\"operations\":[\"private_state.stage.v1\"]},"
         "{\"id\":\"commit\",\"namespace\":\"noctium\",\"keyPrefix\":\"noctium/PrivateStateMixed.Wallet/\","
         "\"operations\":[\"private_state.compare_exchange.v1\"]}],"
         "\"operations\":[{\"operation\":\"private_state.read.v1\",\"argumentSchema\":{\"key\":\"Key\"},\"resultSchema\":\"Aggregate:t0\"}],"
         "\"providers\":[{\"input\":\"private_state.read.PrivateStateMixed.Wallet.receipt.v1\",\"operation\":\"private_state.read.v1\","
         "\"capability\":\"private_state:PrivateStateMixed.Wallet\",\"arguments\":{\"key\":\"noctium/PrivateStateMixed.Wallet/receipt\"}}],"
         "\"commitCapability\":\"commit\",\"limits\":{\"requests\":64,\"writes\":64,\"privateBytes\":65536}}";
}

static uint64_t begin(uint64_t target, const std::string &plan, bool stage_again, const std::string &attempt) {
  const auto input = "{\"abiVersion\":1,\"inputs\":{\"expected\":\"2\",\"stageAgain\":" +
                     std::string(stage_again ? "true" : "false") + "},\"hostContext\":" + host_context(attempt) + "}";
  uint64_t session = 0;
  assert(noctium_control_begin_from_native_target(target, bytes(plan), plan.size(), bytes(input), input.size(), &session) == NOCTIUM_CONTROL_OK);
  assert(session != 0);
  return session;
}

static std::string reply(const std::string &pending, const std::string &attempt, const std::string &value) {
  return "{\"protocolVersion\":2,\"requestId\":\"" + string_field(pending, "requestId") +
         "\",\"attemptId\":\"" + attempt + "\",\"outcome\":\"value\",\"operation\":\"" +
         string_field(pending, "operation") + "\",\"capability\":\"" + string_field(pending, "capability") +
         "\",\"schema\":\"" + string_field(pending, "schema") + "\",\"value\":" + value + "}";
}

static std::string pending(uint64_t session) {
  uint64_t token = 0;
  assert(noctium_control_advance(session, &token) == NOCTIUM_CONTROL_OK);
  const auto status = take(token);
  assert(string_field(status, "status") == "need_host");
  assert(status.find("invocationWrites") == std::string::npos);
  assert(status.find("MeterReceipt") == std::string::npos);
  assert(status.find("\"amount\"") == std::string::npos);
  assert(status.find("\"okay\"") == std::string::npos);
  return status;
}

static void resume(uint64_t session, const std::string &pending_status,
                   const std::string &attempt, const std::string &value) {
  const auto response = reply(pending_status, attempt, value);
  uint64_t token = 0;
  assert(noctium_control_resume_typed(session, bytes(response), response.size(), &token) == NOCTIUM_CONTROL_OK);
  const auto status = take(token);
  assert(status.find("invocationWrites") == std::string::npos);
  assert(status.find("MeterReceipt") == std::string::npos);
}

int main(int argc, char **argv) {
  assert(argc == 5);
  const auto descriptor = read(argv[1]);
  const auto state = read(argv[2]);
  const auto parameters = read(argv[3]);
  const auto plan = read(argv[4]);
  std::array<uint8_t, 32> entropy{};
  entropy.back() = 1;
  uint64_t target = 0, native_result = 0;
  assert(noctium_native_witness_target_begin(bytes(descriptor), descriptor.size(), bytes(state), state.size(),
                                             bytes(parameters), parameters.size(), entropy.data(), entropy.size(),
                                             &target, &native_result) == NOCTIUM_NATIVE_OK);
  assert(string_field(take_native(native_result), "status") == "target_ready");

  const std::string host_store = receipt(2, true);
  const std::string first = receipt(3, false), final = receipt(7, true);
  const std::string attempt(64, 'c');
  const uint64_t session = begin(target, plan, true, attempt);
  for (const auto &value : {host_store, first}) {
    const auto status = pending(session);
    uint64_t private_token = 0;
    assert(noctium_control_private_request(session, &private_token) == NOCTIUM_CONTROL_OK);
    const auto private_status = take(private_token, true);
    assert(private_status.find("\"key\":\"noctium/PrivateStateMixed.Wallet/receipt\"") != std::string::npos);
    if (value == first) assert(staged_value(private_status) == first);
    resume(session, status, attempt, value);
  }
  const auto status = pending(session);
  uint64_t private_token = 0;
  assert(noctium_control_private_request(session, &private_token) == NOCTIUM_CONTROL_OK);
  std::array<uint8_t, 32> sentinel;
  sentinel.fill(0xa5);
  size_t written = 99;
  assert(noctium_control_result_copy(private_token, sentinel.data(), sentinel.size(), &written) == NOCTIUM_CONTROL_INVALID_HANDLE);
  assert(written == 0);
  for (const auto byte : sentinel) assert(byte == 0xa5);
  const auto private_status = copy_private(private_token);
  assert(staged_value(private_status) == final);
  assert(private_status.find("\"key\":\"noctium/PrivateStateMixed.Wallet/receipt\"") != std::string::npos);
  const auto retained_token = private_token;

  uint64_t cancel_token = 0;
  assert(noctium_control_cancel(session, &cancel_token) == NOCTIUM_CONTROL_OK);
  const auto cancelled = take(cancel_token);
  assert(string_field(cancelled, "status") == "cancelled");
  assert(cancelled.find("MeterReceipt") == std::string::npos);
  private_token = 99;
  assert(noctium_control_private_request(session, &private_token) == NOCTIUM_CONTROL_INVALID_STATE);
  assert(private_token == 0);
  const auto late = reply(status, attempt, final);
  uint64_t late_token = 99;
  assert(noctium_control_resume_typed(session, bytes(late), late.size(), &late_token) == NOCTIUM_CONTROL_INVALID_RESPONSE);
  assert(late_token == 0);
  assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
  assert(copy_private(retained_token) == private_status);
  assert(noctium_control_private_free(retained_token) == NOCTIUM_CONTROL_OK);

  const uint64_t fresh = begin(target, plan, false, std::string(64, 'd'));
  const auto fresh_status = pending(fresh);
  assert(fresh_status.find("invocationWrites") == std::string::npos);
  private_token = 0;
  assert(noctium_control_private_request(fresh, &private_token) == NOCTIUM_CONTROL_OK);
  const auto fresh_private = take(private_token, true);
  assert(fresh_private.find("\"invocationWrites\":{}") != std::string::npos);
  resume(fresh, fresh_status, std::string(64, 'd'), host_store);
  const auto fresh_after_seed = pending(fresh);
  private_token = 0;
  assert(noctium_control_private_request(fresh, &private_token) == NOCTIUM_CONTROL_OK);
  assert(staged_value(take(private_token, true)) == first);
  assert(string_field(fresh_after_seed, "schema") == "Aggregate:t0");
  assert(noctium_control_free(fresh) == NOCTIUM_CONTROL_OK);
  assert(noctium_native_target_context_free(target) == NOCTIUM_NATIVE_OK);
  std::cout << "C++ private record control: two stages, private token isolation, cancellation, fresh seed\n";
}
