#include <node_api.h>
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <limits.h>
#include <atomic>
#include <mutex>
#include <string>
#include "noctium_native.h"
#include "noctium_control.h"

// The caller selects one native library explicitly. Keep it loaded for the
// process lifetime so no Node handle outlives its function pointers.
static std::atomic<void*> runtime_library{nullptr};
static std::mutex runtime_load_mutex;
static std::string runtime_path;

static napi_value error(napi_env env, const char* message) {
  napi_throw_error(env, nullptr, message);
  return nullptr;
}
static napi_value status_error(napi_env env, int32_t code) {
  char message[64];
  snprintf(message, sizeof(message), "Noctium native status %d", code);
  napi_value text, failure, status;
  napi_create_string_utf8(env, message, NAPI_AUTO_LENGTH, &text);
  napi_create_error(env, nullptr, text, &failure);
  napi_create_int32(env, code, &status);
  napi_set_named_property(env, failure, "status", status);
  napi_throw(env, failure);
  return nullptr;
}
static bool args(napi_env env, napi_callback_info info, size_t expected,
                 napi_value* values) {
  napi_value received[9];
  size_t count = 9;
  if (napi_get_cb_info(env, info, &count, received, nullptr, nullptr) != napi_ok ||
      count != expected) {
    error(env, "Wrong number of Noctium arguments");
    return false;
  }
  memcpy(values, received, expected * sizeof(napi_value));
  return true;
}
struct Bytes { const uint8_t* data; size_t length; };
static bool bytes(napi_env env, napi_value value, Bytes* out) {
  bool is_buffer = false;
  if (napi_is_buffer(env, value, &is_buffer) != napi_ok || !is_buffer) {
    error(env, "Expected Buffer");
    return false;
  }
  napi_typedarray_type kind;
  napi_value backing;
  void* data = nullptr;
  size_t offset = 0;
  bool ordinary_arraybuffer = false;
  if (napi_get_typedarray_info(env, value, &kind, &out->length, &data,
                               &backing, &offset) != napi_ok ||
      kind != napi_uint8_array ||
      napi_is_arraybuffer(env, backing, &ordinary_arraybuffer) != napi_ok) {
    error(env, "Could not inspect intrinsic Buffer backing");
    return false;
  }
  if (!ordinary_arraybuffer) {
    error(env, "Input Buffer must have nonshared ArrayBuffer backing");
    return false;
  }
  out->data = static_cast<const uint8_t*>(data);
  return true;
}
static bool handle(napi_env env, napi_value value, uint64_t* out) {
  napi_valuetype type;
  bool lossless = false;
  if (napi_typeof(env, value, &type) != napi_ok || type != napi_bigint ||
      napi_get_value_bigint_uint64(env, value, out, &lossless) != napi_ok ||
      !lossless || *out == 0) {
    error(env, "Expected nonzero uint64 BigInt handle");
    return false;
  }
  return true;
}
static napi_value bigint(napi_env env, uint64_t value) {
  napi_value result;
  if (napi_create_bigint_uint64(env, value, &result) != napi_ok)
    return error(env, "Could not create handle");
  return result;
}
template<typename Function> static Function symbol(napi_env env, const char* name) {
  void* library = runtime_library.load(std::memory_order_acquire);
  if (!library) {
    error(env, "Load a Noctium runtime first");
    return nullptr;
  }
  void* address = dlsym(library, name);
  if (!address) {
    error(env, "Selected Noctium runtime lacks a required symbol");
    return nullptr;
  }
  return reinterpret_cast<Function>(address);
}
#define SYM(name) symbol<decltype(&name)>(env, #name)

static napi_value load_runtime(napi_env env, napi_callback_info info) {
  napi_value value;
  if (!args(env, info, 1, &value)) return nullptr;
  size_t length = 0;
  if (napi_get_value_string_utf8(env, value, nullptr, 0, &length) != napi_ok ||
      length == 0 || length >= PATH_MAX) return error(env, "Expected absolute runtime path");
  std::string path(length + 1, '\0');
  if (napi_get_value_string_utf8(env, value, path.data(), path.size(), &length) != napi_ok ||
      path[0] != '/') return error(env, "Expected absolute runtime path");
  path.resize(length);
  std::lock_guard<std::mutex> lock(runtime_load_mutex);
  if (runtime_library.load(std::memory_order_acquire)) {
    if (runtime_path != path) return error(env, "A different Noctium runtime is already loaded");
  } else {
    void* library = dlopen(path.c_str(), RTLD_NOW | RTLD_LOCAL);
    if (!library) return error(env, dlerror());
    runtime_path = path;
    runtime_library.store(library, std::memory_order_release);
  }
  napi_value result;
  napi_get_undefined(env, &result);
  return result;
}

// Native tokens have separate ordinary and private copy/free families.
static napi_value take_result(napi_env env, uint64_t token, bool private_result,
                              bool control = false) {
  auto length_fn = control ? (private_result ? SYM(noctium_control_private_length)
                                             : SYM(noctium_control_result_length))
                           : private_result ? SYM(noctium_native_private_length)
                                  : SYM(noctium_native_result_length);
  auto copy_fn = control ? (private_result ? SYM(noctium_control_private_copy)
                                           : SYM(noctium_control_result_copy))
                         : private_result ? SYM(noctium_native_private_copy)
                                : SYM(noctium_native_result_copy);
  auto free_fn = control ? (private_result ? SYM(noctium_control_private_free)
                                           : SYM(noctium_control_result_free))
                         : private_result ? SYM(noctium_native_private_free)
                                : SYM(noctium_native_result_free);
  if (!length_fn || !copy_fn || !free_fn) return nullptr;
  size_t length = 0;
  int32_t code = length_fn(token, &length);
  if (code != 0) { free_fn(token); return status_error(env, code); }
  // SDK60 recovery records have a 32 MiB bound. Reject a broken library too.
  if (length > 32u * 1024u * 1024u) {
    free_fn(token);
    return error(env, "Noctium result exceeds Node binding limit");
  }
  napi_value result;
  void* data = nullptr;
  if (napi_create_buffer(env, length, &data, &result) != napi_ok) {
    free_fn(token);
    return error(env, "Could not allocate Noctium result");
  }
  if (length == 0) {
    free_fn(token);
    return result;
  }
  size_t written = 0;
  code = copy_fn(token, static_cast<uint8_t*>(data), length, &written);
  free_fn(token);
  if (code != 0 || written != length) {
    memset(data, 0, length);
    if (code != 0) return status_error(env, code);
    return error(env, "Noctium result length changed");
  }
  return result;
}

#define HANDLE_FREE(js_name, native_name) \
static napi_value js_name(napi_env env, napi_callback_info info) { \
  napi_value values[1]; uint64_t id; \
  if (!args(env, info, 1, values) || !handle(env, values[0], &id)) return nullptr; \
  auto fn = SYM(native_name); if (!fn) return nullptr; \
  int32_t code = fn(id); if (code != 0) return status_error(env, code); \
  napi_value result; napi_get_undefined(env, &result); return result; \
}
#define HANDLE_RESULT(js_name, native_name, private_result) \
static napi_value js_name(napi_env env, napi_callback_info info) { \
  napi_value values[1]; uint64_t id, token = 0; \
  if (!args(env, info, 1, values) || !handle(env, values[0], &id)) return nullptr; \
  auto fn = SYM(native_name); if (!fn) return nullptr; \
  int32_t code = fn(id, &token); if (code != 0) return status_error(env, code); \
  return take_result(env, token, private_result); \
}
#define HANDLE_TOKEN(js_name, native_name) \
static napi_value js_name(napi_env env, napi_callback_info info) { \
  napi_value values[1]; uint64_t id, token = 0; \
  if (!args(env, info, 1, values) || !handle(env, values[0], &id)) return nullptr; \
  auto fn = SYM(native_name); if (!fn) return nullptr; \
  int32_t code = fn(id, &token); if (code != 0) return status_error(env, code); \
  return bigint(env, token); \
}
HANDLE_FREE(target_free, noctium_native_contract_target_free)
HANDLE_FREE(state_free, noctium_native_contract_state_free)
HANDLE_FREE(witness_free, noctium_native_contract_witness_free)
HANDLE_FREE(client_detach, noctium_client_detach)
HANDLE_FREE(service_free, noctium_client_service_free)
HANDLE_FREE(localnet_free, noctium_localnet_free)
HANDLE_RESULT(witness_advance, noctium_native_contract_witness_advance, false)
HANDLE_RESULT(witness_private_request, noctium_native_contract_witness_private_request, true)
HANDLE_RESULT(client_advance, noctium_client_advance, false)
HANDLE_RESULT(client_recovery_context, noctium_client_recovery_context, true)
HANDLE_RESULT(client_transaction, noctium_client_transaction, false)
HANDLE_RESULT(client_receipt_state, noctium_client_receipt_state, false)
HANDLE_RESULT(localnet_context, noctium_localnet_context, false)
HANDLE_TOKEN(state_take, noctium_native_contract_state_take)
HANDLE_TOKEN(client_request, noctium_client_request)
HANDLE_TOKEN(service_failure, noctium_client_service_failure)

static napi_value target_begin(napi_env env, napi_callback_info info) {
  napi_value values[3]; Bytes descriptor, state, coins;
  if (!args(env, info, 3, values) || !bytes(env, values[0], &descriptor) ||
      !bytes(env, values[1], &state) || !bytes(env, values[2], &coins)) return nullptr;
  auto fn = SYM(noctium_native_contract_target_begin);
  if (!fn) return nullptr;
  uint64_t target = 0, token = 0;
  int32_t code = fn(descriptor.data, descriptor.length, state.data, state.length,
                    coins.data, coins.length, &target, &token);
  if (code != 0) return status_error(env, code);
  napi_value metadata = take_result(env, token, false);
  if (!metadata) { auto free_fn = SYM(noctium_native_contract_target_free); if (free_fn) free_fn(target); return nullptr; }
  napi_value result;
  napi_create_object(env, &result);
  napi_set_named_property(env, result, "handle", bigint(env, target));
  napi_set_named_property(env, result, "metadata", metadata);
  return result;
}
static napi_value target_restore(napi_env env, napi_callback_info info) {
  napi_value values[4]; Bytes descriptor, state, coins, attempt;
  if (!args(env, info, 4, values) || !bytes(env, values[0], &descriptor) ||
      !bytes(env, values[1], &state) || !bytes(env, values[2], &coins) ||
      !bytes(env, values[3], &attempt)) return nullptr;
  auto fn = SYM(noctium_native_contract_target_restore);
  if (!fn) return nullptr;
  uint64_t target = 0, token = 0;
  int32_t code = fn(descriptor.data, descriptor.length, state.data, state.length,
                    coins.data, coins.length, attempt.data, attempt.length,
                    &target, &token);
  if (code != 0) return status_error(env, code);
  napi_value metadata = take_result(env, token, false);
  if (!metadata) { auto free_fn = SYM(noctium_native_contract_target_free); if (free_fn) free_fn(target); return nullptr; }
  napi_value result;
  napi_create_object(env, &result);
  napi_set_named_property(env, result, "handle", bigint(env, target));
  napi_set_named_property(env, result, "metadata", metadata);
  return result;
}
static napi_value target_check_keys(napi_env env, napi_callback_info info) {
  napi_value values[3]; uint64_t target; Bytes descriptor, parameters;
  if (!args(env, info, 3, values) || !handle(env, values[0], &target) ||
      !bytes(env, values[1], &descriptor) || !bytes(env, values[2], &parameters)) return nullptr;
  auto fn = SYM(noctium_native_contract_target_check_keys); if (!fn) return nullptr;
  int32_t code = fn(target, descriptor.data, descriptor.length, parameters.data, parameters.length);
  if (code != 0) return status_error(env, code);
  napi_value result; napi_get_undefined(env, &result); return result;
}
static napi_value deployment_start(napi_env env, napi_callback_info info) {
  napi_value values[4]; uint64_t target, client = 0;
  Bytes operation, descriptor, setup;
  if (!args(env, info, 4, values) || !handle(env, values[0], &target) ||
      !bytes(env, values[1], &operation) || !bytes(env, values[2], &descriptor) ||
      !bytes(env, values[3], &setup)) return nullptr;
  auto fn = SYM(noctium_client_contract_deployment_start); if (!fn) return nullptr;
  int32_t code = fn(target, operation.data, operation.length,
                    descriptor.data, descriptor.length, setup.data, setup.length, &client);
  if (code != 0) return status_error(env, code);
  return bigint(env, client);
}
enum class CheckedClientOperation { RecoverCall, RecoverMaintenance, SubmitPreparedMaintenance };

template<CheckedClientOperation Operation>
static napi_value open_checked_client(napi_env env, napi_callback_info info) {
  napi_value values[5]; uint64_t target, client = 0;
  Bytes attempt, transaction, descriptor, context;
  if (!args(env, info, 5, values) || !handle(env, values[0], &target) ||
      !bytes(env, values[1], &attempt) || !bytes(env, values[2], &transaction) ||
      !bytes(env, values[3], &descriptor) || !bytes(env, values[4], &context)) return nullptr;
  auto fn = Operation == CheckedClientOperation::SubmitPreparedMaintenance
    ? SYM(noctium_native_contract_maintenance_submit_prepared_checked)
    : Operation == CheckedClientOperation::RecoverMaintenance
      ? SYM(noctium_native_contract_maintenance_recover_checked)
      : SYM(noctium_native_contract_call_recover_checked);
  if (!fn) return nullptr;
  int32_t code = fn(target, attempt.data, attempt.length, transaction.data, transaction.length,
                    descriptor.data, descriptor.length, context.data, context.length, &client);
  return code ? status_error(env, code) : bigint(env, client);
}
static napi_value maintenance_propose(napi_env env, napi_callback_info info) {
  napi_value values[3]; uint64_t target, state, token = 0; Bytes request;
  if (!args(env, info, 3, values) || !handle(env, values[0], &target) ||
      !handle(env, values[1], &state) || !bytes(env, values[2], &request)) return nullptr;
  auto fn = SYM(noctium_native_contract_maintenance_propose); if (!fn) return nullptr;
  int32_t code = fn(target, state, request.data, request.length, &token);
  return code ? status_error(env, code) : take_result(env, token, false);
}
static napi_value maintenance_start(napi_env env, napi_callback_info info) {
  napi_value values[7]; uint64_t target, state, client = 0;
  Bytes request, signature, descriptor, setup, coins;
  if (!args(env, info, 7, values) || !handle(env, values[0], &target) ||
      !handle(env, values[1], &state) || !bytes(env, values[2], &request) ||
      !bytes(env, values[3], &signature) || !bytes(env, values[4], &descriptor) ||
      !bytes(env, values[5], &setup) || !bytes(env, values[6], &coins)) return nullptr;
  auto fn = SYM(noctium_client_contract_maintenance_start); if (!fn) return nullptr;
  int32_t code = fn(target, state, request.data, request.length, signature.data, signature.length,
                    descriptor.data, descriptor.length, setup.data, setup.length,
                    coins.data, coins.length, &client);
  return code ? status_error(env, code) : bigint(env, client);
}
static napi_value witness_begin(napi_env env, napi_callback_info info) {
  napi_value values[8]; uint64_t target, state, witness = 0;
  Bytes descriptor, inputs, context, chain, srs, coins;
  if (!args(env, info, 8, values) || !handle(env, values[0], &target) ||
      !handle(env, values[1], &state) || !bytes(env, values[2], &descriptor) ||
      !bytes(env, values[3], &inputs) || !bytes(env, values[4], &context) ||
      !bytes(env, values[5], &chain) || !bytes(env, values[6], &srs) ||
      !bytes(env, values[7], &coins)) return nullptr;
  auto fn = SYM(noctium_native_contract_witness_begin); if (!fn) return nullptr;
  int32_t code = fn(target, state, descriptor.data, descriptor.length,
                    inputs.data, inputs.length, context.data, context.length,
                    chain.data, chain.length, srs.data, srs.length,
                    coins.data, coins.length, &witness);
  if (code != 0) return status_error(env, code);
  return bigint(env, witness);
}
static napi_value witness_resume(napi_env env, napi_callback_info info) {
  napi_value values[2]; uint64_t witness, token = 0; Bytes reply;
  if (!args(env, info, 2, values) || !handle(env, values[0], &witness) ||
      !bytes(env, values[1], &reply)) return nullptr;
  auto fn = SYM(noctium_native_contract_witness_resume); if (!fn) return nullptr;
  int32_t code = fn(witness, reply.data, reply.length, &token);
  if (code != 0) return status_error(env, code);
  return take_result(env, token, false);
}
static napi_value witness_prove_result(napi_env env, napi_callback_info info) {
  napi_value values[2]; uint64_t witness, token = 0; Bytes coins;
  if (!args(env, info, 2, values) || !handle(env, values[0], &witness) ||
      !bytes(env, values[1], &coins)) return nullptr;
  auto fn = SYM(noctium_native_contract_witness_prove_result); if (!fn) return nullptr;
  int32_t code = fn(witness, coins.data, coins.length, &token);
  if (code != 0) return status_error(env, code);
  return take_result(env, token, true);
}
static napi_value witness_cancel(napi_env env, napi_callback_info info) {
  napi_value values[1]; uint64_t witness, state = 0;
  if (!args(env, info, 1, values) || !handle(env, values[0], &witness)) return nullptr;
  auto fn = SYM(noctium_native_contract_witness_cancel); if (!fn) return nullptr;
  int32_t code = fn(witness, &state);
  if (code != 0) return status_error(env, code);
  return bigint(env, state);
}
static napi_value client_start_witness(napi_env env, napi_callback_info info) {
  napi_value values[3]; uint64_t witness, client = 0; Bytes descriptor, coins;
  if (!args(env, info, 3, values) || !handle(env, values[0], &witness) ||
      !bytes(env, values[1], &descriptor) || !bytes(env, values[2], &coins)) return nullptr;
  auto fn = SYM(noctium_client_contract_witness_start); if (!fn) return nullptr;
  int32_t code = fn(witness, descriptor.data, descriptor.length,
                    coins.data, coins.length, &client);
  if (code != 0) return status_error(env, code);
  return bigint(env, client);
}
static napi_value client_recover(napi_env env, napi_callback_info info) {
  napi_value values[3]; Bytes descriptor, context, transaction; uint64_t client = 0;
  if (!args(env, info, 3, values) || !bytes(env, values[0], &descriptor) ||
      !bytes(env, values[1], &context) || !bytes(env, values[2], &transaction)) return nullptr;
  auto fn = SYM(noctium_client_recover_checked); if (!fn) return nullptr;
  int32_t code = fn(descriptor.data, descriptor.length, context.data, context.length,
                    transaction.data, transaction.length, &client);
  if (code != 0) return status_error(env, code);
  return bigint(env, client);
}
static napi_value client_command(napi_env env, napi_callback_info info) {
  napi_value values[2]; uint64_t client, token = 0; Bytes command;
  if (!args(env, info, 2, values) || !handle(env, values[0], &client) ||
      !bytes(env, values[1], &command)) return nullptr;
  auto fn = SYM(noctium_client_command); if (!fn) return nullptr;
  int32_t code = fn(client, command.data, command.length, &token);
  if (code != 0) return status_error(env, code);
  return take_result(env, token, false);
}
static napi_value client_resume(napi_env env, napi_callback_info info) {
  napi_value values[3]; uint64_t client, reply, token = 0; Bytes metadata;
  if (!args(env, info, 3, values) || !handle(env, values[0], &client) ||
      !bytes(env, values[1], &metadata) || !handle(env, values[2], &reply)) return nullptr;
  auto fn = SYM(noctium_client_resume); if (!fn) return nullptr;
  int32_t code = fn(client, metadata.data, metadata.length, reply, &token);
  if (code != 0) return status_error(env, code);
  return take_result(env, token, false);
}
static napi_value localnet_open(napi_env env, napi_callback_info info) {
  napi_value values[2]; Bytes configuration, seed; uint64_t adapter = 0;
  if (!args(env, info, 2, values) || !bytes(env, values[0], &configuration) ||
      !bytes(env, values[1], &seed)) return nullptr;
  auto fn = SYM(noctium_localnet_open); if (!fn) return nullptr;
  int32_t code = fn(configuration.data, configuration.length, seed.data, seed.length, &adapter);
  if (code != 0) return status_error(env, code);
  return bigint(env, adapter);
}
static napi_value localnet_resolve(napi_env env, napi_callback_info info) {
  napi_value values[4]; uint64_t adapter, request, reply = 0; Bytes coins; bool approve;
  if (!args(env, info, 4, values) || !handle(env, values[0], &adapter) ||
      !handle(env, values[1], &request)) return nullptr;
  if (napi_get_value_bool(env, values[2], &approve) != napi_ok)
    return error(env, "Expected signing approval Bool");
  if (!bytes(env, values[3], &coins)) return nullptr;
  auto fn = SYM(noctium_localnet_resolve); if (!fn) return nullptr;
  int32_t code = fn(adapter, request, approve ? 1u : 0u, coins.data, coins.length, &reply);
  if (code != 0) return status_error(env, code);
  return bigint(env, reply);
}
static napi_value localnet_private_value(napi_env env, napi_callback_info info) {
  napi_value values[2]; uint64_t adapter, token = 0; Bytes query;
  if (!args(env, info, 2, values) || !handle(env, values[0], &adapter) ||
      !bytes(env, values[1], &query)) return nullptr;
  auto fn = SYM(noctium_localnet_private_value); if (!fn) return nullptr;
  int32_t code = fn(adapter, query.data, query.length, &token);
  if (code != 0) return status_error(env, code);
  return take_result(env, token, true);
}

// Proof-only ABI. Control and native result tokens belong to separate registries.
HANDLE_FREE(context_free, noctium_native_target_context_free)
HANDLE_FREE(control_free, noctium_control_free)
HANDLE_FREE(proof_free, noctium_native_free)
HANDLE_RESULT(proof_advance, noctium_native_advance, false)
HANDLE_TOKEN(proof_request, noctium_native_private_request)
HANDLE_RESULT(prepared_outputs, noctium_native_private_request, true)

static napi_value context_begin(napi_env env, napi_callback_info info) {
  napi_value values[4]; Bytes descriptor, state, srs, coins;
  if (!args(env, info, 4, values) || !bytes(env, values[0], &descriptor) ||
      !bytes(env, values[1], &state) || !bytes(env, values[2], &srs) ||
      !bytes(env, values[3], &coins)) return nullptr;
  auto fn = SYM(noctium_native_witness_target_begin);
  auto release = SYM(noctium_native_target_context_free);
  if (!fn || !release) return nullptr;
  uint64_t target = 0, token = 0;
  auto code = fn(descriptor.data, descriptor.length, state.data, state.length,
                 srs.data, srs.length, coins.data, coins.length, &target, &token);
  if (code) return status_error(env, code);
  if (!take_result(env, token, false)) { release(target); return nullptr; }
  return bigint(env, target);
}
static napi_value control_begin(napi_env env, napi_callback_info info) {
  napi_value values[3]; uint64_t target, control = 0; Bytes plan, begin;
  if (!args(env, info, 3, values) || !handle(env, values[0], &target) ||
      !bytes(env, values[1], &plan) || !bytes(env, values[2], &begin)) return nullptr;
  auto fn = SYM(noctium_control_begin_from_native_target); if (!fn) return nullptr;
  auto code = fn(target, plan.data, plan.length, begin.data, begin.length, &control);
  return code ? status_error(env, code) : bigint(env, control);
}
template<bool Private>
static napi_value control_read(napi_env env, napi_callback_info info) {
  napi_value value; uint64_t control, token = 0;
  if (!args(env, info, 1, &value) || !handle(env, value, &control)) return nullptr;
  auto fn = Private ? SYM(noctium_control_private_request) : SYM(noctium_control_advance);
  if (!fn) return nullptr;
  auto code = fn(control, &token);
  return code ? status_error(env, code) : take_result(env, token, Private, true);
}
static napi_value control_resume(napi_env env, napi_callback_info info) {
  napi_value values[2]; uint64_t control, token = 0; Bytes reply;
  if (!args(env, info, 2, values) || !handle(env, values[0], &control) ||
      !bytes(env, values[1], &reply)) return nullptr;
  auto fn = SYM(noctium_control_resume_typed); if (!fn) return nullptr;
  auto code = fn(control, reply.data, reply.length, &token);
  return code ? status_error(env, code) : take_result(env, token, false, true);
}
static napi_value check_chain_parameters(napi_env env, napi_callback_info info) {
  napi_value value; Bytes chain;
  if (!args(env, info, 1, &value) || !bytes(env, value, &chain)) return nullptr;
  auto fn = SYM(noctium_native_check_chain_parameters); if (!fn) return nullptr;
  auto code = fn(chain.data, chain.length);
  return code ? status_error(env, code) : nullptr;
}
static napi_value prepare_call(napi_env env, napi_callback_info info) {
  napi_value values[4]; Bytes inputs[4]; uint64_t session = 0;
  if (!args(env, info, 4, values)) return nullptr;
  for (size_t i = 0; i < 4; ++i) {
    if (!bytes(env, values[i], &inputs[i])) return nullptr;
  }
  auto fn = SYM(noctium_native_prepare_call); if (!fn) return nullptr;
  auto code = fn(inputs[0].data, inputs[0].length, inputs[1].data, inputs[1].length,
                 inputs[2].data, inputs[2].length, inputs[3].data, inputs[3].length, &session);
  return code ? status_error(env, code) : bigint(env, session);
}
static napi_value proof_begin(napi_env env, napi_callback_info info) {
  napi_value values[6]; uint64_t target, control, proof = 0;
  Bytes descriptor, chain, srs, coins;
  if (!args(env, info, 6, values) || !bytes(env, values[0], &descriptor) ||
      !handle(env, values[1], &target) || !handle(env, values[2], &control) ||
      !bytes(env, values[3], &chain) || !bytes(env, values[4], &srs) ||
      !bytes(env, values[5], &coins)) return nullptr;
  auto fn = SYM(noctium_native_begin_from_witness); if (!fn) return nullptr;
  auto code = fn(descriptor.data, descriptor.length, target, control,
                 chain.data, chain.length, srs.data, srs.length, coins.data, coins.length, &proof);
  return code ? status_error(env, code) : bigint(env, proof);
}
static napi_value local_prove(napi_env env, napi_callback_info info) {
  napi_value values[2]; uint64_t request, token = 0; Bytes coins;
  if (!args(env, info, 2, values) || !handle(env, values[0], &request) ||
      !bytes(env, values[1], &coins)) return nullptr;
  auto fn = SYM(noctium_native_local_prove); if (!fn) return nullptr;
  auto code = fn(request, coins.data, coins.length, &token);
  return code ? status_error(env, code) : take_result(env, token, false);
}
static napi_value proof_resume(napi_env env, napi_callback_info info) {
  napi_value values[3]; uint64_t proof, token = 0; Bytes meta, reply;
  if (!args(env, info, 3, values) || !handle(env, values[0], &proof) ||
      !bytes(env, values[1], &meta) || !bytes(env, values[2], &reply)) return nullptr;
  auto fn = SYM(noctium_native_resume); if (!fn) return nullptr;
  auto code = fn(proof, meta.data, meta.length, reply.data, reply.length, &token);
  return code ? status_error(env, code) : take_result(env, token, false);
}

template<bool Map> static napi_value ledger_read(napi_env env, napi_callback_info info) {
  napi_value values[3]; uint64_t token = 0; Bytes request, plan, state;
  if (!args(env, info, 3, values) || !bytes(env, values[0], &request) ||
      !bytes(env, values[1], &plan) || !bytes(env, values[2], &state)) return nullptr;
  auto fn = Map ? SYM(noctium_ledger_map_lookup) : SYM(noctium_ledger_cell_get);
  if (!fn) return nullptr;
  auto code = fn(request.data, request.length, plan.data, plan.length,
                 state.data, state.length, &token);
  return code ? status_error(env, code) : take_result(env, token, false);
}

#define EXPORT(name, callback) {name, nullptr, callback, nullptr, nullptr, nullptr, napi_default, nullptr}
static napi_value initialize(napi_env env, napi_value exports) {
  napi_property_descriptor methods[] = {
    EXPORT("loadRuntime", load_runtime), EXPORT("ledgerCell", ledger_read<false>),
    EXPORT("ledgerMapLookup", ledger_read<true>),
    EXPORT("contextBegin", context_begin), EXPORT("contextFree", context_free),
    EXPORT("controlBegin", control_begin), EXPORT("controlFree", control_free),
    EXPORT("controlAdvance", control_read<false>), EXPORT("controlPrivate", control_read<true>),
    EXPORT("controlResume", control_resume), EXPORT("proofBegin", proof_begin),
    EXPORT("checkChainParameters", check_chain_parameters),
    EXPORT("proofAdvance", proof_advance), EXPORT("proofRequest", proof_request),
    EXPORT("localProve", local_prove), EXPORT("proofResume", proof_resume),
    EXPORT("prepareCall", prepare_call), EXPORT("preparedOutputs", prepared_outputs),
    EXPORT("proofFree", proof_free),
    EXPORT("targetBegin", target_begin), EXPORT("targetRestore", target_restore),
    EXPORT("targetFree", target_free), EXPORT("targetCheckKeys", target_check_keys),
    EXPORT("deploymentStart", deployment_start),
    EXPORT("callRecover", open_checked_client<CheckedClientOperation::RecoverCall>),
    EXPORT("maintenanceRecover", open_checked_client<CheckedClientOperation::RecoverMaintenance>),
    EXPORT("maintenanceSubmitPrepared",
           open_checked_client<CheckedClientOperation::SubmitPreparedMaintenance>),
    EXPORT("maintenancePropose", maintenance_propose), EXPORT("maintenanceStart", maintenance_start),
    EXPORT("stateTake", state_take), EXPORT("stateFree", state_free),
    EXPORT("witnessBegin", witness_begin), EXPORT("witnessAdvance", witness_advance),
    EXPORT("witnessPrivateRequest", witness_private_request),
    EXPORT("witnessResume", witness_resume), EXPORT("witnessProveResult", witness_prove_result),
    EXPORT("witnessCancel", witness_cancel),
    EXPORT("witnessFree", witness_free),
    EXPORT("clientStartWitness", client_start_witness), EXPORT("clientRecover", client_recover),
    EXPORT("clientCommand", client_command), EXPORT("clientAdvance", client_advance),
    EXPORT("clientRequest", client_request), EXPORT("clientResume", client_resume),
    EXPORT("clientRecoveryContext", client_recovery_context),
    EXPORT("clientTransaction", client_transaction),
    EXPORT("clientReceiptState", client_receipt_state),
    EXPORT("clientDetach", client_detach), EXPORT("serviceFree", service_free),
    EXPORT("serviceFailure", service_failure),
    EXPORT("localnetOpen", localnet_open), EXPORT("localnetContext", localnet_context),
    EXPORT("localnetResolve", localnet_resolve), EXPORT("localnetFree", localnet_free),
    EXPORT("localnetPrivateValue", localnet_private_value),
  };
  napi_define_properties(env, exports, sizeof(methods) / sizeof(methods[0]), methods);
  return exports;
}
NAPI_MODULE(NODE_GYP_MODULE_NAME, initialize)
