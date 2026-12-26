#include <noctium_control.h>
#include <noctium_native.h>

#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <string_view>
#include <vector>
#include <sys/random.h>

#ifdef NDEBUG
#error The witness smoke requires enabled assertions.
#endif

static const uint8_t* bytes(std::string_view value) {
  return reinterpret_cast<const uint8_t*>(value.data());
}

static std::string read_file(const char* path) {
  std::ifstream file(path, std::ios::binary);
  assert(file);
  return {std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()};
}

template <auto Length, auto Copy, auto Free>
static std::string take(uint64_t token) {
  size_t length = 0, written = 0;
  assert(Length(token, &length) == 0);
  std::string value(length, '\0');
  assert(Copy(token, reinterpret_cast<uint8_t*>(value.data()), length, &written) == 0);
  assert(written == length);
  assert(Free(token) == 0);
  return value;
}

static std::string take_control(uint64_t token) {
  return take<noctium_control_result_length, noctium_control_result_copy,
              noctium_control_result_free>(token);
}

static std::string private_request(uint64_t control) {
  uint64_t token = 0;
  assert(noctium_control_private_request(control, &token) == NOCTIUM_CONTROL_OK);
  return take<noctium_control_private_length, noctium_control_private_copy,
              noctium_control_private_free>(token);
}

static void reject_without_consuming(uint64_t control, const std::string& pending,
                                     std::string_view invalid) {
  const auto before = private_request(control);
  assert(!before.empty());
  uint64_t result = 99;
  assert(noctium_control_resume_typed(control, bytes(invalid), invalid.size(), &result) ==
         NOCTIUM_CONTROL_INVALID_RESPONSE);
  assert(result == 0);
  assert(noctium_control_advance(control, &result) == NOCTIUM_CONTROL_OK);
  assert(take_control(result) == pending);
  assert(private_request(control) == before);
}

static std::string take_native(uint64_t token) {
  return take<noctium_native_result_length, noctium_native_result_copy,
              noctium_native_result_free>(token);
}

// The selected fields are unescaped identifiers or numeric tokens in compact ABI JSON.
static std::string field(const std::string& json, const char* name, bool number = false) {
  const auto key = std::string("\"") + name + (number ? "\":" : "\":\"");
  const auto found = json.rfind(key);
  assert(found != std::string::npos);
  const auto start = found + key.size();
  const auto end = number ? json.find_first_not_of("0123456789", start) : json.find('"', start);
  assert(end != std::string::npos && end > start);
  return json.substr(start, end - start);
}

template <typename Call>
static void with_fresh_entropy(Call call) {
  std::array<uint8_t, 32> entropy;
  assert(getentropy(entropy.data(), entropy.size()) == 0);
  const auto status = call(entropy.data(), entropy.size());
  for (volatile uint8_t& byte : entropy) byte = 0;
  assert(status == NOCTIUM_NATIVE_OK);
}

static std::string typed_reply(const std::string& pending, const std::string& attempt,
                               const char* value) {
  return "{\"protocolVersion\":2,\"requestId\":\"" + field(pending, "requestId") +
      "\",\"attemptId\":\"" + attempt + "\",\"outcome\":\"value\",\"operation\":\"" +
      field(pending, "operation") + "\",\"capability\":\"" + field(pending, "capability") +
      "\",\"schema\":\"UIntRange<256>\",\"value\":\"" + value + "\"}";
}

static int32_t begin_target(const std::string& descriptor, const std::string& parameters,
                            uint64_t* target, uint64_t* result) {
  const std::string_view state = R"({"state":{"total":"0"}})";
  std::array<uint8_t, 32> entropy;
  assert(getentropy(entropy.data(), entropy.size()) == 0);
  const auto status = noctium_native_witness_target_begin(
      bytes(descriptor), descriptor.size(), bytes(state), state.size(), bytes(parameters),
      parameters.size(), entropy.data(), entropy.size(), target, result);
  for (volatile uint8_t& byte : entropy) byte = 0;
  return status;
}

static uint64_t open_witness(const std::string& descriptor, const std::string& parameters,
                             const std::string& plan, const std::string& begin, uint64_t* target) {
  uint64_t control = 0, result = 0;
  assert(begin_target(descriptor, parameters, target, &result) == NOCTIUM_NATIVE_OK);
  const auto ready = take_native(result);
  assert(field(ready, "status") == "target_ready");
  assert(field(ready, "entrypoint") == "claim");
  assert(noctium_control_begin_from_native_target(*target, bytes(plan), plan.size(), bytes(begin),
                                                  begin.size(), &control) == NOCTIUM_CONTROL_OK);
  return control;
}

// Refuse an untrusted manifest pin and a control plan that differs from the bundle.
static void reject_wrong_artifacts(const std::string& descriptor, const std::string& parameters,
                                   const std::string& plan, const std::string& begin) {
  auto untrusted = descriptor;
  const auto pin = field(descriptor, "trustedManifestSha256");
  untrusted.replace(untrusted.find(pin), pin.size(), std::string(64, '0'));
  uint64_t target = 99, control = 99, result = 99;
  assert(begin_target(untrusted, parameters, &target, &result) == NOCTIUM_NATIVE_INVALID_ARGUMENT);
  assert(target == 0 && result == 0);

  assert(begin_target(descriptor, parameters, &target, &result) == NOCTIUM_NATIVE_OK);
  take_native(result);
  const auto altered = plan + "\n";
  assert(noctium_control_begin_from_native_target(target, bytes(altered), altered.size(),
                                                  bytes(begin), begin.size(), &control) !=
         NOCTIUM_CONTROL_OK);
  assert(control == 0);
  assert(noctium_native_target_context_free(target) == NOCTIUM_NATIVE_OK);
}

// A cancelled invocation refuses its late reply, private request and proof handoff.
static void reject_after_cancellation(const std::string& descriptor,
                                      const std::string& proof_descriptor,
                                      const std::string& chain_parameters,
                                      const std::string& parameters, const std::string& plan,
                                      const std::string& begin) {
  uint64_t target = 0, result = 0;
  const auto control = open_witness(descriptor, parameters, plan, begin, &target);
  assert(noctium_control_advance(control, &result) == NOCTIUM_CONTROL_OK);
  const auto late = typed_reply(take_control(result), field(begin, "attemptId"), "1");
  assert(noctium_control_cancel(control, &result) == NOCTIUM_CONTROL_OK);
  assert(field(take_control(result), "status") == "cancelled");
  assert(noctium_control_resume_typed(control, bytes(late), late.size(), &result) ==
         NOCTIUM_CONTROL_INVALID_RESPONSE);
  assert(noctium_control_private_request(control, &result) == NOCTIUM_CONTROL_INVALID_STATE);
  std::array<uint8_t, 32> entropy;
  assert(getentropy(entropy.data(), entropy.size()) == 0);
  uint64_t proof = 99;
  assert(noctium_native_begin_from_witness(
             bytes(proof_descriptor), proof_descriptor.size(), target, control,
             bytes(chain_parameters), chain_parameters.size(), bytes(parameters),
             parameters.size(), entropy.data(), entropy.size(), &proof) ==
         NOCTIUM_NATIVE_INVALID_STATE);
  assert(proof == 0);
  assert(noctium_control_free(control) == NOCTIUM_CONTROL_OK);
  assert(noctium_native_target_context_free(target) == NOCTIUM_NATIVE_OK);
}

int main(int argc, char** argv) {
  assert(argc == 4);
  const auto plan = read_file(argv[1]);
  const auto parameters = read_file(argv[2]);
  const auto chain_parameters = read_file(argv[3]);
  std::string target_descriptor, proof_descriptor, begin;
  assert(std::getline(std::cin, target_descriptor));
  assert(std::getline(std::cin, proof_descriptor));
  assert(std::getline(std::cin, begin));
  const auto attempt = field(begin, "attemptId");
  reject_wrong_artifacts(target_descriptor, parameters, plan, begin);
  reject_after_cancellation(target_descriptor, proof_descriptor, chain_parameters, parameters, plan, begin);

  uint64_t target = 0, result = 0;
  const auto control = open_witness(target_descriptor, parameters, plan, begin, &target);

  const std::vector<std::string> expected{"cache", "cache", "lookup", "cache", "lookup"};
  std::string callback_json = "[";
  std::string first_cache_reply;
  for (size_t index = 0; index < expected.size(); ++index) {
    const auto& name = expected[index];
    assert(noctium_control_advance(control, &result) == NOCTIUM_CONTROL_OK);
    const auto pending = take_control(result);
    assert(field(pending, "status") == "need_host");
    assert(field(pending, "name") == name);
    assert(field(pending, "schema") == "UIntRange<256>");
    const auto reply = [&](const std::string& reply_attempt) {
      return typed_reply(pending, reply_attempt, name == "cache" ? "1" : "14");
    };
    if (index == 0) {
      reject_without_consuming(control, pending, reply(std::string(64, 'c')));
    } else if (index == 1) {
      // These reads share an attempt, capability, operation, schema and value.
      // Replay the exact accepted reply with the previous request ID.
      assert(field(first_cache_reply, "requestId") != field(pending, "requestId"));
      assert(field(first_cache_reply, "operation") == field(pending, "operation"));
      assert(field(first_cache_reply, "capability") == field(pending, "capability"));
      reject_without_consuming(control, pending, first_cache_reply);
    }
    if (index != 0) callback_json += ",";
    callback_json += "\"" + name + "\"";
    const auto matched = reply(attempt);
    assert(noctium_control_resume_typed(control, bytes(matched), matched.size(), &result) ==
           NOCTIUM_CONTROL_OK);
    take_control(result);
    if (index == 0) first_cache_reply = matched;
  }
  assert(noctium_control_advance(control, &result) == NOCTIUM_CONTROL_OK);
  const auto completed = take_control(result);
  assert(field(completed, "status") == "completed");
  const auto value = field(completed, "result");

  uint64_t proof = 0, private_request = 0;
  with_fresh_entropy([&](const auto* entropy, size_t size) {
    return noctium_native_begin_from_witness(
        bytes(proof_descriptor), proof_descriptor.size(), target, control,
        bytes(chain_parameters), chain_parameters.size(), bytes(parameters), parameters.size(), entropy, size, &proof);
  });
  assert(noctium_native_advance(proof, &result) == NOCTIUM_NATIVE_OK);
  const auto request = take_native(result);
  assert(field(request, "status") == "need_proof");
  assert(noctium_native_private_request(proof, &private_request) == NOCTIUM_NATIVE_OK);
  with_fresh_entropy([&](const auto* entropy, size_t size) {
    return noctium_native_local_prove(private_request, entropy, size, &result);
  });
  const auto response = take_native(result);
  const auto reply = "{\"abiVersion\":1,\"requestId\":" + field(request, "requestId", true) +
      ",\"operation\":\"native.prove.v1\",\"capability\":\"" + field(request, "capability") +
      "\",\"profile\":\"" + field(request, "profile") + "\"}";
  assert(noctium_native_resume(proof, bytes(reply), reply.size(), bytes(response), response.size(),
                              &result) == NOCTIUM_NATIVE_OK);
  const auto proved = take_native(result);
  assert(field(proved, "status") == "proved");
  assert(noctium_native_free(proof) == NOCTIUM_NATIVE_OK);

  std::cout << "{\"result\":\"" << value << "\",\"callbacks\":" << callback_json
            << "],\"crossedCallbackRejected\":true,\"staleReplyRejected\":true,"
            << "\"wrongArtifactRejected\":true,\"cancelledRequestRejected\":true,\"proof\":"
            << proved << "}\n";
}
