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

int main(int argc, char** argv) {
  assert(argc == 3);
  const auto plan = read_file(argv[1]);
  const auto parameters = read_file(argv[2]);
  std::string target_descriptor, proof_descriptor, begin;
  assert(std::getline(std::cin, target_descriptor));
  assert(std::getline(std::cin, proof_descriptor));
  assert(std::getline(std::cin, begin));
  const auto attempt = field(begin, "attemptId");
  const std::string_view state = R"({"state":{"total":"0"}})";

  uint64_t target = 0, control = 0, result = 0;
  with_fresh_entropy([&](const auto* entropy, size_t size) {
    return noctium_native_witness_target_begin(
        bytes(target_descriptor), target_descriptor.size(), bytes(state), state.size(),
        bytes(parameters), parameters.size(), entropy, size, &target, &result);
  });
  const auto target_ready = take_native(result);
  assert(field(target_ready, "status") == "target_ready");
  assert(field(target_ready, "entrypoint") == "claim");
  assert(noctium_control_begin_from_native_target(
      target, bytes(plan), plan.size(), bytes(begin), begin.size(), &control) == NOCTIUM_CONTROL_OK);

  const std::vector<std::string> expected{"cache", "cache", "lookup", "cache", "lookup"};
  std::string callback_json = "[";
  for (const auto& name : expected) {
    assert(noctium_control_advance(control, &result) == NOCTIUM_CONTROL_OK);
    const auto pending = take_control(result);
    assert(field(pending, "status") == "need_host");
    assert(field(pending, "name") == name);
    assert(field(pending, "schema") == "UIntRange<256>");
    const auto reply = [&](const std::string& reply_attempt) {
      return "{\"protocolVersion\":2,\"requestId\":\"" + field(pending, "requestId") +
          "\",\"attemptId\":\"" + reply_attempt + "\",\"outcome\":\"value\",\"operation\":\"" +
          field(pending, "operation") + "\",\"capability\":\"" + field(pending, "capability") +
          "\",\"schema\":\"UIntRange<256>\",\"value\":\"" + (name == "cache" ? "1" : "14") + "\"}";
    };
    if (callback_json == "[") {
      const auto crossed = reply(std::string(64, 'c'));
      result = 99;
      assert(noctium_control_resume_typed(control, bytes(crossed), crossed.size(), &result) ==
             NOCTIUM_CONTROL_INVALID_RESPONSE);
      assert(result == 0);
      assert(noctium_control_advance(control, &result) == NOCTIUM_CONTROL_OK);
      assert(take_control(result) == pending);
    } else {
      callback_json += ",";
    }
    callback_json += "\"" + name + "\"";
    const auto matched = reply(attempt);
    assert(noctium_control_resume_typed(control, bytes(matched), matched.size(), &result) ==
           NOCTIUM_CONTROL_OK);
    take_control(result);
  }
  assert(noctium_control_advance(control, &result) == NOCTIUM_CONTROL_OK);
  const auto completed = take_control(result);
  assert(field(completed, "status") == "completed");
  const auto value = field(completed, "result");

  uint64_t proof = 0, private_request = 0;
  with_fresh_entropy([&](const auto* entropy, size_t size) {
    return noctium_native_begin_from_witness(
        bytes(proof_descriptor), proof_descriptor.size(), target, control,
        bytes(parameters), parameters.size(), entropy, size, &proof);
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
            << "],\"crossedCallbackRejected\":true,\"proof\":" << proved << "}\n";
}
