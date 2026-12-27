#include "noctium_native.h"
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iterator>
#include <string>
#include <vector>

static const uint8_t *data(const std::string &text) {
  return reinterpret_cast<const uint8_t *>(text.data());
}

static std::string take(uint64_t token) {
  size_t length = 0, written = 99;
  assert(noctium_native_result_length(token, &length) == NOCTIUM_NATIVE_OK);
  assert(length > 1);
  std::vector<uint8_t> bytes(length, 0xa5);
  assert(noctium_native_result_copy(token, bytes.data(), length - 1, &written) ==
         NOCTIUM_NATIVE_BUFFER_TOO_SMALL);
  assert(written == 0 && bytes[0] == 0xa5);
  assert(noctium_native_result_copy(token, bytes.data(), length, &written) == NOCTIUM_NATIVE_OK);
  assert(written == length);
  assert(noctium_native_result_free(token) == NOCTIUM_NATIVE_OK);
  assert(noctium_native_result_free(token) == NOCTIUM_NATIVE_INVALID_HANDLE);
  return std::string(bytes.begin(), bytes.end());
}

static std::string field(const std::string &json, const std::string &name) {
  const auto found = json.find("\"" + name + "\":");
  assert(found != std::string::npos);
  const auto start = json.find('"', found + name.size() + 3) + 1;
  return json.substr(start, json.find('"', start) - start);
}

static std::string correlation(const std::string &request, const std::string &id) {
  std::string reply = "{\"abiVersion\":1,\"requestId\":\"" + id + "\"";
  for (const std::string name : {"operation", "capability", "schema", "profile"})
    reply += ",\"" + name + "\":\"" + field(request, name) + "\"";
  return reply + "}";
}

static std::string status(uint64_t client) {
  uint64_t result = 0;
  assert(noctium_client_advance(client, &result) == NOCTIUM_NATIVE_OK);
  return take(result);
}

static int32_t resume(uint64_t client, const std::string &metadata, uint64_t reply,
                      uint64_t &result) {
  result = 99;
  return noctium_client_resume(client, data(metadata), metadata.size(), reply, &result);
}

struct Pending {
  uint64_t client = 0, request = 0, failure = 0;
  std::string metadata;
};

static Pending recover(const std::string &descriptor, const std::string &context) {
  const std::string transaction(64, 'f');
  Pending pending;
  assert(noctium_client_recover_checked(data(descriptor), descriptor.size(), data(context),
                                        context.size(), data(transaction), transaction.size(),
                                        &pending.client) == NOCTIUM_NATIVE_OK);
  pending.metadata = status(pending.client);
  assert(field(pending.metadata, "status") == "need_host");
  assert(field(pending.metadata, "operation") == "journal.load.v1");
  assert(noctium_client_request(pending.client, &pending.request) == NOCTIUM_NATIVE_OK);
  assert(noctium_client_service_failure(pending.request, &pending.failure) == NOCTIUM_NATIVE_OK);
  return pending;
}

static void finish(const Pending &pending) {
  const auto metadata = correlation(pending.metadata, field(pending.metadata, "requestId"));
  uint64_t result = 0;
  assert(resume(pending.client, metadata, pending.failure, result) == NOCTIUM_NATIVE_OK);
  const auto step = take(result);
  assert(field(step, "status") == "step_error");
  assert(field(step, "error") == "noctium_client_Persistence");
  assert(resume(pending.client, metadata, pending.failure, result) ==
         NOCTIUM_NATIVE_INVALID_STATE);
  assert(result == 0);
  assert(noctium_client_detach(pending.client) == NOCTIUM_NATIVE_OK);
  assert(noctium_client_detach(pending.client) == NOCTIUM_NATIVE_INVALID_HANDLE);
}

static void refuse_chain_parameters(const std::string &profile) {
  const std::string digest(64, '1');
  const std::string proof = "{\"abiVersion\":1,\"profile\":\"" + profile +
      "\",\"bundleDirectory\":\"/nonexistent\",\"trustedManifestSha256\":\"" + digest +
      "\",\"proofParametersSha256\":\"" + digest + "\",\"k\":9,\"ttl\":2000000000," +
      "\"proofServiceCapability\":\"host.prover\",\"maxResponseBytes\":1048576}";
  const uint8_t bytes[32] = {0};
  uint64_t session = 99;
  assert(noctium_native_begin(data(proof), proof.size(), bytes, 32, bytes, 32, bytes, 32, bytes,
                              32, &session) == NOCTIUM_NATIVE_INVALID_CHAIN_PARAMETERS);
  assert(session == 0);
}

static std::string read(const char *path) {
  std::ifstream file(path);
  assert(file.good());
  return std::string(std::istreambuf_iterator<char>(file), {});
}

int main(int argc, char **argv) {
  assert(argc == 3);
  const auto profile = field(read(argv[1]), "name");
  const auto context = read(argv[2]);
  refuse_chain_parameters(profile);
  const std::string descriptor = "{\"abiVersion\":1,\"policy\":{\"networkId\":\"undeployed\"," +
      std::string("\"genesis\":\"") + std::string(64, '8') +
      "\",\"specVersion\":3000000,\"transactionVersion\":4,\"profile\":\"" + profile +
      "\",\"maxDust\":\"1\"},\"capabilities\":{\"chain\":\"chain\",\"funding\":\"wallet\"," +
      "\"signing\":\"signer\",\"journal\":\"store\"}}";
  const auto first = recover(descriptor, context), second = recover(descriptor, context);
  const auto id = field(first.metadata, "requestId"), other = field(second.metadata, "requestId");
  assert(id != other);
  uint64_t result = 0;
  for (const auto &wrong : {correlation(first.metadata, other), correlation(first.metadata, "0" + id),
                            std::string("{")})
    assert(resume(first.client, wrong, first.failure, result) == NOCTIUM_NATIVE_INVALID_RESPONSE &&
           result == 0);
  assert(resume(first.client, correlation(first.metadata, id), second.failure, result) ==
         NOCTIUM_NATIVE_INVALID_RESPONSE);
  assert(result == 0);
  assert(noctium_client_detach(first.client) == NOCTIUM_NATIVE_INVALID_STATE);
  assert(status(first.client) == first.metadata);
  finish(first);
  finish(second);
  return 0;
}
