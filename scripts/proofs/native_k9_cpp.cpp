#include <noctium_native.h>

#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <string_view>
#include <sys/random.h>

namespace {
void require(bool ok) {
    if (!ok) throw std::runtime_error("PrivateClaim host check failed");
}

std::string read_file(const char* path) {
    std::ifstream input(path, std::ios::binary);
    require(input.good());
    return {std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
}

const uint8_t* bytes(std::string_view value) {
    return reinterpret_cast<const uint8_t*>(value.data());
}

template <typename F> int32_t with_entropy(F invoke) {
    std::array<uint8_t, 32> entropy;
    require(getentropy(entropy.data(), entropy.size()) == 0);
    const auto result = invoke(entropy.data(), entropy.size());
    for (volatile auto& byte : entropy) byte = 0;
    return result;
}

std::string take(uint64_t token) {
    size_t length = 0, written = 0;
    require(noctium_native_result_length(token, &length) == NOCTIUM_NATIVE_OK);
    require(length > 0 && length <= 1048576);
    std::string result(length, '\0');
    require(noctium_native_result_copy(token, reinterpret_cast<uint8_t*>(result.data()),
                                       length, &written) == NOCTIUM_NATIVE_OK);
    require(written == length && noctium_native_result_free(token) == NOCTIUM_NATIVE_OK);
    return result;
}

std::string advance(uint64_t session) {
    uint64_t token = 0;
    require(noctium_native_advance(session, &token) == NOCTIUM_NATIVE_OK);
    return take(token);
}

// Echo only the numeric request ID from the runtime's compact ABI record.
// The host driver checks every field in the request and result separately.
std::string request_id(const std::string& request) {
    const std::string tag = "\"requestId\":";
    const auto pos = request.find(tag);
    require(pos != std::string::npos && request.rfind(tag) == pos);
    const auto first = pos + tag.size();
    const auto end = request.find_first_not_of("0123456789", first);
    require(end != std::string::npos && end > first && end - first <= 20);
    return request.substr(first, end - first);
}
} // namespace

int main(int argc, char** argv) try {
    require(argc == 6);
    const std::string mode(argv[1]);
    require(mode == "prove" || mode == "reject");
    const auto descriptor = read_file(argv[2]);
    auto config = read_file(argv[3]);
    const auto chain = read_file(argv[4]);
    const auto srs = read_file(argv[5]);
    uint64_t session = 99;
    const auto status = with_entropy([&](const uint8_t* entropy, size_t length) {
        return noctium_native_begin(bytes(descriptor), descriptor.size(), bytes(config), config.size(),
                                    bytes(chain), chain.size(), bytes(srs), srs.size(), entropy, length, &session);
    });
    for (volatile auto& byte : config) byte = 0;
    if (mode == "reject") {
        require(status == NOCTIUM_NATIVE_INVALID_ARGUMENT && session == 0);
        std::cout << "NOCTIUM_CPP_K9_INVALID_ARGUMENT\n";
        return 0;
    }
    require(status == NOCTIUM_NATIVE_OK && session != 0);
    const auto request = advance(session);
    const auto id = request_id(request);
    const auto reply = "{\"abiVersion\":1,\"requestId\":" + id +
        ",\"operation\":\"native.prove.v1\",\"capability\":\"host.prover\","
        "\"profile\":\"midnight-ledger-10-zkir-4.0.0-rc.2\"}";
    uint64_t payload = 0, token = 0;
    require(noctium_native_private_request(session, &payload) == NOCTIUM_NATIVE_OK);
    require(with_entropy([&](const uint8_t* entropy, size_t length) {
        return noctium_native_local_prove(payload, entropy, length, &token);
    }) == NOCTIUM_NATIVE_OK);
    auto proof = take(token);
    const auto resume = [&] {
        token = 99;
        return noctium_native_resume(session, bytes(reply), reply.size(), bytes(proof), proof.size(), &token);
    };
    proof.back() ^= 1;
    require(resume() == NOCTIUM_NATIVE_INVALID_RESPONSE && token == 0 && advance(session) == request);
    proof.back() ^= 1;
    require(resume() == NOCTIUM_NATIVE_OK);
    const auto result = take(token);
    require(advance(session) == result);
    require(resume() == NOCTIUM_NATIVE_INVALID_STATE && token == 0);
    require(noctium_native_free(session) == NOCTIUM_NATIVE_OK);
    std::cout << request << '\n' << result << '\n';
    return 0;
} catch (...) {
    return 1;
}
