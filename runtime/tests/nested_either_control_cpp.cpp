#include "noctium_control.h"
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <utility>

static std::string read(const char *path) {
  std::ifstream file(path, std::ios::binary);
  assert(file.good());
  return {std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>()};
}

static std::string take(uint64_t token) {
  size_t length = 0, written = 0;
  assert(noctium_control_result_length(token, &length) == NOCTIUM_CONTROL_OK);
  std::string result(length, '\0');
  assert(noctium_control_result_copy(token, reinterpret_cast<uint8_t *>(result.data()),
                                     result.size(), &written) == NOCTIUM_CONTROL_OK);
  assert(written == result.size());
  assert(noctium_control_result_free(token) == NOCTIUM_CONTROL_OK);
  assert(noctium_control_result_length(token, &length) == NOCTIUM_CONTROL_INVALID_HANDLE);
  return result;
}

static std::string envelope(const std::string &plan, bool is_left, bool is_some,
                            const std::string &value, const std::string &memo) {
  const std::string context =
      R"({"protocolVersion":1,"namespace":"noctium","baseRevision":"r0","attemptId":"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb","capabilities":[{"id":"commit","namespace":"noctium","keyPrefix":"noctium/","operations":["private_state.compare_exchange.v1"]}],"operations":[],"providers":[],"commitCapability":"commit","limits":{"requests":64,"writes":64,"privateBytes":65536}})";
  return R"({"abiVersion":1,"plan":)" + plan + R"(,"inputs":{"isLeft":)" +
         (is_left ? "true" : "false") + R"(,"isSome":)" +
         (is_some ? "true" : "false") + R"(,"value":)" + value +
         R"(,"memo":)" + memo + R"(},"hostContext":)" + context + "}";
}

static std::string expected(bool is_left, bool is_some) {
  std::string json = R"({"abiVersion":1,"result":{"fields":[{"name":"is_left","value":{"kind":"bool","value":@LEFT@}},{"name":"left","value":{"fields":[{"name":"is_some","value":{"kind":"bool","value":@SOME@}},{"name":"value","value":{"kind":"uint","maximum":"255","value":"@VALUE@"}}],"id":"NestedEitherReturn.MaybeUInt8","kind":"struct"}},{"name":"right","value":{"kind":"bytes","values":@BYTES@}}],"id":"NestedEitherReturn.MaybeOrBytes","kind":"struct"},"status":"completed"})";
  const auto replace = [&json](const std::string &name, const std::string &value) {
    const auto position = json.find(name);
    assert(position != std::string::npos);
    json.replace(position, name.size(), value);
  };
  replace("@LEFT@", is_left ? "true" : "false");
  replace("@SOME@", is_left && is_some ? "true" : "false");
  replace("@VALUE@", is_left && is_some ? "255" : "0");
  replace("@BYTES@", is_left ? "[0,0,0,0]" : "[1,2,3,4]");
  return json;
}

static void reject(const std::string &input) {
  uint64_t session = 99;
  assert(noctium_control_begin(reinterpret_cast<const uint8_t *>(input.data()),
                               input.size(), &session) == NOCTIUM_CONTROL_INVALID_ARGUMENT);
  assert(session == 0);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  const auto plan = read(argv[1]);
  const std::string memo = R"({"kind":"bytes","values":[1,2,3,4]})";
  for (const auto &item : {std::pair{true, false}, std::pair{true, true},
                           std::pair{false, true}}) {
    const auto input = envelope(plan, item.first, item.second, "\"255\"", memo);
    uint64_t session = 0;
    assert(noctium_control_begin(reinterpret_cast<const uint8_t *>(input.data()),
                                 input.size(), &session) == NOCTIUM_CONTROL_OK);
    assert(session != 0);
    uint64_t result = 0;
    assert(noctium_control_advance(session, &result) == NOCTIUM_CONTROL_OK);
    assert(take(result) == expected(item.first, item.second));
    assert(noctium_control_free(session) == NOCTIUM_CONTROL_OK);
    assert(noctium_control_free(session) == NOCTIUM_CONTROL_INVALID_HANDLE);
  }
  reject(envelope(plan, true, true, "\"255\"",
                  R"({"kind":"bytes","values":[1,2,3]})"));
  reject(envelope(plan, false, true, "\"256\"", memo));
  std::cout << "nested Either C++ control: 3 exact results, 2 admission rejections, tokens freed\n";
}
