#include "noctium_aggregate.h"

#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <vector>

using Bytes = std::vector<uint8_t>;

static std::string read(const char *path) {
  std::ifstream file(path, std::ios::binary);
  assert(file.good());
  return std::string(std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>());
}

static void assert_schema(const std::string &schema, const std::string &type_id,
                          const std::string &fingerprint) {
  assert(schema.find("\"kind\":\"enum\"") != std::string::npos);
  assert(schema.find("\"id\":\"" + type_id + "\"") != std::string::npos);
  assert(schema.find("\"typeFingerprint\":\"" + fingerprint + "\"") != std::string::npos);
  assert(schema.find("\"name\":\"ShieldedUser\"") != std::string::npos);
  assert(schema.find("\"name\":\"UnshieldedUser\"") != std::string::npos);
  assert(schema.find("\"name\":\"Contract\"") != std::string::npos);
}

static Bytes take(uint64_t token) {
  size_t length = 0;
  assert(noctium_aggregate_buffer_length(token, &length) == NOCTIUM_AGGREGATE_OK);
  assert(length > 0);
  Bytes output(length);
  size_t written = 99;
  assert(noctium_aggregate_buffer_copy(token, output.data(), length, &written) == NOCTIUM_AGGREGATE_OK);
  assert(written == length);
  assert(noctium_aggregate_buffer_free(token) == NOCTIUM_AGGREGATE_OK);
  assert(noctium_aggregate_buffer_free(token) == NOCTIUM_AGGREGATE_INVALID_HANDLE);
  return output;
}

static Bytes encode(const std::string &schema, const std::string &value) {
  uint64_t token = 99;
  const auto status = noctium_aggregate_encode(
      reinterpret_cast<const uint8_t *>(schema.data()), schema.size(),
      reinterpret_cast<const uint8_t *>(value.data()), value.size(), &token);
  assert(status == NOCTIUM_AGGREGATE_OK);
  assert(token != 0);
  return take(token);
}

static std::string decode(const std::string &schema, const Bytes &wire) {
  uint64_t token = 99;
  const auto status = noctium_aggregate_decode(
      reinterpret_cast<const uint8_t *>(schema.data()), schema.size(), wire.data(), wire.size(), &token);
  assert(status == NOCTIUM_AGGREGATE_OK);
  assert(token != 0);
  const Bytes output = take(token);
  return std::string(output.begin(), output.end());
}

static void reject_decode(const std::string &schema, const Bytes &wire) {
  uint64_t token = 99;
  const auto status = noctium_aggregate_decode(
      reinterpret_cast<const uint8_t *>(schema.data()), schema.size(), wire.data(), wire.size(), &token);
  assert(status == NOCTIUM_AGGREGATE_INVALID_ARGUMENT);
  assert(token == 0);
}

static void reject_encode(const std::string &schema, const std::string &value) {
  uint64_t token = 99;
  const auto status = noctium_aggregate_encode(
      reinterpret_cast<const uint8_t *>(schema.data()), schema.size(),
      reinterpret_cast<const uint8_t *>(value.data()), value.size(), &token);
  assert(status == NOCTIUM_AGGREGATE_INVALID_ARGUMENT);
  assert(token == 0);
}

static uint32_t read_u32(const Bytes &wire, size_t offset) {
  assert(offset <= wire.size() && wire.size() - offset >= 4);
  return static_cast<uint32_t>(wire[offset]) |
         static_cast<uint32_t>(wire[offset + 1]) << 8 |
         static_cast<uint32_t>(wire[offset + 2]) << 16 |
         static_cast<uint32_t>(wire[offset + 3]) << 24;
}

static size_t native_leaf_offset(const Bytes &wire) {
  constexpr size_t magic_size = sizeof("noctium:aggregate:value:v1:") - 1;
  assert(wire.size() >= magic_size + 8);
  const uint32_t descriptor_size = read_u32(wire, magic_size);
  const size_t leaf_count_offset = magic_size + 4 + static_cast<size_t>(descriptor_size);
  assert(leaf_count_offset <= wire.size() && wire.size() - leaf_count_offset >= 4);
  assert(read_u32(wire, leaf_count_offset) == 1);
  return leaf_count_offset + 4;
}

static void assert_native_slot(const Bytes &wire, uint8_t ordinal) {
  const size_t offset = native_leaf_offset(wire);
  assert(wire.size() == offset + 32);
  assert(wire[offset] == ordinal);
  for (size_t index = 1; index < 32; ++index) {
    assert(wire[offset + index] == 0);
  }
}

static std::string enum_value(const std::string &type_id, const std::string &variant) {
  return "{\"kind\":\"enum\",\"id\":\"" + type_id + "\",\"variant\":\"" + variant +
         "\",\"fields\":[]}";
}

static void assert_typed_roundtrip(const std::string &decoded, const std::string &type_id,
                                   const std::string &variant) {
  assert(decoded.find("\"kind\":\"enum\"") != std::string::npos);
  assert(decoded.find("\"id\":\"" + type_id + "\"") != std::string::npos);
  assert(decoded.find("\"variant\":\"" + variant + "\"") != std::string::npos);
  assert(decoded.find("\"fields\":[]") != std::string::npos);
}

int main(int argc, char **argv) {
  assert(argc == 3);
  assert(noctium_aggregate_abi_version() == NOCTIUM_AGGREGATE_ABI_VERSION);

  const std::string named_schema = read(argv[1]);
  const std::string other_module_schema = read(argv[2]);
  const std::string named_type = "NamedEnumMembers.RecipientKind";
  const std::string other_module_type = "OtherModule.RecipientKind";
  const std::string named_fingerprint =
      "NoctiumCompositeTypeV1;e30:NamedEnumMembers.RecipientKindNoctiumCompositeLayoutV1;0;1;"
      "E30:NamedEnumMembers.RecipientKind3;V12:ShieldedUser0;V14:UnshieldedUser0;V8:Contract0;";
  const std::string other_module_fingerprint =
      "NoctiumCompositeTypeV1;e25:OtherModule.RecipientKindNoctiumCompositeLayoutV1;0;1;"
      "E25:OtherModule.RecipientKind3;V12:ShieldedUser0;V14:UnshieldedUser0;V8:Contract0;";
  assert_schema(named_schema, named_type, named_fingerprint);
  assert_schema(other_module_schema, other_module_type, other_module_fingerprint);
  assert(named_fingerprint != other_module_fingerprint);

  const Bytes named_shielded = encode(named_schema, enum_value(named_type, "ShieldedUser"));
  const Bytes named_contract = encode(named_schema, enum_value(named_type, "Contract"));
  assert_native_slot(named_shielded, 0);
  assert_native_slot(named_contract, 2);
  assert_typed_roundtrip(decode(named_schema, named_shielded), named_type, "ShieldedUser");
  assert_typed_roundtrip(decode(named_schema, named_contract), named_type, "Contract");

  const Bytes other_module_contract =
      encode(other_module_schema, enum_value(other_module_type, "Contract"));
  assert_native_slot(other_module_contract, 2);
  assert_typed_roundtrip(decode(other_module_schema, other_module_contract), other_module_type,
                         "Contract");
  assert(named_contract != other_module_contract);

  reject_decode(other_module_schema, named_contract);
  reject_decode(named_schema, other_module_contract);
  reject_encode(named_schema, enum_value(other_module_type, "Contract"));

  Bytes invalid_ordinal = named_contract;
  invalid_ordinal[native_leaf_offset(invalid_ordinal)] = 3;
  reject_decode(named_schema, invalid_ordinal);

  std::cout << "Compiler-emitted fieldless enum C aggregate roundtrip and rejection checks passed\n";
}
