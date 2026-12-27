#include "noctium_native.h"
#include <assert.h>
#include <stdint.h>

int main(void) {
  const uint8_t bytes[1] = {0};
  uint64_t token = 99;
  size_t length = 99;
  uint8_t copied = 7;
  assert(noctium_native_begin(NULL, 1, bytes, 1, bytes, 1, bytes, 1, bytes, 1, &token) ==
         NOCTIUM_NATIVE_INVALID_ARGUMENT);
  assert(token == 0);
  assert(noctium_native_begin(NULL, 1, bytes, 1, bytes, 1, bytes, 1, bytes, 1, NULL) ==
         NOCTIUM_NATIVE_INVALID_ARGUMENT);
  token = 99;
  assert(noctium_native_advance(UINT64_MAX, &token) == NOCTIUM_NATIVE_INVALID_HANDLE);
  assert(token == 0);
  assert(noctium_native_result_length(UINT64_MAX, &length) == NOCTIUM_NATIVE_INVALID_HANDLE);
  assert(length == 0);
  length = 99;
  assert(noctium_native_result_copy(UINT64_MAX, &copied, 1, &length) ==
         NOCTIUM_NATIVE_INVALID_HANDLE);
  assert(length == 0 && copied == 7);
  assert(noctium_native_result_free(UINT64_MAX) == NOCTIUM_NATIVE_INVALID_HANDLE);
  assert(noctium_native_private_free(UINT64_MAX) == NOCTIUM_NATIVE_INVALID_HANDLE);
  assert(noctium_native_cancel(UINT64_MAX) == NOCTIUM_NATIVE_INVALID_HANDLE);
  assert(noctium_native_free(UINT64_MAX) == NOCTIUM_NATIVE_INVALID_HANDLE);
  token = 99;
  assert(noctium_client_advance(UINT64_MAX, &token) == NOCTIUM_NATIVE_INVALID_HANDLE);
  assert(token == 0);
  token = 99;
  uint64_t reply = 99;
  assert(noctium_client_request_or_reply(UINT64_MAX, &token, &reply) == NOCTIUM_NATIVE_INVALID_HANDLE);
  assert(token == 0 && reply == 0);
  token = 99;
  assert(noctium_client_service_failure(UINT64_MAX, &token) == NOCTIUM_NATIVE_INVALID_HANDLE);
  assert(token == 0);
  assert(noctium_client_detach(UINT64_MAX) == NOCTIUM_NATIVE_INVALID_HANDLE);
  return 0;
}
