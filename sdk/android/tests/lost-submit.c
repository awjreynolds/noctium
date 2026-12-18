/* Linked only into the submit-loss instrumentation package. The Kotlin driver
 * arms this hook around one correlated chain.submit.v1 resolution. */
#include <jni.h>
#include "noctium_native.h"

enum stage { READY, ARMED, FAILED, DROPPED, FINISHED };
static _Thread_local enum stage state;

JNIEXPORT jboolean JNICALL Java_org_noctium_sdk_tests_DevelopmentSmoke_submitLoss(
        JNIEnv *env, jobject self, jboolean arm) {
    (void)env;
    (void)self;
    if (arm && state == READY) {
        state = ARMED;
        return JNI_TRUE;
    }
    if (!arm && state == DROPPED) {
        state = FINISHED;
        return JNI_TRUE;
    }
    return JNI_FALSE;
}

extern int32_t __real_noctium_localnet_resolve(
    uint64_t, uint64_t, uint32_t, const uint8_t *, size_t, uint64_t *);

int32_t __wrap_noctium_localnet_resolve(uint64_t adapter, uint64_t request, uint32_t approve,
        const uint8_t *entropy, size_t length, uint64_t *reply) {
    if (state != ARMED) {
        return __real_noctium_localnet_resolve(adapter, request, approve, entropy, length, reply);
    }
    state = FAILED;
    if (approve || entropy || length) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
    int32_t status = __real_noctium_localnet_resolve(adapter, request, 0, NULL, 0, reply);
    if (status != NOCTIUM_NATIVE_OK) return status;
    // A service token is opaque. Only the later matching receipt proves inclusion.
    status = noctium_client_service_free(*reply);
    *reply = 0;
    if (status != NOCTIUM_NATIVE_OK) return status;
    status = noctium_client_service_failure(request, reply);
    if (status == NOCTIUM_NATIVE_OK) state = DROPPED;
    return status;
}
