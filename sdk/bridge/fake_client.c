#include "fake_client.h"

#include <stdarg.h>
#include <stdbool.h>
#include <stdio.h>
#include <string.h>

#include "noctium_control.h"
#include "noctium_native.h"

enum { STEPS = 32, STEP_BYTES = 2048, CALL_BYTES = 8192 };
enum { TARGET = 3, CONTROL = 4, PROOF = 5, CLIENT = 7, ADAPTER = 9, REQUEST = 900, REPLY = 901, RESULT = 1000 };

static char steps[STEPS][STEP_BYTES];
static int step_count, current, refusals;
static bool request_live, reply_live, limit_resume;
static char calls[CALL_BYTES];
static void (*on_advance)(void);

static void record(const char *format, ...) {
    size_t used = strlen(calls);
    va_list arguments;
    va_start(arguments, format);
    vsnprintf(calls + used, sizeof calls - used, format, arguments);
    va_end(arguments);
}

void noctium_fake_reset(int count) {
    step_count = current = 0;
    refusals = count;
    request_live = reply_live = limit_resume = false;
    calls[0] = 0;
    on_advance = NULL;
}

void noctium_fake_step(const char *json) {
    if (step_count < STEPS) snprintf(steps[step_count++], STEP_BYTES, "%s", json);
}

void noctium_fake_on_advance(void (*hook)(void)) { on_advance = hook; }

const char *noctium_fake_calls(void) { return calls; }

/* A result token names one scripted step, so reading a step twice returns the same bytes. */
static int32_t current_step(uint64_t client, uint64_t *result) {
    if (client != CLIENT) return NOCTIUM_NATIVE_INVALID_HANDLE;
    if (current >= step_count) return NOCTIUM_NATIVE_INVALID_STATE;
    *result = RESULT + (uint64_t)current;
    return NOCTIUM_NATIVE_OK;
}

static int32_t next_step(uint64_t client, uint64_t *result) {
    ++current;
    return current_step(client, result);
}

static const char *text(uint64_t token) {
    return token >= RESULT && token < RESULT + (uint64_t)step_count ? steps[token - RESULT] : NULL;
}

int32_t noctium_native_result_length(uint64_t token, size_t *length) {
    const char *value = text(token);
    if (!value) return NOCTIUM_NATIVE_INVALID_HANDLE;
    *length = strlen(value);
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_native_result_copy(uint64_t token, uint8_t *target, size_t capacity, size_t *written) {
    const char *value = text(token);
    if (!value) return NOCTIUM_NATIVE_INVALID_HANDLE;
    if (capacity < strlen(value)) return NOCTIUM_NATIVE_BUFFER_TOO_SMALL;
    *written = strlen(value);
    memcpy(target, value, *written);
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_native_result_free(uint64_t token) {
    return text(token) ? NOCTIUM_NATIVE_OK : NOCTIUM_NATIVE_INVALID_HANDLE;
}

static bool holds(const uint8_t *bytes, size_t length, const char *expected) {
    return length == strlen(expected) && memcmp(bytes, expected, length) == 0;
}

static bool system_bundle(const uint8_t *bytes, size_t length) {
    return holds(bytes, length, "{\"bundleDirectory\":\"/private/tmp/a\"}");
}

static const char *bundle_reason = "";

size_t noctium_native_bundle_reason(uint8_t *out, size_t capacity) {
    size_t length = strlen(bundle_reason);
    if (!out || length > capacity) return 0;
    memcpy(out, bundle_reason, length);
    return length;
}

int32_t noctium_native_check_chain_parameters(const uint8_t *chain_parameters, size_t length) {
    record("check chain parameters\n");
    return holds(chain_parameters, length, "chain") ? NOCTIUM_NATIVE_OK : NOCTIUM_NATIVE_INVALID_CHAIN_PARAMETERS;
}

int32_t noctium_native_witness_target_begin(const uint8_t *descriptor, size_t descriptor_length,
        const uint8_t *state, size_t state_length, const uint8_t *srs, size_t srs_length,
        const uint8_t *entropy, size_t entropy_length, uint64_t *target, uint64_t *result) {
    (void)entropy;
    bundle_reason = holds(descriptor, descriptor_length, "old") ? "invalid_abi" : "";
    record("open target\n");
    if ((!holds(descriptor, descriptor_length, "target") && !system_bundle(descriptor, descriptor_length)) || !holds(state, state_length, "state") ||
        !holds(srs, srs_length, "srs") || entropy_length != 32) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
    *target = TARGET;
    *result = RESULT;
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_native_target_context_free(uint64_t target) {
    return target == TARGET ? NOCTIUM_NATIVE_OK : NOCTIUM_NATIVE_INVALID_HANDLE;
}

int32_t noctium_control_begin_from_native_target(uint64_t target, const uint8_t *plan, size_t plan_length,
        const uint8_t *begin, size_t begin_length, uint64_t *control) {
    record("open witness\n");
    if (target != TARGET) return NOCTIUM_CONTROL_INVALID_HANDLE;
    if (!holds(plan, plan_length, "plan") || !holds(begin, begin_length, "begin"))
        return NOCTIUM_CONTROL_INVALID_ARGUMENT;
    *control = CONTROL;
    return NOCTIUM_CONTROL_OK;
}

int32_t noctium_control_free(uint64_t control) {
    return control == CONTROL ? NOCTIUM_CONTROL_OK : NOCTIUM_CONTROL_INVALID_HANDLE;
}

int32_t noctium_native_begin_from_witness(const uint8_t *descriptor, size_t descriptor_length,
        uint64_t target, uint64_t control, const uint8_t *chain_parameters, size_t chain_parameters_length,
        const uint8_t *srs, size_t srs_length, const uint8_t *entropy, size_t entropy_length, uint64_t *proof) {
    (void)entropy;
    bundle_reason = holds(descriptor, descriptor_length, "old") ? "invalid_abi" : "";
    record("prepare proof\n");
    if (target != TARGET || control != CONTROL) return NOCTIUM_NATIVE_INVALID_HANDLE;
    if (!holds(chain_parameters, chain_parameters_length, "chain")) return NOCTIUM_NATIVE_INVALID_CHAIN_PARAMETERS;
    if (!holds(descriptor, descriptor_length, "descriptor") || !holds(srs, srs_length, "srs") ||
        entropy_length != 32) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
    *proof = PROOF;
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_native_begin(const uint8_t *descriptor, size_t descriptor_length,
        const uint8_t *configuration, size_t configuration_length,
        const uint8_t *chain_parameters, size_t chain_parameters_length, const uint8_t *srs, size_t srs_length,
        const uint8_t *entropy, size_t entropy_length, uint64_t *proof) {
    (void)entropy;
    bundle_reason = holds(descriptor, descriptor_length, "old") ? "invalid_abi" : "";
    if (!holds(chain_parameters, chain_parameters_length, "chain")) return NOCTIUM_NATIVE_INVALID_CHAIN_PARAMETERS;
    if ((!holds(descriptor, descriptor_length, "descriptor") && !system_bundle(descriptor, descriptor_length)) ||
        !holds(configuration, configuration_length, "configuration") ||
        !holds(srs, srs_length, "srs") || entropy_length != 32) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
    *proof = PROOF;
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_native_free(uint64_t proof) {
    return proof == PROOF ? NOCTIUM_NATIVE_OK : NOCTIUM_NATIVE_INVALID_HANDLE;
}

int32_t noctium_native_cancel(uint64_t proof) {
    if (proof != PROOF) return NOCTIUM_NATIVE_INVALID_HANDLE;
    if (refusals > 0) {
        --refusals;
        record("cancel refused\n");
        return NOCTIUM_NATIVE_INVALID_STATE;
    }
    record("cancel\n");
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_client_start(uint64_t proof, uint32_t kind, const uint8_t *descriptor, size_t descriptor_length,
        const uint8_t *setup, size_t setup_length, uint64_t *client) {
    (void)kind, (void)descriptor, (void)descriptor_length, (void)setup, (void)setup_length;
    if (proof != PROOF) return NOCTIUM_NATIVE_INVALID_HANDLE;
    record("start\n");
    *client = CLIENT;
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_client_recover_checked(const uint8_t *descriptor, size_t descriptor_length,
        const uint8_t *context, size_t context_length, const uint8_t *id, size_t id_length, uint64_t *client) {
    if (id_length > 64) return NOCTIUM_NATIVE_LIMIT;
    if (id_length < 64) return NOCTIUM_NATIVE_INVALID_ARGUMENT;
    record("recover %.*s %.*s %.*s\n", (int)descriptor_length, (const char *)descriptor,
        (int)context_length, (const char *)context, (int)id_length, (const char *)id);
    *client = CLIENT;
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_client_command(uint64_t client, const uint8_t *name, size_t length, uint64_t *result) {
    record("command %.*s\n", (int)length, (const char *)name);
    return next_step(client, result);
}

int32_t noctium_client_advance(uint64_t client, uint64_t *result) {
    void (*hook)(void) = on_advance;
    on_advance = NULL;
    if (hook) hook();
    return current_step(client, result);
}

int32_t noctium_client_request(uint64_t client, uint64_t *request) {
    if (client != CLIENT || request_live) return NOCTIUM_NATIVE_INVALID_HANDLE;
    request_live = true;
    *request = REQUEST;
    return NOCTIUM_NATIVE_OK;
}

void noctium_fake_limit_resume(void) { limit_resume = true; }

int32_t noctium_client_request_or_reply(uint64_t client, uint64_t *request, uint64_t *reply) {
    *request = 0;
    *reply = 0;
    if (!reply_live) return noctium_client_request(client, request);
    *reply = REPLY;
    return NOCTIUM_NATIVE_OK;
}

static int32_t reply_with(uint64_t request, uint64_t *reply) {
    if (request != REQUEST || !request_live || reply_live) return NOCTIUM_NATIVE_INVALID_HANDLE;
    reply_live = true;
    *reply = REPLY;
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_localnet_resolve(uint64_t adapter, uint64_t request, uint32_t approve,
        const uint8_t *entropy, size_t length, uint64_t *reply) {
    (void)entropy;
    if (adapter != ADAPTER) return NOCTIUM_NATIVE_INVALID_HANDLE;
    record("resolve approve=%u entropy=%zu\n", approve, length);
    return reply_with(request, reply);
}

int32_t noctium_client_service_failure(uint64_t request, uint64_t *reply) {
    record("failure\n");
    return reply_with(request, reply);
}

int32_t noctium_client_resume(uint64_t client, const uint8_t *metadata, size_t length,
        uint64_t reply, uint64_t *result) {
    if (current < step_count && strstr(steps[current], "\"intentSha256\"")) {
        char json[STEP_BYTES];
        if (length >= sizeof json) return NOCTIUM_NATIVE_LIMIT;
        memcpy(json, metadata, length);
        json[length] = 0;
        if (!strstr(json, "\"intentSha256\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\""))
            return NOCTIUM_NATIVE_INTENT_SHA256_MISMATCH;
    }
    if (reply != REPLY || !reply_live) return NOCTIUM_NATIVE_INVALID_HANDLE;
    if (limit_resume) {
        limit_resume = false;
        return NOCTIUM_NATIVE_LIMIT;
    }
    reply_live = false;
    return next_step(client, result);
}

int32_t noctium_client_service_free(uint64_t token) {
    bool *live = token == REQUEST ? &request_live : token == REPLY ? &reply_live : NULL;
    if (!live || !*live) return NOCTIUM_NATIVE_INVALID_HANDLE;
    *live = false;
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_client_detach(uint64_t client) {
    if (client != CLIENT) return NOCTIUM_NATIVE_INVALID_HANDLE;
    if (refusals > 0) {
        --refusals;
        record("detach refused\n");
        return NOCTIUM_NATIVE_INVALID_STATE;
    }
    record("detach\n");
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_client_transaction(uint64_t client, uint64_t *result) {
    record("read transaction\n");
    return current_step(client, result);
}

int32_t noctium_client_receipt_state(uint64_t client, uint64_t *result) {
    record("read state\n");
    return current_step(client, result);
}

int32_t noctium_localnet_open(const uint8_t *configuration, size_t length,
        const uint8_t *seed, size_t seed_length, uint64_t *adapter) {
    (void)configuration, (void)length, (void)seed, (void)seed_length;
    *adapter = ADAPTER;
    return NOCTIUM_NATIVE_OK;
}

int32_t noctium_localnet_free(uint64_t adapter) {
    return adapter == ADAPTER ? NOCTIUM_NATIVE_OK : NOCTIUM_NATIVE_INVALID_HANDLE;
}
