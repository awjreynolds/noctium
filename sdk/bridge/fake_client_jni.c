#include <jni.h>

#include "fake_client.h"

/* The checks run on one thread, so the environment stays valid until the hook runs. */
static JNIEnv *hook_env;
static jbyteArray hook_target, hook_source;

static void rewrite(void) {
    jsize length = (*hook_env)->GetArrayLength(hook_env, hook_source);
    jbyte *bytes = (*hook_env)->GetByteArrayElements(hook_env, hook_source, NULL);
    if (!bytes) return;
    (*hook_env)->SetByteArrayRegion(hook_env, hook_target, 0, length, bytes);
    (*hook_env)->ReleaseByteArrayElements(hook_env, hook_source, bytes, JNI_ABORT);
    (*hook_env)->DeleteGlobalRef(hook_env, hook_target);
    (*hook_env)->DeleteGlobalRef(hook_env, hook_source);
}

JNIEXPORT void JNICALL Java_org_noctium_sdk_FakeClient_reset(JNIEnv *env, jobject self, jint refusals) {
    (void)env, (void)self;
    noctium_fake_reset(refusals);
}

JNIEXPORT void JNICALL Java_org_noctium_sdk_FakeClient_limitResume(JNIEnv *env, jobject self) {
    (void)env, (void)self;
    noctium_fake_limit_resume();
}

JNIEXPORT void JNICALL Java_org_noctium_sdk_FakeClient_step(JNIEnv *env, jobject self, jstring json) {
    (void)self;
    const char *text = (*env)->GetStringUTFChars(env, json, NULL);
    if (!text) return;
    noctium_fake_step(text);
    (*env)->ReleaseStringUTFChars(env, json, text);
}

JNIEXPORT jstring JNICALL Java_org_noctium_sdk_FakeClient_calls(JNIEnv *env, jobject self) {
    (void)self;
    return (*env)->NewStringUTF(env, noctium_fake_calls());
}

JNIEXPORT void JNICALL Java_org_noctium_sdk_FakeClient_rewriteOnAdvance(
        JNIEnv *env, jobject self, jbyteArray target, jbyteArray source) {
    (void)self;
    hook_env = env;
    hook_target = (*env)->NewGlobalRef(env, target);
    hook_source = (*env)->NewGlobalRef(env, source);
    noctium_fake_on_advance(rewrite);
}
