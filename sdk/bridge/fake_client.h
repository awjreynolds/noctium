/* Scripted native client for bridge tests. It holds no key, proof or network access. */
#ifndef NOCTIUM_FAKE_CLIENT_H
#define NOCTIUM_FAKE_CLIENT_H

/* Start again with an empty script. Refuse the first `refusals` detach or cancel calls. */
void noctium_fake_reset(int refusals);
void noctium_fake_limit_resume(void);
/* Append the JSON step returned after the next command or service reply. */
void noctium_fake_step(const char *json);
/* Run a hook once, inside the next advance call. It can rewrite memory the caller still holds. */
void noctium_fake_on_advance(void (*hook)(void));
/* Read the native calls so far, one per line. */
const char *noctium_fake_calls(void);

#endif
