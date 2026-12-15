# PrivateClaim source-model review (2026-12-15)

## Historical comparison at f70f7880

This section records the earlier f70f7880 review. It does not validate the
integrated V2 head, which has its own comparison below.

The fresh export at `f7f6c824` reproduced the previous model pin
`6d9cf8bc7e9d31d242b4cb7dcf3da61cb128c6918d08548c9bd296bab16a7054`.
The fresh export at `f70f7880` is
`a438a564143b83dd5b584a1c15fcae4060e2a8feefcc84cf12529afc9ddfab7e`.
Both use Lean 4.35.0 and lean4export 3.1.0. The target profile remains
`02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093`.

The normalized declaration comparison found 93 additions, 12 removals, and
485 changed records among 6,858 old and 6,939 current declarations. These
counts include reducibility hints and generated names. They do not represent
485 semantic changes. The model grew with paged opaque bindings and raw
Poseidon lane support in the IR and source evaluator.

The PrivateClaim contract source, functional conditions, privacy observer and
release policy remain unchanged. Its entrypoint receives an empty page-binding
list, its state has no published pages, and the fixture keeps raw Poseidon
disabled with a fail-closed oracle. The updated effect lemmas use the context
installed by `Entrypoint.run`. The policy, subject, specification, postcondition
and `PrivacyObligation` keep their existing bodies and types; their exported
reducibility-hint heights each increase by two.

Old and current direct-axiom reports are byte-identical and list only
`propext`, `Classical.choice` and `Quot.sound`. The source audit covers the
functional obligation and successful-only privacy obligation. It does not
establish native preservation, deployed identity or independent policy
approval.

The fresh audit against the updated pin passed with status
`source-functional-and-scoped-privacy-checked`. Its baseline model hash matches
the pin, its proof export hash is
`ea76d0be327ee20976b89d218e4468e14132c988f864652514991894ee8907ce`, and it
rechecked both roles against the same policy with kernel-definitional equality.
The report lists only the three axioms above and keeps
`compiledContractVerified` false. The profile output hashes are
`b2be2263f12c90f0337c6e5c651ca2dae1ca8df78ef90778da6f276ebcfc70c3` (JSON)
and `0c89c220508c013ef5b3691b62c6f7fecb369564efcf540f950346dc2476abd9`
(Markdown).

The existing negative suite passed. Against the clean current model and exact
pin, the stale proof export rejected with
`model_declaration_mismatch: PrivateClaim`; the forged proof rejected with
`forbidden_axiom: PrivateClaimAuditNegative.forbiddenFunctional`. The new
export also rejected with `model_pin_mismatch` when checked against the old
pin.

## Integrated V2 comparison at 7614a6a4

The prior reviewed export at commit `05952d23` reproduces model pin
`a438a564143b83dd5b584a1c15fcae4060e2a8feefcc84cf12529afc9ddfab7e`.
The fresh export at integrated head `7614a6a4951f70145b9c5ca6e1980616ceecfaae`
is `791e94f2ec288ba509154fc0b8da5ff7f3eaf9d91c62d1ae0bfdcc9bbcfe2163`.
Both use Lean 4.35.0 and lean4export 3.1.0. The target profile remains
`02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093`.

The model export comparison resolves Name, Level and Expr references, expands
inductive types, constructors and recursors, then compares declarations by
name. The model export has 6,939 old and 7,019 current declarations, with 83
additions, 3 removals and 144 changed declarations. The proof export has 7,507
old and 7,587 current declarations, with 85 additions, 5 removals and 171
changed declarations. The proof closure includes the model changes, so these
per-export counts are separate and must not be added together.

The model additions cover V2 paged bindings and their evaluator context. The
exported `PrivateClaim` value gains an empty V2 binding list. Its fixture also
uses empty V1 and V2 bindings. The `effects_reject_existing` helper now records
the V2 binding context installed by `Entrypoint.run`. The contract source,
functional conditions, privacy observer and release policy stay unchanged.
`FunctionalObligation` and the functional and privacy proof declarations keep
their exported types and values. The policy, subject, specification,
postcondition and `PrivacyObligation` keep their types and bodies, with only
reducibility-hint changes.

Old and current direct-axiom exports are byte-identical. Both list only
`propext`, `Classical.choice` and `Quot.sound`. The fresh integrated export
rejected against the old `a438…` pin with `model_pin_mismatch`, as expected.

The exact-pin report and profile passed on clean Big Bang head `2819ddda`.
The current model hash is `791e94f2ec288ba509154fc0b8da5ff7f3eaf9d91c62d1ae0bfdcc9bbcfe2163`;
the proof export hash is `36e0337cbbf18da63381f3f80f30663278e4b03f1e7c031e4a109f2b54dfd454`.
The report JSON hash is
`f56a07b211098246f8ff8f71952700838a8b4f7aef133e3ae64d9bb78b113f66`.
The profile JSON and Markdown hashes are
`6f0959c8a5310a62cbd4277d04a0725ba7da8273ee1e37ef55942e31dc0bc5ab`
and `cdbcc579671530c3da251abefcb4d69654d429ccf2963369bac13abd0a069687`.
The wrong-policy, forged-axiom and changed-source negative controls rejected
as expected. The report verifies source functional and successful-only privacy
obligations under the declared policy. It does not establish native
preservation, deployed identity or independent policy approval.
