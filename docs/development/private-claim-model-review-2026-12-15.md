# PrivateClaim source-model review (2026-12-15)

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
