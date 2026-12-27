#ifndef NOCTIUM_NATIVE_H
#define NOCTIUM_NATIVE_H
#include <stddef.h>
#include <stdint.h>
#define NOCTIUM_NATIVE_ABI_VERSION 1u
#ifdef __cplusplus
extern "C" {
#endif
/* Native proof API, phase A of the host binding. Funding, signing, submission and
   journal persistence are outside this API. The control ABI is
   separate. Tokens belong to this ABI and this process only.

   begin receives separate public descriptor, private configuration and public SRS
   byte channels. Descriptor UTF-8 JSON (unknown fields reject):
     {"abiVersion":1,"profile":"<selected profile NAME>",
      "bundleDirectory":"<explicit host-authorized filesystem directory>",
      "trustedManifestSha256":"<independently supplied lowercase SHA256>",
      "proofParametersSha256":"<independently supplied SRS SHA256>",
      "k":9,"ttl":2000000000,"proofServiceCapability":"host.prover",
      "maxResponseBytes":1048576}
   Bundle authentication/key validation and SRS validation precede private parsing.
   A digest authenticates retained bytes. Source certificate authority, native
   implementation/keygen, SRS ceremony relations and service disclosure authority
   require the host's own policy. No network, provider credential or ambient RNG
   is selected by this API. Supply 32 fresh unpredictable secret entropy bytes to
   begin and separately to every local_prove call. Entropy quality stays external.

   advance returns need_proof metadata with requestId, operation native.prove.v1,
   capability, profile, encoding midnight-prove-v2, k, source/SRS identities and
   bounds. Repeated advance returns the same pending request. Scheduling and
   request transport are private host data, outside contract-observer guarantees.
   private_request grants a separate owned token for the witness-bearing official
   /prove payload. Ordinary result access rejects private tokens. The host alone
   authorizes external service transmission and enforces service deadlines.

   resume accepts separate JSON correlation metadata and raw versioned V4 proof:
     {"abiVersion":1,"requestId":<exact uint64>,"operation":"native.prove.v1",
      "capability":"host.prover","profile":"<selected profile NAME>"}
   Wrong/stale/crossed replies reject and retain pending state. Successful resume
   verifies the frozen statement/proof with the retained VK/SRS, attaches native
   ledger V4 proof, rechecks binding and roundtrips serialization inside Rust. Exactly
   one response completes a session. Save intentSha256 with the displayed call
   inputs and deploymentIntentSha256 with the deployment inputs (null when
   absent). Each digest covers the tagged unsealed proved intent, including
   its binding randomness. Result JSON also contains publicIntentHex and
   publicIntentSha256, with intentEncoding=public-pedersen-commitment, funded=false
   and submitted=false. This public native intent projection contains the binding
   commitment, never its private randomness. It is not a funded/sealed transaction.
   The bounded completed session retains its typed private unsealed ProvedIntent
   until free for a later phase-B integration. Phase A exposes no private-intent
   serialization or funding/sealing operation.

   Optional local_prove dispatches the private token to the linked Rust LocalProver
   synchronously, once per session, returning a raw V4 response result token. The
   host then calls resume. External service adapters instead read private bytes
   and supply their raw response to resume. No callback, foreign pointer, stack
   frame or asynchronous future from these phase-A proof functions survives an ABI call.

   cancel revokes pending payload tokens and rejects subsequent resume. Completion
   rejects later cancellation. Free revokes private tokens. Already copied host
   bytes stay under the host's clearing policy. Owned private payload buffers are
   zeroized on revocation/free. No blanket native-allocation wiping is promised.
   Calls running outside the registry lock retain owned Rust data until return.
   Cancellation discards their late completion but does not hard-stop CPU work.
   Hard stop/deadline enforcement requires a host worker policy. In-flight work
   still occupies its resource slot after cancel/free, until its call returns.

   prepare_call opens a session whose advance returns the height, block and call count.
   Its private_request returns the values that the call returns, as a JSON object or
   null. They may be secret. The arguments are private too. Free the session, or take
   it from Rust, to revoke the private tokens. A prepared call cannot be resumed.

   Limits: 8 combined proof sessions, witness target contexts, client sessions and
   composition owner contexts,
   2 live prepare/prove/verification calls, 64 ordinary result
   tokens, 16 private tokens, 1MiB private config/proof/result, 64KiB public
   descriptor/reply metadata, and SRS bytes of the exact size for k, up to k=25.
   The private request carries the prover key, whose size follows from the circuit.
   A request that is larger than the address space of the host returns LIMIT, and
   so does one whose buffer the host cannot reserve. A host that runs out of memory
   elsewhere can still be ended by the system. Real claim
   qualification measured 456374 request / 3852 response / 4433 attached bytes.
   Reaching a bound rejects without an output token. Free tokens after use.

   Inputs must reference the declared readable bytes until return. Output pointers
   and copy buffers must be writable, correctly aligned and non-overlapping.
   Nulls, lengths and token classes are checked. Arbitrary invalid pointers or
   concurrent modification of borrowed foreign memory violate the caller contract.
   Caller-owned copies remain valid after token free. No Rust allocation is freed
   through a foreign allocator. */
enum { NOCTIUM_NATIVE_OK=0, NOCTIUM_NATIVE_INVALID_ARGUMENT=1,
  NOCTIUM_NATIVE_INVALID_HANDLE=2, NOCTIUM_NATIVE_INVALID_STATE=3,
  NOCTIUM_NATIVE_INVALID_RESPONSE=4, NOCTIUM_NATIVE_LIMIT=5,
  NOCTIUM_NATIVE_INTERNAL=6, NOCTIUM_NATIVE_BUFFER_TOO_SMALL=7,
  NOCTIUM_NATIVE_INVALID_CHAIN_PARAMETERS=8,
  NOCTIUM_NATIVE_MISSING_INTENT_SHA256=9,
  NOCTIUM_NATIVE_INTENT_SHA256_MISMATCH=10 };
/* chain_parameters in this file is the chain's current LedgerParameters, in
   tagged Ledger 10 encoding. Read it from the node or indexer that serves the chain on
   which the call will run. The proof fixes the call's gas, so parameters of another
   chain or of an older version make the chain refuse the call. There is no default.
   Empty, malformed or oversized bytes return NOCTIUM_NATIVE_INVALID_CHAIN_PARAMETERS
   before private input is parsed.
   A client that later reads a chain snapshot compares it with these bytes. If anything
   except the fee prices differs, prepare ends with noctium_client_ChainParametersChanged
   before any funding or signing request. Prove the call again with the new bytes. */
/* noctium_native_begin_from_witness takes the parameters after the providers have
   answered. Check them here first, so that no provider is asked for private values
   in a call that cannot be proved. */
int32_t noctium_native_check_chain_parameters(
  const uint8_t *chain_parameters,size_t chain_parameters_len);
/** Immediately after a failed begin, witness_target_begin or begin_from_witness on this
    thread, copy the public bundle code without a terminator. Returns its byte count,
    or zero for no bundle error, a null destination or insufficient capacity. */
size_t noctium_native_bundle_reason(uint8_t *out,size_t capacity);
int32_t noctium_native_prepare_call(
  const uint8_t *descriptor,size_t descriptor_len,
  const uint8_t *arguments,size_t arguments_len,
  const uint8_t *caller_srs,size_t caller_len,
  const uint8_t *callee_srs,size_t callee_len,uint64_t *out_session);
int32_t noctium_native_begin(
  const uint8_t *descriptor,size_t descriptor_len,
  const uint8_t *configuration,size_t configuration_len,
  const uint8_t *chain_parameters,size_t chain_parameters_len,
  const uint8_t *srs,size_t srs_len,
  const uint8_t *coins,size_t coins_len,uint64_t *out_session);
int32_t noctium_native_advance(uint64_t,uint64_t*);
int32_t noctium_native_private_request(uint64_t,uint64_t*);
int32_t noctium_native_resume(uint64_t,const uint8_t*,size_t,const uint8_t*,size_t,uint64_t*);
int32_t noctium_native_local_prove(uint64_t,const uint8_t*,size_t,uint64_t*);
int32_t noctium_native_cancel(uint64_t);
int32_t noctium_native_free(uint64_t);
int32_t noctium_native_result_length(uint64_t,size_t*);
int32_t noctium_native_result_copy(uint64_t,uint8_t*,size_t,size_t*);
int32_t noctium_native_result_free(uint64_t);
int32_t noctium_native_private_length(uint64_t,size_t*);
int32_t noctium_native_private_copy(uint64_t,uint8_t*,size_t,size_t*);
int32_t noctium_native_private_free(uint64_t);

/* Independent owner side of one native contract-call composition. The host supplies
   an authenticated finalized snapshot; this ABI does not contact a ledger.

   Begin descriptor UTF-8 JSON (unknown fields reject):
     {"abiVersion":1,"profile":"<selected profile NAME>",
      "bundleDirectory":"<explicit host-authorized directory>",
      "trustedManifestSha256":"<independently supplied lowercase SHA256>",
      "proofParametersSha256":"<independently supplied SRS SHA256>",
      "k":9,"ttl":2000000000,"networkId":"<ledger network>",
      "contractAddress":"<64 lowercase hex characters>"}
   inputs are a UTF-8 JSON object of private entrypoint inputs. contract_state and
   chain_parameters are exact canonical tagged Ledger 10 ContractState and
   LedgerParameters encodings from one finalized snapshot. proof_parameters are the
   public pinned native SRS bytes. Supply 32 fresh unpredictable entropy bytes.
   The encoded ContractState input has a 2 MiB limit. A representative 1 MiB raw
   OpaqueBytes value across FAB map chunks measured 1,053,037 bytes with tagged state
   metadata. Plan schema and ordinary request/result inputs retain their 1 MiB limits.
   Bundle and SRS pins, profile, k, installed entrypoint, and the encoding of the
   chain parameters are checked before source inputs are parsed. Gas and fee prices
   come from the supplied chain_parameters. The caller authenticates snapshot
   provenance and pairing.
   The output offer token contains canonical public CompositionOffer bytes.

   Prove accepts the exact public composition draft bytes and this owner's slot index.
   The ABI rebuilds the draft against its retained snapshot, checks its TTL against
   begin, and checks the owner's execution, entrypoint, state and commitment against
   the selected slot before producing a detached native proof. Supply 32 fresh entropy
   bytes. Output proof and offer tokens use the result length/copy/free functions above.
   An invalid draft or slot returns INVALID_RESPONSE, leaves output zero and permits
   retry. A successful proof consumes the owner context for further proof calls.
   Free the context after receiving its detached proof. Free during active proving
   returns INVALID_STATE. Offer and proof outputs follow the 1MiB ordinary result cap.

   Inputs must remain immutable and readable until return, outputs writable and
   non-overlapping. Contract state and snapshot provenance remain the host's
   responsibility. Offers expose the compiled plan's public transcript, including
   authorized disclosures. They contain neither the private input map nor its
   communication opening. Errors contain no private input values. */
int32_t noctium_native_composition_owner_begin(
  const uint8_t *descriptor, size_t descriptor_len,
  const uint8_t *inputs, size_t inputs_len,
  const uint8_t *contract_state, size_t contract_state_len,
  const uint8_t *chain_parameters, size_t chain_parameters_len,
  const uint8_t *proof_parameters, size_t proof_parameters_len,
  const uint8_t *coins, size_t coins_len,
  uint64_t *out_owner, uint64_t *out_offer);
int32_t noctium_native_composition_owner_prove(
  uint64_t owner, const uint8_t *draft, size_t draft_len, size_t slot,
  const uint8_t *coins, size_t coins_len, uint64_t *out_proof);
int32_t noctium_native_composition_owner_free(uint64_t owner);

/* Read a bounded JSON page from a public ledger snapshot, or a Merkle path from
   a native Merkle tree snapshot.
   Request UTF-8 JSON (unknown fields reject):
     {"abiVersion":1,"planSha256":"<lowercase SHA-256>",
      "stateSha256":"<lowercase SHA-256>","name":"<state name>",
      "keys":[{"type":"<Noctium scalar type>","value":<canonical JSON>}],
      "offset":0,"limit":32}
   Plan is the exact UTF-8 plan JSON. Snapshot is the exact canonical tagged
   ContractState<Db> serialization. Supply the plan digest independently from a
   verified plan manifest and the state digest from a matching finalized public
   receipt. This function checks both exact byte digests, but the caller remains
   responsible for pairing the plan and snapshot with the right chain provenance.
   No network access occurs. Keep the same snapshot and digests for every page of
   one read. Offsets scan from the beginning of the collection. For a Map
   with scalar values, entries are objects with typed key and value members:
     {"abiVersion":1,"kind":"map","entries":[{"key":"1","value":true}],
      "nextOffset":1}
   Map values with checked composite schemas use canonical record JSON. Aggregate
   records use their schema value shape. Mixed records use named fields. Map
   records with supported key fields use canonical record JSON for the key.
   For a Set, entries are typed member values:
     {"abiVersion":1,"kind":"set","entries":["1"],"nextOffset":1}
   For a scalar List, entries are typed values in head-to-tail order:
     {"abiVersion":1,"kind":"list","entries":["1"],"nextOffset":1}
   List elements with checked composite schemas use the same canonical record JSON.
   Scalar Map keys, ordinary typed record keys, and Set members use stable
   ascending typed order. Numeric values sort numerically, Bool sorts false before
   true, byte values sort lexicographically, and foreign keys sort by canonical
   bytes. Record Map and Set keys sort lexicographically by declared field order.
   Supported record key fields are Native, Bool, UInt and checked fixed-width
   Bytes. Qualified shielded coin Set members return record JSON and sort by
   nonce bytes, color bytes, numeric value, then numeric mtIndex. Use an empty keys
   array for a root collection. To read a nested collection, provide one typed
   key per enclosing Map. The path must resolve to a supported Map, Set, or List. List pages validate each linked node's count and empty sentinel.
   Merkle result JSON has abiVersion, kind, entries, and nextOffset (integer or null).
   Merkle pages also have root and firstFree as decimal strings. The merkleTree kind has
   empty entries. historicMerkleTree entries contain history root digests as
   decimal strings in unspecified order. Use the native result token calls to
   read and free the response.

   For a Merkle path, replace offset and limit with "merklePath":
     {"leaf":{"kind":"field","value":"<canonical Field decimal>"},"index":"3"}
   Omit index to search for a stored match. An index is a decimal UInt64.
   Leaf alternatives are {"kind":"prehashed","value":[<32 bytes>]} and
   {"kind":"structured","schemaJson":"<schema JSON>","valueJson":"<value JSON>"}.
   Curve leaves use the native witness forms jubjubScalar, jubjubPoint, and
   foreign (ZKIR 4.0.0-rc.2), with the same typed values. A fab leaf takes a
   value object with native FAB value atoms and alignment.
   A Merkle path result has abiVersion, kind (merklePath), snapshotRoot,
   candidateRoot, and steps [{sibling,goesLeft}] in leaf-to-root order.
   Digests and siblings are decimal strings. A missing search match has null
   candidateRoot and steps. Equal roots confirm that the indexed path
   reconstructs the snapshot root. Use a search to require a stored match.
   A missing or out-of-capacity indexed branch returns an error.

   Request is limited to 64KiB, plan to 1MiB and the encoded ContractState snapshot
   to 2MiB, 12 path keys,
   offset 0..=1048576, and page size 1..=64. A plan may declare up to 3375 state
   fields, and more return LIMIT. Returned JSON is limited to 1MiB. Errors contain
   no input values.
   A state above the limits of the ledger decoder returns LIMIT. So does a busy
   runtime. Damaged state bytes return INVALID_ARGUMENT. */
int32_t noctium_ledger_collection_page(
  const uint8_t *request, size_t request_len,
  const uint8_t *plan, size_t plan_len,
  const uint8_t *snapshot, size_t snapshot_len,
  uint64_t *out_result);

/* Read one entry from a pinned, canonical Map snapshot.
   Request UTF-8 JSON (unknown fields reject):
     {"abiVersion":1,"planSha256":"<lowercase SHA-256>",
      "stateSha256":"<lowercase SHA-256>","name":"<state name>",
      "keys":[{"type":"<Noctium scalar type>","value":<canonical JSON>}],
      "key":<canonical JSON>}
   The keys array contains only enclosing Map keys, or is empty for a root
   Map. The final key uses the resolved Map declaration for its type. Scalar
   keys use native input JSON. Flat record keys use an object of named fields,
   with one value for every field in the declaration.
   Missing enclosing Maps, invalid keys and malformed selected values return
   an error. A valid final key with no entry returns found:false and null.
   The result token owns copied public JSON:
     {"abiVersion":1,"kind":"mapLookup","found":true,"value":<canonical JSON>}
   Value formats, snapshot provenance and input limits match
   noctium_ledger_collection_page. This getter reads the immutable snapshot
   without contacting or changing the ledger. */
int32_t noctium_ledger_map_lookup(
  const uint8_t *request, size_t request_len,
  const uint8_t *plan, size_t plan_len,
  const uint8_t *snapshot, size_t snapshot_len,
  uint64_t *out_result);

/* Test one member of a pinned root or nested Set snapshot.
   Use the same request fields as noctium_ledger_map_lookup. The keys array
   contains only enclosing Map keys. Key encoding follows the Set declaration.
   The result token owns copied public JSON:
     {"abiVersion":1,"kind":"setMember","member":true}
   A valid key missing from the Set returns member:false. A missing enclosing
   Map, wrong schema, invalid key, or non-null value for the selected key
   returns an error. The snapshot and request limits match the Map lookup. */
int32_t noctium_ledger_set_member(
  const uint8_t *request, size_t request_len,
  const uint8_t *plan, size_t plan_len,
  const uint8_t *snapshot, size_t snapshot_len,
  uint64_t *out_result);

/* Read the optional head of a pinned root or nested List snapshot.
   Request UTF-8 JSON (unknown fields reject):
     {"abiVersion":1,"planSha256":"<lowercase SHA-256>",
      "stateSha256":"<lowercase SHA-256>","name":"<state name>",
      "keys":[{"type":"<Noctium scalar type>","value":<canonical JSON>}]}
   The keys array contains only enclosing Map keys. Use an empty array for
   a root List. The reader uses the same node and element validation as
   noctium_ledger_collection_page.
   A valid empty List returns found:false and null. An absent enclosing
   Map, wrong schema or malformed list returns an error. The result token
   owns copied public JSON:
     {"abiVersion":1,"kind":"listHead","found":true,"value":<canonical JSON>}
   Value formats, snapshot provenance and input limits match
   noctium_ledger_collection_page. */
int32_t noctium_ledger_list_head(
  const uint8_t *request, size_t request_len,
  const uint8_t *plan, size_t plan_len,
  const uint8_t *snapshot, size_t snapshot_len,
  uint64_t *out_result);

/* Read the size of a pinned root or nested Map, Set, or List.
   Use the same request fields and limits as noctium_ledger_list_head.
   Map and Set sizes come from the selected native container. List size
   validates the linked nodes, elements, and empty sentinel.
   The result token owns copied public JSON:
     {"abiVersion":1,"kind":"collectionSize","collection":"map","size":"2"}
   Collection is map, set, or list. Size uses UInt64 decimal. A missing
   enclosing Map, unsupported collection or malformed List returns an error. */
int32_t noctium_ledger_collection_size(
  const uint8_t *request, size_t request_len,
  const uint8_t *plan, size_t plan_len,
  const uint8_t *snapshot, size_t snapshot_len,
  uint64_t *out_result);

/* Read a typed root Cell from a pinned contract-state snapshot.
   Use the same request fields and limits as noctium_ledger_counter_get,
   with an empty keys array. The declaration supplies the value type and
   FAB alignment. The result token owns copied public JSON:
     {"abiVersion":1,"kind":"cell","value":"17"}
   The value uses native scalar JSON or the checked record encoding.
   Wrong state kinds, invalid encodings, and mismatched pins return an
   error. Use the native result token calls to read and free the response. */
int32_t noctium_ledger_cell_get(
  const uint8_t *request, size_t request_len,
  const uint8_t *plan, size_t plan_len,
  const uint8_t *snapshot, size_t snapshot_len,
  uint64_t *out_result);

/* Read one UInt64 Counter from a pinned, canonical contract-state snapshot.
   Request UTF-8 JSON (unknown fields reject):
     {"abiVersion":1,"planSha256":"<lowercase SHA-256>",
      "stateSha256":"<lowercase SHA-256>","name":"<state name>",
      "keys":[{"type":"<Noctium scalar type>","value":<canonical JSON>}]}
   Plan and snapshot use the exact byte encodings and caller-supplied digest
   provenance described for noctium_ledger_collection_page. Use an empty keys
   array for a root Counter. For a Counter nested under Maps, provide one typed
   key for each enclosing Map. The resolved declaration and stored value must
   both use the Counter schema and canonical UInt64 storage alignment.
   On success, out_result owns a copied JSON result under the native result
   handle API: {"abiVersion":1,"kind":"counter","value":"<UInt64>"}.
   Request, plan and snapshot limits match noctium_ledger_collection_page.
   This getter reads the supplied immutable snapshot and does not contact or
   mutate the ledger. */
int32_t noctium_ledger_counter_get(
  const uint8_t *request, size_t request_len,
  const uint8_t *plan, size_t plan_len,
  const uint8_t *snapshot, size_t snapshot_len,
  uint64_t *out_result);


/* Typed source witness handoff, additive to phase A. Prepare a target before source
   providers run. The helper authenticates the selected bundle and SRS, reads only
   private initial contract state, creates the deployment nonce once, and retains
   the exact deployment under an opaque process-local context token. Private state
   JSON is strict: {"state":{...}}. The ordinary result reports the frozen address
   and entrypoint. Control begins through noctium_control_begin_from_native_target
   using this token and the exact retained witness.control.json bytes.

   Target descriptor: {"abiVersion":1,"profile":"<profile>",
     "bundleDirectory":"<selected bundle>","trustedManifestSha256":"<pin>",
     "proofParametersSha256":"<SRS pin>","k":9,"ttl":2000000000}.
   Target preparation validates bundle and SRS before reading state. Supply 32 fresh
   entropy bytes. The target context is one-use and must be freed if abandoned.
   During synchronous proof preparation, target free returns INVALID_STATE while
   the native registry reserves that context; retry free after the call returns.

   begin_from_witness accepts no circuit-input map or arbitrary Runtime. It obtains
   all canonical original inputs and ordered witness leaves from the completed
   Control session, builds Config.inputs inside Rust, prepares against the retained
   exact deployment, and consumes Control plus target only after every proof input
   and target check passes. Pre-take validation failures retain a completed Control
   session and target for retry. If Control is canceled or freed during preparation,
   the target reservation is released and a fresh Control invocation is required.
   Once take succeeds, canceling the proof session drops its owned source Runtime.
   The proof descriptor omits bundleDirectory,
   since the target context pins the selected bundle:
     {"abiVersion":1,"profile":"<profile>",
      "trustedManifestSha256":"<same pin>","proofParametersSha256":"<SRS pin>",
      "k":9,"ttl":2000000000,"proofServiceCapability":"host.prover",
      "maxResponseBytes":1048576}.
   The source Runtime remains owned by the completed proof session. Deployment
   client start uses the existing fresh Setup path and leaves source writes untouched.
   `noctium_client_start_from_witness` consumes the exact source Runtime for the
   proved CALL and persists its typed recovery envelope through the existing SDK60
   journal, finality and CAS lifecycle. */
int32_t noctium_native_witness_target_begin(const uint8_t*,size_t,
  const uint8_t*,size_t,const uint8_t*,size_t,const uint8_t*,size_t,
  uint64_t*,uint64_t*);
int32_t noctium_native_target_context_free(uint64_t);
int32_t noctium_native_begin_from_witness(
  const uint8_t *descriptor,size_t descriptor_len,
  uint64_t target,uint64_t control,
  const uint8_t *chain_parameters,size_t chain_parameters_len,
  const uint8_t *srs,size_t srs_len,
  const uint8_t *coins,size_t coins_len,uint64_t *out_session);

/* Multi-entry native contract execution. A target authenticates every selected
   operation bundle and binds their complete operation map to one deployment.
   It retains an opaque current-state token only after SDK60 verifies finalized
   receipt state and durable private-state CAS. It accepts no caller-supplied state
   bytes. Free target and state handles when finished.

   Target descriptor UTF-8 JSON (unknown fields reject):
     {"abiVersion":1,"profile":"<selected profile NAME>","ttl":2000000000,
      "journalDirectory":"<absolute host-authorized SDK60 journal directory>",
      "operations":[{"bundleDirectory":"<explicit directory>",
        "trustedManifestSha256":"<independent lowercase SHA-256>"}, ...]}
   Every contract operation must appear exactly once. The payloads of one
   operation may total 1 GiB without its prover key. The circuit fixes the size
   of that key. Private initial state is the existing strict {"state":{...}}
   JSON. Target result metadata includes contractAddress and the ordered
   operation names. Supply fresh 32-byte host entropy.

   target_restore takes the same descriptor, state and entropy, plus the exact
   durable deployment attempt ID. It restores the original address from the
   host-authorized DirectoryJournal before registering the target.
   Wrap the target descriptor as {"target":<target descriptor>,
   "client":<client descriptor>,"transactionId":"<deployment transaction ID>",
   "contractAddress":"<deployment address>"}. Rust checks the full client policy,
   transaction ID and address against the same record before registration.
   The checked wrapper accepts optional "stagedVerifier":{
     "prior":{"bundleDirectory":"<explicit directory>",
       "trustedManifestSha256":"<independent lowercase SHA-256>"},
     "bootstrapKeyHex":"<canonical lowercase hex tagged Schnorr verifying key>"}.
   call_recover_checked takes the restored target, a separate interrupted call
   attempt ID, its expected transaction ID, an SDK60
   client descriptor and its private hostContext JSON. It recovers through the
   same journal and revalidates that attempt ID against the context.

   deployment_start chooses one authenticated operation name for the SDK60
   deployment binding and accepts the existing client descriptor plus private
   setup JSON. It starts the retained operation-map deployment once.

   contract_state_take returns an opaque state only after finality, receipt
   verification, journal durability and successful private CAS. Each bound
   client issues at most one state token. Repeated extraction returns
   INVALID_STATE. The token is consumed by a successful contract_call_start.
   Failed validation or proof/client startup leaves the token available to retry.

   contract_call_start descriptor UTF-8 JSON (unknown fields reject):
     {"abiVersion":1,"operation":"firstUpdate","k":9,"ttl":2000000000,
      "proofParametersSha256":"<independent SRS SHA-256>"}
   SRS bytes, private scalar input object, entropy, client descriptor and setup
   use separate length-bounded channels. This direct route supports scalar
   entrypoints without a WitnessControl sidecar. Sidecar entrypoints use the
   typed witness front door. The local proof is verified and bound before the
   SDK60 client starts. State is borrowed through every failure path and consumed
   only after successful bound client startup. No receipt, state or proof claim is
   accepted from the host.

   Each byte channel is bounded, immutable and caller-owned until return. Private
   maps and local proof responses are cleared by Rust on drop. DirectoryJournal
   recovery requires feature localnet and otherwise returns INVALID_STATE. */
int32_t noctium_native_contract_target_begin(
  const uint8_t *descriptor,size_t descriptor_len,
  const uint8_t *state_config,size_t state_config_len,
  const uint8_t *coins,size_t coins_len,
  uint64_t *out_target,uint64_t *out_metadata);
int32_t noctium_native_contract_target_restore(
  const uint8_t *descriptor,size_t descriptor_len,
  const uint8_t *state_config,size_t state_config_len,
  const uint8_t *coins,size_t coins_len,
  const uint8_t *deployment_attempt_id,size_t deployment_attempt_id_len,
  uint64_t *out_target,uint64_t *out_metadata);
int32_t noctium_native_contract_target_free(uint64_t target);
/* Make every operation's prover and verifier key again from its circuit and compare
   both with the pinned bundles. A deployment and a verifier replacement return
   INVALID_STATE until this succeeds on the same target. A host that only calls an
   existing contract does not need it: calls compare with the deployed verifier.
   Descriptor: {"abiVersion":1,"k":15,"proofParametersSha256":"<independent SRS SHA-256>"}.
   Parameters for the largest circuit of the contract serve the smaller ones. A key
   made from another circuit is INVALID_ARGUMENT and leaves the target unchecked. */
int32_t noctium_native_contract_target_check_keys(
  uint64_t target,const uint8_t *descriptor,size_t descriptor_len,
  const uint8_t *srs,size_t srs_len);
int32_t noctium_client_contract_deployment_start(
  uint64_t target,const uint8_t *operation,size_t operation_len,
  const uint8_t *client_descriptor,size_t client_descriptor_len,
  const uint8_t *setup,size_t setup_len,uint64_t *out_client);
int32_t noctium_native_contract_state_take(uint64_t client,uint64_t *out_state);
int32_t noctium_native_contract_state_free(uint64_t state);
/* Sidecar-enabled operation path. It executes the authenticated WitnessControl
   artifact through the typed source interpreter, keeps the exact state token in
   one opaque witness handle, and never calls Node or a second execution engine.

   call_descriptor uses the same UTF-8 JSON shape as contract_call_start:
     {"abiVersion":1,"operation":"advance","k":9,"ttl":2000000000,
      "proofParametersSha256":"<independent SRS SHA-256>"}
   inputs is a UTF-8 JSON object containing the Lean entrypoint arguments.
   host_context is the typed provider context accepted by the native control ABI.
   SRS validation, operation binding and the current state check run before source
   arguments are admitted. `coins` must contain 32 bytes. Source begin currently
   makes no random draws from this channel.

   advance returns an ordinary result token containing only status. A need_host
   status also carries requestId, attemptId, operation, capability and schema.
   The private callback arguments are available only from private_request and the
   native private buffer functions. resume accepts the exact typed V2 response:
     {"protocolVersion":2,"requestId":"...","attemptId":"...",
      "outcome":"value","operation":"...","capability":"...",
      "schema":"...","value":<typed value>}
   Invalid replies retain the pending callback. Accepted replies revoke copied
   private request tokens. Call advance again to obtain the next callback or the
   completed status. Status and callback metadata are host scheduling data, not
   contract outputs.

   witness_start prepares the completed call, proves it with the linked local
   prover, and starts the SDK60 native call client without setup JSON. Fresh
   32-byte entropy is required. Ordinary proof or client errors preserve the
   witness at its retryable phase. Successful startup consumes the witness handle.
   cancel consumes an unprepared witness and returns the same current state in a
   new state token. Once proof preparation succeeds, cancellation cannot return
   state. Freeing an active handle discards its owned state, so cancel first when
   the state must be reused. Free revokes private tokens in either case. */
int32_t noctium_native_contract_witness_begin(
  uint64_t target,uint64_t state,
  const uint8_t *call_descriptor,size_t call_descriptor_len,
  const uint8_t *inputs,size_t inputs_len,
  const uint8_t *host_context,size_t host_context_len,
  const uint8_t *chain_parameters,size_t chain_parameters_len,
  const uint8_t *srs,size_t srs_len,
  const uint8_t *coins,size_t coins_len,uint64_t *out_witness);
int32_t noctium_native_contract_witness_advance(uint64_t witness,uint64_t *out_result);
int32_t noctium_native_contract_witness_private_request(uint64_t witness,uint64_t *out_private);
int32_t noctium_native_contract_witness_resume(
  uint64_t witness,const uint8_t *typed_response,size_t typed_response_len,
  uint64_t *out_result);
/* Prove a completed witness and return its declared call outputs as a private
   application JSON token. Fresh 32-byte entropy is required for the first proof.
   After proof, witness_advance returns intentSha256 alongside completed.
   Repeated reads return separate owned tokens without reproving. Tokens are
   revoked by witness_start or witness_free. This does not submit the call. */
int32_t noctium_native_contract_witness_prove_result(
  uint64_t witness,const uint8_t *coins,size_t coins_len,uint64_t *out_private);
int32_t noctium_client_contract_witness_start(
  uint64_t witness,const uint8_t *client_descriptor,size_t client_descriptor_len,
  const uint8_t *coins,size_t coins_len,uint64_t *out_client);
int32_t noctium_native_contract_witness_cancel(uint64_t witness,uint64_t *out_state);
int32_t noctium_native_contract_witness_free(uint64_t witness);
int32_t noctium_client_contract_call_start(
  uint64_t target,uint64_t state,
  const uint8_t *call_descriptor,size_t call_descriptor_len,
  const uint8_t *inputs,size_t inputs_len,
  const uint8_t *chain_parameters,size_t chain_parameters_len,
  const uint8_t *srs,size_t srs_len,
  const uint8_t *coins,size_t coins_len,
  const uint8_t *client_descriptor,size_t client_descriptor_len,
  const uint8_t *setup,size_t setup_len,uint64_t *out_client);

/* Bind recovery to the checkpoint's 64-byte lowercase hex Call transaction ID. */
int32_t noctium_native_contract_call_recover_checked(
  uint64_t target,
  const uint8_t *call_attempt_id,size_t call_attempt_id_len,
  const uint8_t *transaction_id,size_t transaction_id_len,
  const uint8_t *client_descriptor,size_t client_descriptor_len,
  const uint8_t *host_context,size_t host_context_len,uint64_t *out_client);

/* Recover a maintenance attempt bound to the checkpoint's 64-byte lowercase
   hex maintenance transaction ID. */
int32_t noctium_native_contract_maintenance_recover_checked(
  uint64_t target,
  const uint8_t *maintenance_attempt_id,size_t maintenance_attempt_id_len,
  const uint8_t *transaction_id,size_t transaction_id_len,
  const uint8_t *client_descriptor,size_t client_descriptor_len,
  const uint8_t *host_context,size_t host_context_len,uint64_t *out_client);

/* Open a submit-only client for a prepared maintenance attempt bound to the
   checkpoint's 64-byte lowercase hex maintenance transaction ID. Use the
   returned client handle to submit the stored transaction. */
int32_t noctium_native_contract_maintenance_submit_prepared_checked(
  uint64_t target,
  const uint8_t *maintenance_attempt_id,size_t maintenance_attempt_id_len,
  const uint8_t *transaction_id,size_t transaction_id_len,
  const uint8_t *client_descriptor,size_t client_descriptor_len,
  const uint8_t *host_context,size_t host_context_len,uint64_t *out_client);

/* Describe an unsigned maintenance update for the exact held contract state.
   Request: {"abiVersion":1,"ttl":<seconds>,"action":{"kind":"lock"}} or
   {"kind":"replaceVerifier","operation":"<name>"}. The public JSON result has
   the address, counter, state and verifier digests, authority key and the bytes
   to sign. The signature covers only the address, updates and counter. The state
   digests, verifier changes and TTL are for information. A call can change the
   contract data without moving the counter, and the signature still applies.
   The TTL is not an expiry: a holder can reuse the signature with a new TTL
   until the counter moves.
   The state token stays with the caller. */
int32_t noctium_native_contract_maintenance_propose(
  uint64_t target,uint64_t state,
  const uint8_t *request,size_t request_len,uint64_t *out_result);

/* Start a maintenance client from the owner's canonical tagged Schnorr
   signature over the proposal's signing bytes. Rust derives the update again
   from the held state. Success consumes the state token. A refused signature
   leaves the token with the caller. Entropy is 32 fresh bytes. */
int32_t noctium_client_contract_maintenance_start(
  uint64_t target,uint64_t state,
  const uint8_t *request,size_t request_len,
  const uint8_t *signature,size_t signature_len,
  const uint8_t *client_descriptor,size_t client_descriptor_len,
  const uint8_t *setup,size_t setup_len,
  const uint8_t *entropy,size_t entropy_len,uint64_t *out_client);

/* Phase B: explicit pull/resume SDK60 client extension. Existing phase-A calls
   above keep their original behavior. Only Rust-owned futures/objects survive
   calls. No foreign callback, stack frame or buffer is retained.

   Today a client attempt can be completed only on the local development net, with a
   library built with feature localnet. A host cannot give the client its own snapshot,
   funding, signature, submission, observation or journal reply, so it cannot keep the
   private journal in its own store. Without that feature service_failure is the only
   reply, so prepare and recovery end at their first request.

   start accepts source proof session, kind 0=exact retained deployment or 1=call,
   public descriptor, and separate private setup. Each source kind starts once.
   Descriptor: {"abiVersion":1,"policy":{"networkId":"undeployed",
     "genesis":"<independent genesis>","specVersion":3000000,
     "transactionVersion":4,"profile":"<selected profile>",
     "maxDust":"10000000000000000000000"},
     "capabilities":{"chain":"dev.chain","funding":"dev.wallet",
                     "signing":"dev.approval","journal":"dev.store"}}
   New u64 identities and u128 budgets use canonical decimal JSON strings or
   opaque uint64_t handles. Phase A numeric requestId remains unchanged.
   Private setup: {"hostContext":<existing host protocol context>,
                   "stages":[<existing private_state.stage.v1 records>]}
   Target address/entrypoint derive from the retained typed native objects.
   Stages are host integration state, with no new source-effect proof claim.

   command is prepare, submit, observe, commit, cancel, deadline, reload or discard.
   advance/resume return need_host metadata or an owned step result. Every host
   request binds requestId (string), operation, capability, schema and profile.
   request_or_reply needs distinct outputs. On success exactly one is nonzero.
   Dispatch only for out_request. Pass out_reply directly to resume, including
   after LIMIT.
   request returns a typed opaque request token. Checked service replies come
   from noctium_localnet_resolve only; claimed receipt JSON is never
   accepted. resume accepts the exact metadata fields plus that reply token.
   Wrong/stale/crossed/duplicate/class-mismatched replies reject before mutation.
   service_failure reports a host failure, never finalized rejection evidence.
   Funding/signing remain explicit host approvals/capabilities. SDK60 validates
   the unchanged contract intent, native proof, fees, sealed transaction, applied
   state, receipt and journal correlation inside the library. Funding and signing
   requests carry the public fields entrypoint (string or null), networkId (string)
   and maxDust (canonical decimal string). Both require intentSha256, the
   64 lowercase hex digits from the matching proof result. For a standalone
   client, save intentSha256 from the ready result before prepare. Compare
   before calling noctium_localnet_resolve. Include intentSha256 in the
   correlation JSON for noctium_client_resume, even on service failure.
   Missing or null returns NOCTIUM_NATIVE_MISSING_INTENT_SHA256 (9).
   A different value returns NOCTIUM_NATIVE_INTENT_SHA256_MISMATCH (10).
   Both leave the reply and pending request live for retry.
   Rust checks the fee budget and current ledger rules before signing. A call
   proved on a contract state that has changed since fails with
   noctium_client_StaleState before any funding or signing request. Load the state
   again and prove a new call. A call proved with other chain parameters than the
   snapshot holds fails with noctium_client_ChainParametersChanged at the same point.
   noctium_client_OutsideTimeToDismiss means work before fee collection exceeds the
   ledger time limit for this transaction size. Split the call into smaller calls.
   noctium_client_start and noctium_client_start_from_witness compare the chain with the initial state of the
   session's own deployment, so they also refuse a contract that is not deployed.
   They cannot succeed after any change. Use noctium_client_contract_call_start or
   noctium_client_contract_witness_start with a current state token then.

   noctium_client_recover_checked takes the public descriptor, the private
   hostContext and the transaction ID that the caller saved outside the journal.
   It loads the current full record and revision through journal.load.v1.
   It never imports an unchecked BoundTransaction or rebuilds a funded identity.
   Recovery requires finalized re-observation before private CAS. reload repeats
   that trusted recovery path for a live attempt after lost acknowledgements.
   noctium_client_NoRecord means that the journal was read and holds no such
   record. noctium_client_Persistence covers every other journal failure.
   After reload reports noctium_client_NoRecord, discard releases a locally
   prepared attempt only if no journal write ever started. Then call detach.
   Durable storage/version-CAS/idempotency truth is the host store capability.

   Preparing/funding/signing supports cancellation. Once submit starts, do not
   drop unresolved persist/broadcast/CAS work: finish the current method through
   its host replies or explicit failure, then use SDK60 deadline/recovery.
   Cancellation after submission rejects. Unknown broadcast stays Uncertain.
   A refused resubmission is also Uncertain, because an earlier broadcast can still
   land. Only finalized evidence ends such an attempt. The localnet adapter ends
   it with phase Rejected when it read every finalized block after the snapshot up to
   the first one that is more than 30 seconds past the intent's time to live, and no
   block holds the attempt. The ledger itself allows no tolerance.
   noctium_client_IncludedElsewhere from observe means that another transaction
   carried this intent into a finalized block. The attempt can never land again,
   but the call may have failed there. Read the contract state before deciding
   what to do. No private write is committed.
   noctium_client_StateSuperseded from observe means that this transaction is
   finalized and applied in full, but another transaction changed the contract after
   the call's snapshot, up to the end of this block. The call took effect, so do not
   repeat it. No private write is committed. Keep the journal record, because it
   holds the private values. Read the contract state and reconcile them yourself.
   noctium_client_FailedInPart from observe means that this transaction is
   finalized and its fallible part failed. The fee and everything before the
   checkpoint already took effect, including token movements. No private write is
   committed. Do not repeat the call blindly. The step has the boolean field
   guaranteedPartApplied. true means that something besides the fee took effect.
   After any of these three codes, submit fails with noctium_client_State, also
   after reload.
   detach refuses live work or a bound record lacking a current durable ack. An
   observation without a journal write keeps the earlier acknowledgement.
   Each command has its own budget of 1024 host requests.
   On slot exhaustion retry command or advance when capacity returns. LIMIT from
   resume leaves the service reply with the client. The service may already have
   submitted a transaction or written the journal or private state. Retry resume
   with the same metadata and token. Never dispatch the service again. Even
   service_free cannot discard this reply before consumption or client revocation.
   A failed cancellation/deadline persist retains Cancelled but undurable state.
   Retry the same cancel/deadline to obtain its durable acknowledgement. No
   rebroadcast is permitted from Cancelled. CAS completion requires durable
   terminal receipt before runtime acknowledgement.
   Service work stays counted after source/session cancellation until its call
   returns. Hard CPU/transport stop remains host worker/deadline policy.

   Phase-B private_request returns a separate zeroized buffer of native private
   bytes (up to SDK60's 32MiB recovery-record bound). Ordinary token functions
   reject private buffers. transaction returns sealed public bytes (max4MiB).
   receipt_state returns full checked public state (max2MiB). Step metadata is
   private host transport, not a contract observation. Free service/result tokens.
   No blanket native-allocation zeroization is promised. */
int32_t noctium_client_start(uint64_t,uint32_t,const uint8_t*,size_t,const uint8_t*,size_t,uint64_t*);
int32_t noctium_client_start_from_witness(uint64_t,const uint8_t*,size_t,uint64_t*);
/* Recover only the 64-byte lowercase hex transaction ID that the caller saved
   outside the journal. A malformed ID returns INVALID_ARGUMENT and a longer one
   LIMIT. The first host request is journal.load.v1. A record with any other
   transaction ends that step with noctium_client_Identity. A record for another
   network policy ends it with noctium_client_Network, and one half of a composed
   pair with noctium_client_Persistence. Every later command except reload then
   fails. */
int32_t noctium_client_recover_checked(
  const uint8_t *descriptor,size_t descriptor_len,
  const uint8_t *context,size_t context_len,
  const uint8_t *transaction_id,size_t transaction_id_len,uint64_t *out_client);
/* command, advance and resume return the step of the current command. A step with
   status step_done is not always a success, so checking only for step_error is not
   enough. Read phase as well. The journal holds that phase only when
   durableAcknowledged is true, which it is not yet after prepare.

   Phases in a step:
     Prepared: The attempt was never sent. Submit or cancel it.
     Submitted: The chain may hold the attempt, now or later. Observe again. Do not
       send a replacement.
     Uncertain: The result of the broadcast is unknown. The attempt may still land.
       Observe again. Do not send a replacement.
     AwaitingCas: The transaction is finalized and took effect. The private write is
       still staged. Send commit. A recovered client must observe again first.
     PartiallyAccepted: The fee and everything before the checkpoint took effect. The
       rest did not. No private write is committed. Do not repeat the call blindly.
       Read the contract state and the balances.
     Committed: The transaction took effect and its private write is stored.
     Conflicted: The transaction took effect, but its private write lost, because the
       private store held another revision. Never repeat the call. privateCommitted
       is false. Keep the journal record, because it holds the staged private values.
       Read the contract state and reconcile the private state yourself.
     Rejected: The attempt can never land. After submit, the chain adapter reported that
       no node can have taken the first broadcast. After observe, its time to live
       passed and a complete scan of the finalized chain did not find it. Prove a new
       call if it is still needed.
     Cancelled: The attempt was cancelled before it was sent. It is over.
     Failed: The client could not read its own attempt. Treat it as Uncertain and
       reload it.
     Open: Never reported, because every attempt here has a bound transaction.

   Phases with step_done, by command:
     prepare: Prepared, or Cancelled when a cancel arrived during prepare.
     submit: Submitted, Uncertain or Rejected.
     observe: Submitted, Uncertain or AwaitingCas while no final result was read.
       AwaitingCas, PartiallyAccepted or Rejected after one. Committed or Conflicted
       when commit had already ended the attempt.
     commit: Committed or Conflicted. Conflicted is no step_error.
     cancel: Cancelled.
     deadline: None. It ends with step_error and noctium_client_Deadline, with phase
       Cancelled or Uncertain.
     reload, and the first step of a recovered client: Every phase above except
       Failed and Open. */
int32_t noctium_client_command(uint64_t,const uint8_t*,size_t,uint64_t*);
/* Returns the same steps as command, so step_done can carry each phase listed there,
   also Conflicted. */
int32_t noctium_client_advance(uint64_t,uint64_t*);
int32_t noctium_client_request(uint64_t,uint64_t*);
int32_t noctium_client_request_or_reply(uint64_t client,uint64_t *out_request,uint64_t *out_reply);
/* Returns the same steps as command, so step_done can carry each phase listed there,
   also Conflicted after the last reply to a commit. */
int32_t noctium_client_resume(uint64_t,const uint8_t*,size_t,uint64_t,uint64_t*);
int32_t noctium_client_service_failure(uint64_t,uint64_t*);
int32_t noctium_client_private_request(uint64_t,uint64_t*);
int32_t noctium_client_service_free(uint64_t);
int32_t noctium_client_detach(uint64_t);
int32_t noctium_client_transaction(uint64_t,uint64_t*);
int32_t noctium_client_receipt_state(uint64_t,uint64_t*);
/* Export the idle client's exact private input to recover. Use the native
   private result API and retain bytes securely before submission. */
int32_t noctium_client_recovery_context(uint64_t,uint64_t*);

/* Explicit qualification helper, linked only with feature localnet. It restricts
   execution to the qualified isolated development genesis and loopback endpoint.
   Use only a node that you control. The helper trusts it for complete and correct
   blocks and events, so a node that omits them can end a landed attempt as Rejected.
   Config includes abiVersion, policy/capabilities above, endpoint, timeoutMillis,
   maxResponseBytes, maxReplayBlocks (string), journalDirectory, parameterCache,
   parameterSource, dustSrsSha256 and publicDevelopmentGenesis=true. Cache/source/
   SRS fields are null for recovery-only use. No cache fetch fallback is enabled.
   open authenticates network/metadata and public proof material before reading
   separate seed bytes. Seed is optional for recovery. This helper selects no
   production wallet or endpoint. resolve dispatches the typed request through
   existing Node, DevelopmentFunding, ExplicitSeal and DirectoryJournal code.
   approve=1 explicitly authorizes signing; funding/signing require fresh32-byte
   host entropy. Native checked replies preserve receipt ancestry/extrinsic/event/
   state validation. context returns public finalized time/reference for TTL, and the
   chain's current LedgerParameters as lowercase hex in chainParameters.
   At most two adapters exist; blocking jobs share the two live-work slots. */
int32_t noctium_localnet_open(const uint8_t*,size_t,const uint8_t*,size_t,uint64_t*);
int32_t noctium_localnet_context(uint64_t,uint64_t*);
int32_t noctium_localnet_resolve(uint64_t,uint64_t,uint32_t,const uint8_t*,size_t,uint64_t*);
int32_t noctium_localnet_free(uint64_t);
/* Explicit host-store inspection for qualification. Returns a private token. */
int32_t noctium_localnet_private_value(uint64_t,const uint8_t*,size_t,uint64_t*);
#ifdef __cplusplus
}
#endif
#endif
