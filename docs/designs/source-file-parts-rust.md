# Parts of the Rust files

The one list for `runtime/src`. Line numbers at `2f8b76694`, 28 December 2026. Delete this page when the moves are done. The limit and the order are in [the design](source-file-size.md) and [the order](source-file-order.md).

## Which cut was taken

Four designs exist: mine, and three made item by item in the night folder, `split-runtime-lib.md`, `split-runtime-control.md` and `split-runtime-net.md`. I measured all with one script. "Shared" counts private names that another part uses.

| File | Private names | Mine: parts, shared | Theirs: parts, shared, most in one part | Taken |
| --- | --- | --- | --- | --- |
| `lib.rs` | 207 | 9, 131 | 29, 144, 18 | Theirs |
| `control.rs` | 169 | 9, 90 | 33, 111, 15 | Theirs |
| `localnet.rs` | 56 | 3, 25 | 15, 29, 7 | Theirs, already begun |
| `client.rs` | 37 | 3, **7** | 15, 24, 6 | **Mine** |
| `proof.rs` | 58 | 4, 21 | 18, 24, 7 | Theirs |
| `native_ffi.rs` | 94 | 5, 35 | 13, 53, 13 | Theirs, already begun |

Why theirs, although my numbers are lower: my parts for these five files are near the limit and mix subjects, for example the expression parser with the hash operations. Theirs have one subject each, and folders hide what only one group uses. For `client.rs` my three parts have one subject each and share a third of the names.

Unlike Lean, Rust enforces the borders. Use `pub(super)` or `pub(in crate::control)`, never `pub(crate)`, for a name that only the folder shares. Then no extra check is needed. Nothing here was compiled. My script reported circles in their graphs. I looked at each link that closes one: they came from equal names, such as `clone` and `parse`, or from methods that the designs move on purpose.

Before each move, read the design's own page for the items that must change place, the pins and the tests.

## `lib.rs` → `runtime/src/`

From `split-runtime-lib.md`.

| Module | Lines |
| --- | --- |
| `primitives` | 45–51, 92–116 |
| `value` | 53–91, 203–224, 2875–2882, 3480–3493, 4740–4760, 4874–5040, 6266–6274 |
| `value/encoding` | 117–155, 182–201, 254–315, 736–779, 4382–4395, 4483–4545, 4726–4739, 5866–5964, 6422–6446 |
| `expression` | 316–671 |
| `expression/evaluate` | 47, 157–166, 226–252, 673–734, 781–960, 964–1511 |
| `plan` | 1513–1541, 1707–2148, 3900–3905 |
| `private_config` | 4761–4831 |
| `call_inputs` | 5041–5053, 5151–5287 |
| `return_views` | 5289–5491, 6448–6551, 8160–8188 |
| `ledger_schema/key_codec` | 1543–1706 |
| `ledger_schema/paths` | 2181–2359, 2826–2830, 2846–2873, 2884–2915, 3159–3202, 5966–5989, 6260–6264 |
| `ledger_schema/records` | 3351–3410, 3464–3478, 3495–3863, 3907–3917, 6025–6033 |
| `ledger_schema/record_values` | 3865–3898, 4291–4380, 4397–4481 |
| `ledger_schema/trees` | 2838–2844, 3204–3349, 5676–5728, 5991–6015, 6043–6076 |
| `ledger_schema/collections` | 3919–4020 |
| `ledger_schema/writes` | 2917–3157 |
| `ledger_schema/operations` | 2361–2439, 4022–4289 |
| `native_state` | 5730–5802, 6078–6087 |
| `native_state/read` | 5804–5864, 6089–6136 |
| `native_state/create` | 5571–5674 |
| `amounts` | 168–180, 2150–2164, 6188–6205, 7838–7862 |
| `impact_widths` | 2166–2179, 2441–2824, 2832–2836, 6017–6023, 6035–6041 |
| `environment` | 4547–4557, 5055–5149, 5493–5570, 7181–7368 |
| `preparation/ops` | 6138–6186, 6207–6258, 6276–6420, 7709–7744, 7864–7909 |
| `preparation/reads` | 3412–3462, 4559–4724, 7135–7141, 7631–7707, 7746–7836 |
| `preparation/probe` | 7370–7629, 7910–7975 |
| `preparation` | 7078–7133, 7143–7179, 7977–8158, 8190–8235, 10249–10288 |
| `preparation/finish` | 10069–10235 |
| `preparation/advance` | 8238–10067 |

## `control.rs` → `runtime/src/control/`

From `split-runtime-control.md`.

| Module | Lines |
| --- | --- |
| `limits` | 19–25 |
| `descriptor` | 1178–1207, 1238–1263, 2635–2654, 2734–2768 |
| `types` | 66–107, 143–168, 385–391 |
| `target` | 33–64 |
| `response` | 5418–5464 |
| `assertion` | 1208–1237, 5520–5530 |
| `budget` | 26–30, 4943–5205 |
| `operations` | 170–188, 1137–1177, 1270–1275 |
| `operations/curves` | 190–383 |
| `operations/fab` | 393–527 |
| `operations/bytes` | 529–1135, 10031–10069 |
| `syntax` | 1265–1269, 1276–1351 |
| `native/guard` | 3080–3210, 3227–3250 |
| `native/relation` | 2770–3078 |
| `native/binding` | 3252–3693 |
| `native/ledger_calls` | 1546–1551, 3695–3797 |
| `native/impact_inputs` | 3834–3917, 4433–4640 |
| `native/ledger_boundaries` | 3799–3832, 3919–4066 |
| `plan` | 1529–1545, 2655–2733, 4068–4431 |
| `plan/loop_depth` | 1352–1527 |
| `plan/expressions` | 1552–2529 |
| `plan/statements` | 2530–2634 |
| `witness_artifacts` | 4642–4722 |
| `session` | 5465–5519, 5531–5558, 5810–5885, 5947–5964, 6151–6180, 6462–6523, 7828–7833 |
| `session/constant_flow` | 4723–4745, 4751–4927 |
| `session/tracked` | 109–142, 4746–4750, 4929–4942, 5206–5368, 7835–7912 |
| `session/task` | 5369–5416 |
| `session/start` | 5564–5809 |
| `session/native_inputs` | 3212–3225, 5965–6150, 6181–6311 |
| `session/step` | 31, 6802–7826 |
| `session/advance` | 6734–6801 |
| `session/exchange` | 6427–6461, 6524–6733 |
| `session/completion` | 5559–5563, 5886–5946, 6312–6426 |

## `localnet.rs` → `runtime/src/localnet/`

From `split-runtime-net.md`.

| Module | Lines |
| --- | --- |
| `error` | 41–82 |
| `codec` | 83–97, 537–545 |
| `image` | 98–117 |
| `headers` | 1650–1666, 1800–1805 |
| `proof_cache` | 125–181 |
| `metadata` | 319–536, 1769–1799 |
| `rpc` | 118–124, 182–318 |
| `observed` | 585–625 |
| `node` | 550–557, 573–584, 646–710, 864–877 |
| `contract_state` | 626–645, 736–863, 1524–1534 |
| `replay` | 546–549, 558–572, 878–1066, 1098–1104, 1116–1263, 1806–1815 |
| `inclusion` | 711–716, 1264–1523, 1535–1649, 1667–1768, 1892–1909 |
| `funding` | 1910–2070 |
| `seal` | 2071–2152 |
| `submission` | 717–735, 1067–1097, 1105–1115, 1816–1891 |

## `proof.rs` → `runtime/src/proof/`

From `split-runtime-net.md`.

| Module | Lines |
| --- | --- |
| `error` | 1745–1799 |
| `encoding` | 78–80, 1517–1532, 1800–1820, 2944–2954 |
| `gas_preview` | 81–208 |
| `secrets` | 209–240, 2071–2086 |
| `parameters` | 1940–2016 |
| `key_material` | 1821–1939, 2017–2070 |
| `current_state` | 285–304, 317–330, 1372–1493 |
| `control_target` | 1533–1590, 1719–1744 |
| `service` | 3047–3217 |
| `proved` | 51–52, 2973–3046 |
| `contract_target` | 256–273, 331–558, 761–805, 1363–1371 |
| `proving` | 3218–3361 |
| `operation_target` | 274–284, 717–760, 1123–1153, 1263–1362, 1494–1516, 2887–2917 |
| `witness_target` | 241–255, 1591–1718 |
| `restore` | 559–716, 806–845 |
| `prepared` | 2087–2721, 2871–2886 |
| `state_composition` | 305–316, 2722–2870, 2918–2943, 2955–2972 |
| `operation_call` | 1154–1262 |
| `maintenance` | 846–1122 |

## `native_ffi.rs` → `runtime/src/native_ffi/`

From `split-runtime-net.md`.

| Module | Lines |
| --- | --- |
| `status` | 33–57, 1288–1327 |
| `slots` | 148–222, 2640–2652 |
| `registry` | 226–375 |
| `buffers` | 376–449, 458–474, 880–891, 1859–1963, 3338–3357 |
| `composition_owner` | 97–109, 475–498, 892–1156 |
| `witness_target` | 74–84, 1157–1287 |
| `session` | 58–73, 85–96, 141–147, 450–457, 1328–1858 |
| `client` | 2653–3337 |
| `contract_target` | 110–131, 499–533, 3358–3712, 4576–4594 |
| `contract_state` | 534–656, 3853–3882, 4595–4606 |
| `contract_witness` | 132–140, 657–797, 3883–4166, 4206–4235 |
| `contract_client` | 798–879, 3713–3757, 4167–4205, 4236–4471 |
| `contract_maintenance` | 3758–3852, 4472–4575 |
| `tests` | 1964–2638 |

## `client.rs` → `runtime/src/client/`

- `bound_transaction` (policy, snapshot, receipts, signing), 42 KB: 1–30, 33–120, 124–139, 164–1144. Shares `BoundData`, `checkpoint_call`, `encode`, `require`, `Result` and two size limits
- `public_reference`, 8 KB: 31–32, 1145–1363. Shares nothing
- `attempt` (journal, recovery, submission), 42 KB: 121–123, 140–163, 1364–2436. Shares nothing

`public_reference` and `attempt` import `bound_transaction`. Tests, from `split-runtime-net.md`: fixtures 2437–2958 · receipts 2959–3245 · journal 3246–3823 · directory_journal 3824–4100 · broadcast 4101–4200 · signing 4201–4431 · outcomes 4432–4717 · references 4718–4927. Night 191 goes first.

## Not divided now

`aggregates.rs` (122 KB): only its tests leave. The schema type and its leaves use each other. `execute_next` (81 KB) keeps its own file and is named in `divided-files.json` until stage 2 of the `lib.rs` design.
