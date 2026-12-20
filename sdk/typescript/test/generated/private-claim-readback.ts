// Use one generated client in Node and Chrome. Only receipt metadata is synthetic.
import {binding, client, schema} from "./claim/bindings/typescript/PrivateClaim.claim"
import {protocolVersions, recoveryTransport} from "@noctium/sdk"
import evidence from "./readback.json"

const capabilities = ["recover", "read"] as const
const attemptId = "1".repeat(64), transactionId = "2".repeat(64), contractAddress = "3".repeat(64)
const nullifier = 16533581147424469099777953019315187868248076859940057971562926865714239641352n
const root = 28399696706114328615841781920356350076672934126225635254148383513591039775413n

async function run() {
  if (evidence.states.length !== 2 || evidence.states[0].stateSha256 === evidence.states[1].stateSha256)
    throw Error("expected two distinct snapshots")
  for (const [index, snapshot] of evidence.states.entries()) {
    const {planSha256} = evidence
    function check(input: {abiVersion: number, planSha256: string, stateSha256: string, keys: readonly []}) {
      if (input.abiVersion !== 1 || input.planSha256 !== planSha256 ||
          input.stateSha256 !== snapshot.stateSha256 || input.keys.length) throw Error("crossed snapshot")
    }
    const transport = recoveryTransport(schema.state, {
      attemptId, transactionId, contractAddress, planSha256,
      async recover(id) {
        if (id !== transactionId) throw Error("crossed transaction")
        return {attemptId, transactionId, contractAddress, finalizedHeight: 1n,
          finalizedHash: "4".repeat(64), contractStateSha256: snapshot.stateSha256}
      },
      readCell(input) {
        check(input)
        if (input.name !== "acceptedRoot" && input.name !== "campaignId") throw Error("unexpected cell")
        return snapshot.cells[input.name]
      },
      readMap(input) {
        check(input)
        if (input.name !== "spent") throw Error("unexpected map")
        return snapshot.spent.find(row => row.key === input.key)?.reply
      }
    })
    const app = client({...protocolVersions, binding, capabilities}, capabilities, transport)
    await app.recover(attemptId)
    const state = await app.read()
    if (state.acceptedRoot !== root || state.campaignId !== 9n ||
        state.spent.get(nullifier) !== (index === 0 ? undefined : true) ||
        state.spent.get(12n) !== false || state.spent.get(0n) !== undefined)
      throw Error("unexpected PrivateClaim state")
  }
}

run().then(() => {
  if (typeof document !== "undefined") document.body.textContent = "map-readback-passed"
  else console.log("map-readback-passed")
})
