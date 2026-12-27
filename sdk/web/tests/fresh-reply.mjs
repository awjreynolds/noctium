export function checkFreshReply(reply, recovery) {
  const text = JSON.stringify(reply)
  if (/"(?:result|privateCallResult|seed|recoveryContext|journal|writes)"\s*:/.test(text) ||
      text.includes('"237"') || text.includes("private-revision-57238694201735619"))
    throw Error("private worker reply")
  if (!recovery) {
    if (Object.keys(reply).length !== 1 || reply.cut !== "broadcast") throw Error("missing broadcast")
    return
  }
  const {localnet} = reply
  if (reply.passed !== true || localnet?.exactState !== true || localnet.broadcasts !== 1 ||
      localnet.privateCommits !== 1 || localnet.recoveredWithoutReproof !== true ||
      localnet.alteredStateRefused !== true) throw Error("invalid recovery")
}
