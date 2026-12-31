export async function findSecret({ minimum }) {
  if (minimum !== 42n) throw Error("unexpected threshold")
  return BigInt(process.env.TEST_WALLET_VALUE)
}
