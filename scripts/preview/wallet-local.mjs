import assert from 'node:assert/strict';
import { randomBytes } from 'node:crypto';
import { filter, firstValueFrom, throwError, timeout } from 'rxjs';
import { rpc } from '../localnet10/stack.mjs';
import { NIGHT, genesis, open, send } from '../localnet10/wallet.mjs';
import { registerDust, unregisteredNight } from './wallet-full.mjs';

const amount = 1_000_000_000_000n;

const until = (wallet, event, holds) => firstValueFrom(wallet.state().pipe(
  filter((state) => state.isSynced && holds(state)),
  timeout({ first: 120_000, with: () => throwError(() => new Error(`Not seen in 120 seconds: ${event}`)) })));

async function registersNothing({ wallet, keystore }, message) {
  const transactionId = await registerDust(wallet, keystore)
    .catch((cause) => { throw new Error(message, { cause }); });
  assert.equal(transactionId, undefined, message);
}

const funder = await open(genesis);
const receiver = await open(randomBytes(32));
try {
  const empty = await receiver.wallet.waitForSyncedState();
  assert.equal(empty.unshielded.balances[NIGHT] ?? 0n, 0n, 'The new wallet has NIGHT');
  assert.equal(empty.dust.balance(new Date()), 0n, 'The new wallet has DUST');
  await registersNothing(receiver, 'A wallet without NIGHT tried to register DUST');

  await funder.wallet.waitForSyncedState();
  await send(funder, { type: 'unshielded',
    outputs: [{ type: NIGHT, receiverAddress: empty.unshielded.address, amount }] });
  const funded = await until(receiver.wallet, 'the NIGHT of the transfer',
    (state) => state.unshielded.balances[NIGHT] === amount);
  assert.equal(unregisteredNight(funded).length, 1, 'New NIGHT is not offered for registration');

  const transactionId = await registerDust(receiver.wallet, receiver.keystore);
  const state = await until(receiver.wallet, 'registered NIGHT that generates DUST', ({ unshielded, dust }) =>
    dust.balance(new Date()) > 0n && unshielded.balances[NIGHT] === amount &&
    unshielded.availableCoins.every((coin) => coin.meta?.registeredForDustGeneration === true));
  assert.equal(unregisteredNight(state).length, 0, 'Registered NIGHT is offered for registration again');
  await registersNothing(receiver, 'A wallet with registered NIGHT tried to register it again');

  console.log(JSON.stringify({
    genesis: await rpc('chain_getBlockHash', [0]), protocolVersion: state.activeProtocolVersion,
    night: state.unshielded.balances[NIGHT], transactionId, dust: state.dust.balance(new Date()),
  }, (_key, value) => typeof value === 'bigint' ? value.toString() : value));
} finally {
  await Promise.all([funder.wallet.stop(), receiver.wallet.stop()]);
}
