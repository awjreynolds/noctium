import { randomBytes } from 'node:crypto';
import { mkdir, open, readFile, chmod, stat } from 'node:fs/promises';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { MidnightBech32m, UnshieldedAddress } from '@midnightntwrk/wallet-sdk/address-format';
import { WalletSeeds } from '@midnightntwrk/wallet-sdk/hd';
import { createKeystore } from '@midnightntwrk/wallet-sdk/unshielded';

export async function loadPreviewIdentity(directory = process.env.NOCTIUM_WALLET_DIR ?? '/private/tmp/noctium-preview-wallet') {
  directory = resolve(directory);
  await mkdir(directory, { recursive: true, mode: 0o700 });
  await chmod(directory, 0o700);
  const seedPath = join(directory, 'wallet.seed');
  try {
    const file = await open(seedPath, 'wx', 0o600);
    try { await file.writeFile(randomBytes(32).toString('hex') + '\n'); }
    finally { await file.close(); }
  } catch (error) {
    if (error.code !== 'EEXIST') throw error;
  }
  await chmod(seedPath, 0o600);
  const seed = (await readFile(seedPath, 'utf8')).trim();
  if (!/^[0-9a-f]{64}$/.test(seed)) throw new Error('Invalid stored seed format');
  return { ...deriveIdentity(Buffer.from(seed, 'hex'), 'preview'), seedPath };
}

export function unshieldedAddress(address, networkId) {
  const parsed = MidnightBech32m.parse(address);
  if (parsed.asString() !== address) throw new Error('Non-canonical address');
  return parsed.decode(UnshieldedAddress, networkId);
}

export function deriveIdentity(master, networkId) {
  const seeds = WalletSeeds.fromMasterSeed(master);
  const keystore = createKeystore({ kind: 'schnorr', secret: seeds.unshielded }, networkId);
  return { seeds, keystore, address: keystore.getBech32Address().asString() };
}

async function main() {
  const { seedPath, address } = await loadPreviewIdentity();
  console.log(JSON.stringify({
    network: 'preview', address, faucet: 'https://midnight-tmnight-preview.nethermind.dev/',
    seedFile: seedPath, seedMode: (await stat(seedPath)).mode & 0o777,
  }));
}

if (process.argv[1] && pathToFileURL(resolve(process.argv[1])).href === import.meta.url) await main();
