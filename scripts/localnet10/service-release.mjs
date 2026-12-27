import { readFileSync } from 'node:fs';

const { releases } = JSON.parse(readFileSync(new URL('../../midnight-releases.json', import.meta.url)));

export function serviceRelease(name) {
  const { version, ledger, images } = releases.find((item) => item.name === name);
  if (!ledger) throw new Error(`Missing ledger release for ${name}`);
  return { version, ledger, images };
}

export function serviceImage(name) {
  const image = `midnightntwrk/midnight-${name}`;
  const digest = serviceRelease(name).images[image];
  if (!digest) throw new Error(`Missing release image for ${name}`);
  return `${image}@${digest}`;
}
