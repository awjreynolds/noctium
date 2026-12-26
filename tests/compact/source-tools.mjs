import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { withCompact } from './support/compiler.mjs';

const untidy = version => `pragma language_version ${version};
import   CompactStandardLibrary;
export ledger c:Counter;
export circuit f():[]{c+=1;
// kept
}
`;
const tidy = `pragma language_version 0.30;

import CompactStandardLibrary;

export ledger c: Counter;

export circuit f(): [] {
  c += 1;
  // kept
}
`;

await withCompact('source-tools', async ({ compactc, scratch, accepted }) => {
  const body = 'export ledger total: Uint<64>;\n'
    + 'export circuit f(x: Uint<64>): [] { total = disclose(x); }\n';
  const bound = accepted('bound', body);
  const map = JSON.parse(readFileSync(join(bound, 'contract/index.js.map'), 'utf8'));
  assert.equal(map.version, 3);
  assert.deepEqual(map.sources, ['bound.compact']);
  assert.match(readFileSync(join(bound, 'contract/index.js'), 'utf8'),
    /\/\/# sourceMappingURL=index\.js\.map\s*$/);

  const loose = accepted('loose', body, { flags: ['--no-communications-commitment'] });
  const [withCommitment, without] = [bound, loose].map(output =>
    JSON.parse(readFileSync(join(output, 'zkir/f.zkir'), 'utf8')));
  assert.equal(withCommitment.do_communications_commitment, true);
  assert.deepEqual(without, { ...withCommitment, do_communications_commitment: false });

  const tool = (name, version, flags = []) => {
    const source = join(scratch, `untidy-${version}.compact`);
    writeFileSync(source, untidy(version));
    const { status, stdout, stderr } = spawnSync(join(dirname(compactc), name), [...flags, source],
      { encoding: 'utf8' });
    return { status, text: stdout, message: stderr.replace(/\s+/g, ' ') };
  };
  assert.deepEqual(tool('format-compact', '0.30'), { status: 0, text: tidy, message: '' });
  assert.deepEqual(tool('fixup-compact', '0.30', ['--feature-ledger-10']),
    { status: 0, text: tidy, message: '' });
  const old = tool('fixup-compact', '0.29', ['--feature-ledger-10']);
  assert.equal(old.status, 255);
  assert.match(old.message, /language version 0\.30\.0 mismatch/);
  return { sourceMap: 3, formatted: true, updatesPragma: false };
});
