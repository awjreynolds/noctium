import { registerHooks } from 'node:module';

export const transactionAdapter = new URL('../transaction.mjs', import.meta.url);

// Keep native fixture tests runnable before the TypeScript package is built.
export async function loadTransactionAdapter() {
  const compiled = new Map([
    ['../typescript/dist/transaction.js',
      'export const approvals = null, preparationInterrupted = null, transactions = null'],
    ['../typescript/dist/index.js', `
      export const protocolVersions = {abiVersion: 1, witnessProtocolVersion: 2};
      export class SdkError extends Error {
        code;
        attemptId;
        constructor(code, attemptId) {
          super(code);
          this.code = code;
          this.attemptId = attemptId;
          this.name = 'SdkError';
        }
      }
    `],
  ]);
  const hooks = registerHooks({
    resolve(specifier, context, next) {
      if (context.parentURL === transactionAdapter.href && compiled.has(specifier))
        return {url: 'data:text/javascript,' + encodeURIComponent(compiled.get(specifier)), shortCircuit: true};
      return next(specifier, context);
    },
  });
  try { return await import(transactionAdapter.href); }
  finally { hooks.deregister(); }
}
