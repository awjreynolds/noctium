import { registerHooks } from 'node:module';

export const transactionAdapter = new URL('../transaction.mjs', import.meta.url);

// Keep native fixture tests runnable before the TypeScript package is built.
export async function loadTransactionAdapter({worker = false} = {}) {
  const transactionSource = new URL('../typescript/src/transaction.ts', transactionAdapter);
  const index = 'data:text/javascript,' + encodeURIComponent(`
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
  `);
  const hooks = registerHooks({
    resolve(specifier, context, next) {
      if (context.parentURL === transactionSource.href && specifier === './index.js')
        return {url: index, shortCircuit: true};
      if (context.parentURL === transactionAdapter.href) {
        if (specifier === '../typescript/dist/transaction.js') return {url: transactionSource.href, shortCircuit: true};
        if (specifier === '../typescript/dist/index.js') return {url: index, shortCircuit: true};
        if (worker && specifier === 'node:worker_threads')
          return {url: 'data:text/javascript,export const isMainThread = false', shortCircuit: true};
      }
      return next(specifier, context);
    },
  });
  try { return await import(transactionAdapter.href); }
  finally { hooks.deregister(); }
}
