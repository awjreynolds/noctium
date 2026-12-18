import { isDeepStrictEqual } from 'node:util';

function check(valid) {
  if (!valid) throw new Error('invalid contract witness request');
}

// native_ffi::contract_witness_status deliberately hides the witness name and arguments.
export function checkedWitnessRequest(context, status, witness) {
  const request = status?.request;
  check(status?.abiVersion === 1 && status.status === 'need_host' && request &&
    isDeepStrictEqual(Object.keys(request).sort(), ['attemptId', 'capability', 'operation', 'requestId', 'schema']) &&
    request.attemptId === context.attemptId && typeof request.requestId === 'string' &&
    /^[1-9][0-9]{0,19}$/.test(request.requestId) && BigInt(request.requestId) < 1n << 64n);
  const providers = context.providers.filter(row =>
    row.operation === request.operation && row.capability === request.capability);
  const operations = context.operations.filter(row => row.operation === request.operation);
  check(providers.length === 1 && operations.length === 1 && request.schema === operations[0].resultSchema);
  const provider = providers[0];
  const bytes = witness.privateRequest();
  try {
    const hidden = JSON.parse(bytes.toString('utf8'));
    check(hidden.protocolVersion === 2 && hidden.attemptId === request.attemptId &&
      hidden.namespace === context.namespace && hidden.name === provider.input &&
      hidden.requestId === request.requestId && hidden.operation === request.operation &&
      hidden.capability === request.capability && hidden.arguments && typeof hidden.arguments === 'object' &&
      !Array.isArray(hidden.arguments) &&
      isDeepStrictEqual(Object.keys(hidden.arguments).sort(), Object.keys(operations[0].argumentSchema).sort()) &&
      Object.entries(provider.arguments).every(([name, value]) => hidden.arguments[name] === value));
    return hidden;
  } catch {
    throw new Error('invalid private witness request');
  } finally {
    bytes.fill(0);
  }
}
