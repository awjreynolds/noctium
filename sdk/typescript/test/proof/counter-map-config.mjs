import {counterConfig as baseConfig} from "./counter-config.mjs"
export {counterHostContext, counterKey, counterSchema, counterNamespace, counterRead, counterNext}
  from "./counter-config.mjs"

export const counterPlanSha256 = "8041c469903979e6e945952a5777f699419b5c5e6091f11bc4b9bfee484f2fe7"

export function counterConfig(trustedManifestSha256, contextOptions) {
  return {
    ...baseConfig(trustedManifestSha256, contextOptions),
    proofParametersSha256: "909b707551eaaea79828e883cde6fc46ab15986c3b1d791bed462c9e2805c933",
    k: 8,
    state: {count: "0", spent: []}
  }
}
