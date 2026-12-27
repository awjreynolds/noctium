import {counterConfig as baseConfig} from "./counter-config.mjs"
export {counterHostContext, counterKey, counterSchema, counterNamespace, counterRead, counterNext}
  from "./counter-config.mjs"

export const counterPlanSha256 = "b6cc7159bb7e85c00dc55be964c6e38ff8e534d022f0a24adaec9810c0f39060"

export function counterConfig(trustedManifestSha256, contextOptions) {
  return {...baseConfig(trustedManifestSha256, contextOptions), state: {count: "0", spent: []}}
}
