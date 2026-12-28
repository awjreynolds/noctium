import {counterConfig as baseConfig} from "./counter-config.mjs"
export {counterHostContext, counterKey, counterSchema, counterNamespace, counterRead, counterNext}
  from "./counter-config.mjs"

export const counterPlanSha256 = "2fb52c64a53d5f64220b5f3632f037530c2a7da3c5400bd64575469ae03ad6c2"

export function counterConfig(trustedManifestSha256, contextOptions) {
  return {...baseConfig(trustedManifestSha256, contextOptions), state: {}}
}
