import {counterConfig as baseConfig} from "./counter-config.mjs"
export {counterHostContext, counterKey, counterSchema, counterNamespace, counterRead, counterNext}
  from "./counter-config.mjs"

export const counterPlanSha256 = "f5cda9cb38efaf0ad78108aa69a9973c5334d6c319e0f4d10f5a1ee0539df9e9"

export function counterConfig(trustedManifestSha256, contextOptions) {
  return {...baseConfig(trustedManifestSha256, contextOptions), state: {count: "0", spent: []}}
}
