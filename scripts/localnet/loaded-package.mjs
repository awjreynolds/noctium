import {createHash} from "node:crypto"
import {appendFileSync, readFileSync} from "node:fs"
import {registerHooks} from "node:module"
import {pathToFileURL} from "node:url"

const root = new URL("./node_modules/@noctium/sdk/", import.meta.url).href
function record(url, bytes) {
  if (!url.startsWith(root)) return
  const digest = createHash("sha256").update(bytes ?? readFileSync(new URL(url))).digest("hex")
  appendFileSync(process.env.NOCTIUM_LOAD_LOG, JSON.stringify([url.slice(root.length), digest]) + "\n")
}

registerHooks({
  load(url, context, nextLoad) {
    const loaded = nextLoad(url, context)
    record(url, loaded.source)
    return loaded
  }
})

const open = process.dlopen
process.dlopen = function(module, path, ...options) {
  const result = open.call(this, module, path, ...options)
  record(pathToFileURL(path).href)
  return result
}
