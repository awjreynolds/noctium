// Emit exactly the wire objects produced by the freshly generated binding.
import {pathToFileURL} from "node:url"

if (process.argv.length !== 3) throw Error("expected generated ConstructorPreflight.inspect.js")
const {schema} = await import(pathToFileURL(process.argv[2]).href)
for (let seedValue = 0n; seedValue <= 65535n; seedValue++)
  console.log(JSON.stringify(schema.constructor.encode({seedValue})))
