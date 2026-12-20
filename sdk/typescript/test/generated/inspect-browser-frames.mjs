// Exercise the staged browser bundle with synthetic frames, without starting a browser.
import {createInterface} from "node:readline"
import {checkInspection} from "./inspect-browser.js"

const input = createInterface({input: process.stdin, crlfDelay: Infinity})
const frames = input[Symbol.asyncIterator]()
await checkInspection({
  async receive() {
    const frame = await frames.next()
    if (frame.done) throw new Error("missing inspection frame")
    return JSON.parse(frame.value)
  },
  async send(frame) { console.log(JSON.stringify(frame)) },
})
input.close()
