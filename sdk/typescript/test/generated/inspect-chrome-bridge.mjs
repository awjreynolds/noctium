import assert from 'node:assert/strict'
import {randomBytes} from 'node:crypto'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {createServer} from 'node:http'
import {tmpdir} from 'node:os'
import {join, resolve} from 'node:path'
import {spawn} from 'node:child_process'

const chrome = process.env.CHROME
assert(chrome?.startsWith('/'), 'CHROME must be an absolute path')
const bundle = readFileSync(resolve('inspect-browser.js'))
const token = randomBytes(32).toString('hex')
const profile = mkdtempSync(join(tmpdir(), 'noctium-inspect-'))
const digest = /^[0-9a-f]{64}$/
let server, child, origin, pending, queued, buffer = '', phase = 'receive', count = 0, stopped = false, inputEnded = false
let received = 0
const seen = new Set()
const sequence = ['deploy', 'call', 'call', 'call']

async function stop(code, reason) {
  if (stopped) return
  stopped = true
  if (reason) process.stderr.write(`Inspection bridge: ${reason}\n`)
  process.stdin.destroy()
  if (child && child.exitCode === null) {
    const exited = new Promise(done => { child.once('exit', done); setTimeout(done, 2000).unref() })
    child.kill('SIGKILL')
    await exited
  }
  if (server) {
    server.close()
    server.closeAllConnections()
  }
  rmSync(profile, {recursive: true, force: true})
  process.exitCode = code
}
function fail(error) { void stop(1, error.message || String(error)) }
for (const event of ['SIGTERM', 'SIGINT', 'SIGHUP']) process.once(event, () => stop(1))
function object(value, keys) {
  return value && typeof value === 'object' && !Array.isArray(value) &&
    Object.keys(value).length === keys.length && keys.every(key => Object.hasOwn(value, key))
}
function output(frame) {
  if (count === 4) {
    assert(object(frame, ['checked', 'transcriptSha256']) && frame.checked === true && digest.test(frame.transcriptSha256), 'Invalid completion frame')
  } else {
    const kind = sequence[count]
    assert(object(frame, [kind, 'attemptId']) && digest.test(frame.attemptId) && !seen.has(frame.attemptId), 'Invalid request frame')
    seen.add(frame.attemptId)
    if (kind === 'deploy') assert(object(frame.deploy, ['seedValue']), 'Invalid deployment request')
    else assert(object(frame.call, ['public', 'private']), 'Invalid call request')
  }
}
process.stdin.setEncoding('utf8')
process.stdin.on('data', chunk => {
  try {
    buffer += chunk
    assert(Buffer.byteLength(buffer) < 4096, 'Rust frame too long')
    let at
    while ((at = buffer.indexOf('\n')) >= 0) {
      assert(received === count && count < 5 && queued === undefined &&
        (phase === 'receive' || phase === 'receiving'), 'Unsolicited Rust frame')
      const line = buffer.slice(0, at)
      buffer = buffer.slice(at + 1)
      const frame = JSON.parse(line)
      assert(frame && typeof frame === 'object' && !Array.isArray(frame), 'Invalid Rust frame')
      received++
      if (pending) { const accept = pending; pending = undefined; accept(frame) }
      else queued = frame
    }
  } catch (error) { fail(error) }
})
process.stdin.on('end', () => {
  inputEnded = true
  // Setup and all four replies must have arrived, including the spent refusal.
  if (!stopped && (received !== 5 || buffer.length > 0)) fail(new Error('Rust channel closed'))
})
process.stdin.on('error', fail)

async function body(req) {
  let bytes = 0, text = ''
  for await (const chunk of req) {
    bytes += chunk.length
    assert(bytes < 4096, 'Browser frame too long')
    text += chunk
  }
  return JSON.parse(text)
}
const page = `<script type="module" src="/boot?token=${token}"></script>`
const boot = `import {checkInspection} from '/inspect-browser.js?token=${token}';
const token='${token}';
async function exchange(route, frame) {
 const response=await fetch(route+'?token='+token,{method:'POST',headers:{'content-type':'application/json'},body:JSON.stringify(frame)});
 if (!response.ok) throw new Error('Bridge rejected '+route);
 return response.json();
}
try { await checkInspection({receive:()=>exchange('/receive',{}),send:frame=>exchange('/send',frame)}); }
catch(error) { await exchange('/error',{message:String(error)}).catch(()=>{}); }`
server = createServer(async (req, res) => {
  try {
    assert(req.socket.remoteAddress === '127.0.0.1', 'Non-loopback request')
    assert(req.headers.host === new URL(origin).host, 'Invalid host')
    const url = new URL(req.url, origin)
    assert(url.searchParams.get('token') === token, 'Invalid token')
    if (req.method === 'GET') {
      const content = url.pathname === '/' ? page : url.pathname === '/boot' ? boot : url.pathname === '/inspect-browser.js' ? bundle : null
      assert(content !== null, 'Invalid route')
      res.writeHead(200, {'content-type': url.pathname === '/' ? 'text/html' : 'text/javascript', 'cache-control':'no-store', 'content-security-policy':"default-src 'none'; script-src 'self'; connect-src 'self'"})
      res.end(content)
      return
    }
    assert(req.method === 'POST' && req.headers.origin === origin, 'Invalid origin')
    assert(['/receive','/send','/error'].includes(url.pathname), 'Invalid route')
    assert(!stopped, 'Already stopped')
    const frame = await body(req)
    if (url.pathname === '/error') throw new Error(`Browser failed: ${String(frame?.message).slice(0,200)}`)
    if (url.pathname === '/receive') {
      assert(phase === 'receive' && object(frame, []), 'Unexpected receive')
      phase = 'receiving'
      assert(queued || !inputEnded, 'Rust channel closed')
      const reply = queued || await new Promise(accept => { pending = accept })
      queued = undefined
      phase = 'send'
      res.writeHead(200, {'content-type':'application/json','cache-control':'no-store'})
      res.end(JSON.stringify(reply))
    } else {
      assert(phase === 'send' && count <= 4, 'Unexpected send')
      output(frame)
      process.stdout.write(JSON.stringify(frame)+'\n')
      count++
      phase = 'receive'
      res.writeHead(200, {'content-type':'application/json','cache-control':'no-store'})
      res.end('{}')
      if (count === 5) setImmediate(() => { void stop(0) })
    }
  } catch (error) {
    if (!res.headersSent) res.writeHead(400)
    res.end()
    fail(error)
  }
})
server.on('error', fail)
server.listen(0, '127.0.0.1', () => {
  if (stopped) return
  origin = `http://127.0.0.1:${server.address().port}`
  child = spawn(chrome, ['--headless','--no-first-run','--use-mock-keychain','--password-store=basic','--disable-background-networking','--disable-extensions',`--user-data-dir=${profile}`,`${origin}/?token=${token}`], {stdio:'ignore',env:{HOME:profile,PATH:process.env.PATH || '/usr/bin:/bin'}})
  child.on('error', fail)
  child.on('exit', (code, signal) => { if (!stopped) fail(new Error(`Chrome exited early: ${code ?? signal}`)) })
  setTimeout(() => { if (!stopped) fail(new Error('Browser deadline exceeded')) }, 90000).unref()
})
