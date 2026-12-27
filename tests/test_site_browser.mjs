import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join, relative } from 'node:path'
import { fileURLToPath } from 'node:url'

const site = new URL('../build/noctium-site/', import.meta.url)
const published = readdirSync(site, { recursive: true, withFileTypes: true })
  .filter(entry => entry.isFile())
  .map(entry => relative(fileURLToPath(site), join(entry.parentPath, entry.name)))
const pages = published.filter(name => name.endsWith('.html'))
const types = {
  css: 'text/css', html: 'text/html; charset=utf-8', jpg: 'image/jpeg', js: 'text/javascript',
  lean: 'text/plain; charset=utf-8', svg: 'image/svg+xml', txt: 'text/plain; charset=utf-8', woff2: 'font/woff2'
}
const server = createServer((request, response) => {
  const path = new URL(request.url, 'http://127.0.0.1').pathname
  const name = path.replace('/noctium/', '').replace(/(^|\/)$/, '$1index.html')
  const found = path.startsWith('/noctium/') && published.includes(name)
  response.writeHead(found ? 200 : 404, { 'Content-Type': types[found ? name.split('.').at(-1) : 'html'] })
  response.end(readFileSync(new URL(found ? name : '404.html', site)))
})
server.listen(0, '127.0.0.1')
await once(server, 'listening')
const hosted = new URL('http://127.0.0.1:' + server.address().port + '/noctium/')
const shots = process.argv[2]
if (shots) mkdirSync(shots, { recursive: true })
const profile = mkdtempSync(join(tmpdir(), 'noctium-site-'))
const chrome = spawn('/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', [
  '--headless', '--use-mock-keychain', '--password-store=basic', '--no-first-run',
  '--disable-background-networking', '--disable-component-update', '--disable-sync',
  '--no-default-browser-check', '--remote-debugging-pipe', '--user-data-dir=' + profile,
  'about:blank'
], { stdio: ['ignore', 'ignore', 'inherit', 'pipe', 'pipe'] })
let buffer = ''
let id = 0
let sessionId
const pending = new Map()
const requests = []
chrome.stdio[4].setEncoding('utf8').on('data', chunk => {
  const messages = (buffer + chunk).split('\0')
  buffer = messages.pop()
  for (const line of messages) {
    const reply = JSON.parse(line)
    if (reply.method === 'Network.requestWillBeSent') requests.push(reply.params.request.url)
    pending.get(reply.id)?.(reply)
    pending.delete(reply.id)
  }
})

async function send(method, params = {}) {
  const message = { id: ++id, method, params, sessionId }
  const reply = await new Promise((resolve, reject) => {
    const timer = setTimeout(() => reject(Error(method)), 10000)
    pending.set(message.id, result => { clearTimeout(timer); resolve(result) })
    chrome.stdio[3].write(JSON.stringify(message) + '\0')
  })
  assert.equal(reply.error, undefined, JSON.stringify(reply.error))
  return reply.result
}

async function evaluate(expression, awaitPromise = false) {
  const value = await send('Runtime.evaluate', { expression, awaitPromise, returnByValue: true })
  assert.equal(value.exceptionDetails, undefined, JSON.stringify(value.exceptionDetails))
  return value.result.value
}

function inspect() {
  function parse(color) {
    const [r, g, b, a = 1] = color.match(/[0-9.]+/g).map(Number)
    return [r, g, b, a]
  }
  const over = ([r, g, b, a], base) => [r, g, b].map((v, i) => v * a + base[i] * (1 - a))
  function luminance(color) {
    const [r, g, b] = color.map(v => v / 255).map(v => v <= .04045 ? v / 12.92 : ((v + .055) / 1.055) ** 2.4)
    return .2126 * r + .7152 * g + .0722 * b
  }
  function grounds(el) {
    const style = globalThis.getComputedStyle(el)
    const own = parse(style.backgroundColor)
    const below = own[3] === 1 || !el.parentElement ? [[0, 0, 0]] : grounds(el.parentElement)
    const flat = below.map(base => over(own, base))
    const stops = style.backgroundImage.match(/rgba?\([^)]+\)/g) ?? []
    return [...flat, ...stops.flatMap(stop => flat.map(base => over(parse(stop), base)))]
  }
  let contrast = Infinity
  for (const el of globalThis.document.body.querySelectorAll('*')) {
    if (!el.checkVisibility() || ![...el.childNodes].some(n => n.nodeType === 3 && n.textContent.trim())) continue
    for (const ground of grounds(el)) {
      const [a, b] = [luminance(over(parse(globalThis.getComputedStyle(el).color), ground)), luminance(ground)]
      contrast = Math.min(contrast, (Math.max(a, b) + .05) / (Math.min(a, b) + .05))
    }
  }
  const seen = selector => [...globalThis.document.querySelectorAll(selector)].filter(el => el.checkVisibility()).length
  return [globalThis.document.documentElement.scrollWidth, contrast, globalThis.document.scripts.length, seen('h1'),
    seen('aside [aria-current], details[open] [aria-current]')]
}

function unseen() {
  return [...globalThis.document.querySelectorAll('main :is(h1, h2, h3, p, li, td, pre), header nav a')]
    .filter(el => !el.checkVisibility()).map(el => el.textContent.slice(0, 60))
}

async function key(key, code, modifiers = 0) {
  for (const type of ['rawKeyDown', 'keyUp'])
    await send('Input.dispatchKeyEvent', { type, key, code: key, windowsVirtualKeyCode: code, modifiers })
}

async function resize(width, height) {
  await send('Emulation.setDeviceMetricsOverride', { width, height, deviceScaleFactor: 1, mobile: width < 500 })
}

async function open(url) {
  await send('Page.navigate', { url })
  for (let attempt = 0; attempt < 100; attempt++) {
    if (await evaluate('document.readyState === "complete" && location.href === ' + JSON.stringify(url))) return
    await new Promise(resolve => setTimeout(resolve, 25))
  }
  assert.fail('did not load ' + url)
}

async function capture(name, full) {
  const { data } = await send('Page.captureScreenshot', full ? { captureBeyondViewport: true, clip: full } : {})
  writeFileSync(join(shots, name), Buffer.from(data, 'base64'))
}

async function checkFocus(name) {
  const count = await evaluate(`[...document.querySelectorAll('a, button, input, summary')]
    .filter(el => el.checkVisibility()).length`)
  let last = ''
  for (let step = 0; step < 2 * count; step++) {
    await key('Tab', 9)
    const [tag, outline, inside] = await evaluate(`(() => {
      const el = document.activeElement, box = el.getBoundingClientRect()
      return [el.outerHTML.slice(0, 90), getComputedStyle(el).outlineStyle,
        box.bottom > 0 && box.top < innerHeight && box.right > 0 && box.left < innerWidth]
    })()`)
    if (tag.startsWith('<body') || step && tag.startsWith('<a class="skip"')) break
    assert.notEqual(outline, 'none', name + ' focus not shown on ' + tag)
    assert.ok(inside, name + ' focus outside the screen on ' + tag)
    last = tag
  }
  const end = name === 'index.html' ? /^<a href="https:\/\/github\.com\/awjreynolds\/noctium">GitHub / : /<a href=".*guarantees\/#C-/
  assert.match(last, end, name + ' Tab stopped before the end')
}

async function checkHome() {
  for (const [width, height] of [[390, 844], [1440, 1000]]) {
    await resize(width, height)
    await open(hosted.href)
    const low = await evaluate(`[...document.querySelectorAll('.intro h1, .intro p, .intro .actions a')]
      .filter(el => el.getBoundingClientRect().bottom > innerHeight).map(el => el.textContent)`)
    assert.deepEqual(low, [], 'below the first screen at ' + width)
  }
  const counts = Array(511).fill(0)
  for (let a = 0; a < 256; a++) for (let b = 0; b < 256; b++) counts[a + b]++
  const shown = await evaluate(`Array.from({ length: 511 }, (_, n) => {
    const input = document.querySelector('#sum')
    input.value = n
    input.dispatchEvent(new Event('input'))
    return ['#n', '#pairs', '#example'].map(id => document.querySelector(id).textContent)
  })`)
  for (const [n, [sum, pairs, example]] of shown.entries()) {
    assert.equal(sum, String(n))
    assert.equal(pairs, counts[n] === 1 ? '1 possible pair' : counts[n] + ' possible pairs')
    const values = example.match(/\d+/g).map(Number)
    assert.ok(values.every(value => value <= 255))
    if (counts[n] === 1) assert.equal(2 * values[0], n)
    else assert.deepEqual([values[0] + values[1], values[2] + values[3], values[0] !== values[2]], [n, n, true])
  }
  const panels = `['circuit', 'lemma'].map(id => document.getElementById(id).checkVisibility())`
  assert.deepEqual(await evaluate(panels), [true, false])
  await evaluate(`document.querySelector('[data-panel=lemma]').focus()`)
  await key(' ', 32)
  assert.deepEqual(await evaluate(panels), [false, true])
  await evaluate(`document.querySelector('.copy').click()`)
  await new Promise(resolve => setTimeout(resolve, 100))
  assert.match(await evaluate(`document.querySelector('.copy').textContent`), /^(Copied|Selected)$/)
  console.log('PASS first screen, 511 slider sums, code tabs and copy button')
}

async function checkSearch() {
  await open(new URL('start/', hosted).href)
  await key('k', 75, 2)
  await evaluate(`new Promise(done => setTimeout(done, 300))`, true)
  const find = async text => evaluate(`(() => {
    const input = document.querySelector('#query')
    input.value = ${JSON.stringify(text)}
    input.dispatchEvent(new Event('input'))
    return [...document.querySelectorAll('.results > :not([hidden])')].map(el => el.dataset.page ?? el.id)
  })()`)
  assert.equal(await evaluate('document.activeElement.id'), 'query')
  assert.equal(await evaluate(`getComputedStyle(document.activeElement).outlineStyle`), 'solid')
  assert.equal((await find('')).length, pages.length - 2)
  assert.deepEqual(await find('omega'), ['proof'])
  assert.deepEqual(await find('nosuchword'), ['empty'])
  if (shots) await capture('search.png')
  await key('Escape', 27)
  assert.equal(await evaluate(`document.querySelector('dialog').open`), false)
  await key('k', 75, 2)
  await find('omega')
  await key('Enter', 13)
  await new Promise(resolve => setTimeout(resolve, 500))
  assert.equal(await evaluate('location.href'), new URL('proof/', hosted).href)
  console.log('PASS search by keyboard, no result, Escape and Enter')
}

async function checkWithoutScript() {
  await send('Emulation.setScriptExecutionDisabled', { value: true })
  for (const [width, height] of [[390, 844], [1440, 1000]]) {
    await resize(width, height)
    for (const name of pages) {
      await open(new URL(name.replace(/index\.html$/, ''), hosted).href)
      assert.deepEqual(await evaluate('(' + unseen + ')()'), [], name + ' hides text without scripts')
      assert.equal(await evaluate(`[...document.querySelectorAll('button')].some(el => el.checkVisibility())`), false)
    }
  }
  await send('Emulation.setScriptExecutionDisabled', { value: false })
  console.log('PASS', pages.length, 'pages readable without scripts at both widths')
}

try {
  console.log((await send('Browser.getVersion')).product)
  const { targetId } = await send('Target.createTarget', { url: 'about:blank' })
  sessionId = (await send('Target.attachToTarget', { targetId, flatten: true })).sessionId
  await send('Page.bringToFront')
  await send('Network.enable')
  const missing = new URL('old/guide/deep/missing.html', hosted)
  assert.equal((await fetch(missing)).status, 404)
  assert.equal((await fetch(hosted)).status, 200)
  assert.ok(pages.includes('index.html'))
  for (const [base, width, height] of [[hosted, 390, 844], [hosted, 1440, 1000], [site, 1440, 1000]]) {
    await resize(width, height)
    let min = Infinity
    for (const name of pages) {
      const errorPage = name === '404.html'
      const address = base === hosted ? name.replace(/index\.html$/, '') : name
      const url = base === hosted && errorPage ? missing.href : new URL(address, base).href
      await open(url)
      const [size, ratio, scripts, headings, active] = await evaluate('(' + inspect + ')()')
      assert.equal(await evaluate('getComputedStyle(document.' + (errorPage ? 'documentElement' : 'body') +
        ').backgroundColor'), 'rgb(11, 11, 17)', name)
      const links = await evaluate('Array.from(document.querySelectorAll("[href]"), a => [a.getAttribute("href"), a.href])')
      for (const [href, resolved] of links) {
        assert.equal(resolved, new URL(href, url).href)
        if (/^https:\/\/github\.com\/awjreynolds\/noctium(\/(blob|tree)\/main\/|$)/.test(href)) continue
        if (errorPage && href === 'https://awjreynolds.github.io/noctium/') continue
        assert.ok(resolved.startsWith(base.href), resolved)
        const { hash, pathname } = new URL(resolved)
        const target = href.startsWith('#') ? name
          : decodeURI(pathname.slice(base.pathname.length)).replace(/(^|\/)$/, '$1index.html')
        assert.ok(published.includes(target), resolved)
        if (hash) assert.ok(readFileSync(new URL(target, site), 'utf8').includes('id="' + hash.slice(1) + '"'), resolved)
      }
      assert.equal(size, width, name)
      assert.ok(ratio >= 4.5, name + ' contrast ' + ratio)
      min = Math.min(min, ratio)
      const guide = !errorPage && name !== 'index.html' && width > 900
      assert.deepEqual([scripts, headings, active], [errorPage ? 0 : 1, 1, guide ? 1 : 0], name)
      if (shots && base === hosted) {
        await capture(width + '-' + name.replace('/index.html', '').replace('.html', '') + '.png', {
          x: 0, y: 0, width, height: await evaluate('document.documentElement.scrollHeight'), scale: 1
        })
      }
      await key('Tab', 9)
      assert.equal(await evaluate('document.activeElement.className'), 'skip', name)
      assert.equal(await evaluate('getComputedStyle(document.activeElement).outlineStyle'), 'solid')
      await key('Enter', 13)
      assert.equal(await evaluate('document.activeElement.id'), 'main', name)
      if (base === hosted && !errorPage) {
        await open('about:blank')
        await open(url)
        await checkFocus(name)
      }
    }
    console.log('PASS', base.href, width, pages.length, 'pages, no overflow, Tab/Enter skip, focus shown, minimum contrast', min.toFixed(2))
  }
  await checkHome()
  await checkSearch()
  await checkWithoutScript()
  const outside = requests.filter(url => !url.startsWith(hosted.origin + '/') && !url.startsWith(site.href) && url !== 'about:blank')
  assert.deepEqual(outside, [], 'request to another place')
  console.log('PASS', requests.length, 'requests, none to another host')
} finally {
  server.close()
  const exit = once(chrome, 'exit')
  sessionId = undefined
  await send('Browser.close').catch(() => chrome.kill())
  await exit
  rmSync(profile, { recursive: true, force: true })
}
