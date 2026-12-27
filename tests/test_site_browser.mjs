import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'

const site = new URL('../build/noctium-site/', import.meta.url)
const pages = readdirSync(site).filter(name => name.endsWith('.html'))
const server = createServer((request, response) => {
  const path = new URL(request.url, 'http://127.0.0.1').pathname
  const name = path === '/noctium/' ? 'index.html' : path.slice('/noctium/'.length)
  const found = path.startsWith('/noctium/') && (pages.includes(name) || name === 'style.css')
  response.writeHead(found ? 200 : 404, {
    'Content-Type': found && name === 'style.css' ? 'text/css' : 'text/html; charset=utf-8'
  })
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
chrome.stdio[4].setEncoding('utf8').on('data', chunk => {
  const messages = (buffer + chunk).split('\0')
  buffer = messages.pop()
  for (const line of messages) {
    const reply = JSON.parse(line)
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

async function evaluate(expression) {
  const value = await send('Runtime.evaluate', { expression, returnByValue: true })
  assert.equal(value.exceptionDetails, undefined, JSON.stringify(value.exceptionDetails))
  return value.result.value
}

function inspect() {
  function luminance(color) {
    const rgb = color.match(/[0-9.]+/g).slice(0, 3).map(v => v / 255)
    const [r, g, b] = rgb.map(v => v <= .04045 ? v / 12.92 : ((v + .055) / 1.055) ** 2.4)
    return .2126 * r + .7152 * g + .0722 * b
  }
  let contrast = Infinity
  for (const el of document.body.querySelectorAll('*')) {
    if (![...el.childNodes].some(n => n.nodeType === 3 && n.textContent.trim())) continue
    let parent = el
    while (getComputedStyle(parent).backgroundColor === 'rgba(0, 0, 0, 0)') parent = parent.parentElement
    const a = luminance(getComputedStyle(el).color)
    const b = luminance(getComputedStyle(parent).backgroundColor)
    contrast = Math.min(contrast, (Math.max(a, b) + .05) / (Math.min(a, b) + .05))
  }
  return [document.documentElement.scrollWidth, contrast, document.scripts.length,
    document.querySelectorAll('h1').length, document.querySelectorAll('nav [aria-current]').length]
}

async function key(key, code) {
  for (const type of ['rawKeyDown', 'keyUp'])
    await send('Input.dispatchKeyEvent', { type, key, code: key, windowsVirtualKeyCode: code })
}

try {
  console.log((await send('Browser.getVersion')).product)
  const { targetId } = await send('Target.createTarget', { url: 'about:blank' })
  sessionId = (await send('Target.attachToTarget', { targetId, flatten: true })).sessionId
  await send('Page.bringToFront')
  const missing = new URL('old/guide/deep/missing.html', hosted)
  assert.equal((await fetch(missing)).status, 404)
  assert.equal((await fetch(hosted)).status, 200)
  assert.ok(pages.includes('index.html'))
  for (const [base, width, height] of [[hosted, 390, 844], [hosted, 1440, 1000], [site, 1440, 1000]]) {
    await send('Emulation.setDeviceMetricsOverride', { width, height, deviceScaleFactor: 1, mobile: width < 500 })
    let min = Infinity
    for (const name of pages) {
      const errorPage = name === '404.html'
      const url = base === hosted && errorPage ? missing.href : new URL(name, base).href
      await send('Page.navigate', { url })
      for (let attempt = 0; attempt < 100; attempt++) {
        if (await evaluate('document.readyState === "complete" && location.href === ' + JSON.stringify(url))) break
        await new Promise(resolve => setTimeout(resolve, 25))
      }
      assert.equal(await evaluate('location.href'), url)
      const [size, ratio, scripts, headings, active] = await evaluate('(' + inspect + ')()')
      assert.equal(await evaluate('getComputedStyle(document.documentElement).backgroundColor'), 'rgb(250, 250, 246)', name)
      const links = await evaluate('Array.from(document.querySelectorAll("[href]"), a => [a.getAttribute("href"), a.href])')
      for (const [href, resolved] of links) {
        assert.equal(resolved, new URL(href, url).href)
        if (href === 'https://github.com/awjreynolds/noctium') continue
        if (errorPage && href === 'https://awjreynolds.github.io/noctium/') continue
        assert.ok(resolved.startsWith(base.href), resolved)
        const [path, fragment] = href.split('#')
        const target = path || name
        assert.ok(pages.includes(target) || target === 'style.css', resolved)
        if (fragment) assert.ok(readFileSync(new URL(target, site), 'utf8').includes('id="' + fragment + '"'), resolved)
      }
      assert.equal(size, width, name)
      assert.ok(ratio >= 4.5, name + ' contrast ' + ratio)
      min = Math.min(min, ratio)
      assert.deepEqual([scripts, headings, active], [0, 1, errorPage ? 0 : 1], name)
      if (shots && base === hosted) {
        const { data } = await send('Page.captureScreenshot')
        writeFileSync(join(shots, width + '-' + name.replace('.html', '.png')), Buffer.from(data, 'base64'))
      }
      await key('Tab', 9)
      assert.equal(await evaluate('document.activeElement.className'), 'skip', name)
      assert.equal(await evaluate('getComputedStyle(document.activeElement).outlineStyle'), 'solid')
      await key('Enter', 13)
      assert.equal(await evaluate('document.activeElement.id'), 'main', name)
    }
    console.log('PASS', base.href, width, pages.length, 'pages, no overflow or scripts, Tab/Enter skip, minimum contrast', min.toFixed(2))
  }
} finally {
  server.close()
  const exit = once(chrome, 'exit')
  sessionId = undefined
  await send('Browser.close').catch(() => chrome.kill())
  await exit
  rmSync(profile, { recursive: true, force: true })
}
