import { chromium } from 'playwright-core'
import assert from 'node:assert/strict'
import { preview } from 'vite'

const server = await preview({
  configFile: false, build: {outDir: 'dist-offline'},
  preview: {host: '127.0.0.1', port: 0}
})
let browser
try {
  browser = await chromium.launch({channel: 'chrome', headless: true})
  const page = await browser.newPage({serviceWorkers: 'block'})
  const errors = []
  page.on('pageerror', error => { console.error(error); errors.push(error) })
  page.setDefaultTimeout(8000)
  const url = 'http://127.0.0.1:' + server.httpServer.address().port
  await page.route('**/*', route =>
    new URL(route.request().url()).origin === url ? route.continue() : route.abort())
  await page.routeWebSocket('**/*', socket => socket.close())
  await page.goto(url + '/')
  await page.getByTestId('board-deploy-btn').waitFor()
  await page.goto(url + '/offline.html')
  await page.getByTestId('board-deploy-btn').click()
  const board = page.getByTestId('board-0')
  for (const message of ['Noctium', 'héllo!']) {
    await board.getByPlaceholder('Message to post').fill(message)
    await board.getByTestId('board-post-message-btn').click()
    assert.equal(await board.getByTestId('board-posted-message').innerText(), message)
    await board.getByTestId('board-take-down-message-btn').click()
    await board.getByPlaceholder('Message to post').waitFor()
  }
  assert.deepEqual(errors, [])
  console.log('Chrome: original entry loaded, local App posted and removed two messages')
} finally {
  await browser?.close()
  server.httpServer.close()
}
