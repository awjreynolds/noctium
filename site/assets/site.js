const el = s => globalThis.document.querySelector(s)
const all = s => globalThis.document.querySelectorAll(s)
const dialog = el('dialog')
const search = el('#query')

function matches() {
  const words = search.value.toLowerCase().trim().split(/\s+/)
  const links = [...dialog.querySelectorAll('a')]
  for (const link of links) {
    const terms = globalThis.searchTerms?.[link.dataset.page] ?? link.textContent.toLowerCase()
    link.hidden = !words.every(word => terms.includes(word))
  }
  el('#empty').hidden = links.some(link => !link.hidden)
}

function openSearch() {
  if (dialog.open) return
  if (!el('script[data-search]')) {
    const index = globalThis.document.createElement('script')
    index.dataset.search = ''
    index.src = dialog.dataset.index
    index.onload = matches
    globalThis.document.head.append(index)
  }
  search.value = ''
  matches()
  dialog.showModal()
  search.focus()
}

el('#search').hidden = false
el('#search').onclick = openSearch
el('#close').onclick = () => dialog.close()
search.oninput = matches
dialog.onclick = event => { if (event.target === dialog) dialog.close() }
globalThis.document.addEventListener('keydown', event => {
  if ((event.metaKey || event.ctrlKey) && event.key.toLowerCase() === 'k') {
    event.preventDefault()
    openSearch()
  }
  if (event.key === 'Escape' && dialog.open) {
    event.preventDefault()
    dialog.close()
  }
  if (event.key === 'Enter' && globalThis.document.activeElement === search) {
    dialog.querySelector('a:not([hidden])')?.click()
  }
})

const copyIcon = '<svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7"><rect x="8" y="8" width="12" height="13" rx="2"/><path d="M15 5V3H3v13h2"/></svg>'

async function copy(button, code) {
  try {
    await navigator.clipboard.writeText(code.textContent)
    button.textContent = 'Copied'
  } catch {
    globalThis.getSelection().selectAllChildren(code)
    button.textContent = 'Selected'
  }
  setTimeout(() => { button.innerHTML = copyIcon }, 1700)
}

for (const block of all('pre')) {
  const button = globalThis.document.createElement('button')
  button.type = 'button'
  button.className = 'copy'
  button.title = 'Copy code'
  button.setAttribute('aria-label', 'Copy code')
  button.innerHTML = copyIcon
  button.onclick = () => copy(button, block.querySelector('code'))
  block.append(button)
}

const slider = el('#sum')

function showPairs() {
  const n = Number(slider.value)
  const low = Math.max(0, n - 255)
  const high = Math.min(255, n)
  const count = high - low + 1
  el('#n').textContent = n
  el('#pairs').textContent = count === 1 ? '1 possible pair' : count + ' possible pairs'
  el('#example').textContent = count === 1
    ? 'Both inputs must be ' + low + '.'
    : low + ' + ' + high + ' or ' + (low + 1) + ' + ' + (high - 1) + ', for example.'
  slider.style.setProperty('--pos', (100 * n / 510) + '%')
  for (const mark of all('[data-n]')) mark.setAttribute('aria-pressed', String(Number(mark.dataset.n) === n))
}

function showPanel(chosen) {
  for (const tab of all('[data-panel]')) {
    tab.setAttribute('aria-pressed', String(tab === chosen))
    globalThis.document.getElementById(tab.dataset.panel).hidden = tab !== chosen
  }
}

if (slider) {
  el('#slider').hidden = false
  slider.oninput = showPairs
  for (const mark of all('[data-n]')) mark.onclick = () => { slider.value = mark.dataset.n; showPairs() }
  showPairs()
  el('.tabs').hidden = false
  for (const tab of all('[data-panel]')) tab.onclick = () => showPanel(tab)
  showPanel(el('[data-panel]'))
}
