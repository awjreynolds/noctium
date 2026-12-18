import { build } from 'vite'
import { resolve } from 'node:path'
await build({
  mode: 'preprod',
  build: {
    outDir: 'dist-offline',
    rollupOptions: {input: [resolve('index.html'), resolve('offline.html')]}
  }
})
