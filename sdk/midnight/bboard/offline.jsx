// Extra entry point for the original App. Supply local providers through its
// React context. No wallet, fabricated receipts, network or transaction hashes.
import './src/globals'
import React from 'react'
import { createRoot } from 'react-dom/client'
import { ThemeProvider, CssBaseline } from '@mui/material'
import { BehaviorSubject, of } from 'rxjs'
import { sampleContractAddress, createCircuitContext, createConstructorContext } from '@midnight-ntwrk/compact-runtime'
import { setNetworkId } from '@midnight-ntwrk/midnight-js-network-id'
import { Contract, witnesses } from '../contract/src/index'
import { BBoardAPI } from '../api/src/index'
import { DeployedBoardContext } from './src/contexts/DeployedBoardContext'
import { theme } from './src/config/theme'
import App from './src/App'

setNetworkId('undeployed')
const boards = new Map()
const boardDeployments$ = new BehaviorSubject([])
function resolve(address) {
  if (address) {
    const existing = boards.get(address)
    if (existing) return existing
    const error = new Error('Only local boards in this tab are available')
    const failed = of({status: 'failed', error})
    boardDeployments$.next([...boardDeployments$.value, failed])
    return failed
  }
  const contractAddress = sampleContractAddress()
  const contract = new Contract(witnesses)
  const privateState = {secretKey: crypto.getRandomValues(new Uint8Array(32))}
  const initial = contract.initialState(createConstructorContext(privateState, '0'.repeat(64)))
  let context = createCircuitContext(contractAddress, initial.currentZswapLocalState,
    initial.currentContractState, initial.currentPrivateState)
  const states = new BehaviorSubject(initial.currentContractState)
  const call = (name, ...args) => {
    context = contract.impureCircuits[name](context, ...args).context
    states.next({data: context.currentQueryContext.state})
  }
  // The archived API constructor is TypeScript-private. Instantiate only in
  // this simulator harness to exercise its original state projection and calls.
  const api = new BBoardAPI({
    deployTxData: {public: {contractAddress}},
    callTx: {post: message => call('post', message), takeDown: () => call('takeDown')}
  }, {
    privateStateProvider: {setContractAddress() {}, get: async () => privateState},
    publicDataProvider: {contractStateObservable: () => states}
  })
  const deployment = of({status: 'deployed', api})
  boards.set(contractAddress, deployment)
  boardDeployments$.next([...boardDeployments$.value, deployment])
  return deployment
}

createRoot(document.getElementById('root')).render(
  <ThemeProvider theme={theme}>
    <CssBaseline />
    <DeployedBoardContext.Provider value={{boardDeployments$, resolve}}>
      <App />
    </DeployedBoardContext.Provider>
  </ThemeProvider>
)
