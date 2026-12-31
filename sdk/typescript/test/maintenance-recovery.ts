import { transact, transactions } from "../src/transaction.js"
import type { Driver, MaintenanceRecoveryDriver } from "../src/transaction.js"
import type { Cancellation, Receipt } from "../src/index.js"

declare const maintenance: MaintenanceRecoveryDriver
declare const fresh: Driver
declare const checkpoint: string
declare const signal: Cancellation
maintenance.step("observe", signal)

const recovery = transactions(maintenance)
const receipt: Promise<Receipt> = recovery.recover(checkpoint)
const resumed: Promise<Receipt> = transact(maintenance, checkpoint)
const submitted: Promise<Receipt> = transactions(fresh).submit()

// @ts-expect-error A maintenance driver has no fresh submission path.
recovery.submit()
// @ts-expect-error Both entry points require a transaction ID.
recovery.recover()
// @ts-expect-error A missing checkpoint must never select preparation.
transact(maintenance)
// @ts-expect-error Recovery never requests a new signature or submission.
maintenance.step("submit")
