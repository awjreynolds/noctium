import { submitPreparedMaintenance, transactions } from "../src/transaction.js"
import type { Driver, MaintenanceRecoveryDriver, PreparedMaintenanceDriver, SubmittedMaintenance } from "../src/transaction.js"

declare const prepared: PreparedMaintenanceDriver
declare const recovery: MaintenanceRecoveryDriver
declare const fresh: Driver
declare const checkpoint: string

const submitted: Promise<SubmittedMaintenance> = submitPreparedMaintenance(prepared, checkpoint)

// @ts-expect-error The native checkpoint is required.
submitPreparedMaintenance(prepared)
// @ts-expect-error Fresh call and deployment drivers have a different event.
submitPreparedMaintenance(fresh, checkpoint)
// @ts-expect-error The recovery driver lacks submit authority.
submitPreparedMaintenance(recovery, checkpoint)
// @ts-expect-error The prepared driver lacks observation and commit authority.
transactions(prepared)
// @ts-expect-error Prepared maintenance already carries a signature.
prepared.step("prepare")
