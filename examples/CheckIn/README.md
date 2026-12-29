# Check in once

The app lives in examples/CheckIn/app.ts. A visitor checks in once on a
fresh deployment. The contract records the visitor number in a public cell.
Zero means nobody checked in. The contract refuses a second check-in.

Use the Lean compiler's TypeScript binding and the SDK's codecs.
The existing generated client expects a transaction receipt. The persistent
project host returns a public view instead. Add a project adapter to the
generated client so authors need no receipt conversion or journal access.

Use openProject, the existing build helpers, locked authority, the managed
local node and Rust's DirectoryJournal. Only the Node host sees paths,
approvals and deployment bundles. Chrome runs the same bundle through a
private debugging pipe to the host. No listening app server, extension,
second journal, framework or new package.

Keep the public address from deployment. Check the project address before
a call and on every returned view. After a lost reply, read only. Rust
checks the original attempt against finalized history and finishes pending
work. Report the resulting visitor or an empty cell. On an unresolved
attempt stop and request another read. Never replay the write.
