// Interrupt after a durable write but before returning its acknowledgement.
struct CutDispatch<'a> {
    inner: &'a DirectoryJournal,
    remaining: Cell<usize>,
}
impl JournalStore for CutDispatch<'_> {
    async fn load(&self, id: &str) -> std::result::Result<StoredRecord, HostFailure> {
        self.inner.load(id).await
    }
    async fn persist(
        &self,
        record: &RecoveryRecord,
        previous: Option<u64>,
    ) -> std::result::Result<StoreAcknowledgement, HostFailure> {
        let ack = self.inner.persist(record, previous).await?;
        self.remaining.set(self.remaining.get() - 1);
        if self.remaining.get() == 0 {
            return Err(HostFailure);
        }
        Ok(ack)
    }
    async fn compare_exchange(
        &self,
        _: &RecoveryRecord,
    ) -> std::result::Result<CasReceipt, HostFailure> {
        panic!("unexpected exchange before observation")
    }
}

#[test]
fn paired_dispatch_recovers_preparation_without_repeating_submission() {
    block_on(async {
        for cut in 1..=4 {
            let dir = PairedDirectory::new();
            let chain = paired_chain();
            chain.inner.submission.set(Submission::Broadcast);
            let digest = {
                let mut pair = paired_attempt(composed_bound());
                let store = dir.open();
                let interrupted = CutDispatch {
                    inner: &store,
                    remaining: Cell::new(cut),
                };
                let digest = pair.immutable_digest().unwrap();
                assert_eq!(
                    pair.submit_once(&chain, &interrupted).await,
                    Err(Error::Persistence)
                );
                assert!(chain.inner.sent.borrow().is_empty());
                digest
            };
            let store = dir.open();
            paired_check_private(&store, [None, None]);
            if cut == 1 {
                // The second writer never reached storage. Recreate the same authorized inputs.
                let mut retry = paired_attempt(composed_bound());
                assert_eq!(retry.immutable_digest().unwrap(), digest);
                assert_eq!(
                    retry.submit_once(&chain, &store).await,
                    Ok(Submission::Broadcast)
                );
            } else {
                let mut retry = paired_recover(&store, &digest).await;
                let mut stale = paired_recover(&store, &digest).await;
                if cut == 4 {
                    // Both Submitted writes survived. Treat the dispatch as unknown.
                    assert_eq!(retry.submit_once(&chain, &store).await, Err(Error::State));
                    assert!(chain.inner.sent.borrow().is_empty());
                    continue;
                }
                assert_eq!(
                    retry.submit_once(&chain, &store).await,
                    Ok(Submission::Broadcast)
                );
                assert_eq!(
                    stale.submit_once(&chain, &store).await,
                    Err(Error::Persistence)
                );
            }
            assert_eq!(chain.inner.sent.borrow().len(), 1);
            let mut reloaded = paired_recover(&store, &digest).await;
            assert_eq!(
                reloaded.submit_once(&chain, &store).await,
                Err(Error::State)
            );
            assert_eq!(chain.inner.sent.borrow().len(), 1);
        }
    });
}
