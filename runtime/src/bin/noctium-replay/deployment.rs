use super::*;

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub(super) enum Deployment {
    Accepted {
        deployed: String,
        constructor: Fields,
        after: Fields,
    },
    Refused {
        #[serde(rename = "refusedDeployment")]
        refused: String,
        constructor: Fields,
        #[serde(default)]
        reason: Reason,
    },
}

#[derive(Default, Deserialize)]
pub(super) enum Reason {
    #[default]
    Assertion,
    #[serde(rename = "counterUnderflow")]
    CounterUnderflow,
}

impl Deployment {
    pub(super) fn check(&self, ops: &Operations, index: usize) -> Result<bool> {
        let (owner, args) = match self {
            Self::Accepted {
                deployed,
                constructor,
                ..
            } => (deployed, constructor),
            Self::Refused {
                refused,
                constructor,
                ..
            } => (refused, constructor),
        };
        let mut plans = ops
            .iter()
            .filter(|(name, _)| {
                name.rsplit_once('.')
                    .is_some_and(|(contract, _)| contract == owner)
            })
            .peekable();
        ensure!(plans.peek().is_some(), "unknown deployment contract");
        for (_, operation) in plans {
            let plan = &operation.plan;
            let result = construct_state(plan, args);
            match self {
                Self::Accepted { after, .. } => {
                    let state = result.context("constructor arguments")?;
                    let expected = replay_state(plan, after).context("deployment state")?;
                    ensure!(
                        state.get_ref() == expected.get_ref(),
                        "deployment {index}: constructor state"
                    );
                }
                Self::Refused { reason, .. } => {
                    let Err(error) = result else {
                        bail!("deployment {index} unexpectedly accepted")
                    };
                    use noctium_runtime::constructor::ConstructorRefusal;
                    if !matches!(
                        (reason, error.downcast_ref::<ConstructorRefusal>()),
                        (Reason::Assertion, Some(ConstructorRefusal::Assertion))
                            | (
                                Reason::CounterUnderflow,
                                Some(ConstructorRefusal::CounterUnderflow)
                            )
                    ) {
                        return Err(error.context("constructor arguments"));
                    }
                }
            }
        }
        Ok(matches!(self, Self::Accepted { .. }))
    }
}
