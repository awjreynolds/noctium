use anyhow::{Result, anyhow};
use serde::Deserialize;
use serde_json::Value as Json;
use std::collections::BTreeMap;

#[derive(Clone, Deserialize)]
pub struct Config {
    #[serde(deserialize_with = "deserialize_unique_config_map")]
    pub inputs: BTreeMap<String, Json>,
    #[serde(deserialize_with = "deserialize_unique_config_map")]
    pub state: BTreeMap<String, Json>,
    #[serde(rename = "negativeCases", default)]
    pub negative_cases: Vec<NegativeCase>,
    #[serde(rename = "replayReason", default)]
    pub replay_reason: RejectionReason,
}

pub(crate) fn deserialize_unique_config_map<'de, D>(
    deserializer: D,
) -> Result<BTreeMap<String, Json>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct UniqueMap;

    impl<'de> serde::de::Visitor<'de> for UniqueMap {
        type Value = BTreeMap<String, Json>;

        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("an object with unique member names")
        }

        fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
        where
            A: serde::de::MapAccess<'de>,
        {
            let mut values = BTreeMap::new();
            while let Some(key) = map.next_key::<String>()? {
                let std::collections::btree_map::Entry::Vacant(entry) = values.entry(key) else {
                    return Err(serde::de::Error::custom("duplicate configuration member"));
                };
                entry.insert(map.next_value()?);
            }
            Ok(values)
        }
    }

    deserializer.deserialize_map(UniqueMap)
}

/// Private decoding errors retain locations, never parser messages or values.
pub fn parse_private_config(bytes: &[u8]) -> Result<Config> {
    serde_json::from_slice(bytes).map_err(|error| {
        anyhow!(
            "invalid private configuration (line {}, column {})",
            error.line(),
            error.column()
        )
    })
}
#[derive(Clone, Copy, Default, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RejectionReason {
    #[default]
    Circuit,
    StateTranscript,
}

#[derive(Clone, Deserialize)]
pub struct NegativeCase {
    #[serde(default)]
    pub reason: RejectionReason,
    pub name: String,
    #[serde(deserialize_with = "deserialize_unique_config_map")]
    pub inputs: BTreeMap<String, Json>,
}
