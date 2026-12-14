//! A build selects exactly one native source profile. Release and banner are distinct.
use serde_json::{Value as Json, json};
#[cfg(feature = "zkir-330")]
pub const NAME: &str = "midnight-ledger-9-zkir-continuation-3.3.0";
#[cfg(feature = "zkir-321")]
pub const NAME: &str = "midnight-ledger-9-zkir-3.2.1";
#[cfg(feature = "zkir-320")]
pub const NAME: &str = "midnight-ledger-9";
#[cfg(feature = "zkir-330")]
pub const ABI: &str = "midnight-ledger-9-zkir-continuation-3.3.0";
#[cfg(feature = "zkir-321")]
pub const ABI: &str = "midnight-ledger-9-zkir-3.2.1";
#[cfg(feature = "zkir-320")]
pub const ABI: &str = "midnight-ledger-9-zkir-3.2.0";
#[cfg(feature = "zkir-330")]
pub const RELEASE: &str = "3.3.0-continuation";
#[cfg(feature = "zkir-321")]
pub const RELEASE: &str = "3.2.1";
#[cfg(feature = "zkir-320")]
pub const RELEASE: &str = "3.2.0";
#[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
pub const REVISION: &str = "7a51b3385bbf4bce3604df87a7c70867c9ab43c0";
#[cfg(feature = "zkir-320")]
pub const REVISION: &str = "446c7fecc6bd41dab99ebe89ab404e9d077d11a9";
pub const CLI_BANNER: &str = "midnight-zkir 3.2.0";
pub const CRATE_VERSION: &str = "3.2.0";
pub fn target_json() -> Json {
    let mut profile = json!({"schemaVersion":1,"name":NAME,"ledger":"9.1.0.1","zkir":RELEASE,"circuits":"7.3.0","zkStdlib":"2.4.0","proofServer":"9.0.0","onchainRuntime":"4.0.1","qualification":"source-baseline-unqualified"});
    if cfg!(feature = "zkir-330") {
        profile["qualification"] = json!("local-continuation-unqualified");
        profile["nativeSource"] = json!({"repository":"local:runtime/vendor/zkir-continuation","tag":"poseidon-permutation-v1-continuation","revision":REVISION,"declaredCrateVersion":CRATE_VERSION,"reportedCliVersion":CLI_BANNER});
        profile["vendorSha256"] =
            json!("48275732b4cd9f8ab592cbd5955a71419669d7d5d31fdc915ae4a385062f3f5a");
        profile["vendorFileCount"] = json!(398);
    } else if cfg!(feature = "zkir-321") {
        profile["qualification"] = json!("selected-native-subset-qualified");
        profile["nativeSource"] = json!({"repository":"https://github.com/midnightntwrk/midnight-zkir","tag":"zkir-3.2.1","revision":REVISION,"declaredCrateVersion":CRATE_VERSION,"reportedCliVersion":CLI_BANNER});
    }
    profile
}
/// Legacy unlabeled plans are 3.2.0 inputs only. A 3.2.1 consumer requires explicit provenance.
pub fn validate_plan(target: Option<&str>, profile: Option<&Json>) -> bool {
    match (target, profile) {
        (None, None) => cfg!(feature = "zkir-320"),
        (Some(target), Some(profile)) => target == NAME && *profile == target_json(),
        _ => false,
    }
}
