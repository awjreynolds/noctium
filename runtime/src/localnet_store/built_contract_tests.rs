use super::*;
use crate::bundles::{Fixture, circuit_with_conditions};
use crate::{artifacts::Role, localnet::store::EqualSource};
use std::fs;

fn assembled(fixture: &Fixture, folder: &str, compiler: &str) -> BuiltBundle {
    let mut recipe = fixture.recipe();
    recipe.compiler_digest = compiler.repeat(64);
    for file in &mut recipe.files {
        if file.role == Role::Source {
            file.name = "Contract.lean".into();
        }
    }
    crate::bundles::assemble(recipe, &fixture.path(folder)).unwrap();
    let manifest = fs::read(fixture.path(folder).join("manifest.json")).unwrap();
    BuiltBundle {
        bundle: fixture.path(folder),
        manifest_sha256: hash(&manifest),
    }
}

struct Case {
    fixture: Fixture,
    recorded: Recorded,
}

impl Case {
    fn new() -> Self {
        let fixture = Fixture::new();
        let (contract, sources) = built_bundles(&[assembled(&fixture, "recorded", "c")]).unwrap();
        retained_bundles::save(&fixture.path("session"), &contract, &sources).unwrap();
        let recorded = Recorded {
            bundle: contract.identity().to_owned(),
            source: source_digest(&contract).unwrap(),
            equal_source: None,
            unsettled: false,
            locked: true,
        };
        fs::write(fixture.path("Contract.lean"), "import Noctium\n-- Text.\n").unwrap();
        Self { fixture, recorded }
    }
    fn present(&self) -> String {
        hash(&fs::read(self.fixture.path("Contract.lean")).unwrap())
    }
    fn compare(&self, bundles: Vec<BuiltBundle>) -> (Option<String>, usize) {
        let (compared, asked) = self.compared(Some(bundles));
        (compared.unwrap_or(None), asked)
    }
    fn refusal(&self, bundles: Option<Vec<BuiltBundle>>) -> String {
        self.compared(bundles).0.unwrap_err()
    }
    fn compared(
        &self,
        bundles: Option<Vec<BuiltBundle>>,
    ) -> (Result<Option<String>, String>, usize) {
        let mut asked = 0;
        let (session, project) = (self.fixture.path("session"), self.fixture.path(""));
        let equal = equal_source(&self.recorded, &session, &project, || {
            asked += 1;
            bundles
        });
        let source = match equal {
            Ok(equal) => Ok(equal.map(|equal| {
                assert_eq!(equal.bundle, self.recorded.bundle);
                equal.source
            })),
            Err(Unequal::OtherCompiler(reason) | Unequal::Other(reason)) => Err(reason),
        };
        (source, asked)
    }
}

#[test]
fn a_comment_leaves_the_contract_equal() {
    let case = Case::new();
    let built = assembled(&case.fixture, "built", "c");
    let (contract, _) = built_bundles(std::slice::from_ref(&built)).unwrap();
    assert_ne!(contract.identity(), case.recorded.bundle);
    assert_eq!(case.compare(vec![built]), (Some(case.present()), 1));
}

#[test]
fn another_rule_plan_or_compiler_is_not_equal() {
    let refused = (None, 1);
    let case = Case::new();
    let compiler = assembled(&case.fixture, "compiler", "d");
    assert_eq!(case.compare(vec![compiler]), refused);

    let case = Case::new();
    fs::write(case.fixture.path("entry.zkir"), circuit_with_conditions(1)).unwrap();
    case.fixture
        .record("call", "entry.impact.json", "entry.zkir");
    let circuit = assembled(&case.fixture, "circuit", "c");
    assert_eq!(case.compare(vec![circuit]), refused);

    let case = Case::new();
    let plan = fs::read_to_string(case.fixture.path("entry.impact.json")).unwrap();
    fs::write(case.fixture.path("entry.impact.json"), format!("{plan}\n")).unwrap();
    case.fixture
        .record("call", "entry.impact.json", "entry.zkir");
    let plan = assembled(&case.fixture, "plan", "c");
    assert_eq!(case.compare(vec![plan]), refused);
}

#[test]
fn a_missing_damaged_or_stale_build_is_not_equal() {
    let case = Case::new();
    assert_eq!(case.compare(Vec::new()), (None, 1));
    let mut built = assembled(&case.fixture, "built", "c");
    built.manifest_sha256 = "f".repeat(64);
    assert_eq!(case.compare(vec![built]), (None, 1));
    let stale = assembled(&case.fixture, "stale", "c");
    fs::write(case.fixture.path("Contract.lean"), "edited later").unwrap();
    assert_eq!(case.compare(vec![stale]), (None, 1));
}

#[test]
fn a_known_text_or_an_unsettled_attempt_asks_for_no_build() {
    let mut case = Case::new();
    case.recorded.equal_source = Some(EqualSource {
        bundle: case.recorded.bundle.clone(),
        source: case.present(),
    });
    assert_eq!(case.compare(Vec::new()), (None, 0));
    case.recorded.equal_source.as_mut().unwrap().bundle = "e".repeat(64);
    assert_eq!(case.compare(Vec::new()), (None, 1));
    case.recorded.unsettled = true;
    assert_eq!(case.compare(Vec::new()), (None, 0));
    case.recorded.unsettled = false;
    case.recorded.source = case.present();
    assert_eq!(case.compare(Vec::new()), (None, 0));
}

const LOCKED: &str =
    "Locked deployment differs from source. Use deploy --new to archive and redeploy.";

#[test]
fn another_compiler_is_named_beside_the_recorded_one() {
    let case = Case::new();
    let built = assembled(&case.fixture, "compiler", "d");
    assert_eq!(
        case.refusal(Some(vec![built])),
        "The deployed contract comes from another compiler. Recorded: leanprover/lean4:v4.35.0 \
         source cccccccccccc. Present: leanprover/lean4:v4.35.0 source dddddddddddd. Use the \
         recorded compiler, which accepts a new comment. Nothing sent."
    );
}

#[test]
fn a_failed_build_says_that_the_deployed_contract_is_unchanged() {
    assert_eq!(
        Case::new().refusal(None),
        "The edited contract does not build. The deployed contract is unchanged. Nothing sent."
    );
}

#[test]
fn a_changed_contract_names_its_first_difference() {
    let mut case = Case::new();
    assert_eq!(case.refusal(Some(Vec::new())), LOCKED);
    fs::write(case.fixture.path("entry.zkir"), circuit_with_conditions(1)).unwrap();
    case.fixture
        .record("call", "entry.impact.json", "entry.zkir");
    let circuit = || vec![assembled(&case.fixture, "circuit", "c")];
    let difference = "First difference: file circuit/entrypoint.zkir of operation call.";
    assert_eq!(
        case.refusal(Some(circuit())),
        format!("{LOCKED} {difference}")
    );
    fs::remove_dir_all(case.fixture.path("circuit")).unwrap();
    let built = circuit();
    case.recorded.locked = false;
    assert_eq!(
        case.refusal(Some(built)),
        format!(
            "Deployment differs from source. Restore the recorded revision or use deploy --new. \
             {difference}"
        )
    );
}

#[test]
fn a_call_and_a_preview_give_the_reason_of_a_comparison_and_a_read_goes_on() {
    let shown = |arguments: &[&str], reason| {
        settled(&Command::parse(arguments).unwrap(), Err(reason)).map(|present| {
            assert!(present.equal.is_none());
            present.other_compiler
        })
    };
    let compiler = || Unequal::OtherCompiler("another compiler".into());
    let named = Some("another compiler".to_owned());
    assert_eq!(shown(&["read"], compiler()), Ok(named));
    let changed = || Unequal::Other("changed".into());
    assert_eq!(shown(&["read"], changed()), Ok(None));
    for command in ["call", "preview"] {
        let refused = |reason| shown(&[command, "mint"], reason).unwrap_err();
        assert_eq!(refused(compiler()), "another compiler");
        assert_eq!(refused(changed()), "changed");
    }
}
