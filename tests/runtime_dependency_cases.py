import re
import tempfile
import unittest
from pathlib import Path

from code_rules import runtime_dependencies as DEPENDENCIES
from code_rules import tools as TOOLS


MODULES = {
    "lib.rs": "mod low;\nmod high;\nmod front;\npub use low::{Item, deep::Deep};\n",
    "low.rs": "pub mod deep;\npub struct Item;\npub enum Choice { One }\npub fn help() {}\n",
    "low/deep.rs": "pub struct Deep;\n",
    "front.rs": "mod inner;\npub use inner::Inside;\n",
    "front/inner.rs": "pub struct Inside;\n",
    "high.rs": "",
}
USES = {
    "use crate::low::Item;": {"low"},
    "use crate::{low::{Choice, deep::{self}}};": {"low", "low::deep"},
    "use crate::low::Item as Other;": {"low"},
    "use crate::{Item, Deep};": {"low", "low::deep"},
    "use crate::front::Inside;": {"front::inner"},
    "use crate::low;\nfn a() { low::deep::Deep; }": {"low", "low::deep"},
    "fn a() { crate::low::help(); }": {"low"},
    "fn a() -> super::front::Inside { b() }": {"front::inner"},
    "use crate::low::*;\nfn a() { help(); }": {"low"},
    "use crate::low::Choice::*;\nfn a() { One; }": {"low"},
    "enum A {\n#[cfg(test)]\nB,\nC(crate::low::Item),\n}": {"low"},
    "fn a() { match b {\n#[cfg(test)]\nB => {}\nC => crate::low::help(),\n} }": {"low"},
    "struct A {\n#[cfg(test)]\nb: u8,\nc: crate::low::Item,\n}": {"low"},
    "#[cfg(test)]\n#[allow(dead_code)]\nfn a(b: u8, c: u8) { crate::low::help(); }": set(),
    "#[test]\nfn a() { crate::low::help(); }": set(),
    "#[cfg(test)]\nuse crate::low::{Item, Choice};\nstruct A;": set(),
    "struct A;\n// crate::low::help()\nconst B: &str = \"crate::low\";": set(),
}


class RuntimeDependencies(unittest.TestCase):
    """The reader of runtime modules sees each way to name an item of another module."""

    def test_localnet_public_exports(self):
        source = (Path(__file__).resolve().parents[1] / "runtime/src/localnet.rs").read_text()
        exports = set(re.findall(r"^pub (?:mod|struct|enum|type|trait|fn|const) (\w+)", source, re.M))
        for tree in re.findall(r"^pub use ([^;]+);", source, re.M):
            exports.update(name for _, name in DEPENDENCIES.imports(tree))
        self.assertEqual(exports, {
            "journal", "live_project", "FinalizedContractState", "Error", "WitnessPreparationError",
            "DevelopmentFunding", "DEVELOPMENT_GENESIS", "Metadata", "Node",
            "ObservedInclusion", "ObservedSnapshot", "ProofCache", "Rpc", "ExplicitSeal",
        })

    def test_runtime_layers(self):
        root = Path(__file__).resolve().parents[1]
        table = (root / "docs/designs/runtime-layers.md").read_text()
        levels = {}
        for level, row in re.findall(r"^\| (\d+) \| [^|]+ \| ([^|]+) \|$", table, re.M):
            for name in re.findall(r"`([^`]+)`", row):
                self.assertNotIn(name, levels)
                levels[name] = int(level)
        graph = DEPENDENCIES.dependencies(DEPENDENCIES.production(root / "runtime/src"))
        layers = {}
        for name in graph.keys() - {"lib"}:
            group = name.partition("::")[0] + "::*"
            layers[name] = levels.get(name, levels.get(group) if "::" in name else None)
            self.assertIsNotNone(layers[name], name)
        self.assertEqual({
            (user, target) for user in layers for target in graph[user] - {"lib"}
            if layers[user] < layers[target]
        }, set())

    def test_preparation_dispatch_dependencies(self):
        sources = DEPENDENCIES.production(Path(__file__).resolve().parents[1] / "runtime/src")
        prefix = "preparation::cursor::"
        advance, stack = prefix + "advance", prefix + "stack"
        families = {"context", "counters", "lists", "maps", "merkle", "reads", "stack", "tokens"}
        graph = DEPENDENCIES.dependencies(sources)
        with self.subTest("active families"):
            self.assertEqual({prefix + name for name in families} - graph[advance], set())
        with self.subTest("recursive dispatch"):
            sources[advance] = sources[advance].replace("fn dispatch(", "pub(super) fn dispatch(", 1)
            sources[stack] = sources[stack].replace(
                "Ok(Op::Dup { n: 0 })", "super::advance::dispatch(self, &crate::plan::Instruction::Dup)", 1
            )
            cycles = DEPENDENCIES.cyclic_edges(DEPENDENCIES.dependencies(sources))
            self.assertIn((stack, advance), cycles)
            self.assertIn((advance, stack), cycles)

    def graph(self, **changed: str) -> dict:
        with tempfile.TemporaryDirectory() as folder:
            for name, text in (MODULES | changed).items():
                file = Path(folder) / name
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text(text)
            return DEPENDENCIES.dependencies(DEPENDENCIES.production(Path(folder)))

    def test_each_way_to_name_an_item(self):
        for text, expected in USES.items():
            with self.subTest(text):
                self.assertEqual(self.graph(**{"high.rs": text})["high"], expected)

    def test_a_child_names_its_parents_and_their_imports(self):
        for text, expected in {
            "use super::*;\nfn a() { help(); }": {"low"},
            "use super::*;\nfn a() { Inside; }": {"front::inner"},
            "use super::*;\nfn a() { Named; }": {"front::inner"},
            "use super::*;\nfn a() { b(); }": set(),
            "fn a() { super::super::front::Inside; }": {"front::inner"},
        }.items():
            with self.subTest(text):
                graph = self.graph(**{
                    "low.rs": MODULES["low.rs"] + "use crate::front::{Inside, Inside as Named};\n",
                    "low/deep.rs": MODULES["low/deep.rs"] + text,
                })
                self.assertEqual(graph["low::deep"], expected)

    def test_a_front_uses_only_the_children_that_its_own_code_names(self):
        self.assertEqual(self.graph()["front"], set())
        text = MODULES["front.rs"] + "fn a() { Inside; }"
        self.assertEqual(self.graph(**{"front.rs": text})["front"], {"front::inner"})

    def test_a_method_outside_the_module_of_its_type_counts(self):
        sources = {
            "low/deep.rs": "pub struct Deep;\nuse crate::Item;\nimpl Item { pub fn far(&self) {} }",
            "high.rs": "fn a(b: B) { b.far(); }",
        }
        self.assertEqual(self.graph(**sources)["high"], {"low::deep"})

    def modules(self, **sources: str) -> dict:
        """Read a crate that has only the named modules; `__` stands for `::`."""
        files = {name.replace("__", "/") + ".rs": text for name, text in sources.items()}
        for name in sources:
            parent, _, child = name.rpartition("__")
            owner = (parent.replace("__", "/") or "lib") + ".rs"
            files[owner] = f"pub mod {child};\n" + files.get(owner, "")
        with tempfile.TemporaryDirectory() as folder:
            for name, text in files.items():
                file = Path(folder) / name
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text(text)
            return DEPENDENCIES.dependencies(DEPENDENCIES.production(Path(folder)))

    def test_function_local_imports_do_not_hide_each_other(self):
        first = "pub fn a() { use crate::low::Item; let _ = Item; }\n"
        second = "fn b() { use crate::other::Item; let _ = Item; }\n"
        for order in (first + second, second + first):
            graph = self.modules(
                low="pub struct Item;\nfn c() { crate::high::a(); }",
                other="pub struct Item;",
                high=order,
            )
            with self.subTest(order):
                self.assertEqual(graph["high"], {"low", "other"})
                self.assertEqual(
                    DEPENDENCIES.cyclic_edges(graph), {("low", "high"), ("high", "low")}
                )

    def test_a_function_local_import_is_read_only_in_its_block(self):
        graph = self.modules(
            low="pub struct Item;",
            low__deep="pub fn a() {}",
            other="pub struct Item;",
            high="fn a() { use crate::low; low::deep::a(); }\n"
                 "fn b() { use crate::other::*; Item; }",
        )
        self.assertEqual(graph["high"], {"low", "low::deep", "other"})
        with self.assertRaisesRegex(TOOLS.ToolError, "cannot find crate::high::Item"):
            self.modules(
                low="pub struct Item;",
                high="fn a() { use crate::low::Item; Item; }",
                user="use crate::high::Item;",
            )

    def test_the_innermost_import_of_a_block_gives_the_meaning(self):
        parts = {"low": "pub struct A;", "low__deep": "pub fn a() {}", "front": "pub use inner::B;",
                 "front__inner": "pub fn b() {}\npub struct B;"}
        both = {"low", "low::deep", "front", "front::inner"}
        for text, expected in {
            "fn a() { use crate::low as m; m::deep::a(); }\n"
            "fn b() { use crate::front as m; m::inner::b(); }": both,
            "fn a() { use crate::front as m; m::inner::b(); }\n"
            "fn b() { use crate::low as m; m::deep::a(); }": both,
            "fn a() { use crate::low as m; { use crate::front as m; m::inner::b(); } }":
                {"low", "front", "front::inner"},
            "fn a() { use crate::front::*; B; }": {"front", "front::inner"},
        }.items():
            with self.subTest(text):
                self.assertEqual(self.modules(**parts, high=text)["high"], expected)

    def test_two_module_imports_of_one_name_are_an_error(self):
        with self.assertRaisesRegex(TOOLS.ToolError, "two imports outside a block are called Item"):
            self.modules(low="pub struct Item;", other="pub struct Item;",
                         high="use crate::low::Item;\nuse crate::other::Item;")

    def test_a_typed_receiver_decides_between_two_methods_of_one_name(self):
        restore = (
            "use crate::{client::Attempt, proof::Target};\nimpl Target {\n"
            "pub(crate) fn recovery_binding(&self, attempt: &Attempt) {}\n}\n"
        )
        layout = (
            "use crate::client::Attempt;\npub struct Layout;\nimpl Layout {\n"
            "fn recovery_binding(&self, attempt: &Attempt) {}\n}\n"
        )
        state = (
            "pub fn committed(&self, target: &crate::proof::Target) "
            "{ target.recovery_binding(self) }"
        )
        attempt = "pub struct Attempt;\n"
        before = self.modules(
            proof="pub struct Target;",
            proof__restore=restore,
            proof__layout=layout,
            client=attempt + f"impl Attempt {{ {state} }}",
        )
        self.assertEqual(
            DEPENDENCIES.cyclic_edges(before),
            {("client", "proof::restore"), ("proof::restore", "client")},
        )
        after = self.modules(
            proof="pub struct Target;",
            client=attempt,
            proof__layout=layout,
            proof__restore=restore + f"impl Attempt {{ {state} }}",
        )
        self.assertEqual(DEPENDENCIES.cyclic_edges(after), set())

    def test_a_stored_cell_moves_together_with_its_renderer(self):
        cell = "pub(crate) fn root_cell_value() { record_values_json(); }\n"
        renderer = "pub(crate) fn record_values_json() {}\n"
        user = "fn read() { root_cell_value(); record_values_json(); }\n"
        records = "ledger_schema::record_values"
        apart = self.modules(
            ledger_schema="",
            collection_ffi=f"use crate::{records}::root_cell_value;\n{renderer}{user}",
            ledger_schema__record_values=f"use crate::collection_ffi::record_values_json;\n{cell}")
        self.assertEqual(DEPENDENCIES.cyclic_edges(apart),
                         {("collection_ffi", records), (records, "collection_ffi")})
        together = self.modules(
            ledger_schema="", ledger_schema__record_values=cell + renderer,
            collection_ffi=f"use crate::{records}::{{record_values_json, root_cell_value}};\n"
                           + user)
        self.assertEqual(together[records], set())
        self.assertEqual(DEPENDENCIES.cyclic_edges(together), set())

    def test_an_undecided_receiver_is_a_possible_use_of_each_method(self):
        home = "pub struct A;\npub struct B;\n"
        one = ("use crate::home::A;\nimpl A {\n"
               "pub fn go(&self, x: u8) {} pub fn make(x: u8, y: u8) {} }\n"
               "impl Named for A { fn by_trait(&self, x: u8) {} }")
        two = "use crate::home::B;\nimpl B { pub fn go(&self, x: u8) {} }"
        for text, expected in {
            "fn a() { b().go(1); }": {"one", "two"},
            "fn a(b: T) { b.go(1); }": {"one", "two"},
            "fn a(b: &crate::home::A) { let b = c(b); b.go(1); }": {"home", "one", "two"},
            "fn a(b: &crate::home::A) { c(|b| b.go(1)); }": {"home", "one", "two"},
            "fn a(b: &'a mut crate::home::A) { b.go(1); }": {"home", "one"},
            "fn a(b: &crate::home::B) { b.go(1,); }": {"home", "two"},
            "fn a() { crate::home::A::go(b, 1); }": {"home", "one"},
            "fn a() { b().go(); }": set(),
            "fn a() { b().go(|x, y| x); }": {"one", "two"},
            "fn a() { b().go(c::<T, U>(1)); }": {"one", "two"},
            "fn a() { b().make(1); }": set(),
            "fn a() { b().by_trait(1); }": set(),
            "impl crate::home::A { fn a(&self) { self.go(1); } }": {"home", "one"},
            "fn a(b: &mut std::fmt::Formatter<'_>) { b.c(2)\n.d.go(1); }": set(),
            "use other::B;\nfn a(b: &B) { b.go(1); }": set(),
            "use other::B;\nfn a(b: &B<T>) { b.go(1); }": {"one", "two"},
            "fn a(b: &crate::home::A) { b.c()?.go(1); }": {"home", "one", "two"},
            "fn a() { b().go(c(1, 2), [3, 4]); }": set(),
        }.items():
            with self.subTest(text):
                graph = self.modules(home=home, one=one, two=two, high=text)
                self.assertEqual(graph["high"], expected)

    def test_a_method_of_a_trait_is_not_followed(self):
        graph = self.modules(
            home="pub struct A;", one__child="fn a() { b().by_trait(); }",
            one="use crate::home::A;\nimpl Named for A { fn by_trait(&self) {} }")
        self.assertEqual(graph["one::child"], set())

    def test_a_possible_use_has_a_question_mark(self):
        sources = {"lib": "", "home": "pub struct A;",
                   "one": "use crate::home::A;\nimpl A { pub fn go(&self) {} }"}
        for text, name in {"fn a() { b().go(); }": "A.go?",
                           "fn a(b: &crate::home::A) { b.go(); }": "A.go"}.items():
            with self.subTest(text):
                self.assertEqual(DEPENDENCIES.uses(sources | {"high": text})["high", "one"], {name})

    def test_a_private_method_is_no_possible_use_from_outside(self):
        for seen, expected in {
            "": set(),
            "pub(super) ": set(),
            "pub(crate) ": {"front::one"},
        }.items():
            with self.subTest(seen):
                graph = self.modules(
                    front="pub struct A;",
                    high="fn a() { b().go(); }",
                    front__one=f"use super::A;\nimpl A {{ {seen}fn go(&self) {{}} }}",
                )
                self.assertEqual(graph["high"], expected)

    def test_a_name_that_is_not_found_is_an_error(self):
        for text in ("use crate::low::Missing;", "fn a() { crate::nothing::b(); }"):
            with self.subTest(text), self.assertRaisesRegex(TOOLS.ToolError, "cannot find crate"):
                self.graph(**{"high.rs": text})

    def test_only_edges_on_a_cycle_are_listed(self):
        graph = {"a": {"b"}, "b": {"c"}, "c": {"b", "d"}, "d": set()}
        self.assertEqual(DEPENDENCIES.cyclic_edges(graph), {("b", "c"), ("c", "b")})
