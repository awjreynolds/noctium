"""Read whether a program or a live recipe really starts a named Rust test."""
import ast
import json
import re

SCRIPT_COMMENT = re.compile(r"""("(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|`(?:\\.|[^`\\])*`)"""
                            r"|//[^\n]*|/\*.*?\*/", re.DOTALL)
SHELL_COMMENT = re.compile(r"(?m)(^|\s)#.*$")
SCRIPT_SKIP = re.compile(r"\w*skip\w*\s*(?::[^=;]*)?=(?![=>])[^;]*(?:;|$)", re.IGNORECASE)
SHELL_SKIP = re.compile(r"""\w*skip\w*\+?=(?:"[^"]*"|'[^']*'|\([^)]*\)|\S*)""", re.IGNORECASE)
SKIPPED = re.compile(
    r"""skip\w*["']?\s*[:=,]?\s*(?:\[[^\]]*\]|\{[^}]*\}|\([^)]*\)|["']?[\w:.$-]+)""", re.IGNORECASE)


def is_skip_list(node):
    """Say whether a Python node only gives a value to a name that contains "skip"."""
    if isinstance(node, ast.Assign):
        names = node.targets
    elif isinstance(node, ast.AnnAssign | ast.AugAssign):
        names = [node.target]
    elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
        names = [node.func.value]
    elif isinstance(node, ast.keyword):
        return "skip" in (node.arg or "").lower()
    else:
        return False
    return any("skip" in ast.unparse(name).lower() for name in names)


def python_strings(node):
    """Yield the strings of a Python tree, without docstrings and skip lists."""
    if is_skip_list(node) or isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant):
        return
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        yield node.value
    children = ast.iter_child_nodes(node)
    if isinstance(node, ast.Dict):
        children = [value for key, value in zip(node.keys, node.values, strict=True)
                    if key is None or "skip" not in ast.unparse(key).lower()]
    for child in children:
        yield from python_strings(child)


def code(path):
    """Return the text of a program that can name a test which the program starts."""
    text = path.read_text()
    if path.suffix == ".py":
        return " ".join(python_strings(ast.parse(text)))
    if path.suffix == ".mjs":
        return SCRIPT_SKIP.sub(" ", SCRIPT_COMMENT.sub(lambda found: found[1] or " ", text))
    if path.suffix == ".sh":
        return SHELL_SKIP.sub(" ", SHELL_COMMENT.sub(" ", text))
    return None


def recipe_starts(recipe, suite, function):
    """Say whether a recipe of replay-live-receipts.py starts this test. A client is no test."""
    return ("client" not in recipe and recipe.get("program", "--lib") == suite
            and function in (recipe["test"], *recipe.get("with", [])))


def problem(root, name, suite, test):
    """Say why a file does not start a test, or return None."""
    path, function = root / name, test.split("::")[-1]
    if not path.is_file():
        return f"{name} does not exist"
    if path.suffix == ".json":
        recipes = json.loads(path.read_text()).values()
        started = any(recipe_starts(recipe, suite, function) for recipe in recipes)
        return None if started else f"{name} has no recipe that starts it"
    if (text := code(path)) is None:
        return f"{name} is no program or recipe list that this check can read"
    if not re.search(rf"(?<![\w-]){function}(?![\w-])", SKIPPED.sub(" ", text)):
        return f"{name} does not name it outside comments and skip lists"
    return None
