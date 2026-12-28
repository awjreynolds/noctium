#!/usr/bin/env python3
"""Compile a contract with 256, 257, 300 and 3375 state fields into DIRECTORY/WideRoot<fields>."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SIZES = (256, 257, 300, 3375)
ENDS = ("first", "last")
KINDS = {
    "Cell": "cell {} : Native",
    "Count": "counter {}",
    "Table": "map {} : Bytes32 => Native",
    "Queue": "list {} : Native",
    "Tree": "merkleTree {} : 4",
}
PUT = """
    write {0}Cell := amount
    increment {0}Count by count
    insert {0}Table[owner] := amount
    pushFront {0}Queue := amount
    insertField {0}Tree := amount"""
GET = """
    read {0}Cell as {0}Value
    read {0}Count as {0}Total
    read {0}Table[owner] as {0}Entry
    length {0}Queue as {0}Length
    isFull {0}Tree as {0}Full"""
RETURNS = """
    return {0}ValueOut : Native := {0}Value
    return {0}TotalOut : UInt 64 := {0}Total
    return {0}EntryOut : Native := {0}Entry
    return {0}LengthOut : UInt 64 := {0}Length
    return {0}FullOut : Bool := {0}Full"""
CLEAR = """
    reset {0}Cell
    reset {0}Count
    remove {0}Table[owner]
    popFront {0}Queue
    reset {0}Tree"""


def source(total: int) -> str:
    first, last = ([form.format(end + kind) for kind, form in KINDS.items()] for end in ENDS)
    pads = [f"cell pad{index} : Native" for index in range(total - len(first) - len(last))]
    fields = "\n".join(f"  {field}" for field in [*first, *pads, *last])
    put, get, returns, clear = (
        "".join(text.format(end) for end in ENDS) for text in (PUT, GET, RETURNS, CLEAR)
    )
    return f"""import Noctium.Frontend
open scoped Noctium

set_option maxRecDepth 100000

noctium_circuit wideInputs where
  public owner : Bytes32
  public amount : Native
  public count : UInt 16
end

noctium_circuit wideOwner where
  public owner : Bytes32
end

noctium_contract WideRoot where
{fields}

  entry put uses wideInputs where{put}
  end

  entry get uses wideOwner where{get}{returns}
  end

  entry clear uses wideOwner where{clear}
  end
end
"""


def compile_contract(directory: Path, total: int) -> None:
    path = directory / f"WideRoot{total}.lean"
    path.write_text(source(total))
    subprocess.run(
        [
            ROOT / ".lake/build/bin/noctium",
            "compile",
            path,
            "--emit",
            "ledger",
            "--output",
            directory / f"WideRoot{total}",
        ],
        cwd=ROOT,
        check=True,
    )


def main() -> None:
    directory = Path(sys.argv[1]).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(lambda total: compile_contract(directory, total), SIZES))


if __name__ == "__main__":
    main()
