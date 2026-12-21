"""Prepare the pinned Formalpedia definitions and accepted proofs for Lean."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
LOCK = json.loads((ROOT / "sources.json").read_text())
URL = "https://raw.githubusercontent.com/prove2me/formalpedia/" + LOCK["commit"]
SNAPSHOT = Path(sys.argv[1]) if len(sys.argv) > 1 else None


def prepare(path):
    if SNAPSHOT:
        data = (SNAPSHOT / path).read_bytes()
    else:
        with urlopen(f"{URL}/{path}", timeout=90) as response:
            data = response.read()
    if sha256(data).hexdigest() != LOCK["files"][path]:
        raise ValueError(f"Unexpected source digest for {path}")

    folder, *dirs, filename = Path(path).parts[2:]
    if folder == "Solutions":
        # The upstream Theorems directory only contains statements.
        source = data.decode()
        match = re.match(r"-- Prove2me \| solution \d+ for ([\w.]+)\n-- status +: ACCEPTED +\(prove\)", source)
        if not match or source.count("\ntheorem solution ") != 1:
            raise ValueError(f"Unexpected proof format in {path}")
        name = match[1]
        source = source.replace("\ntheorem solution ", f"\ntheorem {name} ")
        data = ("-- Local change: renamed solution to its theorem name.\n" + source).encode()
        folder, filename = "Theorems", "Thm_" + name.replace(".", "_") + ".lean"

    target = ROOT.joinpath(folder, *dirs, filename)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(prepare, LOCK["files"]))
    print(f"Prepared {len(LOCK['files'])} sources from Formalpedia {LOCK['commit']}.")
