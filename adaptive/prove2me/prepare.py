"""Prepare the pinned Formalpedia proofs and the adaptive QFT for Lean 4.33.1."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
LOCK = json.loads((ROOT / "sources.json").read_text())
URL = "https://raw.githubusercontent.com/prove2me/formalpedia/" + LOCK["commit"]
SNAPSHOT = Path(sys.argv[1]) if len(sys.argv) > 1 else None
IMPORT = re.compile(r"^import (LinearQFT(?:\.\w+)+)", re.M)
PORT_SHA256 = "5d776d08eedb570920deef861b5cf2c1027e27b2f8d23e80e73bea0d8984bbeb"


def install(target, data):
    """Keep local edits and avoid invalidating cached builds on repeated runs."""
    target.resolve().relative_to(ROOT)
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        with target.open("xb") as file:
            file.write(data)
    except FileExistsError:
        if target.read_bytes() != data:
            raise ValueError(f"Refusing to overwrite a different file at {target}")


def prepare_qft():
    # Start from every QFT import in the translation, including the norm proofs.
    pending = [m for f in (ROOT / 'Bridge').glob('*.lean') for m in IMPORT.findall(f.read_text())]
    paths = set()
    with TemporaryDirectory() as work:
        while pending:
            path = Path(*pending.pop().split(".")).with_suffix(".lean")
            if path in paths:
                continue
            paths.add(path)
            source = (ROOT.parent / path).read_bytes()
            pending.extend(IMPORT.findall(source.decode()))
            target = Path(work) / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source)

        subprocess.run(["git", "apply", str(ROOT / "lean433.patch")], cwd=work, check=True)
        # Pin the complete source tree, including modules unchanged by the patch.
        digest = sha256()
        for path in sorted(paths, key=lambda p: p.as_posix()):
            digest.update(path.as_posix().encode() + b"\0" + (Path(work) / path).read_bytes() + b"\0")
        if digest.hexdigest() != PORT_SHA256:
            raise ValueError("Unexpected Lean 4.33.1 source digest for the adaptive QFT")
        for path in sorted(paths):
            install(ROOT / path, (Path(work) / path).read_bytes())
    print(f"Prepared {len(paths)} adaptive QFT modules for Lean 4.33.1.")


def prepare(path):
    # Cache the unmodified upstream file, before renaming any theorem.
    digest = LOCK["files"][path]
    cached = ROOT / ".lake" / "formalpedia" / digest
    if SNAPSHOT:
        data = (SNAPSHOT / path).read_bytes()
    elif cached.is_file():
        data = cached.read_bytes()
    else:
        with urlopen(f"{URL}/{path}", timeout=90) as response:
            data = response.read()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected source digest for {path}")
    if not SNAPSHOT:
        install(cached, data)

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

    install(ROOT.joinpath(folder, *dirs, filename), data)


if __name__ == "__main__":
    prepare_qft()
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(prepare, LOCK["files"]))
    print(f"Prepared {len(LOCK['files'])} sources from Formalpedia {LOCK['commit']}.")
