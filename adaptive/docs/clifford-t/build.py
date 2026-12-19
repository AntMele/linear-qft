"""Build the stand-alone compilation proof and check the typeset PDF."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader

SOURCE = Path(__file__).resolve().parent
PROJECT = SOURCE.parent.parent
TARGET = PROJECT / "output" / "pdf" / "Adaptive-Clifford-T.pdf"
GITHUB = "https://github.com/AntMele/linear-qft"
LEAN_FILES = (
    "Compiler/Step", "Compiler/Moment", "Compiler/SingleState",
    "Compiler/Diamond", "Compiler/Compile", "Paper/CliffordT",
)


def main():
    scratch = PROJECT / "tmp" / "pdfs"
    scratch.mkdir(parents=True, exist_ok=True)
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch) as out:
        tmp = Path(out)
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797552000", FORCE_SOURCE_DATE="1")
        # References are in the TeX source. No external bibliography is needed.
        for _ in range(3):
            subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", "-file-line-error", f"-output-directory={tmp}", "proof.tex"],
                cwd=SOURCE, check=True, env=env,
            )
        log = (tmp / "proof.log").read_text(errors="replace")
        for marker in ("Overfull", "undefined references", "multiply defined"):
            if marker in log:
                raise ValueError(f"Check the TeX log for {marker}")

        # REVTeX typesets the entire page, including its number.
        final = tmp / "proof.pdf"
        check = PdfReader(final)
        if len(check.pages) != 5:
            raise ValueError("Check page breaks in the five-page note.")
        links = {
            annotation.get_object().get("/A", {}).get("/URI")
            for page in check.pages for annotation in page.get("/Annots", [])
        }
        for name in LEAN_FILES:
            url = f"{GITHUB}/blob/main/adaptive/LinearQFT/{name}.lean"
            if url not in links:
                raise ValueError(f"Missing link to {name}.lean")
        final.replace(TARGET)
        print(TARGET.relative_to(PROJECT))


if __name__ == "__main__":
    main()
