"""Build the stand-alone compilation proof with TeX, ReportLab and pypdf."""

from io import BytesIO
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
from reportlab.pdfgen.canvas import Canvas

SOURCE = Path(__file__).resolve().parent
PROJECT = SOURCE.parent.parent
TARGET = PROJECT / "output" / "pdf" / "Adaptive-Clifford-T.pdf"
HEADS = ("The compilation claim", "Injection and refill", "Adaptive cost",
         "State preparation", "Total cost and error")
GITHUB = "https://github.com/AntMele/linear-qft"
INK = HexColor("#182638")
ACCENT = HexColor("#135E69")
SLATE = HexColor("#465E70")
RULE = HexColor("#BDCFD0")


def furniture(page, number):
    """Make the running titles and folios as a vector layer."""
    stream = BytesIO()
    width, height = float(page.mediabox.width), float(page.mediabox.height)
    sheet = Canvas(stream, pagesize=(width, height), invariant=1)
    left, right = 0.93 * 72, width - 0.93 * 72
    sheet.setStrokeColor(RULE)
    sheet.setLineWidth(0.5)
    sheet.line(left, height - 46, right, height - 46)
    sheet.line(left, 46, right, 46)
    sheet.setFillColor(ACCENT)
    sheet.setFont("VeraBd", 8.5)
    sheet.drawString(left, height - 36, "ADAPTIVE QUANTUM FOURIER TRANSFORM")
    sheet.setFillColor(SLATE)
    sheet.setFont("Vera", 9)
    sheet.drawRightString(right, height - 36, HEADS[number - 1])
    sheet.setFont("Vera", 8.5)
    sheet.drawString(left, 29, "Proof note prepared with OpenAI Codex")
    sheet.setFillColor(INK)
    sheet.setFont("VeraBd", 9)
    sheet.drawRightString(right, 29, f"{number}   /   {len(HEADS)}")
    sheet.showPage()
    sheet.save()
    return PdfReader(stream).pages[0]


def main():
    fonts = Path(reportlab.__file__).resolve().parent / "fonts"
    for name in ("Vera", "VeraBd"):
        pdfmetrics.registerFont(TTFont(name, str(fonts / (name + ".ttf"))))
    scratch = PROJECT / "tmp" / "pdfs"
    scratch.mkdir(parents=True, exist_ok=True)
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=scratch) as out:
        tmp = Path(out)
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797552000", FORCE_SOURCE_DATE="1")
        subprocess.run(["latexmk", "-interaction=nonstopmode", "-halt-on-error",
                        "-file-line-error", "-pdf", f"-outdir={tmp}", "proof.tex"],
                       cwd=SOURCE, check=True, env=env)
        log = (tmp / "proof.log").read_text(errors="replace")
        for marker in ("Overfull", "undefined references", "multiply defined"):
            if marker in log:
                raise ValueError(f"Check the TeX log for {marker}")
        paper = PdfReader(tmp / "proof.pdf")
        if len(paper.pages) != len(HEADS):
            raise ValueError("Check page breaks and running titles.")
        output = PdfWriter(clone_from=paper)
        for i, page in enumerate(output.pages, 1):
            page.merge_page(furniture(page, i))
            page.compress_content_streams()
        final = tmp / TARGET.name
        output.write(final)
        check = PdfReader(final)
        links = {
            annotation.get_object().get("/A", {}).get("/URI")
            for page in check.pages for annotation in page.get("/Annots", [])
        }
        theorem = GITHUB + "/blob/main/adaptive/LinearQFT/Paper/CliffordT.lean"
        if theorem not in links or len(check.pages) != len(HEADS):
            raise ValueError("The PDF lost a link or a page.")
        final.replace(TARGET)
        print(TARGET.relative_to(PROJECT))


if __name__ == "__main__":
    main()
