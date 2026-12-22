"""Optional typesetting helper for the ten-page proof note.

Run from the repository root with Tectonic on PATH and reportlab + pypdf
installed. Run 'tectonic papers/genus/Schubert-pencil-genus.tex' instead for a plain,
standalone copy containing the same mathematics. The argument is an output
directory and the working TeX files stay under a temporary directory.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from io import BytesIO
import subprocess
import sys

from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

TITLE = "Genus and branching of one-input Schubert pencils"
SOURCE = Path("papers/genus/Schubert-pencil-genus.tex")
SHORT = ["The formulas", "The relaxed curve", "Ordinary degrees", "Comparing inputs",
         "The degree threshold", "Positive genus", "Rational cases", "Strip comparison",
         "Holomorphic forms", "Sources and scope"]


def stamp(n, width, height):
    stream = BytesIO()
    cv = Canvas(stream, pagesize=(width, height), invariant=1)
    x, r = 1.13 * 72, width - 1.13 * 72
    cv.setStrokeColor(HexColor("#b1c7c8"))
    cv.setLineWidth(.55)
    cv.line(x, height - 55.5, r, height - 55.5)
    cv.line(x, 54.5, r, 54.5)
    cv.setFillColor(HexColor("#11565c"))
    cv.setFont("Helvetica-Bold", 8.2)
    cv.drawString(x, height - 46, "SCHUBERT CALCULUS")
    cv.setFillColor(HexColor("#466167"))
    cv.setFont("Helvetica", 8.2)
    cv.drawRightString(r, height - 46, SHORT[n - 1].upper())
    cv.drawString(x, 39.2, "One-input pencils on complex Grassmannians")
    cv.setFont("Helvetica-Bold", 8.8)
    cv.setFillColor(HexColor("#11565c"))
    cv.drawRightString(r, 39.2, f"{n:02d}   /   {len(SHORT)}")
    cv.showPage()
    cv.save()
    stream.seek(0)
    return PdfReader(stream).pages[0]


def render(out):
    out.mkdir(parents=True, exist_ok=True)
    work = Path("tmp/pdfs")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as temp:
        src = Path(temp, SOURCE.name)
        src.write_text("\\def\\externalfolio{1}\n" + SOURCE.read_text(encoding="utf-8-sig"),
                       encoding="utf-8")
        subprocess.run(["tectonic", "--keep-logs", src.name], cwd=src.parent, check=True)
        log = src.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
        if any(item in log for item in ("Overfull", "Missing character")):
            raise ValueError("Review font coverage or TeX line breaking")
        doc = PdfReader(src.with_suffix(".pdf"))
        if len(doc.pages) != len(SHORT):
            raise ValueError("Check section breaks")
        target = out / SOURCE.with_suffix(".pdf").name
        writer = PdfWriter(clone_from=doc)
        writer.add_metadata({"/Title": TITLE, "/Subject": "Special Schubert problems"})
        for i, page in enumerate(writer.pages, start=1):
            w, h = float(page.mediabox.width), float(page.mediabox.height)
            page.merge_page(stamp(i, w, h))
        with target.open("wb") as f:
            writer.write(f)
        print(f"Created {target} with {len(doc.pages)} pages.")


if __name__ == "__main__":
    render(Path(sys.argv[1] if len(sys.argv) > 1 else "output/pdf"))
