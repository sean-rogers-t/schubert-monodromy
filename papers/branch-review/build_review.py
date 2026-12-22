"""Recreate the distributed note in a scratch directory.
Requires Tectonic on PATH, ReportLab and pypdf in Python.
The standalone TeX file also works directly with ordinary page numbers.
"""
from io import BytesIO
from pathlib import Path
import subprocess
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter

source=Path('schubert-branch-review.tex')
wrapper=Path('review.tex')
wrapper.write_text(r"\def\AddFolio{1}\input{schubert-branch-review.tex}"+"\n",encoding="ascii")
subprocess.run(["tectonic","--keep-logs",str(wrapper)],check=True)
pdf=PdfReader(str(wrapper.with_suffix('.pdf')))
labels=['FINDINGS','EXCEPTIONAL DIVISORS','SIMPLE BRANCHING','MAXIMAL INPUT','INDEPENDENT PROOF','EXACT CHECKS']
assert len(pdf.pages)==len(labels)
out=PdfWriter()
out.clone_document_from_reader(pdf)
for i, pg in enumerate(out.pages):
    buf=BytesIO()
    c=Canvas(buf, pagesize=(612,792))
    c.setFillColor(HexColor('#045f64'))
    c.setFont('Helvetica-Bold',8.5)
    c.drawString(73.44,747,'SCHUBERT CALCULUS     /     PROOF AUDIT')
    c.setFont('Helvetica',8.5)
    c.drawRightString(538.56,747, labels[i])
    c.setStrokeColor(HexColor('#65a1a3'))
    c.setLineWidth(0.5)
    c.line(73.44,740,538.56,740)
    c.setFillColor(HexColor('#3b5264'))
    c.drawString(73.44,43,'Special Schubert problems     /     Review of the 19 December 2026 draft')
    c.setFont('Helvetica-Bold',8.5)
    c.drawRightString(538.56,43,f'{i+1}   /   {len(labels)}')
    c.showPage()
    c.save()
    buf.seek(0)
    pg.merge_page(PdfReader(buf).pages[0])
    out.add_outline_item(labels[i].capitalize(),i)
out.write(str(source.with_suffix('.pdf')))
