"""Render the review copy, with chapter bookmarks and linked running headers."""
from io import BytesIO
from pathlib import Path
import os
import re
import typst
import fitz
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

os.chdir(Path(__file__).resolve().parent)
headings = [
    "Statement and scope",
    "Finding a pivot",
    "Determinant modulo 17",
    "Case A · one line",
    "Case B · three lines",
    "The 87 local obstructions",
    "Construction and reproduction",
]
src=Path("Proof.typ").read_text()
rows=[tuple(map(int,x.split(','))) for x in re.findall(r'\[([0-9]+(?:, [0-9]+){6})\]',src.split('An explicit family of 45 lines]')[1])]
actual=[tuple(map(int,x.split(','))) for x in re.findall(r'^  \| \d+ => \{([0-9,]+)\}',Path("bfinal/lean/Base46.lean").read_text(),re.M)]
assert len(rows)==len(actual)==45
assert sum((rows[i::3] for i in range(3)),[])==actual
doc=fitz.open(stream=typst.compile("Proof.typ"),filetype="pdf")
assert len(doc)==len(headings)
buf=BytesIO()
c=Canvas(buf,pagesize=(612,792),invariant=True)
for i,p in enumerate(doc):
    assert p.rect==fitz.Rect(0,0,612,792)
    c.setFillColor(HexColor("#096C63"))
    c.rect(51+73*i,792-44.3,72,1.65,stroke=0,fill=1)
    c.showPage()
c.save()
bar=fitz.open(stream=buf.getvalue(),filetype="pdf")
doc.set_toc([[1,t,i+1] for i,t in enumerate(headings)])
for i,p in enumerate(doc):
    p.show_pdf_page(p.rect,bar,i)
    p.insert_link({"kind":fitz.LINK_GOTO,"from":fitz.Rect(50,22,210,42),"page":0,"to":fitz.Point(0,0)})
    if i>0:
        p.insert_link({"kind":fitz.LINK_GOTO,"from":fitz.Rect(490,747,565,774),"page":0,"to":fitz.Point(0,0)})
doc.save("Packing46-Proof.pdf",garbage=4,deflate=True)
