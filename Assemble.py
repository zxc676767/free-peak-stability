"""Assemble the twenty-one stand-alone articles and keep their link targets distinct.
Optional. Tested with pypdf and reportlab. Does not change any Lean file or input PDF.
"""
from pathlib import Path
from pypdf import PdfReader, PdfWriter
from pypdf.generic import ArrayObject, NameObject

root = Path(__file__).resolve().parent
pdf = PdfWriter()
pdf.add_metadata({"/Title":"Information content and free-peak stability",
                  "/Subject":"Revised manuscript and twenty analytical supplements"})
parts = [("Manuscript","Main manuscript, including optimal normal approximation rates"),
         ("FreePeak","Sharp free-peak stability on the line"),
         ("FreeGeometry","The plane and higher dimensions"),
         ("EqualityPlane","Equality in the planar bound"),
         ("HigherPeak","Higher dimensions and facet optimization"),
         ("HPCompact","Compactness and the energy bound"),
         ("HPEquality","Dual equality criterion"),
         ("HPBounds","Two-sided approximation and error estimates"),
         ("PlanarStability","Verified stability results and three-dimensional lower bound"),
         ("Trapezoid","Transport and planar tests for free peaks"),
         ("Secant","Two-section reconstruction and finite-plane tests"),
         ("Normals","Moving trapezoids, normal traces and relaxed energy"),
         ("Height","Sharp stability in the plane and separation of recovery sequences"),
         ("Median","Trapezoid rigidity and optimal integration over all heights"),
         ("Joint","Joint optimization and exact distance on recovery sequences"),
         ("Boundary","Free peaks on the boundary and geometric recovery"),
         ("Levels","All-height comparison and a local boundary lower bound"),
         ("Prisms","Sharp distance for truncated cubes with a boundary apex"),
         ("Cones","Simultaneous contact facets and optimal free-peak fits"),
         ("Tents","Exact polytope distance and the moving-body problem"),
         ("Mixed","The sharp modulus, equality and limiting marked bodies")]
from io import BytesIO
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
cover = BytesIO()
c = Canvas(cover,pagesize=A4)
def label(x,y,t,font="Helvetica",size=10,ink="#173347"):
    c.setFillColor(ink)
    c.setFont(font,size)
    c.drawString(x,y,t)
label(55,779,"INFORMATION THEORY    /    CONVEX GEOMETRY","Helvetica-Bold",9,"#11796E")
label(55,724,"Free-peak stability","Times-Bold",32)
label(55,690,"Reading guide and proof status","Times-Roman",21)
c.setStrokeColor("#A9C0C5")
c.line(55,665,537,665)
label(55,637,"Current results", "Helvetica-Bold",12)
lines = [
    "Article 21 proves the unrestricted limit for every dimension at least two.",
    "The sharp coefficient is a supremum over pairs of polytopes with one",
    "marked point. It also gives necessary and sufficient conditions for",
    "asymptotic equality, including a characterization of the limiting shapes",
    "by finite models. Earlier proof-status notes refer to their own articles.",
    "The final verification scope and reproducible checks are in the archive."
]
for i,t in enumerate(lines):
    label(55,613-16*i,t,"Times-Roman",12)
label(55,463,"Contents", "Helvetica-Bold",12)
label(477,463,"PDF pages", "Helvetica-Bold",10)
idx=2
for i,(stem, title) in enumerate(parts):
    count=len(PdfReader(root / (stem+".pdf")).pages)
    y=431-i*14.5
    label(55,y,str(i+1).zfill(2),"Helvetica-Bold",10,"#11796E")
    label(84,y,title,"Helvetica-Bold" if i==20 else "Helvetica",10)
    label(478,y,str(idx)+" - "+str(idx+count-1),"Helvetica",10)
    idx+=count
c.line(55,116,537,116)
label(55,90,"The articles retain their local page numbers. Use the bookmarks for navigation.",
      "Helvetica",9)
label(55,71,"See README.md, Section7.md and Supplement.md for the Lean proofs and their scope.",
      "Helvetica",9)
c.showPage()
c.save()
cover.seek(0)
pdf.add_page(PdfReader(cover).pages[0])
pdf.add_outline_item("Reading guide and proof status",0)
links = []
ranges = []
def bookmarks(reader, nodes, parent, first):
    current = parent
    for item in nodes:
        if isinstance(item,list):
            bookmarks(reader,item,current,first)
        else:
            p = reader.get_destination_page_number(item)
            if p is not None and p >= 0:
                current = pdf.add_outline_item(item.title,first+p,parent=parent)

for stem,title in parts:
    r = PdfReader(root / (stem + ".pdf"))
    first = len(pdf.pages)
    for p in r.pages:
        pdf.add_page(p)
    last = len(pdf.pages)
    ranges.append((first,last))
    parent = pdf.add_outline_item(title,first)
    bookmarks(r,r.outline,parent,first)
    # Resolve each named location in its original file before merging.
    for i in range(first,last):
        for ref in pdf.pages[i].get("/Annots",[]):
            a = ref.get_object().get("/A")
            if not a or a.get("/S") != "/GoTo":
                continue
            loc = r.named_destinations[str(a["/D"])]
            dest = first + r.get_destination_page_number(loc)
            if not first <= dest < last:
                raise ValueError((stem, i, dest))
            a[NameObject("/D")] = ArrayObject([pdf.pages[dest].indirect_reference,
                                               *loc.dest_array[1:]])
            links.append((i,dest))
def locate(stem, text):
    j = next(k for k,pair in enumerate(parts) if pair[0] == stem)
    a, b = ranges[j]
    return next(i for i in range(a,b) if text in pdf.pages[i].extract_text())

pdf.add_outline_item("Three-dimensional log-concave example",
                     locate("HigherPeak", "A three-dimensional improvement"))
pdf.add_outline_item("Section 6. Free comparison peak",
                     locate("Manuscript", "Allowing the comparison peak to vary"))
pdf.add_outline_item("Planar log-concave numerical bounds",
                     locate("FreeGeometry", "A numerical enclosure"))
main = PdfReader(root / "Manuscript.pdf")
for number, title in [("7.3", "Normal approximation and both optimal orders"),
                      ("7.4", "Exact variance at every prefix")]:
    dst = main.named_destinations["theorem." + number]
    pdf.add_outline_item(number + ". " + title,
                         ranges[0][0] + main.get_destination_page_number(dst))
# Share identical objects, including fonts embedded in multiple source files.
pdf.compress_identical_objects()
path = root / "Research.pdf"
with open(path,"wb") as f:
    pdf.write(f)
r = PdfReader(path)
lookup = {p.indirect_reference.idnum:i for i,p in enumerate(r.pages)}
actual = []
for i,p in enumerate(r.pages):
    for ref in p.get("/Annots",[]):
        a = ref.get_object().get("/A")
        if a and a.get("/S") == "/GoTo":
            actual.append((i,lookup[a["/D"][0].idnum]))
if links != actual or len(r.pages)!=idx-1:
    raise ValueError("incorrect internal link or page count")
print(f"Combined PDF OK | pages {len(r.pages)} | internal links {len(actual)} | ranges {ranges}")
