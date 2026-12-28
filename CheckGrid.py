"""Match all exact diagram samples to the Lean grid. Python 3 standard library."""
from decimal import Decimal
from pathlib import Path
import re

base = Path(__file__).resolve().parent
read = lambda name: (base / name).read_text(encoding="utf-8")
raw = read("JNGrid.lean").split("set_option")[0]
rows = [tuple(map(int, row.split(","))) for row in re.findall(r"⟨([0-9,]+)⟩", raw)]
source = read("Manuscript.tex")
coords = re.findall(r"\\def\\(?:lower|upper)curve\{(.*)\}", source)
D = 10**14
if len(rows) != 172 or len(coords) != 4:
    raise ValueError("Unexpected grid size")
for j, samples in enumerate(coords):
    n = (1,4)[j//2]
    verts = [(Decimal(x)*D,Decimal(y)*D) for x,y in re.findall(r"\(([0-9.]+),([0-9.]+)\)",samples)]
    if len(verts) != 88 or verts[0] != (0,0) or verts[-1] != (D,D):
        raise ValueError(f"Invalid endpoints on curve {j}")
    for i,(x,y) in enumerate(verts[1:-1],1):
        r = rows[(j//2)*86+i-1]
        grid = i*D//80 if i < 80 else (553+i)*D//640
        if (n,x,y,grid) != (r[0],r[1],r[2+j%2],r[1]):
            raise ValueError(f"Node mismatch on curve {j}, index {i}")
print("GRID MATCH OK | curves 4 | vertices 352 | interior 344 | endpoints 8")
