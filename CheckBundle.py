"""Validate the archived inventory and hashes using only the Python standard library.
To recheck the proofs themselves, run the Lean commands in README.md.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tomllib

base = Path(__file__).resolve().parent


def require(value, msg):
    if not value:
        raise ValueError(msg)


def read(p):
    return (base / p).read_text(encoding="utf-8-sig")


def main():
    manifest = {}
    for row in read("SHA256SUMS").splitlines():
        digest, name = row.split("  ", 1)
        path = (base / name).resolve()
        require(path.is_relative_to(base) and name not in manifest, name)
        require(sha256(path.read_bytes()).hexdigest() == digest, name)
        manifest[name] = digest
    mods = re.findall(r"^import (\S+)$", read("Planar.lean"), re.M)
    roots = tomllib.loads(read("lakefile.toml"))["lean_lib"][0]["roots"]
    require(len(set(mods)) == len(mods) == 3080 and roots == mods + ["Planar"], "Lake roots")
    require(all(m + ".lean" in manifest for m in mods), "Missing Lean source")
    legacy, section = mods[:3043], mods[3043:]
    require(all(x.startswith("Z7") for x in section), "Section 7 modules")
    coverage = read("Coverage.md").splitlines()[6:]
    manuscript = read("Manuscript.tex").splitlines()
    kinds = r"^\\begin\{(?:theorem|lemma|corollary|proposition|remark)\}"
    positions = [i for i, row in enumerate(manuscript, 1) if re.match(kinds, row)]
    targets = [int(re.search(r"\((\d+)\)", row)[1]) for row in coverage]
    require(targets == positions and len(positions) == 29, "Manuscript positions")
    index = {}
    for row in read("Index.tsv").splitlines()[1:] + read("Section7Index.tsv").splitlines()[1:]:
        name, f, i = row.split("\t")
        line = read(f).splitlines()[int(i) - 1]
        decl = re.search(r"\b(?:theorem|lemma) (\S+)", line)
        require(name not in index and decl and name.endswith("." + decl[1]), row)
        index[name] = (f, i)
    for row in coverage:
        links = re.findall(r"\[([^ ]+) \((\d+)\)\]\(([^)]+)\)", row)
        require(links, row)
        for name, line, f in links:
            require(index["Planar." + name] == (f, line), name)
    supplement = read("Supplement.md")
    refs = re.findall(r"^\| [` ]*(Planar\.[^`]+)` \| \[\w+\.lean\]\((\w+\.lean)\) \| (\d+) \|", supplement, re.M)
    require(len(refs) == 353, "Supplement references")
    for name, f, i in refs:
        require(index[name] == (f, i), name)
    checks = re.findall(r"^#check (\S+)$", read("Statements.lean"), re.M)
    logs = read("logs/statements.log")
    actual = [s.split()[0].split(".{")[0] for s in logs.splitlines() if s.startswith("Planar.")]
    require(checks == actual and set(checks) == set(list(index)[:10523]) and len(checks) == 10523, "Statements")
    definitions = re.findall(r"^#print (\S+)$", read("Definitions.lean"), re.M)
    printed = read("logs/definitions.log")
    require(len(definitions) == 2742 and all(x in printed for x in definitions), "Definitions")
    ax = read("logs/proof-audit.log")
    ax2 = read("logs/proof-envelope.log")
    require("AUDIT OK | modules 1 | safe declarations 21 | theorem declarations 17" in ax2, "Envelope audit")
    require("AUDIT OK | modules 3042 | safe declarations 20350 | theorem declarations 15880" in ax,
            "Audit totals")
    ax += "\n" + ax2
    for log in [ax,read("logs/results.log")]:
        require(not any(bad in log for bad in ("error:", "PANIC", "warning:")), "Lean diagnostics")
    found = re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", ax)
    targets = re.findall(r"^#print axioms (\S+)$", (read("ProofAudit.lean")+"\n"+read("EnvelopeAudit.lean")), re.M)
    require(len(targets) == 353 and [name for name, _ in found] == targets, "Audit names")
    for name, group in found:
        require(set(s.strip() for s in group.split(",")) <=
                {"propext", "Classical.choice", "Quot.sound"}, name)
    require({x[0] for x in refs} == set(targets), "Supplement versus audit")
    # Verify every explicit declaration reference in the latest article.
    named = set(checks) | set(definitions)
    cited = re.findall(r"\\tool\{([^{}]+)\}", read("Height.tex"))
    for label in cited:
        name = "Planar." + label.replace(r"\_", "_")
        require(name in named, "Unresolved declaration in Height.tex " + name)
    require("Planar.PZ.planar" in checks and "Planar.QE.modulus_lower" in checks,
            "Missing principal theorem")
    print(f"ARTICLE 13 OK | {len(cited)} declaration references")
    # Verify every explicit declaration reference in the latest article.
    named = set(checks) | set(definitions)
    cited = re.findall(r"\\tool\{([^{}]+)\}", read("Median.tex"))
    for label in cited:
        name = "Planar." + label.replace(r"\_", "_")
        require(name in named, "Unresolved declaration in Median.tex " + name)
    require("Planar.XW.attain" in checks and "Planar.ZV.realize" in checks,
            "Missing principal theorem")
    print(f"ARTICLE 14 OK | {len(cited)} declaration references")
    # Verify every explicit declaration reference in the latest article.
    named = set(checks) | set(definitions)
    cited = re.findall(r"\\tool\{([^{}]+)\}", read("Joint.tex"))
    for label in cited:
        name = "Planar." + label.replace(r"\_", "_")
        require(name in named, "Unresolved declaration in Joint.tex " + name)
    require("Planar.YM.exact_distance" in checks and "Planar.YN.classification" in checks,
            "Missing principal theorem")
    print(f"ARTICLE 15 OK | {len(cited)} declaration references")
    # Verify every explicit declaration reference in the latest article.
    named = set(checks) | set(definitions)
    cited = re.findall(r"\\tool\{([^{}]+)\}", read("Boundary.tex"))
    for label in cited:
        name = "Planar." + label.replace(r"\_", "_")
        require(name in named, "Unresolved declaration in Boundary.tex " + name)
    require("Planar.IGH.near_input" in checks and "Planar.IGM.worst" in checks,
            "Missing principal theorem")
    print(f"ARTICLE 16 OK | {len(cited)} declaration references")
    named = set(checks) | set(definitions)
    cited = re.findall(r"\\tool\{([^{}]+)\}", read("Levels.tex"))
    for label in cited:
        name = "Planar." + label.replace(r"\_", "_")
        require(name in named, "Unresolved declaration in Levels.tex " + name)
    require("Planar.BAG.sequence" in checks and "Planar.BAT.cut_price" in checks,
            "Missing all-height or contact theorem")
    print(f"ARTICLE 17 OK | {len(cited)} declaration references")
    named = set(checks) | set(definitions)
    cited = re.findall(r"\\tool\{([^{}]+)\}", read("Prisms.tex"))
    for label in cited:
        name = "Planar." + label.replace(r"\_", "_")
        require(name in named, "Unresolved declaration in Prisms.tex " + name)
    require("Planar.BBU.distance" in checks and "Planar.BBR.rigidity" in checks,
            "Missing all-height or contact theorem")
    require("Planar.BBI.family" in checks and "Planar.BBK.bounds" in checks, "Missing 3D theorem")
    print(f"ARTICLE 18 OK | {len(cited)} declaration references")
    named = set(checks) | set(definitions)
    cited = re.findall(r"\\tool\{([^{}]+)\}", read("Cones.tex"))
    for label in cited:
        name = "Planar." + label.replace(r"\_", "_")
        require(name in named, "Unresolved declaration in Cones.tex " + name)
    require("Planar.BCW.distance" in checks and "Planar.BCW.survival" in checks,
            "Missing all-height or contact theorem")
    require("Planar.BCQ.asymptotic" in checks and "Planar.BCQ.dual" in checks, "Missing minimax theorem")
    print(f"ARTICLE 19 OK | {len(cited)} declaration references")
    named = set(checks) | set(definitions)
    cited = re.findall(r"\\tool\{([^{}]+)\}", read("Tents.tex"))
    for label in cited:
        name = "Planar." + label.replace(r"\_", "_")
        require(name in named, "Unresolved declaration in Tents.tex " + name)
    require("Planar.BDW.distance" in checks and "Planar.BDN.aligned" in checks,
            "Missing all-height or contact theorem")
    require("Planar.BDZ.family" in checks and "Planar.BDZ.reduction" in checks, "Missing recovery or reduction theorem")
    print(f"ARTICLE 20 OK | {len(cited)} declaration references")
    cited = re.findall(r"\\tool\{([^{}]+)\}", read("Mixed.tex"))
    for label in cited:
        name = "Planar." + label.replace(r"\_", "_")
        require(name in named, "Unresolved declaration in Mixed.tex " + name)
    for key in ["BEZ.sharp","BEZ.classification","BEZ.all_heights","BER.tests",
                "BEJ.envelope_supremum","BEM.derivative","BEP.pair","BEK.criterion","BEK.budget_iff"]:
        require("Planar."+key in targets, "Missing main theorem "+key)
    print(f"ARTICLE 21 OK | {len(cited)} declaration references")
    replayed = []
    checked = 0
    thms = 0
    for i in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14):
        code = read(f"Replay{i}.lean")
        names = re.findall(chr(96) + r"(\w+)", code.split("let modules :")[1].split("]")[0])
        log = read(f"logs/proof-replay{i}.log")
        m = re.search(r"KERNEL REPLAY OK \| modules (\d+) \| safe declarations (\d+) \| "
                      r"theorem declarations (\d+) \| kernel additions (\d+)", log)
        require(m and len(names) == int(m[1]) and m[2] == m[4], "Kernel totals")
        replayed.extend(names)
        checked += int(m[2])
        thms += int(m[3])
    require(sorted(replayed) == sorted(mods) and thms == 16195 and checked == 20768, "Kernel scope")
    subprocess.run([sys.executable, str(base / "CheckGrid.py")], check=True)
    subprocess.run([sys.executable, str(base / "CheckPlanar.py")], check=True)

    subprocess.run([sys.executable, str(base / "CheckMedian.py")], check=True)

    subprocess.run([sys.executable, str(base / "CheckJoint.py")], check=True)

    subprocess.run([sys.executable, str(base / "CheckPrisms.py")], check=True)

    # Check the numerical lower test independently of the Lean evaluation.
    # All input strings denote exact rational numbers.
    from fractions import Fraction as F
    a,b,k,sigma,X,Y = map(F, ("2.74","-0.4828","0.29","2.493","0.40745","-0.4297"))
    P = 1+b/2
    L = 1+a/2
    Q = L+k*P
    A0 = 1+k/2
    A1 = (1+b)*(1+a+k*(1+b)/2)
    V = 1+(a+b)/2+a*b/3+k*(1+b+b*b/3)/2
    require(P+Q+A1 == 3*V and min(P,Q,A1,L,A0)>0, "Facet masses")
    Y0 = (Q*Y-k*P*X)/L
    Z1 = -(P*X+Q*Y)/A1
    Z0 = (A1*Z1-a*P*X-b*Q*Y)/A0
    require(-F("0.42971") < min(X,Y,Z1) and max(X,Y,Z1)<F("0.40746"),"Ordinary prices")
    require(-F("0.50742") < min(X,Y0,Z0) and max(X,Y0,Z0)<F("0.40746"),"Lower prices")
    E = ((P*sigma-Q)/(3*V))**2 - (k-2*sigma)/(6*V)
    U = (P*X*sigma-Q*Y)/(6*V)
    require(E>0 and U>0, "Positive test and energy")
    C2 = U**2/E
    require(C2 == F(35475184039905938677561,519347991984961600000000), "Test square")
    require(F(261356376402204977,10**18)**2 < C2 < F(261356376402204978,10**18)**2,
            "Three-dimensional enclosure")
    print("FACET TEST OK | squared lower test", C2)
    # Independent rational check of the all-height coefficient at s = 0.
    # In this case T(y) = y and the polynomial under the integral is q(y)^2.
    from math import factorial
    for n in range(2, 65):
        q = [n*(n+1), -2*(n+1), 1]
        moment = sum(a*b*factorial(n-2+i+j)
                     for i,a in enumerate(q) for j,b in enumerate(q))
        prefactor = F(n*n*(n-1), 2*factorial(n))
        require(prefactor*moment == n*n*(n+1), f"All-height energy coefficient n={n}")
    print("QUADRATIC WEIGHT OK | s=0 | dimensions 2 through 64")
    audit = read("ProofAudit.lean")
    checknames = re.findall(chr(96) + r"(\w+)", audit.split("let modules :")[1].split("]")[0])
    aux = read("EnvelopeAudit.lean")
    checknames += re.findall(chr(96) + r"(\w+)", aux.split("let modules :")[1].split("]")[0])
    require(checknames == legacy, "Audit module list")
    public = re.findall(chr(96) + r"([^,\s\]]+)", audit.split("let inventory :")[1].split("  let rootSet")[0])
    public += re.findall(chr(96) + r"([^,\s\]]+)", aux.split("let inventory :")[1].split("  let rootSet")[0])
    require(public == list(index)[:10523], "Original inventory order")
    batch = read("Section7Audit.lean")
    batchmods = re.findall(chr(96) + r"(\w+)", batch.split("let modules :")[1].split("]")[0])
    more = re.findall(chr(96) + r"([^,\s\]]+)", batch.split("let inventory :")[1].split("  let rootSet")[0])
    require(batchmods == section and public + more == list(index) and len(more) == 192,
            "Section 7 inventory")
    require(all(index[name][0][:-5] in section for name in more), "Section 7 sources")
    for key in ("Z7.linear_bound", "Z7D.linear_raw", "Z7N.uniform", "Z7N.no_smaller_dimension",
                "Z7D.uniform_deficit", "Z7D.no_sublinear_replacement", "Z7N.exact_process",
                "Z7N.normalized_limit", "Z7P.full_cert"):
        require("Planar." + key in more, "Missing Section 7 theorem " + key)
    records = {k: read("logs/" + k + ".log") for k in
               ("section7-statements", "section7-definitions", "section7-audit",
                "build-section7", "proof-replay14")}
    for k, log in records.items():
        require(not any(bad in log for bad in ("error:", "PANIC", "warning:", "sorryAx")), k)
    exported = [s.split()[0].split(".{")[0] for s in records["section7-statements"].splitlines()
                if s.startswith("Planar.")]
    require(more == exported == re.findall(r"^#check (\S+)$", read("Section7Statements.lean"), re.M),
            "Section 7 statements")
    dd = re.findall(r"^#print (\S+)$", read("Section7Definitions.lean"), re.M)
    require(len(set(dd)) == len(dd) == 72 and all(x in records["section7-definitions"] for x in dd),
            "Section 7 definitions")
    ax7 = records["section7-audit"]
    require("AUDIT OK | modules 37 | safe declarations 401 | theorem declarations 298" in ax7 and
            "Public theorem inventory 192" in ax7, "Section 7 axiom audit")
    found7 = re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", ax7)
    require([name for name, _ in found7] == more == re.findall(r"^#print axioms (\S+)$", batch, re.M),
            "Section 7 axiom targets")
    for name, group in found7:
        require(set(s.strip() for s in group.split(",")) <=
                {"propext", "Classical.choice", "Quot.sound"}, name)
    require([line[6:] for line in records["build-section7"].splitlines() if line.startswith("Built ")]
            == section + ["Planar"], "Section 7 build")
    require("KERNEL REPLAY OK | modules 37 | safe declarations 401 | theorem declarations 298"
            in records["proof-replay14"], "Section 7 replay")
    print(f"SECTION 7 OK | modules {len(section)} | statements {len(more)} | definitions {len(dd)}")
    built = read("logs/build.log")
    require(all(("Built " + m + "\n") in built for m in legacy), "Missing build record")
    require(all("error:" not in read("logs/" + n + ".log") for n in
                ("proof-audit", "proof-replay1", "proof-replay2", "proof-replay3", "proof-replay4", "proof-replay5", "proof-replay6", "proof-replay7", "proof-replay8", "proof-replay9", "proof-replay10", "proof-replay11", "proof-replay12", "proof-replay13", "statements", "definitions", "build")),
            "Lean errors")
    for m in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14):
        require("PANIC" not in read(f"logs/proof-replay{m}.log"), "Kernel replay panic")
    require("Build completed successfully." in read("logs/final-build.log"), "Final build")
    require("warning:" not in read("logs/final-build.log"), "Build warnings")
    print(f"BUNDLE OK | hashes {len(manifest)} | modules {len(mods)} | "
          f"public statements {len(index)} | paper entries {len(positions)}")


if __name__ == "__main__":
    main()
