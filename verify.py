"""Run the offline consistency checks. These do not verify the proof."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROOF = ROOT / "proof"


def check_files():
    index = (PROOF / "README.md").read_text(encoding="utf8")
    entries = re.findall(r"^(\d+)\. \[.*?\]\(([^)]+)\)", index, re.M)
    assert [int(i) for i, _ in entries] == list(range(1, 73))
    assert len({p for _, p in entries}) == 72
    chapters = {}
    for folder, wanted in [(PROOF, range(1, 73)), (ROOT / "history", [*range(73, 85), 97, 98, 99]),
                           (PROOF / "formal", range(85, 97))]:
        guide = (folder / "README.md").read_text("utf8")
        listing = re.findall(r"^(\d+)\. \[(.*?)\]\(([^)]+)\)", guide, re.M)
        assert [int(i) for i, _, _ in listing] == list(wanted), folder
        for i, title, path in listing:
            chapter = folder / path
            assert chapter.read_text("utf8").splitlines()[0] == "# " + title, chapter
            chapters[int(i)] = chapter
    assert set(chapters) == set(range(1, 100))
    assert set(chapters.values()) == {p for x in (PROOF, ROOT/"history")
                                      for p in x.rglob("*.md") if p.name != "README.md"}
    history=(ROOT/"history/README.md").read_text(encoding="utf8")
    links=re.findall(r"\* \[(\d+)\. [^\]]+\]\(([^#]+)#([^)]+)\)",history)
    assert [int(i) for i,_,_ in links] == list(range(1,35))
    for i, page, slug in links:
        body=(ROOT/"history"/page).read_text(encoding="utf8")
        title=next(s[3:] for s in body.splitlines() if s.startswith(f"## {i}. "))
        assert slug==re.sub("[^a-z0-9 -]","",title.lower()).replace(" ","-")
    print("Historical approaches:",len(links))
    count = 0
    for src in ROOT.rglob("*.md"):
        text = src.read_text(encoding="utf8")
        assert text.count(chr(96)*3) % 2 == 0, src
        text = re.sub(r"\x60{3}.*?\x60{3}|\x60[^\x60]+\x60", "", text, flags=re.S)
        assert text.count("$$") % 2 == 0 and text.count("$") % 2 == 0, src
        prose = re.sub(r"\$\$.*?\$\$|\$[^$]*\$", "", text, flags=re.S)
        for ref in re.findall(r"\]\(([^)\s]+)\)", prose):
            if ref.startswith(("https://", "http://", "#")):
                continue
            dest = (src.parent / ref.split("#")[0]).resolve()
            assert ROOT in dest.parents and dest.is_file(), (src, ref)
            count += 1
    print("Chapters:", len(chapters), "local file references:", count)


def check_cases():
    # Coordinates are (f, r, e, g, n), in the earlier numerical order.
    earlier = [
        (5,2,4,2,12), (5,2,4,3,12), (5,2,4,3,13), (4,2,4,2,12),
        (4,2,3,2,13), (4,3,3,2,13), (4,4,4,2,12), (4,3,4,2,12),
        (5,4,4,2,12), (5,4,4,3,12), (5,3,4,2,12), (5,3,4,3,12),
        (5,4,4,3,13), (5,3,4,3,13), (5,3,5,3,12), (6,4,5,3,12),
        (6,3,5,3,12), (6,3,4,4,14),
    ]
    removed = {i for i, (f, r, e, g, n) in enumerate(earlier, 1) if n == 12 and f > e}
    assert removed == {1, 2, 9, 10, 11, 12, 16, 17}
    kept = {row for i, row in enumerate(earlier, 1) if i not in removed}
    small = {(f, r, f, f-2, 12) for f in (2, 3) for r in range(1, f+1)}
    current = []
    for line in (PROOF / "systems/front.md").read_text(encoding="utf8").splitlines():
        if re.match(r"^\|\s*\d+\s*\|", line):
            fields = line.split("|")
            n, f, e, g = map(int, fields[1:5])
            current.extend((f, int(r), e, g, n) for r in fields[5].split(","))
    assert len(current) == 15 and set(current) == kept | small
    supplement = []
    for line in (PROOF / "formal/profiles.md").read_text("utf8").splitlines():
        if re.match(r"^\|\s*\d+\s*\|", line):
            fields = line.split("|")
            n, f, e = map(int, fields[1:4])
            values = list(map(int, fields[4].split(",")))
            assert len(values) == int(fields[5])
            supplement.extend((f, h, e, n) for h in values)
    assert sorted(supplement) == sorted((f, h, e, n) for f, h, e, g, n in current)
    print("Earlier and current lists agree after reduction: 18 - 8 + 5 = 15.")


def check_formal_counts():
    # Section 86, after centering. The two sharp bounds leave only d = 3.
    # In the first bound 8*d <= 21 + m, and the second falls short for m <= 4.
    for m in range(5):
        assert 21 + m < 8*4 and 22 + m < 9*3
        d = 3
        x = 22 + 3*d + m
        if m <= 2:
            assert d - 1 + x < 12*d
        if m <= 3:
            assert x < 12*d  # Uncharged exceptional sets.

    # TrioBounds.arithmetic, OriginalCosts and PlaneCosts.
    cost = [0, 0, 0, 12, 16, 18, 21, 24, 26]
    possible = set()
    for d in range(4, 7):
        for t in range(6):
            for n in range(39):
                m, s = 38 - n, 8 - t
                if m+d >= 20 and m+d-6 >= cost[s] and n-t >= cost[d]:
                    possible.add((d, t, n))
    assert possible == {(5,5,23), (4,4,20), (4,5,21), (4,5,22)}
    for d, t, n in possible:
        def upper(size):
            return max(c for c in range(9) if cost[c] <= 32+d+size-n)
        def lower(size):
            return (26 if d == 5 else 24)+size-n
        if n in (20, 23):
            assert lower(1) > upper(1)
        elif n == 21:
            assert 2*lower(1) > (8-t)+upper(2)
        else:
            assert 2*lower(2) > upper(1)+upper(3)
    print("Section 86: degree bounds and four deletion cases checked.")

    # Section 92, where the restriction and projection estimates are hypotheses.
    cost3 = [0, 0, 0, 0, 0, 18, 20, 22, 24, 25]
    residual = set()
    sections = set()
    for t in range(2, 5):
        for h in range(10):
            for m in range(11, 41):
                if 36-m+t < cost3[h]:
                    continue
                for b in range(4*(4-t)+1):
                    if m < 4*t+12-h+b:
                        continue
                    if h+t >= 10:
                        if t == 2 and b < 2:
                            continue
                        if t == 3 and (m < 16 or b < 1):
                            continue
                        residual.add((t, h, m, b))
                        continue
                    if t == 4:
                        assert h <= 4 and 40-m <= 16
                    if t == 3 and h >= 5:
                        # Additional bounds if every column line carries a row.
                        assert m+4*(4-b)+9 > 40 or 36-m+t < {5: 19, 6: 21}[h]
                    for k in range(min(4, h)+1):
                        j = h-k
                        if h <= 3*k and j+t > 6:
                            sections.add((t,h,j,k))
                        if t == 4 and h <= 2*k and j >= 2:
                            assert (h,k) == (4,2)
    assert residual == {(2,8,14,2), (2,9,13,2)}  # Excluded by Restriction.no_six.
    assert sections == {(3,6,4,2)}
    assert 36-19+3 < 21  # Cub.Essential.price and Horizontal.nineteen.
    print("Section 92: complementary supports and maximal sections checked.")


def check_lean_record():
    # Compare the saved build record with the distributed sources. This does
    # not authenticate a record or run the compiler or the kernel.
    lean = ROOT / "lean"
    record = json.loads((lean/"verification.json").read_bytes())
    external = json.loads((PROOF/"rectangles/rank26-evidence.json").read_bytes())
    predicate = "OMAStatements.S_aist_rank_4x4_matrix_multiplication_char0"
    hashes = record["source_sha256"]
    files = {p.stem: p for p in lean.glob("*.lean")}
    upstream = external["source_sha256"]
    assert record["rectangular"] == external["commit"]
    assert record["catalogue"] == "89c5895805a2fd62d4f24998e56a8c13eeaf3daa"
    assert record["catalogue_sha256"] == "b88d9983296d9a1f396d9e715f4a660df1c45834475a795b0f988f07ad0d7244"
    assert record["formal_conjectures"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert record["packages"]["mathlib"] == record["mathlib"]
    assert len(record["packages"]) == 9
    assert any(rec["lean"] == record["lean"] and rec["mathlib_revision"] == record["mathlib"]
               and rec["exit_code"] == 0 for rec in external["replays"])
    assert len(files) == record["local_modules"] == 1306 and len(upstream) == 30
    assert len(hashes) == record["total_modules"] == 1337
    assert record["theorem_modules"] == 1325
    assert set(hashes) == files.keys() | upstream.keys() | {predicate}
    assert all(hashes[m] == h for m, h in upstream.items())
    assert record["exit_code"] == record["kernel_exit_code"] == 0
    assert record["axiom_reports"] == 2275
    warnings = record["warnings_by_module"]
    assert warnings.keys() <= hashes.keys()
    assert len(warnings) == record["modules_with_warnings"]
    assert sum(warnings.values()) == record["warning_count"] == 108
    assert sum(v for k, v in warnings.items() if k in files) == 11
    assert sum(v for k, v in warnings.items() if k in upstream) == 97
    canonical = ["Classical.choice", "Quot.sound", "propext"]
    assert all(set(a) <= set(canonical) for a in record["axiom_sets"])
    assert record["axiom_sets"] == [canonical, ["Quot.sound", "propext"]]
    assert record["smaller_axiom_sets"] == {"Rank41.Nine.budget": ["Quot.sound", "propext"]}
    assert record["distinct_declarations"] == 2262
    assert "Kernel replay succeeded" in record["kernel_summary"]
    assert "Inspected 79800 reachable declarations" in record["kernel_summary"]
    assert ("Additional modules 1337, distinct constants 15298, theorem entries 11711, "
            "unsafe/partial entries 3") in record["kernel_summary"]
    assert record["partial_entries"] == {
        "TriangularRank": "Rank41.Triangular.stair._unsafe_rec",
        "TwvTriangle": "Rank41.Twv.triangle._unsafe_rec",
        "MinorWedge": "Rank41.Minor.pairs._unsafe_rec",
    }
    for mod, name in record["partial_entries"].items():
        function = name.split(".")[-2]
        assert re.search(r"^def " + function + r"\b", files[mod].read_text("utf8"), re.M)
    assert "Checked 12 named results" in record["kernel_summary"]
    assert sorted(x[6:] for x in record["kernel_summary"] if x.startswith("Axiom ")) == canonical
    assert hashlib.sha256((lean/"audit/Replay.lean").read_bytes()).hexdigest() == record["replay_sha256"]
    audit = files["Rank41Audit"].read_text("utf8")
    names = re.findall(r"^#print axioms\s+(\S+)", audit, re.M)
    assert len(names) == len(set(names)) == 12
    assert {"Rank41.lower41", "Rank41.lower41_rat", "Rank41.rational41",
            "Rank41.Nine.no_forty", external["theorem"]} <= set(names)
    assert record["audited"] == {name: canonical for name in names}
    sources = {name: p.read_bytes() for name,p in files.items()}
    assert record["source_sizes"]["project"] == {
        "files": len(sources), "bytes": sum(map(len, sources.values())),
        "lines": sum(len(data.splitlines()) for data in sources.values()),
        "nonblank_lines": sum(bool(line.strip()) for data in sources.values() for line in data.splitlines())
    }
    assert record["source_sizes"]["rectangular"]["bytes"] == external["upstream_source_bytes"]
    for mod, data in sources.items():
        assert hashlib.sha256(data).hexdigest() == hashes[mod], files[mod]
    # Check the distributed part of both import closures directly.
    imports = {m: set(re.findall(r"^(?:public )?import +([\w.]+)", data.decode("utf8"), re.M))
               for m, data in sources.items()}
    def project_closure(entry):
        done, todo = set(), [entry]
        while todo:
            name = todo.pop()
            if name in done or name == "Mathlib" or name.startswith("Mathlib."):
                continue
            assert name in hashes, name
            done.add(name)
            todo.extend(imports.get(name, ()))
        return done & files.keys()
    assert project_closure("Rank41Audit") == files.keys()
    assert len(project_closure("Lower41")) == record["theorem_modules"]-len(upstream)-1
    assert "NineExclusion" in project_closure("Lower41")
    print("Lean record: 1,306 source hashes, 30 external digests, replay script and 12 axiom reports matched.")


def degree(a, n0, n1):
    eps = 0 if a == 1 else 2
    e = 1 if a == 1 else (3*a + 1)//2
    t = 28*a + 11*n0 + 10*n1 - eps
    return max((28*a + 14*n0 + 12*n1)//14, t//12,
               (t - int(a >= 2))//11, (t - 2*e)//10)


def compositions(total):
    if total == 0:
        yield ()
    for k in range(1, total+1):
        for rest in compositions(total-k):
            yield (k,) + rest


def check_degrees():
    # Section 72, final displayed bounds. The hypotheses are proved in the text.
    plain = [degree(a, 0, 0) for a in range(1, 5)]
    one = [max(degree(a, 1, 0), degree(a, 0, 1), plain[a-1]) for a in range(1, 5)]
    assert plain == [2, 4, 7, 9] and one == [3, 5, 8, 10]
    for parts in compositions(4):
        baseline = sum(plain[a-1] for a in parts)
        assert baseline + 1 < 11
        for a in parts:
            assert baseline - plain[a-1] + one[a-1] < 11
    print("Degree bounds:", plain, one, "total at most 10.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization to enable checks.")
    check_files()
    check_cases()
    check_degrees()
    check_formal_counts()
    check_lean_record()
    sys.stdout.flush()
    for script in ("pencil/verify.py", "rectangles/verify.py", "quadrics/verify-active-reverse.py"):
        subprocess.run([sys.executable, "-B", "-X", "utf8", str(PROOF / script)],
                       cwd=ROOT, check=True)
    for script in ("verify_routes_weights.py", "verify_recovery.py", "verify_nine.py"):
        subprocess.run([sys.executable, "-B", "-X", "utf8", str(ROOT/"history"/script)],
                       cwd=ROOT, check=True)
    print("Offline checks passed. Use the separate Lean rebuild to check the formal proof.")
