"""Offline source rebuild in the pinned LeftToSolve Lean and Mathlib environment."""
from __future__ import annotations

import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
STATEMENT = "OMAStatements.S_aist_rank_4x4_matrix_multiplication_char0"
OMA = "89c5895805a2fd62d4f24998e56a8c13eeaf3daa"
STATEMENT_SHA = "b88d9983296d9a1f396d9e715f4a660df1c45834475a795b0f988f07ad0d7244"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
IMPORTS = re.compile(r"^(?:public )?import +([\w.]+)", re.M)
REPORTS = re.compile(r"^'([^\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.M)
REQUESTS = re.compile(r"^#print axioms\s+(\S+)", re.M)
WARNINGS = re.compile(r"^(?:.*?\.lean:\d+:\d+: )?warning:", re.M)
FINAL = {"Rank41.lower41", "Rank41.lower41_rat", "Rank41.rational41",
         "Rank41.Nine.no_forty", "MatMulRank.rank_four_two_four_ge_26"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pinned(path, expected):
    data = path.read_bytes()
    if sha(data) != expected:
        raise ValueError(f"Incorrect SHA-256 for {path.name}")
    return data


def definition(data):
    """Keep the catalogue namespace and its exact predicate. Exclude the open question."""
    start = data.index(b"namespace OMA.")
    end = data.index(b"/-- The question of the source:", start)
    close = data.index(b"end OMA.", end)
    return b"import Mathlib\n\n" + data[start:end] + data[close:]


def write_json(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n", encoding="utf8")


def environment():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if LEAN not in version or "version 4.33.1," not in version:
        raise ValueError(f"Unexpected Lean build: {version}")
    paths = [Path(s).resolve() for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s]
    libs = [p for p in paths if (p / "Mathlib.olean").is_file()]
    if len(libs) != 1:
        raise ValueError("Supply LEAN_PATH with exactly one Mathlib build directory.")
    rev = subprocess.check_output(["git", "-C", str(libs[0]), "rev-parse", "HEAD"], text=True)
    if rev.strip() != MATHLIB:
        raise ValueError("Mathlib revision mismatch")
    return version, paths


def parse_reports(name, source, text):
    requests = REQUESTS.findall(source)
    found = REPORTS.findall(text)
    if len(requests) != len(found):
        raise ValueError(f"{name} requested {len(requests)} axiom reports and returned {len(found)}")
    proofs = {}
    for requested, (declaration, ax) in zip(requests, found, strict=True):
        if declaration != requested and not declaration.endswith("." + requested):
            raise ValueError(f"Expected {requested}, found {declaration} in {name}")
        used = {s.strip() for s in ax.split(",") if s.strip()}
        if used - STANDARD:
            raise ValueError(f"Extra axioms for {declaration}: {used - STANDARD}")
        proofs[declaration] = sorted(used)
    if name == "Rank41Audit" and FINAL - proofs.keys():
        raise ValueError("Missing final axiom reports")
    return proofs


def review(out):
    """Re-read every emitted log and compare with the original source requests."""
    info = json.loads((out / "sources.json").read_text("utf8"))
    reports, warnings = {}, {}
    count = 0
    for name, digest in info["source_sha256"].items():
        prefix = name.replace(".", "/")
        source = pinned(out / (prefix + ".lean"), digest).decode("utf8")
        if not (out / (prefix + ".olean")).is_file():
            raise ValueError(f"Missing output for {name}")
        text = (out / "logs" / (name + ".log")).read_text("utf8")
        if "sorryAx" in text or "declaration uses 'sorry'" in text or "error:" in text:
            raise ValueError(f"Inspect {name}")
        found = parse_reports(name, source, text)
        count += len(REQUESTS.findall(source))
        for declaration, used in found.items():
            if reports.setdefault(declaration, used) != used:
                raise ValueError(f"Inconsistent reports for {declaration}")
        if count_warnings := len(WARNINGS.findall(text)):
            warnings[name] = count_warnings
    if FINAL - reports.keys() or info["total_modules"] != len(info["source_sha256"]):
        raise ValueError("Incomplete review")
    return count, reports, warnings


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--external", required=True, type=Path, help="Source directory containing MatMulRank and YangBounds")
    ap.add_argument("--statement", required=True, type=Path, help="Pinned catalogue statement source file")
    ap.add_argument("--out", required=True, type=Path, help="A new directory for sources, objects and logs")
    ap.add_argument("--jobs", type=int, default=2, help="Number of concurrent Lean processes")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    version, paths = environment()
    print(version, "Mathlib", MATHLIB, flush=True)
    rect = json.loads((HERE.parent / "proof/rectangles/rank26-evidence.json").read_text("utf8"))
    data = {p.stem: p.read_bytes() for p in sorted(HERE.glob("*.lean"))}
    local = len(data)
    for name, digest in rect["source_sha256"].items():
        data[name] = pinned(args.external / (name.replace(".", "/") + ".lean"), digest)
    data[STATEMENT] = definition(pinned(args.statement, STATEMENT_SHA))
    deps = {}
    for name, raw in data.items():
        if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name):
            raise ValueError(name)
        imports = set(IMPORTS.findall(raw.decode("utf8")))
        deps[name] = {s for s in imports if s != "Mathlib" and not s.startswith("Mathlib.")}
        if deps[name] - data.keys():
            raise ValueError(f"Unresolved imports in {name}: {deps[name] - data.keys()}")
    def closure(name):
        seen, stack = set(), [name]
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                stack.extend(deps[v])
        return seen
    if closure("Rank41Audit") != data.keys():
        raise ValueError(f"Modules outside the audit: {data.keys() - closure('Rank41Audit')}")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    logs = out / "logs"
    logs.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out] + paths)))
    env.setdefault("LEAN_NUM_THREADS", "4")
    files = {n: n.replace(".", "/") for n in data}
    for n, raw in data.items():
        path = out / (files[n] + ".lean")
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(raw)
    manifest = dict(lean=version, mathlib=MATHLIB, catalogue=OMA, catalogue_sha256=STATEMENT_SHA,
                    rectangular=rect["commit"], local_modules=local, total_modules=len(data),
                    theorem_modules=len(closure("Lower41")), source_sha256={n: sha(v) for n, v in data.items()})
    write_json(out / "sources.json", manifest)
    print(f"Fresh build of {len(data)} modules, including {local} project sources", flush=True)
    started = time.monotonic()
    def build(name):
        before = time.monotonic()
        path = files[name]
        run = subprocess.run(["lean", "-R", ".", "-o", path + ".olean", path + ".lean"],
                             cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (logs / (name + ".log")).write_bytes(run.stdout)
        text = run.stdout.decode("utf8")
        if run.returncode or "sorryAx" in text or "declaration uses 'sorry'" in text:
            raise RuntimeError(f"Lean failed on {name}\n{text[-2500:]}")
        proofs = parse_reports(name, data[name].decode("utf8"), text)
        if name == "Rank41Audit":
            print(text, flush=True)
        return round(time.monotonic() - before, 2), proofs, len(WARNINGS.findall(text))

    pending, running, done = set(deps), {}, set()
    reports, warnings = {}, {}
    with futures.ThreadPoolExecutor(args.jobs) as pool:
        while pending or running:
            ready = sorted(n for n in pending if deps[n] <= done)
            for n in ready[:args.jobs - len(running)]:
                running[pool.submit(build, n)] = n
                pending.remove(n)
            if not running:
                raise ValueError("Import cycle")
            finished, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for future in finished:
                name = running.pop(future)
                seconds, proofs, count = future.result()
                done.add(name)
                reports.update(proofs)
                if count:
                    warnings[name] = count
                print(f"{len(done)}/{len(data)} {name} {seconds}s ({count} warnings)", flush=True)
    if len(done) != len(data):
        raise RuntimeError("Incomplete rebuild")
    count, checked, checked_warnings = review(out)
    if checked != reports or checked_warnings != warnings:
        raise ValueError("Saved log mismatch")
    print(f"Matched {count} axiom requests to their reports.")
    write_json(out / "axioms.json", reports)
    write_json(out / "warnings.json", warnings)
    print(f"Success. {len(done)} modules, {len(reports)} distinct axiom reports, "
          f"{sum(warnings.values())} warnings, {time.monotonic()-started:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
