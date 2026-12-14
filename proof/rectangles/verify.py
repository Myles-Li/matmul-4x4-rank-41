"""Offline arithmetic and reference checks for the five-paired-row proof."""

import argparse
import hashlib
import itertools
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
NOTES = (
    "README.md", "profile.md", "independent.md", "proportional.md",
    "rectangle-bounds.md", "sources.md",
)
PIN = "a1e0deb6d5ef38032d64c5b3813ec7a96a49ace0"
EXTRACT_HASH = "72ede14dbd3d2a77eeca7fa011ea8cdae8545c7ef65e7c8ad52da29c681fcd2f"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_notes():
    links = 0
    for name in NOTES:
        note = (HERE / name).read_text(encoding="utf-8")
        require(note.startswith("# "), name)
        require(not re.search(r"\b[A-Za-z]:[\\/](?!/)|file:/", note), name)
        for left, right in ((r"\(", r"\)"), (r"\[", r"\]")):
            require(note.count(left) == note.count(right), (name, left))
        for target in re.findall(r"\]\(([^)]+)\)", note):
            if target.startswith("https://"):
                if "github.com/" in target:
                    require(PIN in target, target)
                continue
            require(target in NOTES + ("rank26-evidence.json", "verify.py", "../formal/overview.md"), target)
            require((HERE / target).is_file(), target)
            links += 1
    print(f"Checked six source notes and {links} local links.")


def check_extract(source_dir):
    info = json.loads((HERE / "rank26-evidence.json").read_text(encoding="utf-8"))
    packed = json.dumps(info, sort_keys=True, separators=(",", ":")).encode()
    require(hashlib.sha256(packed).hexdigest() == EXTRACT_HASH, "Replay extract checksum")
    require(info["commit"] == PIN, "Upstream revision")
    require(info["theorem"] == "MatMulRank.rank_four_two_four_ge_26", "Theorem")
    modules = info["source_sha256"]
    require(len(modules) == info["upstream_module_count"] == 30, "Module count")
    require(info["upstream_source_bytes"] == 612475, "Source length")
    require(all(re.fullmatch("[a-f0-9]{64}", h) for h in modules.values()), "SHA-256")
    records = info["replays"]
    require(len(records) == 2, "Replay count")
    for replay, version in zip(records, ("4.36.0", "4.33.1")):
        require(version in replay["lean"] and replay["exit_code"] == 0, version)
        require(re.fullmatch("[a-f0-9]{40}", replay["mathlib_revision"]), version)
        require(set(replay["axioms"]) == {"Classical.choice", "Quot.sound", "propext"}, version)
    print("Checked the pinned extract of two earlier successful Lean runs.")
    if source_dir is not None:
        size = 0
        for name, digest in modules.items():
            file = source_dir.joinpath(*name.split(".")).with_suffix(".lean")
            data = file.read_bytes()
            size += len(data)
            require(hashlib.sha256(data).hexdigest() == digest, name)
        require(size == info["upstream_source_bytes"], "Checkout length")
        print(f"Matched all 30 module digests and {size} source bytes.")

# Rectangular appendix, §§1 and 5. Costs refer to four free columns.
COST = (0, 4, 8, 12, 14, 18, 20, 21, 22)


def check_caps():
    for a, b in itertools.product(range(1, 5), repeat=2):
        lower = 4 * (a + b - 1)
        for t in range(1, min(6, a * b) + 1):
            if lower < COST[t]:
                require((tuple(sorted((a, b))), t) in (
                    ((2, 2), 4), ((2, 3), 5), ((2, 3), 6),
                ), (a, b, t))
    # Inner dimension, attempted size, upper bound for a, lower cost for E2.
    for s, m, max_a, cost2 in (
        (2, 9, 0, 26), (3, 19, 0, 16), (2, 11, 1, 24),
        (2, 17, 2, 20), (1, 10, 1, 29), (1, 8, 0, 31),
    ):
        for a in range(max_a + 1):
            for b in range(4 * s + 1):
                if 40 - m >= cost2 + b:
                    require(m < COST[min(8, 4 * s - b)] + a, (s, m, a, b))
    print("Checked the minimal rectangle alternatives and six label caps.")


def check_main():
    require(38 - (32 - 6) == 12 and 38 - (32 - 5) == 11, "Kernel sizes")
    require(all(10 - j > 4 * (3 - j) for j in range(1, 4)), "Column argument")
    require(38 - 16 + 2 - (8 - 4) == 20 > 18, "Three supported rows")
    require(8 + 3 < COST[3], "Single group")
    require(7 * 4 - 2 == 26 and 2 * 14 - 1 == 27, "First readings")
    require(27 + (16 - 4) > 38, "No missing labels")
    for j in range(1, 39):
        require(38 - j == 26 + 12 - j, ("Forced equality", j))
    print("Checked the kernel dimensions and equality arithmetic.")


def check_independent():
    # The fourth test costs 16 using the original coefficient caps.
    c = list(COST)
    c[4] = 16
    b = (20, 18, 16)
    cases = []
    for q, s, m in itertools.product(range(3), range(3, 9), range(39)):
        if m >= max(14 + q, c[s] + q) and 38 - m >= b[q] + 8 - s:
            cases.append((q, s, m))
    expected = {(1, 3, 15): 0, (2, 3, 16): 0, (2, 3, 17): 1, (2, 4, 18): 0}
    require(set(cases) == set(expected), cases)
    for q, s, m in cases:
        # Every subset of required rows can be added on its own.
        mandatory = max(j for j in range(9 - s)
                        if all(m + i >= q + c[s + i] for i in range(j + 1)))
        require(mandatory == expected[q, s, m], (q, s, m, mandatory))
        nonzero = 38 - m - 18
        if (q, s, m) != (2, 3, 16):
            require(nonzero > mandatory, "One additional pivot")
            require(38 - m - (8 - s) - 1 < b[q], "Single deletion")
        else:
            ell = m - 12 - q
            require(ell == 2 and 2 * 3 > 3 + ell, "Second adjustments")
            require(nonzero >= 3 and m + 3 < q + c[s + 2], "Independent rows")
            require(38 - m - (8 - s) - 2 < b[q], "Double deletion")
    print(f"Independent row cases before deleting additional pivots: {cases}.")


def check_proportional():
    require(38 - (8 - 4) - 4 * 4 < 2 * 12 - 5, "Six dimensions")
    candidates = [(b, k) for b in range(6, 25) for k in range(9)
                  if 2 * k <= b and 38 >= 26 + 1 + b + 8 - k]
    require(candidates == [(6, 3)], candidates)
    b, k = candidates[0]
    require(2 * k == b and 38 == 26 + 1 + b + 8 - k, "Five dimensions")
    print(f"Proportional row cases before the missing-label argument: {candidates}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path, help="Optional upstream Lean source directory")
    args = parser.parse_args()
    check_notes()
    check_extract(args.lean_dir)
    check_caps()
    check_main()
    check_independent()
    check_proportional()
    print("Static checks passed. No formal proof check was run.")
