# Lower bound of 41 in Lean

[Lower41.lean](Lower41.lean) contains the three unconditional conclusions. All quantify over arbitrary finite lengths. Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Statement |
|---|---|
| `Rank41.lower41` | Every exact complex bilinear formula has length at least 41. |
| `Rank41.lower41_rat` | Every exact rational bilinear formula has length at least 41. |
| `Rank41.rational41` | For every natural number `r`, the catalogue predicate `HasRankDecomposition r` implies `41 ≤ r`. |

[Rank41Audit.lean](Rank41Audit.lean) also applies the theorems to the identity on all input matrices and the scalar coefficient equations written out directly. The [catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/89c5895805a2fd62d4f24998e56a8c13eeaf3daa/statements/aist-rank-4x4-matrix-multiplication-char0.lean) supplies the rational predicate. Its existence question at length 47 is not a premise. This proof does not resolve that question.

## Rebuilding from source

Use the locked LeftToSolve toolchain and already prepared dependencies. This is a local Lean check. It does not invoke a submission service. The [rebuild script](rebuild.py) uses Python 3.11 or later, Git, and Lean on the command path.

* Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
* The [formal-conjectures snapshot](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) used by the catalogue, with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Use the build directories of the packages pinned in its Lake manifest. Git must be able to identify the Mathlib checkout from its build directory.
* The catalogue checkout at `89c5895805a2fd62d4f24998e56a8c13eeaf3daa` and the [external rectangular library](https://github.com/Justus42/matmul-rank-n2m/tree/a1e0deb6d5ef38032d64c5b3813ec7a96a49ace0) at `a1e0deb6d5ef38032d64c5b3813ec7a96a49ace0`. Use LF line endings for those two external inputs. Both are checked by SHA-256. Preserve the distributed project files byte for byte. Some have CRLF line endings, and the recorded hashes distinguish the two encodings.

Run from this directory. In the shell example, set `FC`, `OMA` and `RECT` to the absolute roots of those three prepared checkouts. Use a new output directory outside the source tree. Set `LEAN_PATH` to just the package build directories, excluding any previous build of this proof or the catalogue.

```sh
export LEAN_PATH="$(python3 - "$FC" <<'PY'
from pathlib import Path
import json, os, sys
root = Path(sys.argv[1]).resolve()
lock = json.loads((root / "lake-manifest.json").read_text("utf8"))
print(os.pathsep.join(str(root / lock["packagesDir"] / p["name"] / ".lake/build/lib/lean")
                      for p in reversed(lock["packages"])))
PY
)"
statement="$OMA/statements/aist-rank-4x4-matrix-multiplication-char0.lean"
python3 -B rebuild.py --external "$RECT/lean" --statement "$statement" \
  --out "$PWD/../../rebuilt" --jobs 3
```

For a rectangular source directory already containing `MatMulRank` and `YangBounds`, pass that directory directly to `--external`. The script copies all 1,306 project modules, 30 pinned rectangular modules and the exact catalogue predicate into the new directory. It retains the original namespace and module name and omits the upstream open question entirely. This also checks that the proof needs no declaration for a proposed solution. The prepared Lean toolchain, Mathlib and its package dependencies are reused.

The script checks that the imports of `Rank41Audit` reach the entire set of 1,337 modules. The smaller closure of `Lower41` has 1,325 modules. The output includes `sources.json`, logs for all modules, `axioms.json` and `warnings.json`. It rejects compilation errors, placeholder evidence, unmatched axiom requests and axioms outside the three listed above. To use the result from a further file, prepend the absolute output directory to the same `LEAN_PATH` and run Lean on a file such as

```lean
import Lower41

#check Rank41.lower41
#check Rank41.lower41_rat
#check Rank41.rational41
#print axioms Rank41.rational41
```

## Kernel replay and verification record

After the rebuild, run the separate [replay program](audit/Replay.lean) from this directory using the package path set above.

```sh
LEAN_PATH="$PWD/../../rebuilt:$LEAN_PATH" lean --run audit/Replay.lean
```

The program imports Mathlib and the audit entry point into separate environments. It rejects new axiom declarations in the 1,337 additional modules. Lean's `Environment.replay` checks the additional declarations over the imported Mathlib environment. The program then looks up twelve named results in the replayed environment and traverses the constant dependencies of all the safe, nonpartial entries. This check assumes the specified Lean toolchain and the prepared Mathlib build. Use it with trusted local object files.

The additional modules contained 15,298 distinct constants and 11,711 theorem entries. The three entries marked partial are generated auxiliaries for recursive functions on the natural numbers. Their names are `Rank41.Triangular.stair._unsafe_rec`, `Rank41.Twv.triangle._unsafe_rec` and `Rank41.Minor.pairs._unsafe_rec`. A separate traversal of the imported declarations found that no safe, nonpartial entry depended on any of the three. The traversal after replay reached 79,800 declarations, including dependencies in the base environment.

The [verification record](verification.json) lists the toolchain, package revisions, source digests, compiler diagnostics by module, twelve named axiom reports and the replay summary. The source rebuild returned 2,275 axiom reports for 2,262 distinct declarations. All reported axiom sets are contained in the three standard axioms above. `Rank41.Nine.budget` uses only `propext` and `Quot.sound`. All twelve named results use the three standard axioms.

The compiler emitted 108 warnings, comprising 11 in project modules and 97 in the external rectangular library. They concern unused variables, tactic simplification and deprecated names or syntax. The counts use diagnostic headers. A hint that repeats the word “warning” is part of the same diagnostic. The offline Python checks compare the files with this record. A fresh Lean run is necessary to check the proof independently.

## Structure of the proof

See the [twelve-section guide](../proof/formal/README.md) and the [comparison with the geometric manuscript](Arguments.md). The theorem proves the stated inequality independently of the geometric manuscript's final degree count.

* [Excluding forty products](NineExclusion.lean) uses [two orientations](NineChoice.lean), the [fixed hyperplane](NineReduction.lean) and a [comparison of readings](NineRatio.lean).
* [The disjunction](ShortCases.lean) and the exclusions at simultaneous dimension [fourteen](ExtnFourteen.lean), [thirteen](ExtraThirteen.lean) and [twelve](LastFourChart.lean) precede the [five-row exclusion](TrioFinish.lean) and the last four-row argument.
* [Exact length](ExactLength.lean) deletes zero terms and splits a nonzero term in characteristic zero. [The rational bridge](RationalFormulaBridge.lean) and [scalar extension](LowerBoundScalarExtension.lean) transfer rational solutions to complex solutions of the same length.
* [Lower40](Lower40.lean), [the inner-three estimate](InnerThirtyOne.lean) and [the column exclusion](ColumnExclusion.lean) give earlier bounds. [Block restriction](BlockRestriction.lean) uses [pivot indices](ReadSubstitution.lean) and [the rectangular result](RectangularRank26.lean). The [external sources](../proof/rectangles/sources.md) are credited separately.

## Four equivalences concerning length 47

These four statements concern rational existence. They supply neither the required 47 terms nor a proof that no such terms exist.

* [Anchor selection](AnchorCriterion.lean) proves `Rank47Anchors.exact_criterion`. Adjoin at most 31 product points to the true outputs and require that the resulting space be generated by its rational product points.
* [Hidden products](HiddenCriterion.lean) proves `Rank47Anchors.hidden_iff`. Use at most 36 products, require their span to intersect the target in at least five dimensions, and impose the same generation condition.
* [Matrix units](ProductCoordinates.lean) proves `Rank47R1.iffH2`. It uses trace order for the third coefficient, reversing the output indices.
* [Column frames](ZeroFrames.lean) proves `ZeroFrames.exact_criterion`. Four compatible right-column frames and an invertible output map recover the formula.

The [reconstruction chapter](../history/reconstruction.md) distinguishes these linear criteria from related geometric refinements. The [additional tests](../history/tests-exact.md) and [field-dependent examples](../history/dictionaries.md) are mathematical arguments outside the scope of these four formal equivalences.
