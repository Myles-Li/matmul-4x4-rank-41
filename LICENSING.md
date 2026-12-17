# Licensing and attribution

The **matmul-4x4-rank-41 contributors** grant the permissions below only for original material they have the right to license. The type of material determines the license, including when code and prose appear together. Third-party rights and notices take precedence for their respective material.

| Material | Terms |
| --- | --- |
| Original programs and proof source | [MIT License](LICENSE). Covers the project's Python scripts, Lean definitions and proofs, the kernel replay program, source comments and original code examples in the documentation. Keep the copyright and permission notices with copies or substantial portions of the software. |
| Original writing and graphics | [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). Covers the original manuscript in [PDF](rank-41.pdf) and Markdown, the historical studies, proof guides, both READMEs, other explanatory text, figures and tables. The [legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en) sets out the full terms. |

The verification records and checksum list report test results, versions and file digests. The project claims no exclusive rights in facts, mathematical results or identifiers. Third-party data, tool output and legal texts retain their own terms. Where permission is unnecessary, these notices add no restrictions.

## Giving credit

For reuse under CC BY 4.0, credit the project, link to the work and license, retain applicable notices and indicate any changes, including earlier modifications where indicated. Use the revision you consulted. A suitable credit for the manuscript is

> *[Four-by-four matrix multiplication — A lower bound of 41 for exact bilinear rank](https://github.com/Myles-Li/matmul-4x4-rank-41)*, December 2026 research manuscript, matmul-4x4-rank-41 contributors. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

For a translation, excerpt or modified figure, add a short description of the changes. For software citations, a link to the exact commit helps readers reproduce the result. The MIT notice governs distribution of the code.

## Third-party material

* **Problem and coefficient identities.** The [catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/89c5895805a2fd62d4f24998e56a8c13eeaf3daa/statements/aist-rank-4x4-matrix-multiplication-char0.lean) credits eltociear. The [R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/89c5895805a2fd62d4f24998e56a8c13eeaf3daa/reductions/aist-rank-4x4-matrix-multiplication-char0.R1.lean) credits pix3l-p33p3r. Left to Solve distributes these Lean files under [Apache 2.0](third-party/left-to-solve/LICENSE.txt). Its [notice](third-party/left-to-solve/NOTICE.txt) distinguishes Lean files from the underlying problem texts. Both files reproduce the [upstream license](https://github.com/lefttosolve2/open-math-agents/blob/89c5895805a2fd62d4f24998e56a8c13eeaf3daa/LICENSE) and [notice](https://github.com/lefttosolve2/open-math-agents/blob/89c5895805a2fd62d4f24998e56a8c13eeaf3daa/NOTICE) verbatim. The notice describes the Left to Solve repository.
* **Rebuilding.** The [rebuild script](lean/rebuild.py) takes the statement from a separate checkout. It retains the namespace and predicate, supplies the Mathlib import and omits the surrounding introduction and open question. That generated extract remains upstream material. [Rank41Audit](lean/Rank41Audit.lean) spells out the rational identity at arbitrary length. [ProductCoordinates](lean/ProductCoordinates.lean) restates R1's H2 in local notation and proves both directions. Any upstream expression retained in those statements stays under the upstream terms. The project's own proofs and checks use MIT.
* **Libraries.** The [rectangular result](proof/rectangles/sources.md) comes from [Justus42/matmul-rank-n2m](https://github.com/Justus42/matmul-rank-n2m/blob/a1e0deb6d5ef38032d64c5b3813ec7a96a49ace0/LICENSE) (Apache 2.0). Its 30 external modules, Lean, Mathlib, formal-conjectures and other [build dependencies](lean/README.md) retain their respective licenses. The project distributes its bridge proofs and verification records. Anyone redistributing rebuilt sources or objects should also consult each upstream license and notice.
* **Historical studies and examples.** The project's explanations, example constructions and checking programs follow the division above. Source papers, third-party algorithms, coefficient tables, transcriptions, external examples and any quoted material remain subject to their original terms. This includes third-party inputs to a reconstruction or comparison, even when the project changes coordinates. See [sources and coefficient provenance](SOURCES.md) for the controls and the eight-block support check.
* **Other exclusions.** The grants exclude third-party software, fonts in the PDF, external datasets, model weights, services, trademarks and material whose rights are unclear. The [contribution statement](README.md#contributions) describes the role of AI tools. Links and acknowledgments confer no additional permissions or endorsement.
