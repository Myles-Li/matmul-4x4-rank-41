# Excluding the five-paired-row case

Consider an exact forty-term formula for complex four-by-four matrix multiplication. Fix two original first coefficients spanning a pencil of full column support with a member of rank at least three and no nonzero rank-one member. At a general rank-one matrix killing both coefficients assume the other 38 terms are active. This note excludes the profile

$$
(f,r,e,g,n)=(5,3,5,3,12).
$$

The proof actually excludes all values of $g$ for the displayed $f,r,e,n$. These are the conditional conclusions proved here. A proof of an unconditional rank lower bound would also have to establish the reduction to suitable pencils and exclude every other profile.

## Reading order

1. [Main proof](profile.md) defines the dimensions, derives the common evaluation plane and forces at least five independent tests supported on individual diagonal groups.
2. [Independent rows](independent.md) and [Proportional rows](proportional.md) cover the two possible final cases.
3. [Rectangular bounds](rectangle-bounds.md) proves the auxiliary dimension and support estimates. It uses one imported exact rank bound, $R(4,2,4)\ge26$.
4. [Sources and hypotheses](sources.md) records attribution, the application of that imported theorem and the limits of the computational evidence.

## Reproducible checks

From this directory run the [verification script](verify.py) with Python 3.9 or later.

~~~text
python -B verify.py
~~~

The script uses only the standard library. It checks local references, the [rectangular theorem replay extract](rank26-evidence.json) and the integer counts in the case analysis. The independent case gives four triples before the last deletions. The proportional case gives one pair before the argument with a missing label.

To compare a local copy of the upstream Lean sources at the pinned revision with all thirty digests in the extract, supply the directory containing the MatMulRank and YangBounds source folders.

~~~text
python -B verify.py --lean-dir PATH_TO_LEAN_SOURCES
~~~

This optional comparison uses exact source bytes, including line endings. Neither command invokes a proof assistant. The checks cover arithmetic and records. The geometric and algebraic arguments are supplied in the manuscripts.
