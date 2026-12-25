# Erdős 506: independent rebuild of Wrona's Lean proof

[Problem 506](https://www.erdosproblems.com/506) · [Wrona's Lean proof](https://github.com/rafalwronapl/erdos506-review-package-2026-08-16/tree/f647646e77e48c10cf7928d5203214b520537506) · [Cambie, Paliy and Wrona, arXiv:2610.18918](https://arxiv.org/abs/2610.18918) · [Adapter](Review506.lean) · [What is checked](CHECKING.md) · [Public check](https://github.com/Javilop/erdos-506-verification/actions/workflows/verify.yml)

Take $n \ge 4$ points in the plane, not all on a line and not all on a circle, and count the circles that pass through at least three of them. The minimum of this count is 3, 5, 8, 11 and 17 for $n = 4, \ldots, 8$. For every $n \ge 9$ it is

$$
1 + \binom{n-1}{2} - \left\lfloor \frac{n-1}{2} \right\rfloor .
$$

## Attribution

**The Lean proof is by Rafał Wrona.** It is in his repository
[erdos506-review-package-2026-08-16](https://github.com/rafalwronapl/erdos506-review-package-2026-08-16/tree/f647646e77e48c10cf7928d5203214b520537506)
at commit `f647646e77e48c10cf7928d5203214b520537506`, under the Apache License 2.0. Its theorem
[`Erdos506.erdos_506`](https://github.com/rafalwronapl/erdos506-review-package-2026-08-16/blob/f647646e77e48c10cf7928d5203214b520537506/formalization/Erdos506/Canonical.lean)
proves `IsLeast` for every $n \ge 4$, over the set of the Formal Conjectures statement, with answer `v1Target n`. The author reports a build with Lean 4.30.0 and writes that the development had substantial AI assistance.

**The paper is by Stijn Cambie, Denis Paliy and Rafał Wrona**,
*Short Proofs for the Minimum Number of Determined Circles*,
[arXiv:2610.18918](https://arxiv.org/abs/2610.18918) (October 2026). It gives human proofs that the minimum is 17 for $n = 8$ and that the formula holds for every $n \ge 15$. The paper cites other sources for $9 \le n \le 14$, including the Lean development.

The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/15bd5c6c7ce128f62e04c2862108ca4358e4c0e3/FormalConjectures/ErdosProblems/506.lean)
is by the Formal Conjectures Authors (Apache License 2.0).

The mathematics and the formalization are entirely the work of these authors. We claim only the independent rebuild described below.

## What this repository adds

The [workflow](.github/workflows/verify.yml) fetches Wrona's proof at the pinned commit and builds it from source with `lake build` on a GitHub runner. It then audits the axioms and checks the statement against Formal Conjectures. In detail:

* **Pins.** 426 SHA-256 digests in [sources.sha256](sources.sha256) cover the toolchain file, the Lake files, the license, the author's axiom audit and all 421 modules imported by the root `Erdos506`. They agree with the author's own `CHECKSUMS.sha256`. The Lean release, Mathlib and its eight dependencies are pinned to exact commits in [project.json](project.json).
* **Statement.** [Review506.lean](Review506.lean) copies `numCircles` and the `erdos_506` set from Formal Conjectures, with `ℝ²` written out as `EuclideanSpace ℝ (Fin 2)`. It proves `FC506.erdos_506` with the explicit answer above by applying `Erdos506.erdos_506` unchanged. [verify.py](verify.py) also checks the copied text against the pinned catalogue file and against Wrona's statement, and confirms that ten altered texts are rejected. As a corollary, the adapter also proves the catalogue's `large_n` variant for $n > 393$.
* **Build.** `lake build Erdos506` compiles all 421 upstream modules with Lean 4.30.0. The kernel checks every declaration.
* **Axioms.** `#print axioms` runs on the author's 68-declaration audit and on nine declarations of the adapter, including `Erdos506.erdos_506` and `FC506.erdos_506`. The run fails on `sorryAx` or on any axiom other than `propext`, `Classical.choice` and `Quot.sound`. Four altered targets in the adapter must fail to type-check.

[CHECKING.md](CHECKING.md) lists what was reviewed before anything was built and what falls outside this check.

## Limits

Mathlib and its dependencies come as compiled files from Mathlib's official cache (`lake exe cache get`) and are not rebuilt from source. Wrona's modules are all compiled from source. This is a machine check of the formal statement. It is not a human review of the proof or of the paper. The no-three-collinear variant (V3) and the no-four-concyclic variant (V4) in Wrona's development are compiled, but their statements were not compared with anything.

## Reproduce

1. Install Lean 4.30.0, Git and Python 3.11 or later. The [workflow](.github/workflows/verify.yml) includes the digest of the Linux release.
2. Run `python3 -u verify.py --sources-only` from a clean checkout. This mode fetches the pinned sources and compares hashes and statements. It stops before Lean runs.
3. Run `python3 -u verify.py` for the full check. It fetches Mathlib's cache, runs `lake build`, and then checks the axiom reports and the adapter. All generated files stay under `.work/`.

## Verification credit

Javi Lopez coordinated this check. Claude Opus 5.5 (Anthropic) prepared the verification files. Full credit for the result goes to Cambie, Paliy and Wrona, and for the Lean proof to Wrona. This is a reproducibility check. It claims neither a first solution nor human peer review.
