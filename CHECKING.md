# What is checked, and how

## Review before any build

The pinned upstream tree was read as text before the workflow was written. None of its code was run outside GitHub Actions.

* **Lake configuration.** `formalization/lakefile.toml` is declarative TOML. It declares the package `erdos506`, one library `Erdos506` and one requirement, Mathlib `v4.30.0`. There is no `lakefile.lean`, so the project itself runs no build-time code.
* **Manifest.** `formalization/lake-manifest.json` pins Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`, the `v4.30.0` tag, plus plausible, LeanSearchClient, import-graph, ProofWidgets4, aesop, quote4, batteries and lean4-cli. All of them come from `github.com/leanprover-community` or `github.com/leanprover`. Their revisions equal those in Mathlib's own manifest at that commit. `verify.py` checks every name, URL and revision against [project.json](project.json).
* **Toolchain.** `leanprover/lean4:v4.30.0`. The workflow installs the official release, checked against its SHA-256 digest, and `verify.py` checks the commit that `lean --version` reports.
* **Scripts.** The upstream Python files are manuscript and audit tools: `paper/build_manuscript.py`, `paper/verify_manuscript.py`, `paper/verify_simplifications.py`, `paper/supplement/verify_n13_gamma5_global_closure.py` and `audit/n6_corrected/*.py`. No step invokes any of them. The file `Finite/FanoBV.lean-...lrat` is unused data. `FanoBV.lean` uses `decide +kernel` and does not read it.
* **Lean source.** In the 421 imported modules there is no `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `initialize`, `run_cmd`, `#eval`, `IO` or `System` outside comments. The only `set_option`s are `maxHeartbeats`, `maxRecDepth` and one linter switch. The three `native_decide` calls sit in `Finite/UngarSixEvenAllowable.lean`, which the root does not import. One small custom tactic, `clear_unsplit_between` in `Finite/UngarSixWeightedIntervals.lean`, only clears hypotheses. `verify.py` repeats this screen on every run, but the kernel and the axiom reports are the actual guarantee.
* **License.** Apache License 2.0, at the root of the upstream repository.

## What the workflow does

1. It checks out this repository with `actions/checkout` pinned by commit, without persisting credentials, under `permissions: contents: read`. The workflow runs only on `push` and `workflow_dispatch`.
2. It installs Lean 4.30.0 from the official release archive, verified by SHA-256.
3. `verify.py` fetches Wrona's repository at `f647646e77e48c10cf7928d5203214b520537506` and checks 426 SHA-256 pins. It also checks that the pinned files are exactly the Lake files, the license, the audit file and the import closure of `Erdos506`.
4. It fetches two files of Formal Conjectures at `15bd5c6c7ce128f62e04c2862108ca4358e4c0e3`, each verified by SHA-256. These are `ErdosProblems/506.lean` and `Geometry/2d.lean`, which defines `ℝ²` as `EuclideanSpace ℝ (Fin 2)`. With `ℝ²` written out, it compares, up to whitespace:
   * `numCircles` in the catalogue, in the adapter and in Wrona's `Canonical.lean`;
   * the `erdos_506` statement in all three, up to the answer term;
   * the catalogue's `large_n` statement and value with the adapter's corollary.
   Ten deliberately altered texts must each make the comparison fail.
5. It fetches Mathlib and its dependencies at the pinned commits and downloads Mathlib's compiled cache with `lake exe cache get`. It then runs `lake build Erdos506`. Afterwards it checks that the sources and dependencies are unchanged and that all 421 modules were compiled.
6. It runs the author's `AxiomsAudit.lean` with warnings as errors and requires all 68 reports to use only `propext`, `Classical.choice` and `Quot.sound`.
7. It compiles [Review506.lean](Review506.lean). That file proves `FC506.erdos_506`, the Formal Conjectures statement with the explicit answer, directly from `Erdos506.erdos_506`. Lean must reject four altered targets: a wrong value, a dropped non-concyclic hypothesis, `IsGreatest` in place of `IsLeast`, and a wrong cardinality. The nine axiom reports must again be standard. The report parser must reject three corrupted outputs.

## Outside this check

* Mathlib and its dependencies come from Mathlib's official build cache and are not compiled here.
* This is not a human review of the proof or of arXiv:2610.18918.
* The definitions of `Collinear`, `Cospherical` and `Sphere` are those of Mathlib `v4.30.0`, the version the proof uses. Formal Conjectures builds against a newer Mathlib.
* The V3 and V4 variants are compiled, but their statements were not compared with any catalogue.
