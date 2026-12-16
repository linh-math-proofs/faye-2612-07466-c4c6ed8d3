# The 100% Conjecture for Thue Equations over Q and Imaginary Quadratic Fields

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25033790](https://doi.org/10.5281/zenodo.25033790)  
**Source Problem:** [arXiv:2612.07466](https://arxiv.org/abs/2612.07466)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/faye-2612-07466-c4c6ed8d3/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/faye-2612-07466-c4c6ed8d3/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25033790)

We prove the fixed-right-hand-side 100% conjecture of Bernadette Faye: for every n >= 3, K = Q or any imaginary quadratic field, and nonzero h in O_K, the proportion of degree-n binary forms of height at most X representing h tends to zero. The proof combines a sharp pointed-curve height bound and an elementary small-solution count for n >= 4, and Cayley's cubic covariants plus a Minkowski-lattice adaptation of Chan–Koymans cusp counting for n = 3. The Lean-verified limit is conditional exactly on the formalized statements of Alpöge's sharp Mordell height theorem and fixed-degree abc inequality; a separate symbolic script checks identities and finite local cases only.

- **Axioms.** Depends on Lean's standard axioms plus declared external axioms: `Alpoge.AbcInequalityFields.statement`, `Alpoge.SharpMordellConjecture.statement`. There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 14 Lean modules (16,973 lines total), including the 109-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (109 lines, SHA-256 `3d4c5e9fd1b2e775…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `Faye261207466.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `Faye261207466.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `Faye261207466.formHeight` | H(F) = max_i |a_i| |
| `Faye261207466.formsSet` | F_n(X), the degree-n binary forms over O_K with height at most X |
| `Faye261207466.solubleCount` | N_h(X), the number of forms in F_n(X) representing h over O_K^2 |
| `Faye261207466.ThueHundredPercentConjecture` | The limit N_h(X)/#F_n(X) -> 0 for every n >= 3 and h != 0 |
| `Faye261207466.thue_conj_degree_three` | Theorem 1 for n = 3 |
| `Faye261207466.thue_conj_degree_ge_four` | Theorem 1 for n >= 4 |
| `Faye261207466.main_target` | Theorem 1, splitting into n = 3 and n >= 4 |

**Scope:** For every number field K that is Q or imaginary quadratic (degree 1 or 2 and no real places), every fixed embedding K -> C, every integer n >= 3, and every nonzero h in O_K, the ratio N_h(X)/#F_n(X) tends to zero as real X tends to infinity. The proof has no class-number restriction.

**Mechanization boundary:** The main limit N_h(X)/#F_n(X) -> 0 and its degree-three and degree-at-least-four proof branches are formalized, including the auxiliary height, small-solution, covariant, abc, and cusp-counting estimates. The equivalence to the locally soluble denominator uses Faye's cited density theorem and is not part of the Lean target. The Lean check assumes Alpoge.AbcInequalityFields.statement and Alpoge.SharpMordellConjecture.statement as formalized axioms.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `Alpoge.AbcInequalityFields.statement`, `Alpoge.SharpMordellConjecture.statement`). |
| Static anti-cheating scan | PASS (`files=14 violations=2`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `3d4c5e9fd1b2e775…`, `Defs.lean` `c3a9dd87796582ef…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install sympy`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install sympy`.

```bash
git clone https://github.com/linh-math-proofs/faye-2612-07466-c4c6ed8d3
cd faye-2612-07466-c4c6ed8d3
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms Faye261207466.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install sympy
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`Alpoge/AbcInequalityFields.lean`](Alpoge/AbcInequalityFields.lean), [`Alpoge/SharpMordellConjecture.lean`](Alpoge/SharpMordellConjecture.lean), [`CubicAbc.lean`](CubicAbc.lean), [`CubicAlgebra.lean`](CubicAlgebra.lean), [`CubicCusp.lean`](CubicCusp.lean), [`CubicMain.lean`](CubicMain.lean), +5 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_faye_2612_07466_c4c6ed8d3,
  author       = {Linh V. H. Le},
  title        = {The 100% Conjecture for Thue Equations over Q and Imaginary Quadratic Fields},
  year         = {2026},
  doi          = {10.5281/zenodo.25033790},
  url          = {https://doi.org/10.5281/zenodo.25033790}
}
```
