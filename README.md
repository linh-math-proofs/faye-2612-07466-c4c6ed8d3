# Exact Asymptotics and the 100% Conjecture for Thue Equations over Q and Imaginary Quadratic Fields

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/faye-2612-07466-c4c6ed8d3/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/faye-2612-07466-c4c6ed8d3/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25033790](https://doi.org/10.5281/zenodo.25033790)  
**Source Problem:** [arXiv:2612.07466](https://arxiv.org/abs/2612.07466)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/faye-2612-07466-c4c6ed8d3/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/faye-2612-07466-c4c6ed8d3/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25033790)

Let K be Q or any imaginary quadratic field of arbitrary class number h_K >= 1, d = [K:Q] in {1, 2}, n >= 3, and h in O_K \ {0}. Conditionally on the pointed-line height hypothesis SharpMordellLineHeight (reproducing the LineHeightWith inequality formulated in Alpöge's 2026 statement archive, https://alpo.ge/statements_only.tar.gz — a substantive Diophantine hypothesis which in particular implies an effective abc-type inequality over Q), we prove the exact class-group asymptotic lim_{X -> infinity} X^{-dn} N_h(X) = e_n^{-1} sum_{d^n | h O_K} kappa_{n,K}([d]) > 0 for the number of degree-n binary forms over O_K of height at most X representing h. Conditionally on this height hypothesis, this resolves both Conjecture 1.1 (the fixed-h 100% conjecture for integral Hasse principle failures) and Conjecture 9.2 of Bernadette Faye (arXiv:2612.07466v1), as well as Marques's limiting-constant question (arXiv:2509.09934, Remark 3.1), without any class-number restriction. This single height hypothesis simultaneously yields a sharp pointed-line solution-height cap for all n >= 3 and a uniform cubic-Hessian cap |4 H_F(x_0, y_0)| << |disc(F)|^{2+epsilon} (with no separate abc hypothesis), combined in degree 3 with Cayley's covariants and an O_K adaptation of Chan and Koymans's Mordell-quartic cusp estimate (arXiv:2611.31390). The conditional fixed-h density-zero limit N_h(X)/#F_n(X) -> 0 is verified in Lean using only standard axioms (zero custom axioms), taking Faye261207466.SharpMordell.SharpMordellLineHeight (defined standalone in Challenge.lean and mirrored in Defs.lean) as an explicit theorem hypothesis; the conditional exact asymptotic, sharper tail exponents, and Faye's local-solubility equivalence are established in prose.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 11 Lean modules (15,634 lines total), including the 227-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (227 lines, SHA-256 `a0024d2d63b41f89…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `Faye261207466.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `Faye261207466.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `Faye261207466.IsQOrImaginaryQuadratic` | K is Q or an imaginary quadratic field (d = [K:Q] in {1, 2}, unique archimedean place) |
| `Faye261207466.formHeight` | H(F) = max_{0 <= i <= n} |a_i| |
| `Faye261207466.formsSet` | F_n(X), degree-n binary forms over O_K of height at most X |
| `Faye261207466.solubleCount` | N_h(X), number of forms in F_n(X) representing h over O_K^2 |
| `Faye261207466.ThueHundredPercentConjecture` | Corollary 2 limit N_h(X)/#F_n(X) -> 0 for all n >= 3 and nonzero h in O_K |
| `Faye261207466.SharpMordell.SharpMordellLineHeight` | Explicit theorem hypothesis of main_target, reproducing verbatim the LineHeightWith component of Alpoge.SharpMordellConjecture.statement in equation (2.3) |
| `Faye261207466.line_diffHeight_bound` | Pointed-line height inequality (2.3) deduced from the explicit hypothesis SharpMordell.SharpMordellLineHeight |
| `Faye261207466.landau_inequality` | Lemma 5 (Blaschke-Landau inequality) |
| `Faye261207466.high_degree_height_bound` | Effective height cap for n >= 4 (used to prove Corollary 2 for n >= 4) |
| `Faye261207466.cubic_hessian_cap` | Cubic-Hessian cap |4 H_F(x_0, y_0)| <= C_3 |disc(F)|^{12/5} from SharpMordell.SharpMordellLineHeight alone |
| `Faye261207466.prop_3_1_small` | Proposition 10(1), class-number-free small-solution bound for R_* <= |x|_infty <= R_0 |
| `Faye261207466.prop_3_1_medium` | Proposition 10(2), class-number-free medium-solution bound for R_0 < |x|_infty <= Y |
| `Faye261207466.cusp_dyadic_count` | Theorem 9, Chan-Koymans cusp bound over O_K for arbitrary class number h_K >= 1 |
| `Faye261207466.thue_conj_degree_ge_four` | Corollary 2 density-zero limit for n >= 4 |
| `Faye261207466.thue_conj_degree_three` | Corollary 2 density-zero limit for n = 3 |
| `Faye261207466.main_target` | Corollary 2 density-zero limit for all n >= 3 (conditional on SharpMordell.SharpMordellLineHeight), dispatching to n = 3 and n >= 4 |

**Scope:** Conditionally on the explicit theorem hypothesis Faye261207466.SharpMordell.SharpMordellLineHeight (defined standalone in Challenge.lean and mirrored in Defs.lean, reproducing verbatim the LineHeightWith component of Alpoge.SharpMordellConjecture.statement from https://alpo.ge/statements_only.tar.gz), for every number field K equal to Q or an imaginary quadratic field (degree 1, or degree 2 with no real places, arbitrary class number), every fixed embedding K -> C, every integer n >= 3, and every nonzero h in O_K, the ratio N_h(X)/#F_n(X) tends to 0 as real X tends to infinity.

**Mechanization boundary:** The conditional fixed-h density-zero limit N_h(X)/#F_n(X) -> 0 (Conjecture 1.1) and its complete n = 3 and n >= 4 proof branches—including the scheme-theoretic P^1_K bridge threading the explicit hypothesis Faye261207466.SharpMordell.SharpMordellLineHeight (defined standalone in Challenge.lean and mirrored in Defs.lean, reproducing the LineHeightWith component of Alpoge.SharpMordellConjecture.statement from https://alpo.ge/statements_only.tar.gz), the Blaschke-Landau inequality, the n >= 4 height cap, the cubic-Hessian cap (with no separate abc hypothesis), the class-number-free small/medium-solution bounds, Cayley's syzygy, local root bounds, and the O_K adaptation of Chan and Koymans's cusp count (arXiv:2611.31390)—are verified in Lean using only standard axioms (zero custom axioms). The conditional exact class-group asymptotic (Theorem 1), Conjecture 9.2 (Corollary 3), the sharper quantitative tail bounds of Theorem 4, and the equivalence with N_h(X)/L_h(X) -> 0 via Faye's Proposition 8.3 are proved in prose.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=11 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `a0024d2d63b41f89…`, `Defs.lean` `4c95b4cdc4210bda…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install sympy`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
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
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`CubicAlgebra.lean`](CubicAlgebra.lean), [`CubicCusp.lean`](CubicCusp.lean), [`CubicThue.lean`](CubicThue.lean), [`IdealCongruences.lean`](IdealCongruences.lean), [`ProjLineHeight.lean`](ProjLineHeight.lean), [`RingHelpers.lean`](RingHelpers.lean), +2 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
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
  title        = {Exact Asymptotics and the 100% Conjecture for Thue Equations over Q and Imaginary Quadratic Fields},
  year         = {2026},
  doi          = {10.5281/zenodo.25033790},
  url          = {https://doi.org/10.5281/zenodo.25033790}
}
```
