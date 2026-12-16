# Review guide: Exact Asymptotics and the 100% Conjecture for Thue Equations over Q and Imaginary Quadratic Fields

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25033790](https://doi.org/10.5281/zenodo.25033790)
- **Source problem:** [arXiv:2612.07466](https://arxiv.org/abs/2612.07466)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 31 | `4e65590251b5f58c70ca4ba5fa9323bc795d34640cb3bc28ca48794c77d9e155` |
| [`Defs.lean`](Defs.lean) | 218 | `4c95b4cdc4210bda3b51bd8327c71f79b3b3f28c89e280322d2e4243251841a1` |
| [`comparator.json`](comparator.json) | 15 | `e1859f702d191d665d6a9920400aa050869a858e294e0cc99c52492a8c79c939` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Faye261207466.main_target`
- **Exported answer/definition(s):** `Faye261207466.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Defs

/-!
# Faye's 100% conjecture, conditional on the `LineHeightWith` part of Alpöge's sharp Mordell theorem

Source: B. Faye, `arXiv:2612.07466v1`, Section 1.2, Conjecture 1.1 (`conj:100`): for `n ≥ 3` and
`h ∈ 𝓞_K ∖ {0}` (with `K = ℚ` or imaginary quadratic), `N_h(X) / #ℱ_n(X) → 0` as `X → ∞`.

Explicit hypothesis (no custom axioms): `SharpMordell.SharpMordellLineHeight`, the
`LineHeightWith` component of `Alpoge.SharpMordellConjecture.statement`
(`HeightAckermannBounds`, first conjunct), reproduced verbatim in `Defs.lean`.

Notation dictionary: see `Defs.lean` (`formsCount` = `#ℱ_n(X)`, `solubleCount` = `N_h(X)`).
-/

@[expose] public section

namespace Faye261207466

/-- Truth value of Conjecture 1.1 under the explicit `LineHeightWith` hypothesis. -/
def answer : Bool := sorry

/-- Main target: assuming the `LineHeightWith` component of Alpöge's sharp Mordell theorem,
Faye's Conjecture 1.1 (`arXiv:2612.07466v1`) holds if `answer = true` and fails otherwise. -/
theorem main_target (hAlpoge : SharpMordell.SharpMordellLineHeight) :
    if answer then ThueHundredPercentConjecture else ¬ ThueHundredPercentConjecture := by
  sorry

end Faye261207466
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `Faye261207466.IsQOrImaginaryQuadratic` | K is Q or an imaginary quadratic field (d = [K:Q] in {1, 2}, unique archimedean place) |
| `Faye261207466.formHeight` | H(F) = max_{0 <= i <= n} |a_i| |
| `Faye261207466.formsSet` | F_n(X), degree-n binary forms over O_K of height at most X |
| `Faye261207466.solubleCount` | N_h(X), number of forms in F_n(X) representing h over O_K^2 |
| `Faye261207466.ThueHundredPercentConjecture` | Corollary 2 limit N_h(X)/#F_n(X) -> 0 for all n >= 3 and nonzero h in O_K |
| `Faye261207466.line_diffHeight_bound` | Pointed-line height inequality (2.3) deduced from Alpoge.SharpMordellConjecture.statement |
| `Faye261207466.landau_inequality` | Lemma 5 (Blaschke-Landau height inequality) |
| `Faye261207466.high_degree_height_bound` | Effective height cap for n >= 4 (used to prove Corollary 2 for n >= 4) |
| `Faye261207466.cubic_hessian_cap` | Cubic-Hessian cap |4 H_F(x_0, y_0)| <= C_3 |disc(F)|^{12/5} from LineHeightWith alone |
| `Faye261207466.prop_3_1_small` | Proposition 12(1), zero-ideal small-solution bound for R_* <= |x|_infty <= R_0 |
| `Faye261207466.prop_3_1_medium` | Proposition 12(2), zero-ideal medium-solution bound for R_0 < |x|_infty <= Y |
| `Faye261207466.cusp_dyadic_count` | Theorem 11, O_K Chan-Koymans cusp bound for arbitrary class number h_K >= 1 |
| `Faye261207466.thue_conj_degree_ge_four` | Corollary 2 density-zero limit for n >= 4 |
| `Faye261207466.thue_conj_degree_three` | Corollary 2 density-zero limit for n = 3 |
| `Faye261207466.main_target` | Corollary 2 density-zero limit for all n >= 3, dispatching to n = 3 and n >= 4 |

- **Formalized scope:** For every number field K equal to Q or an imaginary quadratic field (degree 1, or degree 2 with no real places, arbitrary class number), every fixed embedding K -> C, every integer n >= 3, and every nonzero h in O_K, the ratio N_h(X)/#F_n(X) tends to 0 as real X tends to infinity.
- **Mechanization boundary:** The fixed-h density-zero limit N_h(X)/#F_n(X) -> 0 (Conjecture 1.1) and its complete n = 3 and n >= 4 proof branches—including the scheme-theoretic P^1_K bridge from Alpoge.SharpMordellConjecture.statement, the Blaschke-Landau inequality, the n >= 4 height cap, the cubic-Hessian cap (with no separate abc axiom), the zero-ideal small/medium-solution bounds, Cayley's syzygy, local root bounds, and the O_K Chan-Koymans cusp count—are verified in Lean relative to standard axioms plus Alpoge.SharpMordellConjecture.statement. The exact class-group asymptotic (Theorem 1), Conjecture 9.2 (Corollary 3), the sharper quantitative tail bounds of Theorem 4, and the equivalence with N_h(X)/L_h(X) -> 0 via Faye's Proposition 8.3 are proved in prose.
- **Statement divergences from source paper:** The Lean formalization verifies Corollary 2's fixed-h density-zero limit N_h(X)/#F_n(X) -> 0 relative to standard axioms plus Alpoge.SharpMordellConjecture.statement, using an effective X^3 height cap and O(X^{dn}) non-separable bound for n >= 4 and a |disc(F)|^{12/5} cubic-Hessian cap with a fixed-delta small-discriminant cutoff for n = 3. The prose note additionally proves Theorem 1 (exact class-group asymptotic), Corollary 3 (Faye's Conjecture 9.2 and Marques's constant), the sharper exponents in Theorem 4 (zero-discriminant O(X^{(n-1)d}), optimal pointwise height cap X^{(2n-3)/(n-2)+epsilon}, Hessian cap |disc(F)|^{2+epsilon}, and uniform O(X^{(n-1/4)d}) tail), and cites Faye's Proposition 8.3 externally for the equivalence with N_h(X)/L_h(X) -> 0.

## 3. Proof architecture and module map

Solution.lean dispatches main_target by degree to UniversalHeight.thue_conj_degree_ge_four (n >= 4) and CubicThue.thue_conj_degree_three (n = 3) over the shared specification in Defs.lean. RingHelpers.lean and IdealCongruences.lean provide lattice packing, class-group representatives, Minkowski approximation, and ideal-divisor sums; ProjLineHeight.lean constructs the scheme-theoretic P^1_K pointed-pair bridge from Alpoge.SharpMordellConjecture.statement (LineHeightWith) to line_diffHeight_bound. UniversalHeight.lean combines this bridge with Landau's inequality and SmallSolutions.lean (zero-ideal small/medium counts and non-separable forms) to prove both the n >= 4 limit and the cubic-Hessian cap cubic_hessian_cap. CubicAlgebra.lean, CubicCusp.lean, and CubicThue.lean formalize Cayley's syzygy, fiber bounds, unified local root bounds, and the O_K Chan-Koymans cusp bound to close n = 3.

Total Lean source: **11 modules** (**15,438 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 31 | Faye's 100% conjecture, conditional on the `LineHeightWith` part of Alpöge's sharp Mordell theorem — `answer` (L23), `main_target` (L27) |
| [`CubicAlgebra.lean`](CubicAlgebra.lean) | 1556 | Binary cubic invariants: Discriminant, Hessian, Jacobian, and Cayley's Syzygy — `cubicDisc` (L15), `cubicHess` (L19), `cubicJac` (L23), `mkFin4` (L29), `mkFin3` (L40), `cubicAction` (L49), +17 more |
| [`CubicCusp.lean`](CubicCusp.lean) | 2020 | CubicCusp: Local Root Bounds (Lemma 2.3) and Mordell Quartic Invariants — `bulk_cusp_count` (L23), `vP` (L435), `normalizedFactors_prime_pow` (L439), `le_pow_iff_le_vP` (L447), `mem_pow_iff_le_vP_span` (L464), `vP_mul` (L472), +18 more |
| [`CubicThue.lean`](CubicThue.lean) | 3016 | CubicThue: `𝓞 K` Chan–Koymans Cusp Bound (Theorem 2.4) and Cubic 100% Conjecture — `cusp_dyadic_count` (L2473), `thue_conj_degree_three` (L2608) |
| [`Defs.lean`](Defs.lean) | 218 | Definitions for Faye's 100% conjecture (`arXiv:2612.07466v1`, Conjecture 1.1) and the — `IsQOrImaginaryQuadratic` (L47), `evalForm` (L53), `formHeight` (L58), `formsSet` (L64), `solubleFormsSet` (L70), `formsCount` (L76), +19 more |
| [`IdealCongruences.lean`](IdealCongruences.lean) | 1682 | Section 1: Ideal Packing and Class-Group Representatives — `packing_ideal_coset` (L18), `exists_class_reps` (L66), `scale_pair_to_class_rep` (L111), `minkowski_approx_OK` (L315), `ideals_norm_le_finite_and_count` (L524), `omegaIdeal` (L608), +5 more |
| [`ProjLineHeight.lean`](ProjLineHeight.lean) | 2483 | Section 1: Projective Line `ℙ¹_R` and Standard Affine Charts — `P1Graded` (L17), `projLine` (L26), `degZeroEquiv` (L30), `degZeroEquiv_apply_val` (L55), `projLineToSpec` (L59), `X0_mem_deg1` (L62), +83 more |
| [`RingHelpers.lean`](RingHelpers.lean) | 458 | Basic properties of `ℚ` and imaginary quadratic fields — `finrank_eq_one_or_two` (L20), `finrank_pos_of_isQOrIQ` (L27), `card_infinitePlace_eq_one` (L31), `subsingleton_infinitePlace` (L38), `norm_embedding_eq` (L43), `im_eq_zero_of_finrank_one` (L51), +16 more |
| [`SmallSolutions.lean`](SmallSolutions.lean) | 1487 | SmallSolutions: Zero-Ideal Small/Medium Solution Bounds (Proposition 3.1) and Non-Separable Forms — `zero_ideal_diff_factorization` (L133), `prop_3_1_small` (L470), `prop_3_1_medium` (L821), `small_solutions_bound` (L1178), `formToPoly` (L1250), `nonsep_forms_count` (L1255) |
| [`Solution.lean`](Solution.lean) | 51 | Solution: The 100% Conjecture for Thue Equations over `ℚ` and Imaginary Quadratic Fields — `answer` (L35), `main_target` (L41) |
| [`UniversalHeight.lean`](UniversalHeight.lean) | 2436 | UniversalHeight: Blaschke–Landau Inequality (Lemma 1.1) and Universal Height / Cubic-Hessian Caps (Theorem 1.3) — `landau_inequality` (L90), `cramer_mahler_lower_bound` (L219), `formToPolyO` (L429), `formDisc` (L434), `formToPolyO_coeff` (L438), `formToPolyO_natDegree` (L462), +21 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=11 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install sympy`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms Faye261207466.main_target'
```
