# Review guide: The 100% Conjecture for Thue Equations over Q and Imaginary Quadratic Fields

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25033790](https://doi.org/10.5281/zenodo.25033790)
- **Source problem:** [arXiv:2612.07466](https://arxiv.org/abs/2612.07466)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 109 | `3d4c5e9fd1b2e775ee0eb7213ac257f84274723bc1fcdeaeeeff4dedbbfd41d9` |
| [`Defs.lean`](Defs.lean) | 67 | `c3a9dd87796582efb89a02686774f816ae43ec75200b5b85c11cea6555ce3441` |
| [`comparator.json`](comparator.json) | 15 | `e1859f702d191d665d6a9920400aa050869a858e294e0cc99c52492a8c79c939` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Faye261207466.main_target`
- **Exported answer/definition(s):** `Faye261207466.answer`
- **Permitted axioms:** `Alpoge.AbcInequalityFields.statement, Alpoge.SharpMordellConjecture.statement`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace Faye261207466

/-- `K` is either `ℚ` (degree `1`) or an imaginary quadratic field (degree `2` with no real
places), matching the setting of Faye (`arXiv:2612.07466v1`, Section 1.2). -/
def IsQOrImaginaryQuadratic (K : Type) [instField : Field K] [instNF : NumberField K] : Prop :=
  Module.finrank ℚ K = 1 ∨
    (Module.finrank ℚ K = 2 ∧ NumberField.InfinitePlace.nrRealPlaces K = 0)

/-- Evaluation of the degree-`n` binary form `F(x, y) = ∑_{i=0}^n a_i x^{n-i} y^i` over a
commutative ring `R` (`arXiv:2612.07466v1`, Section 1.2). -/
def evalForm {R : Type*} [instCR : CommRing R] {n : ℕ} (a : Fin (n + 1) → R) (x y : R) : R :=
  ∑ i : Fin (n + 1), a i * x ^ (n - i.1) * y ^ i.1

/-- Height `H(F) = max_{0 ≤ i ≤ n} |a_i|` of a degree-`n` binary form over `𝓞 K` with respect to
a fixed complex embedding `ι : K →+* ℂ` (`arXiv:2612.07466v1`, Section 1.2). -/
noncomputable def formHeight {K : Type} [instField : Field K] [instNF : NumberField K]
    (ι : K →+* ℂ) {n : ℕ} (a : Fin (n + 1) → NumberField.RingOfIntegers K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => ‖ι (a i : K)‖)

/-- The set `ℱ_n(X)` of binary forms of degree `n` over `𝓞 K` of height at most `X`
(`arXiv:2612.07466v1`, Section 1.2). -/
def formsSet {K : Type} [instField : Field K] [instNF : NumberField K] (ι : K →+* ℂ) (n : ℕ)
    (X : ℝ) : Set (Fin (n + 1) → NumberField.RingOfIntegers K) :=
  {a | formHeight ι a ≤ X}

/-- The set of binary forms `F ∈ ℱ_n(X)` such that the Thue equation `F(x, y) = h` has a solution
`(x, y) ∈ (𝓞 K)^2` (`arXiv:2612.07466v1`, Section 1.2). -/
def solubleFormsSet {K : Type} [instField : Field K] [instNF : NumberField K] (ι : K →+* ℂ)
    (n : ℕ) (h : NumberField.RingOfIntegers K) (X : ℝ) :
    Set (Fin (n + 1) → NumberField.RingOfIntegers K) :=
  {a ∈ formsSet ι n X | ∃ x y : NumberField.RingOfIntegers K, evalForm a x y = h}

/-- Cardinality `#ℱ_n(X)` (`arXiv:2612.07466v1`, Section 1.2). -/
noncomputable def formsCount {K : Type} [instField : Field K] [instNF : NumberField K]
    (ι : K →+* ℂ) (n : ℕ) (X : ℝ) : ℕ :=
  (formsSet ι n X).ncard

/-- Cardinality `N_h(X)` of forms in `ℱ_n(X)` representing `h` over `(𝓞 K)^2`
(`arXiv:2612.07466v1`, Section 1.2). -/
noncomputable def solubleCount {K : Type} [instField : Field K] [instNF : NumberField K]
    (ι : K →+* ℂ) (n : ℕ) (h : NumberField.RingOfIntegers K) (X : ℝ) : ℕ :=
  (solubleFormsSet ι n h X).ncard

/-- Conjecture 1.1 (`conj:100`, the 100% conjecture over `K`) of B. Faye (`arXiv:2612.07466v1`,
Section 1.2): for every `K` equal to `ℚ` or an imaginary quadratic field (with fixed embedding
`ι : K →+* ℂ`), every degree `n ≥ 3`, and every nonzero `h ∈ 𝓞 K`,
`N_h(X) / #ℱ_n(X) → 0` as `X → ∞`. -/
def ThueHundredPercentConjecture : Prop :=
  ∀ (K : Type) [instField : Field K] [instNF : NumberField K] (ι : K →+* ℂ),
    IsQOrImaginaryQuadratic K →
    ∀ (n : ℕ), 3 ≤ n →
    ∀ (h : NumberField.RingOfIntegers K), h ≠ 0 →
      Filter.Tendsto
        (fun X : ℝ => (solubleCount ι n h X : ℝ) / (formsCount ι n X : ℝ))
        Filter.atTop (nhds 0)

/-- Anchor 1 (`arXiv:2612.07466v1`, Section 1.2): `ℚ` satisfies `IsQOrImaginaryQuadratic`, and a
number field `K` satisfies `IsQOrImaginaryQuadratic K` if and only if `K` has a unique archimedean
place (`Fintype.card (NumberField.InfinitePlace K) = 1`). -/
theorem sanity_rat_and_unique_place :
    IsQOrImaginaryQuadratic ℚ ∧
      ∀ (K : Type) [Field K] [NumberField K],
        IsQOrImaginaryQuadratic K ↔ Fintype.card (NumberField.InfinitePlace K) = 1 := by
  sorry

/-- Anchor 2 (`arXiv:2612.07466v1`, Section 1.2, `#ℱ_n(X) = N_K(X)^{n+1}`): over `K = ℚ` with
`ι = Rat.castHom ℂ`, for every degree `n` and integer bound `m : ℕ`, `ℱ_n(m)` is finite of exact
cardinality `(2 * m + 1) ^ (n + 1)`. -/
theorem sanity_formsCount_rat_eq (n m : ℕ) :
    (formsSet (Rat.castHom ℂ) n (m : ℝ)).Finite ∧
      formsCount (Rat.castHom ℂ) n (m : ℝ) = (2 * m + 1) ^ (n + 1) := by
  sorry

/-- Anchor 3 (`arXiv:2612.07466v1`, Section 1.3 after Theorem A): over `K = ℚ`, whenever
`‖(h : ℂ)‖ ≤ m`, the `(2m + 1)^n` forms with `a_0 = h` represent `h` at `(1, 0)`, yielding
`(2m + 1)^n ≤ N_h(m) ≤ (2m + 1)^(n + 1)`. -/
theorem sanity_soluble_rat_bounds (n m : ℕ) (h : NumberField.RingOfIntegers ℚ)
    (hh : ‖(Rat.castHom ℂ) (h : ℚ)‖ ≤ (m : ℝ)) :
    (2 * m + 1) ^ n ≤ solubleCount (Rat.castHom ℂ) n h (m : ℝ) ∧
      solubleCount (Rat.castHom ℂ) n h (m : ℝ) ≤ (2 * m + 1) ^ (n + 1) := by
  sorry

/-- Anchor 4 (`arXiv:2612.07466v1`, Section 1.2): for every `K` equal to `ℚ` or an imaginary
quadratic field, every embedding `ι : K →+* ℂ`, every `n : ℕ`, and every `X ≥ 0`, `ℱ_n(X)` is
finite and nonempty (`1 ≤ #ℱ_n(X)`), and every form with `a_0 = h` evaluates to `h` at `(1, 0)`. -/
theorem sanity_forms_finite_and_eval_one_zero
    (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ)
    (hK : IsQOrImaginaryQuadratic K) (n : ℕ) (X : ℝ) (hX : 0 ≤ X)
    (a : Fin (n + 1) → NumberField.RingOfIntegers K) :
    (formsSet ι n X).Finite ∧ 1 ≤ formsCount ι n X ∧ evalForm a 1 0 = a 0 := by
  sorry

def answer : Bool := sorry

theorem main_target :
    if answer then ThueHundredPercentConjecture else ¬ ThueHundredPercentConjecture := by
  sorry

end Faye261207466
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `Faye261207466.formHeight` | H(F) = max_i |a_i| |
| `Faye261207466.formsSet` | F_n(X), the degree-n binary forms over O_K with height at most X |
| `Faye261207466.solubleCount` | N_h(X), the number of forms in F_n(X) representing h over O_K^2 |
| `Faye261207466.ThueHundredPercentConjecture` | The limit N_h(X)/#F_n(X) -> 0 for every n >= 3 and h != 0 |
| `Faye261207466.thue_conj_degree_three` | Theorem 1 for n = 3 |
| `Faye261207466.thue_conj_degree_ge_four` | Theorem 1 for n >= 4 |
| `Faye261207466.main_target` | Theorem 1, splitting into n = 3 and n >= 4 |

- **Formalized scope:** For every number field K that is Q or imaginary quadratic (degree 1 or 2 and no real places), every fixed embedding K -> C, every integer n >= 3, and every nonzero h in O_K, the ratio N_h(X)/#F_n(X) tends to zero as real X tends to infinity. The proof has no class-number restriction.
- **Mechanization boundary:** The main limit N_h(X)/#F_n(X) -> 0 and its degree-three and degree-at-least-four proof branches are formalized, including the auxiliary height, small-solution, covariant, abc, and cusp-counting estimates. The equivalence to the locally soluble denominator uses Faye's cited density theorem and is not part of the Lean target. The Lean check assumes Alpoge.AbcInequalityFields.statement and Alpoge.SharpMordellConjecture.statement as formalized axioms.
- **Statement divergences from source paper:** The Lean target formalizes only the limit N_h(X)/#F_n(X) -> 0. It does not formalize the equivalence with N_h(X)/L_h(X) -> 0 or Faye's positive local-solubility density; those are cited from Proposition 8.3 and Lemma 9.1. The limit itself is conditional on the two Alpöge statements named in the verification note.

## 3. Proof architecture and module map

Solution.lean reduces the main statement to the cubic theorem or the n >= 4 theorem. CubicMain formalizes the small-discriminant removal, Cayley covariants, conditional effective Hall bound, and the shifted-quartic cusp count over O_K with ideal-class bookkeeping. HighDegreeHeight formalizes the pointed-line height bound and combines it with the small-solution count; both branches use the common definitions in Defs.lean.

Total Lean source: **14 modules** (**16,973 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Alpoge/AbcInequalityFields.lean`](Alpoge/AbcInequalityFields.lean) | 97 | `absoluteLogHeight` (L23), `logarithmicRadical` (L25), `tower` (L37), `SharpInequalityAt` (L51), `SharpInequalityAllDegrees` (L63), `SharpInequalityFixedDegree` (L74), +2 more |
| [`Alpoge/SharpMordellConjecture.lean`](Alpoge/SharpMordellConjecture.lean) | 795 | `jump` (L18), `primeSum` (L31), `diffHeight` (L33), `IsPointedCurve` (L50), `IsDisc` (L53), `GoodReduction` (L58), +122 more |
| [`Challenge.lean`](Challenge.lean) | 109 | `IsQOrImaginaryQuadratic` (L15), `evalForm` (L21), `formHeight` (L26), `formsSet` (L32), `solubleFormsSet` (L38), `formsCount` (L44), +8 more |
| [`CubicAbc.lean`](CubicAbc.lean) | 556 | Prime-by-prime valuation bridge and Effective Hall Bound (Lemma 2.3) — `pVal` (L15), `one_lt_absNorm_prime` (L19), `log_absNorm_prime_pos` (L28), `finitePlace_mk_coe_int` (L34), `pVal_mul` (L47), `pVal_pow` (L59), +4 more |
| [`CubicAlgebra.lean`](CubicAlgebra.lean) | 1556 | Binary cubic invariants: Discriminant, Hessian, Jacobian, and Cayley's Syzygy — `cubicDisc` (L15), `cubicHess` (L19), `cubicJac` (L23), `mkFin4` (L29), `mkFin3` (L40), `cubicAction` (L49), +17 more |
| [`CubicCusp.lean`](CubicCusp.lean) | 2015 | Section 1: Lemma 2.4 (Bulk Count `\|c₄\| ≤ C₀ B^(2/3)`) — `bulk_cusp_count` (L18), `vP` (L430), `normalizedFactors_prime_pow` (L434), `le_pow_iff_le_vP` (L442), `mem_pow_iff_le_vP_span` (L459), `vP_mul` (L467), +18 more |
| [`CubicMain.lean`](CubicMain.lean) | 2993 | Section 1: Helpers for Elementary Counting over `𝓞 K` — `cusp_dyadic_count` (L2464), `thue_conj_degree_three` (L2599) |
| [`Defs.lean`](Defs.lean) | 67 | `IsQOrImaginaryQuadratic` (L15), `evalForm` (L21), `formHeight` (L26), `formsSet` (L32), `solubleFormsSet` (L38), `formsCount` (L44), +2 more |
| [`HighDegreeHeight.lean`](HighDegreeHeight.lean) | 1850 | Section 1: Landau's Inequality (`\|a\| ∏ max 1 \|α_i\| ≤ ‖P‖₂`) — `landau_inequality` (L76), `cramer_mahler_lower_bound` (L205), `formToPolyO` (L415), `formDisc` (L420), `formToPolyO_coeff` (L424), `formToPolyO_natDegree` (L442), +20 more |
| [`IdealCongruences.lean`](IdealCongruences.lean) | 1682 | Section 1: Ideal Packing and Class-Group Representatives — `packing_ideal_coset` (L18), `exists_class_reps` (L66), `scale_pair_to_class_rep` (L111), `minkowski_approx_OK` (L315), `ideals_norm_le_finite_and_count` (L524), `omegaIdeal` (L608), +5 more |
| [`ProjLineHeight.lean`](ProjLineHeight.lean) | 2469 | Section 1: Projective Line `ℙ¹_R` and Standard Affine Charts — `P1Graded` (L17), `projLine` (L26), `degZeroEquiv` (L30), `degZeroEquiv_apply_val` (L55), `projLineToSpec` (L59), `X0_mem_deg1` (L62), +83 more |
| [`RingHelpers.lean`](RingHelpers.lean) | 458 | Basic properties of `ℚ` and imaginary quadratic fields — `finrank_eq_one_or_two` (L20), `finrank_pos_of_isQOrIQ` (L27), `card_infinitePlace_eq_one` (L31), `subsingleton_infinitePlace` (L38), `norm_embedding_eq` (L43), `im_eq_zero_of_finrank_one` (L51), +16 more |
| [`SmallSolutions.lean`](SmallSolutions.lean) | 2303 | Section 1: Lemma 1.1 (Ideal-Content Factorization) — `ideal_content_factorization` (L71), `lattice_bound_content_ideal` (L419), `formToPoly` (L801), `nonsep_forms_count` (L805), `congruence_lemma_content_ideal` (L1158), `small_solutions_bound` (L1659) |
| [`Solution.lean`](Solution.lean) | 23 | `answer` (L11), `main_target` (L13) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=14 violations=2` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install sympy`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

This formalization uses Lean's standard axioms plus the following explicitly declared external axioms: `Alpoge.AbcInequalityFields.statement`, `Alpoge.SharpMordellConjecture.statement`. There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms Faye261207466.main_target'
```
