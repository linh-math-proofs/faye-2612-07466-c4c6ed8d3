# Review guide: Exact Asymptotics and the 100% Conjecture for Thue Equations over Q and Imaginary Quadratic Fields

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25033790](https://doi.org/10.5281/zenodo.25033790)
- **Source problem:** [arXiv:2612.07466](https://arxiv.org/abs/2612.07466)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 227 | `a0024d2d63b41f89f32e99b0cbfa711cc76ffd8e3bf3d348a4a2bb779f9b7aea` |
| [`Defs.lean`](Defs.lean) | 218 | `4c95b4cdc4210bda3b51bd8327c71f79b3b3f28c89e280322d2e4243251841a1` |
| [`comparator.json`](comparator.json) | 15 | `e1859f702d191d665d6a9920400aa050869a858e294e0cc99c52492a8c79c939` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Faye261207466.main_target`
- **Exported answer/definition(s):** `Faye261207466.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Computability.Ackermann
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-!
# Definitions for Faye's 100% conjecture (`arXiv:2612.07466v1`, Conjecture 1.1) and the
`LineHeightWith` component of Alpöge's sharp Mordell theorem

Source: B. Faye, *Thue equations over `ℚ` and imaginary quadratic fields: small solutions,
failures of the integral Hasse principle and the `100%` conjecture on average*,
`arXiv:2612.07466v1`, Section 1.2, Conjecture 1.1 (`conj:100`).

Notation dictionary (paper ↦ Lean):
* `K` (`ℚ` or imaginary quadratic) ↦ `K` with `IsQOrImaginaryQuadratic K`, embedding `ι : K →+* ℂ`;
* `F = ∑ a_i x^{n-i} y^i` ↦ coefficient vector `a : Fin (n + 1) → 𝓞 K`, `evalForm a x y`;
* `H(F) = max |a_i|` ↦ `formHeight ι a`; `ℱ_n(X)` ↦ `formsSet ι n X`, `#ℱ_n(X)` ↦ `formsCount`;
* `N_h(X)` ↦ `solubleCount ι n h X`.

The namespace `Faye261207466.SharpMordell` reproduces verbatim (same definitional content, with
instances supplied by `haveI`/`letI` instead of global instances) the definitions behind
`Alpoge.SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith` from Alpöge's statement file
(`https://alpo.ge/statements_only.tar.gz`, `SharpMordellConjecture.lean`), used only to state the
explicit hypothesis of `main_target`.
-/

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

namespace SharpMordell

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain Polynomial
  IntermediateField

/-- Alpöge's `MilnorWood.diffHeight`: the logarithmic height of the vector of all pairwise
differences `y_i - y_j`. -/
noncomputable def diffHeight {F : Type} [instF : Field F] [instNF : NumberField F] {d : ℕ}
    (y : Fin d → F) : ℝ :=
  Height.logHeight fun p : Fin d × Fin d => y p.1 - y p.2

/-- Alpöge's `SmoothCurve.constants`: the structure map `R → K(X)` into the function field. -/
noncomputable def constants {R : Type} [instR : CommRing R] {X : Scheme.{0}} [instX : IsIntegral X]
    (t : X ⟶ Spec (.of R)) : R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

/-- Alpöge's `SmoothCurve.localRing`: the image of the stalk at `x` in the function field. -/
noncomputable def localRing {X : Scheme.{0}} [instX : IsIntegral X] (x : X) :
    Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- Alpöge's `SmoothCurve F`: a smooth proper geometrically integral curve over `F`. -/
structure SmoothCurve (F : Type) [instF : Field F] : Type 1 where
  /-- The underlying scheme. -/
  X : Scheme.{0}
  /-- The structure morphism. -/
  hom : X ⟶ Spec (.of F)
  /-- Smooth of relative dimension `1`. -/
  [smooth : SmoothOfRelativeDimension 1 hom]
  /-- Proper. -/
  [proper : IsProper hom]
  /-- Geometrically integral. -/
  [integral : GeometricallyIntegral hom]

/-- A smooth curve over a field is an integral scheme (Alpöge's `IsIntegral C.X` instance). -/
theorem SmoothCurve.isIntegral {F : Type} [instF : Field F] (C : SmoothCurve F) :
    IsIntegral C.X :=
  haveI := C.integral
  GeometricallyIntegral.isIntegral_of_subsingleton C.hom

/-- Alpöge's `SmoothCurve.field`: the function field of the curve. -/
abbrev SmoothCurve.field {F : Type} [instF : Field F] (C : SmoothCurve F) : Type :=
  haveI := C.isIntegral
  C.X.functionField

/-- Alpöge's `SmoothCurve.Point`: an `F`-rational point (section of the structure map). -/
def SmoothCurve.Point {F : Type} [instF : Field F] (C : SmoothCurve F) : Type :=
  {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

/-- Alpöge's `Point.centre`: the scheme point underlying a rational point. -/
noncomputable def SmoothCurve.Point.centre {F : Type} [instF : Field F] {C : SmoothCurve F}
    (x : C.Point) : C.X :=
  x.1 (IsLocalRing.closedPoint F)

/-- Alpöge's `VanishesAt x f`: the rational function `f` vanishes at `x`. -/
def VanishesAt {X : Scheme.{0}} [instX : IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

/-- Alpöge's `HasEtaleReduction C T O`: `C` has a smooth proper model over `O` in which the
closure of `T` is étale over `O`. -/
def HasEtaleReduction {F : Type} [instF : Field F] (C : SmoothCurve F) (T : Set C.X)
    (O : ValuationSubring F) : Prop :=
  ∃ (𝒳 Z : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧
      Etale (z ≫ t) ∧ i ⁻¹' Set.range z = T

/-- Alpöge's `Pair F`: a curve with a rational point `x` and a finite set `Δ` of closed points
not containing `x`. -/
structure Pair (F : Type) [instF : Field F] : Type 1 where
  /-- The curve. -/
  C : SmoothCurve F
  /-- The marked rational point. -/
  x : C.Point
  /-- The finite set of closed points. -/
  Δ : Finset C.X
  /-- Points of `Δ` are closed. -/
  closed : ∀ y ∈ Δ, IsClosed {y}
  /-- `x` is not in `Δ`. -/
  off : x.centre ∉ Δ

/-- Alpöge's `Pair.IsGoodAt O`: étale reduction of `{x} ∪ Δ` at `O`. -/
def Pair.IsGoodAt {F : Type} [instF : Field F] (P : Pair F) (O : ValuationSubring F) : Prop :=
  HasEtaleReduction P.C (insert P.x.centre P.Δ) O

/-- Alpöge's `Pair.IsPolynomial u f`: `u` is a coordinate with pole at `x` and `Δ` is cut out
by the monic polynomial `f` in `u`. -/
def Pair.IsPolynomial {F : Type} [instF : Field F] (P : Pair F) (u : P.C.field) (f : F[X]) :
    Prop :=
  haveI := P.C.isIntegral
  letI : Algebra F P.C.field := (constants P.C.hom).toAlgebra
  F⟮u⟯ = ⊤ ∧ u ∉ localRing P.x.centre ∧ f.Monic ∧
    ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)

/-- Alpöge's `Pair.IsGoodOutside S`: good étale reduction at every prime outside `S`. -/
def Pair.IsGoodOutside {F : Type} [instF : Field F] [instNF : NumberField F] (P : Pair F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.IsGoodAt (l.valuation F).valuationSubring

/-- Alpöge's `bound S a b B = a ∑_{l ∈ S} log N(l) + b log |disc F| + B`. -/
noncomputable def bound {F : Type} [instF : Field F] [instNF : NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

/-- Alpöge's `LineHeightWith n r a b B` (verbatim). -/
def LineHeightWith (n r : ℕ) (a b B : ℝ) : Prop :=
  ∀ (F E : Type) [instF : Field F] [instNF : NumberField F] [instE : Field E]
    [instNE : NumberField E] [instA : Algebra F E] (P : Pair F) u f (α : Fin n → E) S,
    finrank ℚ F ≤ r → P.IsPolynomial u f →
      f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.IsGoodOutside S →
        diffHeight α / finrank F E ≤ bound S a b B

/-- The `LineHeightWith` component of `Alpoge.SharpMordellConjecture.statement` (first conjunct
of `HeightAckermannBounds`, with constants `1 + 1/(s+1)` and `ack 16 (s + 5)`). -/
def SharpMordellLineHeight : Prop :=
  ∀ s : ℕ, ∀ n ≤ s,
    LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))

end SharpMordell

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

- **Formalized scope:** Conditionally on the explicit theorem hypothesis Faye261207466.SharpMordell.SharpMordellLineHeight (defined standalone in Challenge.lean and mirrored in Defs.lean, reproducing verbatim the LineHeightWith component of Alpoge.SharpMordellConjecture.statement from https://alpo.ge/statements_only.tar.gz), for every number field K equal to Q or an imaginary quadratic field (degree 1, or degree 2 with no real places, arbitrary class number), every fixed embedding K -> C, every integer n >= 3, and every nonzero h in O_K, the ratio N_h(X)/#F_n(X) tends to 0 as real X tends to infinity.
- **Mechanization boundary:** The conditional fixed-h density-zero limit N_h(X)/#F_n(X) -> 0 (Conjecture 1.1) and its complete n = 3 and n >= 4 proof branches—including the scheme-theoretic P^1_K bridge threading the explicit hypothesis Faye261207466.SharpMordell.SharpMordellLineHeight (defined standalone in Challenge.lean and mirrored in Defs.lean, reproducing the LineHeightWith component of Alpoge.SharpMordellConjecture.statement from https://alpo.ge/statements_only.tar.gz), the Blaschke-Landau inequality, the n >= 4 height cap, the cubic-Hessian cap (with no separate abc hypothesis), the class-number-free small/medium-solution bounds, Cayley's syzygy, local root bounds, and the O_K adaptation of Chan and Koymans's cusp count (arXiv:2611.31390)—are verified in Lean using only standard axioms (zero custom axioms). The conditional exact class-group asymptotic (Theorem 1), Conjecture 9.2 (Corollary 3), the sharper quantitative tail bounds of Theorem 4, and the equivalence with N_h(X)/L_h(X) -> 0 via Faye's Proposition 8.3 are proved in prose.
- **Statement divergences from source paper:** The Lean formalization verifies Corollary 2's conditional fixed-h density-zero limit N_h(X)/#F_n(X) -> 0 using only standard Lean axioms (zero custom axioms), taking the explicit hypothesis Faye261207466.SharpMordell.SharpMordellLineHeight (defined standalone in Challenge.lean and mirrored in Defs.lean, reproducing the LineHeightWith component of Alpoge.SharpMordellConjecture.statement) as an explicit premise of main_target. In degree n >= 4, Lean uses an effective X^3 height cap and an O(X^{dn}) non-separable bound; in degree n = 3, Lean uses a |disc(F)|^{12/5} cubic-Hessian cap together with a fixed-delta O_{K,h,delta}(1) fiber bound (cubic_fiber_bound) and bulk cusp count (bulk_cusp_count) rather than prose Lemma 6 (exact Hessian lower bound) and uniform Proposition 7 (orbit fiber bound). The prose note additionally proves, conditionally on equation (2.3), Theorem 1 (exact class-group asymptotic), Corollary 3 (Faye's Conjecture 9.2 and Marques's constant), and the sharper quantitative bounds in Theorem 4(2)-(4) (sharp pointed-line height cap X^{(2n-3)/(n-2)+epsilon}, Hessian cap |disc(F)|^{2+epsilon}, and uniform O(X^{(n-1/4)d}) tail), plus unconditionally Theorem 4(1) (zero-discriminant O(X^{(n-1)d})), and cites Faye's Proposition 8.3 externally for the equivalence with N_h(X)/L_h(X) -> 0.

## 3. Proof architecture and module map

Solution.lean dispatches Faye261207466.main_target by degree to Faye261207466.thue_conj_degree_ge_four (in UniversalHeight.lean, for n >= 4) and Faye261207466.thue_conj_degree_three (in CubicThue.lean, for n = 3) over the shared definitions in Defs.lean (matching the standalone specification in Challenge.lean). RingHelpers.lean and IdealCongruences.lean provide lattice packing, class-group representatives, Minkowski approximation, and ideal-divisor sums; ProjLineHeight.lean constructs the scheme-theoretic P^1_K pointed-pair bridge threading the explicit hypothesis Faye261207466.SharpMordell.SharpMordellLineHeight (defined standalone in Challenge.lean and mirrored in Defs.lean) to line_diffHeight_bound. UniversalHeight.lean combines this bridge with Landau's inequality and SmallSolutions.lean (class-number-free small/medium counts and non-separable forms) to prove both the n >= 4 limit and the cubic-Hessian cap cubic_hessian_cap. CubicAlgebra.lean, CubicCusp.lean, and CubicThue.lean formalize Cayley's syzygy, fixed-delta fiber bounds (cubic_fiber_bound), unified local root bounds, and the O_K adaptation of Chan and Koymans's cusp count (cusp_dyadic_count and bulk_cusp_count) to close n = 3.

Total Lean source: **11 modules** (**15,634 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 227 | Definitions for Faye's 100% conjecture (`arXiv:2612.07466v1`, Conjecture 1.1) and the — `IsQOrImaginaryQuadratic` (L47), `evalForm` (L53), `formHeight` (L58), `formsSet` (L64), `solubleFormsSet` (L70), `formsCount` (L76), +21 more |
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
