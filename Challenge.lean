module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Definitions and target statement for Faye's 100% conjecture (`arXiv:2612.07466v1`, Conjecture 1.1)

Source: B. Faye, *Thue equations over `ℚ` and imaginary quadratic fields: small solutions,
failures of the integral Hasse principle and the `100%` conjecture on average*,
`arXiv:2612.07466v1`, Section 1.2, Conjecture 1.1 (`conj:100`).

Notation dictionary (paper ↦ Lean):
* `K` (`ℚ` or imaginary quadratic) ↦ `K` with `IsQOrImaginaryQuadratic K`, embedding `ι : K →+* ℂ`;
* `F = ∑ a_i x^{n-i} y^i` ↦ coefficient vector `a : Fin (n + 1) → 𝓞 K`, `evalForm a x y`;
* `H(F) = max |a_i|` ↦ `formHeight ι a`; `ℱ_n(X)` ↦ `formsSet ι n X`, `#ℱ_n(X)` ↦ `formsCount`;
* `N_h(X)` ↦ `solubleCount ι n h X`.

This Challenge file is completely standalone (Mathlib-only imports, zero external hypotheses):
`main_target` states Faye's Conjecture 1.1 unconditionally over `ℚ` and every imaginary quadratic
field of arbitrary class number.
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

/-- Truth value of Conjecture 1.1. -/
def answer : Bool := sorry

/-- Main target: Faye's Conjecture 1.1 (`arXiv:2612.07466v1`) holds unconditionally if
`answer = true` and fails otherwise. -/
theorem main_target :
    if answer then ThueHundredPercentConjecture else ¬ ThueHundredPercentConjecture := by
  sorry

end Faye261207466
