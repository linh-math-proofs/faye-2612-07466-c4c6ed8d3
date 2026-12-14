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
