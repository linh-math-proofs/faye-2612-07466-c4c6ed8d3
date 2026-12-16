module

public import Defs
public import CubicThue
public import UniversalHeight

/-! # Solution: The 100% Conjecture for Thue Equations over `ℚ` and Imaginary Quadratic Fields

Formalizes Corollary 1.1 (Conjecture 1.1 of B. Faye, `arXiv:2612.07466v1`) using a **single**
external theorem: `Alpoge.SharpMordellConjecture.statement` (`LineHeightWith`).

## Module Architecture
- `RingHelpers`: Unique archimedean place, lattice packing, and box asymptotics for `ℱ_n(X)`.
- `IdealCongruences`: Class-group representatives, Dirichlet–Minkowski approximation over `𝓞 K`,
  ideal counting, `ω(I)` / `τ_K(I)` bounds, and dyadic ideal sums.
- `ProjLineHeight`: Scheme-theoretic `ℙ¹_K` bridge from `Alpoge.SharpMordellConjecture.statement`
  (`LineHeightWith`) to `line_diffHeight_bound`.
- `SmallSolutions`: Zero-ideal small- and medium-solution bounds (Proposition 3.1) and
  `nonsep_forms_count`.
- `CubicAlgebra`, `CubicCusp`: Binary cubic invariants, Cayley's syzygy, uniform fiber bound,
  unified local root bounds (Lemma 2.3), and Mordell quartic identities.
- `UniversalHeight`: Blaschke–Landau height inequality (Lemma 1.1), universal height cap for
  `n ≥ 4` (Theorem 1.3(1)), cubic-Hessian cap (Theorem 1.3(2)), and `thue_conj_degree_ge_four`.
- `CubicThue`: `𝓞 K` Chan–Koymans cusp bound (Theorem 2.4) and `thue_conj_degree_three`. -/

@[expose] public section

namespace Faye261207466

/-- Conjecture 1.1 (`conj:100`) is true for all degrees `n ≥ 3` over `ℚ` and every imaginary
quadratic field (of arbitrary class number `h_K ≥ 1`). -/
def answer : Bool := true

/-- Proof of Conjecture 1.1 (`ThueHundredPercentConjecture`) of B. Faye (`arXiv:2612.07466v1`),
assembling the degree `n = 3` case (`CubicThue.thue_conj_degree_three`) and the degree `n ≥ 4`
case (`UniversalHeight.thue_conj_degree_ge_four`). -/
theorem main_target :
    if answer then ThueHundredPercentConjecture else ¬ ThueHundredPercentConjecture := by
  dsimp only [answer, ThueHundredPercentConjecture]
  simp only [↓reduceIte]
  intro K _ _ ι hK n hn h hh
  by_cases h3 : n = 3
  · subst h3
    exact thue_conj_degree_three hK ι hh
  · exact thue_conj_degree_ge_four hK ι (by omega) hh

end Faye261207466
