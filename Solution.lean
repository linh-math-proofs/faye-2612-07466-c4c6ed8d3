module

public import Defs
public import CubicThue
public import UniversalHeight

/-! # Solution: The 100% Conjecture for Thue Equations over `ℚ` and Imaginary Quadratic Fields

Formalizes Conjecture 1.1 of B. Faye (`arXiv:2612.07466v1`, Section 1.2) **conditionally on a
single explicit hypothesis**: `SharpMordell.SharpMordellLineHeight`, the `LineHeightWith`
component of Alpöge's sharp Mordell theorem (reproduced verbatim in `Defs.lean`). No custom
axioms are used; the hypothesis is threaded as an ordinary argument through the two height
theorems of the refactored proof.

## Module Architecture (refactored proof ↦ Lean)
- `RingHelpers`: unique archimedean place, lattice packing, and box asymptotics for `ℱ_n(X)`.
- `IdealCongruences`: class-group representatives, Dirichlet–Minkowski approximation over `𝓞 K`,
  ideal counting, `ω(I)` / `τ_K(I)` bounds, and dyadic ideal sums.
- `ProjLineHeight`: scheme-theoretic `ℙ¹_K` bridge from the `LineHeightWith` hypothesis to
  `line_diffHeight_bound` (roots of a monic separable polynomial with good reduction outside `S`).
- `SmallSolutions`: zero-ideal small- and medium-solution bounds (Proposition 3.1) and
  `nonsep_forms_count`.
- `CubicAlgebra`, `CubicCusp`: binary cubic invariants, Cayley's syzygy, uniform fiber bound,
  local root bounds (Lemma 2.3), and Mordell quartic identities.
- `UniversalHeight`: Landau height inequality (Lemma 1.1), universal height cap for `n ≥ 4`
  (Theorem 1.3(1)), cubic-Hessian cap (Theorem 1.3(2)), and `thue_conj_degree_ge_four`.
- `CubicThue`: `𝓞 K` Chan–Koymans cusp bound (Theorem 2.4) and `thue_conj_degree_three`. -/

@[expose] public section

namespace Faye261207466

/-- Conjecture 1.1 (`conj:100`) holds, under the explicit `LineHeightWith` hypothesis, for all
degrees `n ≥ 3` over `ℚ` and every imaginary quadratic field (of arbitrary class number). -/
def answer : Bool := true

/-- Conditional proof of Conjecture 1.1 (`ThueHundredPercentConjecture`) of B. Faye
(`arXiv:2612.07466v1`): assuming `SharpMordell.SharpMordellLineHeight`, combine the degree
`n = 3` case (`thue_conj_degree_three`) with the degree `n ≥ 4` case
(`thue_conj_degree_ge_four`). -/
theorem main_target (hAlpoge : SharpMordell.SharpMordellLineHeight) :
    if answer then ThueHundredPercentConjecture else ¬ ThueHundredPercentConjecture := by
  dsimp only [answer, ThueHundredPercentConjecture]
  simp only [↓reduceIte]
  intro K _ _ ι hK n hn h hh
  by_cases h3 : n = 3
  · subst h3
    exact thue_conj_degree_three hAlpoge hK ι hh
  · exact thue_conj_degree_ge_four hAlpoge hK ι (by omega) hh

end Faye261207466
