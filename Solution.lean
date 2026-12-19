module

public import Defs
public import CubicThue
public import UniversalHeight
public import SharpMordellBridge

/-! # Solution: Unconditional Proof of the 100% Conjecture for Thue Equations over `ℚ` and Imaginary Quadratic Fields

Formalizes Conjecture 1.1 of B. Faye (`arXiv:2612.07466v1`, Section 1.2) **unconditionally**
using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture
- `SharpMordellBridge`: proves `SharpMordell.SharpMordellLineHeight` unconditionally from
  `Theorems.sharp_mordell_discs` (`AbcLeanSharpMordell`, the Lean 4.36 module-system port of
  Luke Sernau's `lsernau/abc-lean` formalizing Alpöge et al.'s sharp Mordell theorem).
- `RingHelpers`: unique archimedean place, lattice packing, and box asymptotics for `ℱ_n(X)`.
- `IdealCongruences`: class-group representatives, Dirichlet–Minkowski approximation over `𝓞 K`,
  ideal counting, `ω(I)` / `τ_K(I)` bounds, and dyadic ideal sums.
- `ProjLineHeight`: scheme-theoretic `ℙ¹_K` bridge to `line_diffHeight_bound`.
- `SmallSolutions`: zero-ideal small- and medium-solution bounds (Proposition 3.1) and
  `nonsep_forms_count`.
- `CubicAlgebra`, `CubicCusp`: binary cubic invariants, Cayley's syzygy, uniform fiber bound,
  local root bounds (Lemma 2.3), and Mordell quartic identities.
- `UniversalHeight`: Landau height inequality (Lemma 1.1), universal height cap for `n ≥ 4`
  (Theorem 1.3(1)), cubic-Hessian cap (Theorem 1.3(2)), and `thue_conj_degree_ge_four`.
- `CubicThue`: `𝓞 K` Chan–Koymans cusp bound (Theorem 2.4) and `thue_conj_degree_three`. -/

@[expose] public section

namespace Faye261207466

/-- Conjecture 1.1 (`conj:100`) holds unconditionally for all degrees `n ≥ 3` over `ℚ` and every
imaginary quadratic field (of arbitrary class number). -/
def answer : Bool := true

/-- Unconditional proof of Conjecture 1.1 (`ThueHundredPercentConjecture`) of B. Faye
(`arXiv:2612.07466v1`): discharges `SharpMordell.SharpMordellLineHeight` via
`SharpMordell.sharpMordellLineHeight_proven` and combines the degree `n = 3` case
(`thue_conj_degree_three`) with the degree `n ≥ 4` case (`thue_conj_degree_ge_four`). -/
theorem main_target :
    if answer then ThueHundredPercentConjecture else ¬ ThueHundredPercentConjecture := by
  dsimp only [answer, ThueHundredPercentConjecture]
  simp only [↓reduceIte]
  intro K _ _ ι hK n hn h hh
  by_cases h3 : n = 3
  · subst h3
    exact thue_conj_degree_three SharpMordell.sharpMordellLineHeight_proven hK ι hh
  · exact thue_conj_degree_ge_four SharpMordell.sharpMordellLineHeight_proven hK ι (by omega) hh

end Faye261207466
