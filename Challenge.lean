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
