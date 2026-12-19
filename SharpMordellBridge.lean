module

public import Defs
public import Theorems.SharpMordell

/-! # SharpMordellBridge: Unconditional Proof of `SharpMordell.SharpMordellLineHeight`

Derives `Faye261207466.SharpMordell.SharpMordellLineHeight` unconditionally from
`Theorems.sharp_mordell_discs` in `AbcLeanSharpMordell` (the Lean 4.36 `module`-system port of
`Theorems.SharpMordell` from Luke Sernau's `lsernau/abc-lean`, formalizing Alpöge et al.'s
sharp Mordell theorem using only the standard axioms `propext`, `Classical.choice`, `Quot.sound`). -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain Polynomial

namespace Faye261207466

namespace SharpMordell

private lemma ack_bound (s : ℕ) : s * ack 6 (s + 2) ≤ ack 16 (s + 5) := by
  have h0 : s ≤ ack 6 (s + 2) := by
    have h1 : s < ack 0 (s + 2) := by rw [ack_zero]; omega
    exact h1.le.trans (ack_le_ack (by decide : 0 ≤ 6) le_rfl)
  have h2 : s * ack 6 (s + 2) ≤ ack 6 (s + 2) * ack 6 (s + 2) :=
    Nat.mul_le_mul_right _ h0
  have hsq : ∀ k : ℕ, k * k < ack 3 k := by
    intro k
    rw [ack_three]
    have hpow : k * k + 3 < 2 ^ (k + 3) := by
      induction k with
      | zero => decide
      | succ n ih =>
        have hstep : (n + 1) * (n + 1) + 3 ≤ 2 * (n * n + 3) := by nlinarith
        calc (n + 1) * (n + 1) + 3
            ≤ 2 * (n * n + 3) := hstep
          _ < 2 * 2 ^ (n + 3) := by omega
          _ = 2 ^ (n + 1 + 3) := by ring
    omega
  have h3 : ack 6 (s + 2) * ack 6 (s + 2) < ack 3 (ack 6 (s + 2)) := hsq (ack 6 (s + 2))
  have h4 : ack 3 (ack 6 (s + 2)) < ack (max 3 6 + 2) (s + 2) :=
    ack_ack_lt_ack_max_add_two 3 6 (s + 2)
  have h5 : ack (max 3 6 + 2) (s + 2) ≤ ack 16 (s + 5) :=
    ack_le_ack (by decide : max 3 6 + 2 ≤ 16) (by omega : s + 2 ≤ s + 5)
  omega

/-- Unconditional proof of `Faye261207466.SharpMordell.SharpMordellLineHeight` from
`Theorems.sharp_mordell_discs` (`lsernau/abc-lean`, Lean 4.36 module port). -/
theorem sharpMordellLineHeight_proven : SharpMordellLineHeight := by
  intro s n hns F E _ _ _ _ _ P u f α S hF hPoly hSplit hGood
  -- Transport `P : Faye261207466.SharpMordell.Pair F` to `SmoothCurve.Pair F`.
  let C' : _root_.SmoothCurve F :=
    { X := P.C.X
      hom := P.C.hom
      smooth := P.C.smooth
      proper := P.C.proper
      integral := P.C.integral }
  let P' : _root_.SmoothCurve.Pair F :=
    { C := C'
      x := P.x
      Δ := P.Δ
      closed := P.closed
      off := P.off }
  have hPoly' : P'.IsPolynomial u f := hPoly
  have hgenus : P'.C.genus = 0 := hPoly'.genus_eq_zero
  have hdeg : P'.degree = n := hPoly'.degree_eq hSplit
  have hs' : P'.C.genus + P'.degree ≤ s := by
    rw [hgenus, hdeg, zero_add]
    exact hns
  have hDisc := Theorems.sharp_mordell_discs P' hs' hF
  have hDiff : DiscHeight.diffHeight α ≤
      (Module.finrank ℚ E : ℝ) *
        ((1 + 1 / ((s : ℝ) + 1)) * P'.conductor + (ack 6 (s + 2) : ℝ)) :=
    hDisc.1 E u f n α hPoly' hSplit
  have hFE_pos : (0 : ℝ) < (Module.finrank F E : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  have hFQ_pos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  have hmul : (Module.finrank ℚ E : ℝ) = (Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have hdiv : diffHeight α / (Module.finrank F E : ℝ) ≤
      (Module.finrank ℚ F : ℝ) *
        ((1 + 1 / ((s : ℝ) + 1)) * P'.conductor + (ack 6 (s + 2) : ℝ)) := by
    rw [div_le_iff₀ hFE_pos]
    calc diffHeight α
        = DiscHeight.diffHeight α := rfl
      _ ≤ (Module.finrank ℚ E : ℝ) *
            ((1 + 1 / ((s : ℝ) + 1)) * P'.conductor + (ack 6 (s + 2) : ℝ)) := hDiff
      _ = (Module.finrank ℚ F : ℝ) *
            ((1 + 1 / ((s : ℝ) + 1)) * P'.conductor + (ack 6 (s + 2) : ℝ)) *
            (Module.finrank F E : ℝ) := by rw [hmul]; ring
  have hbad_sub : P'.bad ⊆ (S : Set (HeightOneSpectrum (𝓞 F))) := by
    intro l hl
    by_contra hlS
    exact hl (hGood l hlS)
  have hbad_fin : P'.bad.Finite := S.finite_toSet.subset hbad_sub
  have hsum_le : ∑ᶠ l ∈ P'.bad, l.logNorm ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hbad_fin]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) (fun l _ _ => ?_)
    · exact hbad_sub (hbad_fin.mem_toFinset.mp hl)
    · dsimp only [HeightOneSpectrum.logNorm]
      have hpos : 1 ≤ Ideal.absNorm l.asIdeal :=
        Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp l.ne_bot)
      exact Real.log_nonneg (by exact_mod_cast hpos)
  have hcond : (Module.finrank ℚ F : ℝ) * P'.conductor =
      ∑ᶠ l ∈ P'.bad, l.logNorm + Real.log |(discr F : ℝ)| := by
    dsimp only [_root_.SmoothCurve.Pair.conductor]
    field_simp [hFQ_pos.ne']
  have hcoeff_nonneg : (0 : ℝ) ≤ 1 + 1 / ((s : ℝ) + 1) := by positivity
  have hack_le : (Module.finrank ℚ F : ℝ) * (ack 6 (s + 2) : ℝ) ≤ (ack 16 (s + 5) : ℝ) := by
    have h1 : Module.finrank ℚ F * ack 6 (s + 2) ≤ s * ack 6 (s + 2) :=
      Nat.mul_le_mul_right _ hF
    exact_mod_cast h1.trans (ack_bound s)
  calc diffHeight α / (Module.finrank F E : ℝ)
      ≤ (Module.finrank ℚ F : ℝ) *
          ((1 + 1 / ((s : ℝ) + 1)) * P'.conductor + (ack 6 (s + 2) : ℝ)) := hdiv
    _ = (1 + 1 / ((s : ℝ) + 1)) * ((Module.finrank ℚ F : ℝ) * P'.conductor) +
          (Module.finrank ℚ F : ℝ) * (ack 6 (s + 2) : ℝ) := by ring
    _ = (1 + 1 / ((s : ℝ) + 1)) * (∑ᶠ l ∈ P'.bad, l.logNorm + Real.log |(discr F : ℝ)|) +
          (Module.finrank ℚ F : ℝ) * (ack 6 (s + 2) : ℝ) := by rw [hcond]
    _ ≤ (1 + 1 / ((s : ℝ) + 1)) *
          (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) +
          (ack 16 (s + 5) : ℝ) := by
        gcongr
    _ = bound S (1 + 1 / ((s : ℝ) + 1)) (1 + 1 / ((s : ℝ) + 1)) (ack 16 (s + 5)) := by
        dsimp only [bound]
        ring

end SharpMordell

end Faye261207466
