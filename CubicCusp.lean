module

public import CubicAlgebra
public import IdealCongruences

/-! # CubicCusp: Local Root Bounds (Lemma 2.3) and Mordell Quartic Invariants

Establishes the bulk cusp count, the unified local root bounds over `𝓞 K` (Section 2,
Lemma 2.3: fourth roots modulo `v²` and quadratic roots `3r² ≡ -s (mod w)`),
and the Mordell quartic invariants `(r, w, s)` with local divisibility control. -/

@[expose] public section

namespace Faye261207466

open scoped NumberField
open IsDedekindDomain UniqueFactorizationMonoid

/-! ### Section 1: Lemma 2.4 (Bulk Count `|c₄| ≤ C₀ B^(2/3)`) -/

/-- Lemma 2.4: For any `C₀ ≥ 1`, the number of `(c₄, c₆) ∈ (𝓞 K)²` with
`0 < |c₄³ - c₆²| ≤ B` and `|c₄| ≤ C₀ B^(2/3)` is `O_{K, C₀}(B^(5d/6))`. -/
lemma bulk_cusp_count {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C_bulk : ℝ, 0 < C_bulk ∧ ∀ B : ℝ, 1 ≤ B →
      let S_bulk : Set (𝓞 K × 𝓞 K) :=
        {p | p.1 ^ 3 - p.2 ^ 2 ≠ 0 ∧ ‖ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K)‖ ≤ B ∧
          ‖ι (p.1 : K)‖ ≤ C₀ * B ^ ((2 : ℝ) / 3)}
      S_bulk.Finite ∧ (S_bulk.ncard : ℝ) ≤ C_bulk * B ^ ((5 : ℝ) * (Module.finrank ℚ K : ℝ) / 6) := by
  classical
  let d := Module.finrank ℚ K
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  -- Packing helper for a fixed `c₄` with `‖ι c₄‖ ≤ R`:
  -- fiber size over `c₄` is bounded by `2 * (2 * rad + 1)^d` where `rad = B^(1/2)` always,
  -- and `rad = B / ‖ι c₄‖^(3/2)` whenever `‖ι c₄‖ ≥ B^(1/3)`.
  have hfiber_bound : ∀ (B : ℝ) (c₄ : 𝓞 K), 1 ≤ B →
      let Fib : Set (𝓞 K) :=
        {c₆ | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧ ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}
      let rad : ℝ := if B ^ ((1 : ℝ) / 3) ≤ ‖ι (c₄ : K)‖ then B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)
        else B ^ ((1 : ℝ) / 2)
      Fib.Finite ∧ (Fib.ncard : ℝ) ≤ 2 * (2 * rad + 1) ^ d := by
    intro B c₄ hB Fib rad
    have hB_pos : 0 < B := by linarith
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (ι ((c₄ ^ 3 : 𝓞 K) : K)) (show 0 < 2 by omega)
    have hrad_nn : 0 ≤ rad := by
      dsimp only [rad]; split_ifs <;> positivity
    -- Every `c₆ ∈ Fib` lies in `D(w, rad) ∪ D(-w, rad)`
    let B1 : Set (𝓞 K) := {c₆ | ‖ι (c₆ : K) - w‖ ≤ rad}
    let B2 : Set (𝓞 K) := {c₆ | ‖ι (c₆ : K) - (-w)‖ ≤ rad}
    have hsub : Fib ⊆ B1 ∪ B2 := by
      intro c₆ hc₆
      have hprod : ‖ι (c₆ : K) - w‖ * ‖ι (c₆ : K) - (-w)‖ ≤ B := by
        rw [← norm_mul]
        have hfac : (ι (c₆ : K) - w) * (ι (c₆ : K) - (-w)) = -ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K) := by
          have : ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K) = w ^ 2 - ι (c₆ : K) ^ 2 := by
            rw [hw]; simp [map_sub, map_pow]
          rw [this]; ring
        rw [hfac, norm_neg]; exact hc₆.2
      dsimp only [B1, B2, rad]
      by_cases hbig : B ^ ((1 : ℝ) / 3) ≤ ‖ι (c₄ : K)‖
      · rw [if_pos hbig]
        have hw_norm : ‖w‖ = ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2) := by
          have h1 : ‖w‖ ^ 2 = ‖ι (c₄ : K)‖ ^ 3 := by
            rw [← norm_pow, hw]; simp [map_pow]
          have h2 : (‖w‖ ^ 2) ^ ((1 : ℝ) / 2) = (‖ι (c₄ : K)‖ ^ 3) ^ ((1 : ℝ) / 2) :=
            congrArg (fun x : ℝ => x ^ ((1 : ℝ) / 2)) h1
          rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg _),
            ← Real.rpow_natCast ‖ι (c₄ : K)‖ 3, ← Real.rpow_mul (norm_nonneg _)] at h2
          norm_num at h2
          exact h2
        have hw_pos : 0 < ‖w‖ := by
          rw [hw_norm]
          exact Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hB_pos _) hbig) _
        -- `2 ‖w‖ = ‖(c₆ - (-w)) - (c₆ - w)‖ ≤ ‖c₆ - (-w)‖ + ‖c₆ - w‖`, so max ≥ ‖w‖
        have hsum : 2 * ‖w‖ ≤ ‖ι (c₆ : K) - w‖ + ‖ι (c₆ : K) - (-w)‖ := by
          have htri : ‖(ι (c₆ : K) - (-w)) - (ι (c₆ : K) - w)‖ ≤
              ‖ι (c₆ : K) - (-w)‖ + ‖ι (c₆ : K) - w‖ := norm_sub_le _ _
          have heq : (ι (c₆ : K) - (-w)) - (ι (c₆ : K) - w) = (2 : ℂ) * w := by ring
          rw [heq, norm_mul, Complex.norm_ofNat] at htri
          linarith
        by_cases hle : ‖ι (c₆ : K) - w‖ ≤ ‖ι (c₆ : K) - (-w)‖
        · left
          change ‖ι (c₆ : K) - w‖ ≤ B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)
          have hge : ‖w‖ ≤ ‖ι (c₆ : K) - (-w)‖ := by linarith
          rw [← hw_norm, le_div_iff₀ hw_pos]
          calc
            ‖ι (c₆ : K) - w‖ * ‖w‖ ≤ ‖ι (c₆ : K) - w‖ * ‖ι (c₆ : K) - (-w)‖ :=
              mul_le_mul_of_nonneg_left hge (norm_nonneg _)
            _ ≤ B := hprod
        · right
          change ‖ι (c₆ : K) - (-w)‖ ≤ B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)
          have hge : ‖w‖ ≤ ‖ι (c₆ : K) - w‖ := by linarith
          rw [← hw_norm, le_div_iff₀ hw_pos]
          calc
            ‖ι (c₆ : K) - (-w)‖ * ‖w‖ ≤ ‖ι (c₆ : K) - (-w)‖ * ‖ι (c₆ : K) - w‖ :=
              mul_le_mul_of_nonneg_left hge (norm_nonneg _)
            _ = ‖ι (c₆ : K) - w‖ * ‖ι (c₆ : K) - (-w)‖ := mul_comm _ _
            _ ≤ B := hprod
      · rw [if_neg hbig]
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have h1 : B ^ ((1 : ℝ) / 2) < ‖ι (c₆ : K) - w‖ := not_le.mp hnot.1
        have h2 : B ^ ((1 : ℝ) / 2) < ‖ι (c₆ : K) - (-w)‖ := not_le.mp hnot.2
        have hmul : B < ‖ι (c₆ : K) - w‖ * ‖ι (c₆ : K) - (-w)‖ := by
          have hsq : B ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) = B := by
            rw [← Real.rpow_add hB_pos]; norm_num
          rw [← hsq]
          exact mul_lt_mul'' h1 h2 (Real.rpow_nonneg (le_of_lt hB_pos) _) (Real.rpow_nonneg (le_of_lt hB_pos) _)
        linarith
    have hpack1 := packing_ideal_coset hK ι (I := ⊤) top_ne_bot 0 w hrad_nn
    have hpack2 := packing_ideal_coset hK ι (I := ⊤) top_ne_bot 0 (-w) hrad_nn
    have hB1_eq : B1 = {z : 𝓞 K | ‖ι (z : K) - w‖ ≤ rad ∧ z - 0 ∈ (⊤ : Ideal (𝓞 K))} := by
      ext z; simp [B1]
    have hB2_eq : B2 = {z : 𝓞 K | ‖ι (z : K) - (-w)‖ ≤ rad ∧ z - 0 ∈ (⊤ : Ideal (𝓞 K))} := by
      ext z; simp [B2]
    have hB1_fin : B1.Finite := hB1_eq ▸ hpack1.1
    have hB2_fin : B2.Finite := hB2_eq ▸ hpack2.1
    have htop_lam : (Ideal.absNorm (⊤ : Ideal (𝓞 K)) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = 1 := by
      rw [Ideal.absNorm_top, Nat.cast_one, Real.one_rpow]
    have hB1_card : (B1.ncard : ℝ) ≤ (2 * rad + 1) ^ d := by
      rw [hB1_eq]; simpa only [htop_lam, div_one, d] using hpack1.2
    have hB2_card : (B2.ncard : ℝ) ≤ (2 * rad + 1) ^ d := by
      rw [hB2_eq]; simpa only [htop_lam, div_one, d] using hpack2.2
    refine ⟨(hB1_fin.union hB2_fin).subset hsub, ?_⟩
    have hnc : Fib.ncard ≤ B1.ncard + B2.ncard :=
      (Set.ncard_le_ncard hsub (hB1_fin.union hB2_fin)).trans (Set.ncard_union_le B1 B2)
    calc
      (Fib.ncard : ℝ) ≤ (B1.ncard : ℝ) + (B2.ncard : ℝ) := by exact_mod_cast hnc
      _ ≤ (2 * rad + 1) ^ d + (2 * rad + 1) ^ d := add_le_add hB1_card hB2_card
      _ = 2 * (2 * rad + 1) ^ d := by ring
  -- Constants for the final bound
  let C_sm : ℝ := (3 : ℝ) ^ d * (2 * (3 : ℝ) ^ d)
  let C_lg1 : ℝ := 2 * (4 : ℝ) ^ d * (6 : ℝ) ^ d * (1 / (1 - (2 : ℝ) ^ (-(d : ℝ) / 2)))
  let C_lg2 : ℝ := 2 * (2 : ℝ) ^ d * (3 * C₀) ^ d
  have hgeom_denom : 0 < 1 - (2 : ℝ) ^ (-(d : ℝ) / 2) := by
    have : (2 : ℝ) ^ (-(d : ℝ) / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    linarith
  refine ⟨C_sm + C_lg1 + C_lg2, by positivity, ?_⟩
  intro B hB S_bulk
  have hB_pos : 0 < B := by linarith
  let R₀ : ℝ := C₀ * B ^ ((2 : ℝ) / 3)
  have hR₀_ge1 : 1 ≤ R₀ := by
    have h1 : 1 ≤ B ^ ((2 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
    nlinarith
  let C4Set : Finset (𝓞 K) := (ballSet_finite hK ι R₀).toFinset
  have hfib_fin : ∀ c₄ : 𝓞 K, ({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧
      ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).Finite := fun c₄ => (hfiber_bound B c₄ hB).1
  let PairFin : Finset (𝓞 K × 𝓞 K) :=
    C4Set.biUnion (fun c₄ => (hfib_fin c₄).toFinset.image (fun c₆ => (c₄, c₆)))
  have hS_sub : S_bulk ⊆ (PairFin : Set (𝓞 K × 𝓞 K)) := by
    intro ⟨c₄, c₆⟩ hp
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨c₄, (ballSet_finite hK ι R₀).mem_toFinset.mpr hp.2.2, ?_⟩
    rw [Finset.mem_image]
    exact ⟨c₆, (hfib_fin c₄).mem_toFinset.mpr ⟨hp.1, hp.2.1⟩, rfl⟩
  have hS_fin : S_bulk.Finite := PairFin.finite_toSet.subset hS_sub
  refine ⟨hS_fin, ?_⟩
  have hcard_sum : (S_bulk.ncard : ℝ) ≤ ∑ c₄ ∈ C4Set,
      (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧ ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ) := by
    have h1 : S_bulk.ncard ≤ PairFin.card := by
      calc
        S_bulk.ncard ≤ (PairFin : Set (𝓞 K × 𝓞 K)).ncard := Set.ncard_le_ncard hS_sub PairFin.finite_toSet
        _ = PairFin.card := Set.ncard_coe_finset _
    have h2 : PairFin.card ≤ ∑ c₄ ∈ C4Set, ((hfib_fin c₄).toFinset.image (fun c₆ => (c₄, c₆))).card :=
      Finset.card_biUnion_le
    have h3 : (∑ c₄ ∈ C4Set, ((hfib_fin c₄).toFinset.image (fun c₆ => (c₄, c₆))).card) =
        ∑ c₄ ∈ C4Set, ({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧ ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard := by
      refine Finset.sum_congr rfl fun c₄ _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact_mod_cast (h1.trans (h2.trans (le_of_eq h3)))
  -- Split `C4Set` into `Small4` (`|c₄| < B^(1/3)`) and `Large4` (`B^(1/3) ≤ |c₄| ≤ R₀`)
  let Small4 : Finset (𝓞 K) := C4Set.filter (fun c₄ : 𝓞 K => ‖ι (c₄ : K)‖ < B ^ ((1 : ℝ) / 3))
  let Large4 : Finset (𝓞 K) := C4Set.filter (fun c₄ : 𝓞 K => B ^ ((1 : ℝ) / 3) ≤ ‖ι (c₄ : K)‖)
  have hsplit : (∑ c₄ ∈ C4Set, (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧
      ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ)) =
      (∑ c₄ ∈ Small4, (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧
        ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ)) +
      (∑ c₄ ∈ Large4, (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧
        ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ)) := by
    have hL_eq : Large4 = C4Set.filter (fun c₄ : 𝓞 K => ¬ (‖ι (c₄ : K)‖ < B ^ ((1 : ℝ) / 3))) := by
      ext c₄; simp only [Large4, Finset.mem_filter, not_lt]
    rw [hL_eq]
    exact (Finset.sum_filter_add_sum_filter_not C4Set (fun c₄ : 𝓞 K => ‖ι (c₄ : K)‖ < B ^ ((1 : ℝ) / 3))
      (fun c₄ => (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧
        ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ))).symm
  -- Bound 1: `Small4`
  have hB13_ge1 : 1 ≤ B ^ ((1 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
  have hB12_ge1 : 1 ≤ B ^ ((1 : ℝ) / 2) := Real.one_le_rpow hB (by norm_num)
  have hSmall_bound : (∑ c₄ ∈ Small4, (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧
      ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ)) ≤
      C_sm * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
    have hsm_card : (Small4.card : ℝ) ≤ (3 * B ^ ((1 : ℝ) / 3)) ^ d := by
      have hsub_ball : (Small4 : Set (𝓞 K)) ⊆ ballSet ι (B ^ ((1 : ℝ) / 3)) := by
        intro c₄ hc₄; exact le_of_lt (Finset.mem_filter.mp hc₄).2
      have hnc : Small4.card ≤ (ballSet ι (B ^ ((1 : ℝ) / 3))).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub_ball (ballSet_finite hK ι _)
      exact le_trans (by exact_mod_cast hnc) (ballCount_le_three_pow hK ι hB13_ge1)
    have hterm_sm : ∀ c₄ ∈ Small4,
        (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧ ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ) ≤
        2 * (3 * B ^ ((1 : ℝ) / 2)) ^ d := by
      intro c₄ hc₄
      have hbd := (hfiber_bound B c₄ hB).2
      have hnot : ¬ (B ^ ((1 : ℝ) / 3) ≤ ‖ι (c₄ : K)‖) := not_le.mpr (Finset.mem_filter.mp hc₄).2
      simp only [hnot, ↓reduceIte] at hbd
      refine hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num))
    calc
      ∑ c₄ ∈ Small4, (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧ ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ)
          ≤ ∑ _c₄ ∈ Small4, 2 * (3 * B ^ ((1 : ℝ) / 2)) ^ d := Finset.sum_le_sum hterm_sm
      _ = (Small4.card : ℝ) * (2 * (3 * B ^ ((1 : ℝ) / 2)) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * B ^ ((1 : ℝ) / 3)) ^ d * (2 * (3 * B ^ ((1 : ℝ) / 2)) ^ d) :=
        mul_le_mul_of_nonneg_right hsm_card (by positivity)
      _ = C_sm * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (B ^ ((1 : ℝ) / 3)) d,
          ← Real.rpow_mul (le_of_lt hB_pos),
          ← Real.rpow_natCast (B ^ ((1 : ℝ) / 2)) d,
          ← Real.rpow_mul (le_of_lt hB_pos)]
        have hsum_exp : B ^ ((1 : ℝ) / 3 * (d : ℝ)) * B ^ ((1 : ℝ) / 2 * (d : ℝ)) =
            B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
          rw [← Real.rpow_add hB_pos]; congr 1; ring
        dsimp only [C_sm]
        calc
          (3 : ℝ) ^ d * B ^ ((1 : ℝ) / 3 * (d : ℝ)) * (2 * ((3 : ℝ) ^ d * B ^ ((1 : ℝ) / 2 * (d : ℝ))))
              = (3 : ℝ) ^ d * (2 * (3 : ℝ) ^ d) * (B ^ ((1 : ℝ) / 3 * (d : ℝ)) * B ^ ((1 : ℝ) / 2 * (d : ℝ))) := by ring
          _ = (3 : ℝ) ^ d * (2 * (3 : ℝ) ^ d) * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by rw [hsum_exp]
  -- Bound 2: `Large4` — use `(2 * rad + 1)^d ≤ (4 * rad)^d + 2^d` and dyadic shells on `Large4`
  have hLarge_bound : (∑ c₄ ∈ Large4, (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧
      ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ)) ≤
      (C_lg1 + C_lg2) * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
    have hterm_lg : ∀ c₄ ∈ Large4,
        (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧ ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ) ≤
        2 * (4 : ℝ) ^ d * (B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)) ^ d + 2 * (2 : ℝ) ^ d := by
      intro c₄ hc₄
      have hge := (Finset.mem_filter.mp hc₄).2
      have hbd := (hfiber_bound B c₄ hB).2
      simp only [hge, ↓reduceIte] at hbd
      set rad := B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)
      have hrad_nn : 0 ≤ rad := by positivity
      have hpow_split : (2 * rad + 1) ^ d ≤ (4 * rad) ^ d + (2 : ℝ) ^ d := by
        by_cases hr : 1 ≤ 2 * rad
        · have h1 : (2 * rad + 1) ^ d ≤ (4 * rad) ^ d :=
            pow_le_pow_left₀ (by linarith) (by linarith) d
          linarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) d]
        · have h1 : (2 * rad + 1) ^ d ≤ (2 : ℝ) ^ d :=
            pow_le_pow_left₀ (by linarith) (by linarith) d
          linarith [pow_nonneg (show (0 : ℝ) ≤ 4 * rad by positivity) d]
      rw [mul_pow] at hpow_split
      linarith
    have hsum_split : (∑ c₄ ∈ Large4, (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧
        ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ)) ≤
        2 * (4 : ℝ) ^ d * (∑ c₄ ∈ Large4, (B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)) ^ d) +
        2 * (2 : ℝ) ^ d * (Large4.card : ℝ) := by
      calc
        ∑ c₄ ∈ Large4, (({c₆ : 𝓞 K | c₄ ^ 3 - c₆ ^ 2 ≠ 0 ∧ ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B}).ncard : ℝ)
            ≤ ∑ c₄ ∈ Large4, (2 * (4 : ℝ) ^ d * (B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)) ^ d + 2 * (2 : ℝ) ^ d) :=
          Finset.sum_le_sum hterm_lg
        _ = 2 * (4 : ℝ) ^ d * (∑ c₄ ∈ Large4, (B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)) ^ d) +
            2 * (2 : ℝ) ^ d * (Large4.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (Large4.card : ℝ)]
    -- Part 2b: `Large4.card ≤ (3 * R₀)^d = (3 * C₀)^d * B^(2d/3) ≤ (3 * C₀)^d * B^(5d/6)`
    have hlg2 : 2 * (2 : ℝ) ^ d * (Large4.card : ℝ) ≤ C_lg2 * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
      have hcard_lg : (Large4.card : ℝ) ≤ (3 * R₀) ^ d := by
        have h1 : Large4.card ≤ C4Set.card := Finset.card_filter_le _ _
        have h2 : C4Set.card = (ballSet ι R₀).ncard := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact le_trans (by exact_mod_cast (h1.trans (le_of_eq h2))) (ballCount_le_three_pow hK ι hR₀_ge1)
      have hR₀_pow : (3 * R₀) ^ d = (3 * C₀) ^ d * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
        dsimp only [R₀]
        rw [← mul_assoc, mul_pow, ← Real.rpow_natCast (B ^ ((2 : ℝ) / 3)) d,
          ← Real.rpow_mul (le_of_lt hB_pos)]
        congr 2; ring
      have hB_mono : B ^ ((2 : ℝ) * (d : ℝ) / 3) ≤ B ^ ((5 : ℝ) * (d : ℝ) / 6) :=
        Real.rpow_le_rpow_of_exponent_le hB (by nlinarith)
      dsimp only [C_lg2]
      calc
        2 * (2 : ℝ) ^ d * (Large4.card : ℝ) ≤ 2 * (2 : ℝ) ^ d * (3 * R₀) ^ d :=
          mul_le_mul_of_nonneg_left hcard_lg (by positivity)
        _ = 2 * (2 : ℝ) ^ d * (3 * C₀) ^ d * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by rw [hR₀_pow]; ring
        _ ≤ 2 * (2 : ℝ) ^ d * (3 * C₀) ^ d * B ^ ((5 : ℝ) * (d : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left hB_mono (by positivity)
    -- Part 2a: dyadic shells `2^j B^(1/3) ≤ |c₄| < 2^(j+1) B^(1/3)`
    have hlg1 : 2 * (4 : ℝ) ^ d * (∑ c₄ ∈ Large4, (B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)) ^ d) ≤
        C_lg1 * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let L : ℕ := Nat.floor (Real.log (R₀ / B ^ ((1 : ℝ) / 3)) / Real.log 2)
      let shell : 𝓞 K → ℕ := fun c₄ =>
        Nat.floor (Real.log (‖ι (c₄ : K)‖ / B ^ ((1 : ℝ) / 3)) / Real.log 2)
      have hmaps : ∀ c₄ ∈ Large4, shell c₄ ∈ Finset.range (L + 1) := by
        intro c₄ hc₄
        rw [Finset.mem_range]
        have hc4_R : ‖ι (c₄ : K)‖ ≤ R₀ :=
          (ballSet_finite hK ι R₀).mem_toFinset.mp (Finset.mem_filter.mp hc₄).1
        have hc4_lo : B ^ ((1 : ℝ) / 3) ≤ ‖ι (c₄ : K)‖ := (Finset.mem_filter.mp hc₄).2
        have hc4_pos : 0 < ‖ι (c₄ : K)‖ := lt_of_lt_of_le (by positivity) hc4_lo
        have hratio_pos : 0 < ‖ι (c₄ : K)‖ / B ^ ((1 : ℝ) / 3) := by positivity
        have hratio_le : ‖ι (c₄ : K)‖ / B ^ ((1 : ℝ) / 3) ≤ R₀ / B ^ ((1 : ℝ) / 3) :=
          div_le_div_of_nonneg_right hc4_R (by positivity)
        have hlog_le : Real.log (‖ι (c₄ : K)‖ / B ^ ((1 : ℝ) / 3)) / Real.log 2 ≤
            Real.log (R₀ / B ^ ((1 : ℝ) / 3)) / Real.log 2 :=
          div_le_div_of_nonneg_right (Real.log_le_log hratio_pos hratio_le) (le_of_lt hlog2_pos)
        exact Nat.lt_succ_of_le (Nat.floor_mono hlog_le)
      have hsum_shells : ∑ c₄ ∈ Large4, (B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)) ^ d ≤
          (6 : ℝ) ^ d * B ^ ((5 : ℝ) * (d : ℝ) / 6) *
            ∑ j ∈ Finset.range (L + 1), ((2 : ℝ) ^ (-(d : ℝ) / 2)) ^ j := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        let Sj := Large4.filter (fun c₄ => shell c₄ = j)
        have hSj_card : (Sj.card : ℝ) ≤ (6 : ℝ) ^ d * (2 : ℝ) ^ (d * j) * B ^ ((d : ℝ) / 3) := by
          have hrad_j : 1 ≤ (2 : ℝ) ^ (j + 1) * B ^ ((1 : ℝ) / 3) := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
            nlinarith
          have hsub_j : (Sj : Set (𝓞 K)) ⊆ ballSet ι ((2 : ℝ) ^ (j + 1) * B ^ ((1 : ℝ) / 3)) := by
            intro c₄ hc₄
            have h1 := Finset.mem_filter.mp hc₄
            have hge := (Finset.mem_filter.mp h1.1).2
            have hc4_pos : 0 < ‖ι (c₄ : K)‖ := lt_of_lt_of_le (by positivity) hge
            have hlt : Real.log (‖ι (c₄ : K)‖ / B ^ ((1 : ℝ) / 3)) / Real.log 2 < (j : ℝ) + 1 := by
              rw [← h1.2]; exact Nat.lt_floor_add_one _
            have h2 : Real.log (‖ι (c₄ : K)‖ / B ^ ((1 : ℝ) / 3)) < ((j : ℝ) + 1) * Real.log 2 :=
              (div_lt_iff₀ hlog2_pos).mp hlt
            have h3 := Real.exp_lt_exp.mpr h2
            rw [Real.exp_log (by positivity)] at h3
            have h4 : Real.exp (((j : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (j + 1) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]; push_cast; rfl
            rw [h4, div_lt_iff₀ (by positivity)] at h3
            exact le_of_lt h3
          have hnc : Sj.card ≤ (ballSet ι ((2 : ℝ) ^ (j + 1) * B ^ ((1 : ℝ) / 3))).ncard := by
            rw [← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard hsub_j (ballSet_finite hK ι _)
          have hbd := le_trans (Nat.cast_le.mpr hnc) (ballCount_le_three_pow hK ι hrad_j)
          have heq : (3 * ((2 : ℝ) ^ (j + 1) * B ^ ((1 : ℝ) / 3))) ^ d =
              (6 : ℝ) ^ d * (2 : ℝ) ^ (d * j) * B ^ ((d : ℝ) / 3) := by
            have hpow_j : (3 * ((2 : ℝ) ^ (j + 1) * B ^ ((1 : ℝ) / 3))) =
                (6 * (2 : ℝ) ^ j) * B ^ ((1 : ℝ) / 3) := by rw [pow_succ]; ring
            rw [hpow_j, mul_pow, mul_pow, ← pow_mul, mul_comm j d,
              ← Real.rpow_natCast (B ^ ((1 : ℝ) / 3)) d, ← Real.rpow_mul (le_of_lt hB_pos)]
            congr 2; ring
          rwa [heq] at hbd
        have hterm_j : ∀ c₄ ∈ Sj, (B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)) ^ d ≤
            B ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) * (d : ℝ) * (j : ℝ) / 2) := by
          intro c₄ hc₄
          have h1 := Finset.mem_filter.mp hc₄
          have hge := (Finset.mem_filter.mp h1.1).2
          have hratio_ge1 : 1 ≤ ‖ι (c₄ : K)‖ / B ^ ((1 : ℝ) / 3) :=
            (one_le_div (by positivity)).mpr hge
          have hfl : (j : ℝ) ≤ Real.log (‖ι (c₄ : K)‖ / B ^ ((1 : ℝ) / 3)) / Real.log 2 := by
            rw [← h1.2]; exact Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) (le_of_lt hlog2_pos))
          have h2 := (le_div_iff₀ hlog2_pos).mp hfl
          have h3 := Real.exp_le_exp.mpr h2
          rw [Real.exp_log (by positivity)] at h3
          have h4 : Real.exp ((j : ℝ) * Real.log 2) = (2 : ℝ) ^ j := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
          rw [h4, le_div_iff₀ (by positivity)] at h3
          have hden_ge : ((2 : ℝ) ^ j * B ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) ≤ ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) h3 (by norm_num)
          have hdiv_le : B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2) ≤
              B / ((2 : ℝ) ^ j * B ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) :=
            div_le_div_of_nonneg_left (le_of_lt hB_pos) (by positivity) hden_ge
          have hpow_le := pow_le_pow_left₀ (by positivity) hdiv_le d
          have hrhs_eq : (B / ((2 : ℝ) ^ j * B ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) ^ d =
              B ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) * (d : ℝ) * (j : ℝ) / 2) := by
            have h2pow : (((2 : ℝ) ^ j) ^ ((3 : ℝ) / 2)) ^ d = (2 : ℝ) ^ ((j : ℝ) * ((3 : ℝ) / 2) * (d : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast _ d, ← Real.rpow_mul (by norm_num)]
            have hBpow : ((B ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) ^ d = B ^ ((1 : ℝ) / 2 * (d : ℝ)) := by
              rw [← Real.rpow_mul (le_of_lt hB_pos), ← Real.rpow_natCast _ d,
                ← Real.rpow_mul (le_of_lt hB_pos)]
              congr 1; ring
            rw [Real.mul_rpow (pow_nonneg (by norm_num) _) (by positivity),
              div_pow, mul_pow, h2pow, hBpow, ← Real.rpow_natCast B d]
            have hB_div : B ^ (d : ℝ) / B ^ ((1 : ℝ) / 2 * (d : ℝ)) = B ^ ((d : ℝ) / 2) := by
              rw [← Real.rpow_sub hB_pos]; congr 1; ring
            have h2_div : ((2 : ℝ) ^ ((j : ℝ) * ((3 : ℝ) / 2) * (d : ℝ)))⁻¹ =
                (2 : ℝ) ^ (-(3 : ℝ) * (d : ℝ) * (j : ℝ) / 2) := by
              rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
            calc
              B ^ (d : ℝ) / ((2 : ℝ) ^ ((j : ℝ) * ((3 : ℝ) / 2) * (d : ℝ)) * B ^ ((1 : ℝ) / 2 * (d : ℝ)))
                  = (B ^ (d : ℝ) / B ^ ((1 : ℝ) / 2 * (d : ℝ))) *
                    ((2 : ℝ) ^ ((j : ℝ) * ((3 : ℝ) / 2) * (d : ℝ)))⁻¹ := by ring
              _ = B ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) * (d : ℝ) * (j : ℝ) / 2) := by rw [hB_div, h2_div]
          rwa [hrhs_eq] at hpow_le
        calc
          ∑ c₄ ∈ Sj, (B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)) ^ d
              ≤ ∑ _c₄ ∈ Sj, B ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) * (d : ℝ) * (j : ℝ) / 2) :=
            Finset.sum_le_sum hterm_j
          _ = (Sj.card : ℝ) * (B ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) * (d : ℝ) * (j : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((6 : ℝ) ^ d * (2 : ℝ) ^ (d * j) * B ^ ((d : ℝ) / 3)) *
              (B ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) * (d : ℝ) * (j : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hSj_card (by positivity)
          _ = (6 : ℝ) ^ d * B ^ ((5 : ℝ) * (d : ℝ) / 6) * ((2 : ℝ) ^ (-(d : ℝ) / 2)) ^ j := by
            have hB_mul : B ^ ((d : ℝ) / 3) * B ^ ((d : ℝ) / 2) = B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
              rw [← Real.rpow_add hB_pos]; congr 1; ring
            have h2_mul : (2 : ℝ) ^ (d * j) * (2 : ℝ) ^ (-(3 : ℝ) * (d : ℝ) * (j : ℝ) / 2) =
                ((2 : ℝ) ^ (-(d : ℝ) / 2)) ^ j := by
              rw [← Real.rpow_natCast (2 : ℝ) (d * j), ← Real.rpow_add two_pos,
                ← Real.rpow_natCast ((2 : ℝ) ^ (-(d : ℝ) / 2)) j, ← Real.rpow_mul (by norm_num)]
              congr 1; push_cast; ring
            calc
              (6 : ℝ) ^ d * (2 : ℝ) ^ (d * j) * B ^ ((d : ℝ) / 3) *
                  (B ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) * (d : ℝ) * (j : ℝ) / 2))
                  = (6 : ℝ) ^ d * (B ^ ((d : ℝ) / 3) * B ^ ((d : ℝ) / 2)) *
                    ((2 : ℝ) ^ (d * j) * (2 : ℝ) ^ (-(3 : ℝ) * (d : ℝ) * (j : ℝ) / 2)) := by ring
              _ = (6 : ℝ) ^ d * B ^ ((5 : ℝ) * (d : ℝ) / 6) * ((2 : ℝ) ^ (-(d : ℝ) / 2)) ^ j := by
                rw [hB_mul, h2_mul]
      set r := (2 : ℝ) ^ (-(d : ℝ) / 2)
      have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
      have hgeom : ∑ j ∈ Finset.range (L + 1), r ^ j ≤ 1 / (1 - r) := by
        rw [geom_sum_eq (ne_of_lt hr_lt1)]
        have heq : (r ^ (L + 1) - 1) / (r - 1) = (1 - r ^ (L + 1)) / (1 - r) := by
          have h1 : r - 1 ≠ 0 := by linarith
          have h2 : 1 - r ≠ 0 := by linarith
          field_simp [h1, h2]; ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hr_pos) (L + 1)]) (by linarith)
      dsimp only [C_lg1]
      calc
        2 * (4 : ℝ) ^ d * (∑ c₄ ∈ Large4, (B / ‖ι (c₄ : K)‖ ^ ((3 : ℝ) / 2)) ^ d)
            ≤ 2 * (4 : ℝ) ^ d * ((6 : ℝ) ^ d * B ^ ((5 : ℝ) * (d : ℝ) / 6) *
              ∑ j ∈ Finset.range (L + 1), r ^ j) :=
          mul_le_mul_of_nonneg_left hsum_shells (by positivity)
        _ ≤ 2 * (4 : ℝ) ^ d * ((6 : ℝ) ^ d * B ^ ((5 : ℝ) * (d : ℝ) / 6) * (1 / (1 - r))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (by positivity)) (by positivity)
        _ = 2 * (4 : ℝ) ^ d * (6 : ℝ) ^ d * (1 / (1 - r)) * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by ring
    linarith
  linarith

/-! ### Section 2: Ideal Valuation, Inf-Sup Norm Identity, and Local Congruence Bounds -/

/-- Exact `p`-adic ideal valuation `v_p(I) = Multiset.count p (normalizedFactors I)`. -/
noncomputable def vP {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p.asIdeal (normalizedFactors I)

lemma normalizedFactors_prime_pow {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    normalizedFactors (p.asIdeal ^ n) = Multiset.replicate n p.asIdeal := by
  have hpr : Prime p.asIdeal := Ideal.prime_of_isPrime p.ne_bot p.isPrime
  rw [normalizedFactors_pow, normalizedFactors_irreducible hpr.irreducible]
  have hnorm : normalize p.asIdeal = p.asIdeal := associated_iff_eq.mp (normalize_associated p.asIdeal)
  rw [hnorm, Multiset.nsmul_singleton]

lemma le_pow_iff_le_vP {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (n : ℕ) :
    I ≤ p.asIdeal ^ n ↔ n ≤ vP p I := by
  have hpn_ne : p.asIdeal ^ n ≠ ⊥ := pow_ne_zero n p.ne_bot
  rw [← Ideal.dvd_iff_le,
    dvd_iff_normalizedFactors_le_normalizedFactors hpn_ne hI,
    normalizedFactors_prime_pow, Multiset.le_iff_count]
  constructor
  · intro h
    have h1 := h p.asIdeal
    rw [Multiset.count_replicate_self] at h1
    exact h1
  · intro hn q
    by_cases hq : q = p.asIdeal
    · rw [hq, Multiset.count_replicate_self]; exact hn
    · rw [Multiset.count_replicate, if_neg (Ne.symm hq)]; exact Nat.zero_le _

lemma mem_pow_iff_le_vP_span {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0) (n : ℕ) :
    x ∈ p.asIdeal ^ n ↔ n ≤ vP p (Ideal.span ({x} : Set (𝓞 K))) := by
  have h1 : x ∈ p.asIdeal ^ n ↔ Ideal.span ({x} : Set (𝓞 K)) ≤ p.asIdeal ^ n := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; rfl
  rw [h1]
  exact le_pow_iff_le_vP p (mt Ideal.span_singleton_eq_bot.mp hx) n

lemma vP_mul {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    vP p (I * J) = vP p I + vP p J := by
  unfold vP
  rw [normalizedFactors_mul hI hJ, Multiset.count_add]

lemma vP_pow {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (n : ℕ) :
    vP p (I ^ n) = n * vP p I := by
  induction n with
  | zero =>
    unfold vP
    rw [pow_zero, Ideal.one_eq_top]
    have : normalizedFactors (⊤ : Ideal (𝓞 K)) = 0 := by
      rw [← Ideal.one_eq_top]; exact normalizedFactors_one
    simp [this]
  | succ m ih =>
    rw [pow_succ, vP_mul p (pow_ne_zero m hI) hI, ih, Nat.succ_mul]

lemma vP_sup {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    vP p (I ⊔ J) = min (vP p I) (vP p J) := by
  have hsup_ne : I ⊔ J ≠ ⊥ := fun h => hI (le_bot_iff.mp (le_sup_left.trans h.le))
  apply le_antisymm
  · rw [le_min_iff]
    exact ⟨(le_pow_iff_le_vP p hI _).mp (le_sup_left.trans ((le_pow_iff_le_vP p hsup_ne _).mpr le_rfl)),
           (le_pow_iff_le_vP p hJ _).mp (le_sup_right.trans ((le_pow_iff_le_vP p hsup_ne _).mpr le_rfl))⟩
  · rw [← le_pow_iff_le_vP p hsup_ne, sup_le_iff]
    exact ⟨(le_pow_iff_le_vP p hI _).mpr (min_le_left _ _),
           (le_pow_iff_le_vP p hJ _).mpr (min_le_right _ _)⟩

/-- For any two nonzero ideals `A, B`, `N(A ⊔ B) * N(A ⊓ B) = N(A) * N(B)`. -/
lemma ideal_absNorm_sup_mul_inf {K : Type} [Field K] [NumberField K]
    {A B : Ideal (𝓞 K)} (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    Ideal.absNorm (A ⊔ B) * Ideal.absNorm (A ⊓ B) = Ideal.absNorm A * Ideal.absNorm B := by
  classical
  have hsup_ne : A ⊔ B ≠ ⊥ := fun h => hA (le_bot_iff.mp (le_sup_left.trans h.le))
  have hinf_ne : A ⊓ B ≠ ⊥ := by
    have hmul_ne : A * B ≠ ⊥ := mul_ne_zero hA hB
    intro h0; exact hmul_ne (le_bot_iff.mp (Ideal.mul_le_inf.trans h0.le))
  have mkFin : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → Finite (𝓞 K ⧸ I) := fun I hI => by
    apply Nat.finite_of_card_ne_zero
    change Submodule.cardQuot I ≠ 0
    rw [← Ideal.absNorm_apply]; exact mt Ideal.absNorm_eq_zero_iff.mp hI
  have hfinA := mkFin A hA
  have hfinB := mkFin B hB
  have hfinS := mkFin (A ⊔ B) hsup_ne
  have hfinI := mkFin (A ⊓ B) hinf_ne
  letI : Fintype (𝓞 K ⧸ A) := Fintype.ofFinite _
  letI : Fintype (𝓞 K ⧸ B) := Fintype.ofFinite _
  letI : Fintype (𝓞 K ⧸ (A ⊔ B)) := Fintype.ofFinite _
  letI : Fintype (𝓞 K ⧸ (A ⊓ B)) := Fintype.ofFinite _
  let πA : 𝓞 K ⧸ A →+* 𝓞 K ⧸ (A ⊔ B) := Ideal.Quotient.factor le_sup_left
  let πB : 𝓞 K ⧸ B →+* 𝓞 K ⧸ (A ⊔ B) := Ideal.Quotient.factor le_sup_right
  let φ : (𝓞 K ⧸ A) × (𝓞 K ⧸ B) → 𝓞 K ⧸ (A ⊔ B) := fun p => πA p.1 - πB p.2
  -- Every fiber of `φ` has cardinality equal to `Fintype.card (𝓞 K ⧸ (A ⊓ B))`
  let ιInf : 𝓞 K ⧸ (A ⊓ B) → (𝓞 K ⧸ A) × (𝓞 K ⧸ B) :=
    fun z => (Ideal.Quotient.factor inf_le_left z, Ideal.Quotient.factor inf_le_right z)
  have hι_inj : Function.Injective ιInf := by
    intro z₁ z₂ h
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
    have h1 : Ideal.Quotient.mk A x₁ = Ideal.Quotient.mk A x₂ := congrArg Prod.fst h
    have h2 : Ideal.Quotient.mk B x₁ = Ideal.Quotient.mk B x₂ := congrArg Prod.snd h
    rw [Ideal.Quotient.eq] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  have hker_eq : ∀ y : 𝓞 K ⧸ (A ⊔ B),
      (Finset.univ.filter (fun p : (𝓞 K ⧸ A) × (𝓞 K ⧸ B) => φ p = y)).card =
      Fintype.card (𝓞 K ⧸ (A ⊓ B)) := by
    intro y
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective y
    let p₀ : (𝓞 K ⧸ A) × (𝓞 K ⧸ B) := (Ideal.Quotient.mk A r₀, 0)
    have hp₀ : φ p₀ = Ideal.Quotient.mk (A ⊔ B) r₀ := by
      dsimp only [φ, p₀, πA, πB]; simp
    symm
    refine Finset.card_bij (fun z _ => (ιInf z).1 + p₀.1 |> fun u => (u, (ιInf z).2 + p₀.2)) ?_ ?_ ?_
    · intro z _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      dsimp only [φ, ιInf, p₀, πA, πB]
      simp only [Ideal.Quotient.factor_mk, map_add, add_zero, map_zero, sub_zero]
      ring
    · intro z₁ _ z₂ _ h
      have h1 : (ιInf z₁).1 = (ιInf z₂).1 := add_right_cancel (congrArg Prod.fst h)
      have h2 : (ιInf z₁).2 = (ιInf z₂).2 := add_right_cancel (congrArg Prod.snd h)
      exact hι_inj (Prod.ext h1 h2)
    · intro ⟨a, b⟩ hab
      have hφ := (Finset.mem_filter.mp hab).2
      obtain ⟨xa, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨xb, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hdiff : (xa - r₀) - xb ∈ A ⊔ B := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : Ideal.Quotient.mk (A ⊔ B) xa - Ideal.Quotient.mk (A ⊔ B) xb =
            Ideal.Quotient.mk (A ⊔ B) r₀ := hφ
        rw [map_sub, map_sub, sub_right_comm, h1, sub_self]
      rcases Submodule.mem_sup.mp hdiff with ⟨uA, huA, uB, huB, heq⟩
      let x : 𝓞 K := xb + uB
      refine ⟨Ideal.Quotient.mk (A ⊓ B) x, Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · change Ideal.Quotient.mk A x + Ideal.Quotient.mk A r₀ = Ideal.Quotient.mk A xa
        rw [← map_add, Ideal.Quotient.eq]
        have : (xb + uB + r₀) - xa = -uA := by linear_combination heq
        rw [this]; exact Submodule.neg_mem A huA
      · change Ideal.Quotient.mk B x + 0 = Ideal.Quotient.mk B xb
        rw [add_zero, Ideal.Quotient.eq]
        have : (xb + uB) - xb = uB := by ring
        rw [this]; exact huB
  have hcard_eq : Fintype.card (𝓞 K ⧸ A) * Fintype.card (𝓞 K ⧸ B) =
      Fintype.card (𝓞 K ⧸ (A ⊔ B)) * Fintype.card (𝓞 K ⧸ (A ⊓ B)) := by
    calc
      Fintype.card (𝓞 K ⧸ A) * Fintype.card (𝓞 K ⧸ B)
          = (Finset.univ : Finset ((𝓞 K ⧸ A) × (𝓞 K ⧸ B))).card := (Fintype.card_prod _ _).symm
      _ = ∑ y : 𝓞 K ⧸ (A ⊔ B), (Finset.univ.filter (fun p => φ p = y)).card :=
          Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      _ = ∑ _y : 𝓞 K ⧸ (A ⊔ B), Fintype.card (𝓞 K ⧸ (A ⊓ B)) := Finset.sum_congr rfl fun y _ => hker_eq y
      _ = Fintype.card (𝓞 K ⧸ (A ⊔ B)) * Fintype.card (𝓞 K ⧸ (A ⊓ B)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hnorm_card : ∀ (I : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ I)], Ideal.absNorm I = Fintype.card (𝓞 K ⧸ I) := by
    intro I _
    rw [← Nat.card_eq_fintype_card]; exact Ideal.absNorm_apply I
  rw [hnorm_card (A ⊔ B), hnorm_card (A ⊓ B), hnorm_card A, hnorm_card B, hcard_eq]

/-- Local uniformizer property modulo `p^e`: for every `p : HeightOneSpectrum (𝓞 K)` there exists
`π ∈ p \ p^2` such that for all `a ≤ e`, every `x ∈ p^a` can be written `x ≡ π^a * η (mod p^e)`
and `π^a * r ∈ p^e ↔ r ∈ p^(e - a)`. -/
lemma exists_uniformizer_mod_pow {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) :
    ∃ π : 𝓞 K, π ≠ 0 ∧ π ∈ p.asIdeal ∧ vP p (Ideal.span ({π} : Set (𝓞 K))) = 1 ∧
      (∀ (a e : ℕ), a ≤ e → ∀ x ∈ p.asIdeal ^ a, ∃ η : 𝓞 K, x - π ^ a * η ∈ p.asIdeal ^ e) ∧
      (∀ (a e : ℕ) (r : 𝓞 K), π ^ a * r ∈ p.asIdeal ^ e ↔ r ∈ p.asIdeal ^ (e - a)) := by
  classical
  have hlt : p.asIdeal ^ 2 < p.asIdeal := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) fun heq => ?_
    have hnorm := congrArg Ideal.absNorm heq
    rw [map_pow] at hnorm
    have hq_gt1 : 1 < Ideal.absNorm p.asIdeal := by
      have hpos : 0 < Ideal.absNorm p.asIdeal :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
      have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := fun h1 =>
        p.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
      omega
    nlinarith
  obtain ⟨π, hπ_mem, hπ_not2⟩ := SetLike.exists_of_lt hlt
  have hπ_ne : π ≠ 0 := fun h0 => hπ_not2 (h0 ▸ Ideal.zero_mem _)
  have hπ_val : vP p (Ideal.span ({π} : Set (𝓞 K))) = 1 := by
    have hge1 : 1 ≤ vP p (Ideal.span ({π} : Set (𝓞 K))) :=
      (mem_pow_iff_le_vP_span p hπ_ne 1).mp (by simpa using hπ_mem)
    have hlt2 : ¬ 2 ≤ vP p (Ideal.span ({π} : Set (𝓞 K))) :=
      mt (mem_pow_iff_le_vP_span p hπ_ne 2).mpr hπ_not2
    omega
  refine ⟨π, hπ_ne, hπ_mem, hπ_val, ?_, ?_⟩
  · intro a e hae x hx
    -- Show `Ideal.span {π^a} ⊔ p^e = p^a`
    have hsup : Ideal.span ({π ^ a} : Set (𝓞 K)) ⊔ p.asIdeal ^ e = p.asIdeal ^ a := by
      have hle : Ideal.span ({π ^ a} : Set (𝓞 K)) ⊔ p.asIdeal ^ e ≤ p.asIdeal ^ a := by
        rw [sup_le_iff]
        exact ⟨Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.pow_mem_pow hπ_mem a)),
               Ideal.pow_le_pow_right hae⟩
      have hge : p.asIdeal ^ a ≤ Ideal.span ({π ^ a} : Set (𝓞 K)) ⊔ p.asIdeal ^ e := by
        have hsp_ne : Ideal.span ({π ^ a} : Set (𝓞 K)) ≠ ⊥ :=
          mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero a hπ_ne)
        have hpe_ne : p.asIdeal ^ e ≠ ⊥ := pow_ne_zero e p.ne_bot
        have hsup_ne : Ideal.span ({π ^ a} : Set (𝓞 K)) ⊔ p.asIdeal ^ e ≠ ⊥ :=
          fun h => hpe_ne (le_bot_iff.mp (le_sup_right.trans h.le))
        rw [← Ideal.dvd_iff_le,
          dvd_iff_normalizedFactors_le_normalizedFactors hsup_ne (pow_ne_zero a p.ne_bot),
          normalizedFactors_prime_pow, Multiset.le_iff_count]
        intro q
        by_cases hq : q = p.asIdeal
        · rw [hq, Multiset.count_replicate_self]
          change vP p (Ideal.span ({π ^ a} : Set (𝓞 K)) ⊔ p.asIdeal ^ e) ≤ a
          rw [vP_sup p hsp_ne hpe_ne, ← Ideal.span_singleton_pow,
            vP_pow p (mt Ideal.span_singleton_eq_bot.mp hπ_ne), hπ_val, mul_one]
          exact min_le_left a _
        · rw [Multiset.count_replicate, if_neg (Ne.symm hq)]
          -- Since `p^e ≤ span {π^a} ⊔ p^e`, `normalizedFactors (sup) ≤ normalizedFactors (p^e) = replicate e p`
          have hdvd_pe : Ideal.span ({π ^ a} : Set (𝓞 K)) ⊔ p.asIdeal ^ e ∣ p.asIdeal ^ e :=
            Ideal.dvd_iff_le.mpr le_sup_right
          have hle_nf := (dvd_iff_normalizedFactors_le_normalizedFactors hsup_ne hpe_ne).mp hdvd_pe
          have hc := Multiset.count_le_of_le q hle_nf
          rw [normalizedFactors_prime_pow, Multiset.count_replicate, if_neg (Ne.symm hq)] at hc
          exact hc
      exact le_antisymm hle hge
    rw [← hsup] at hx
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, hyz⟩
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨η, rfl⟩
    refine ⟨η, ?_⟩
    have hsub : x - π ^ a * η = z := by linear_combination -hyz
    rw [hsub]; exact hz
  · intro a e r
    by_cases hr : r = 0
    · simp [hr]
    have hπa_ne : π ^ a ≠ 0 := pow_ne_zero a hπ_ne
    rw [mem_pow_iff_le_vP_span p (mul_ne_zero hπa_ne hr) e,
      mem_pow_iff_le_vP_span p hr (e - a),
      ← Ideal.span_singleton_mul_span_singleton,
      vP_mul p (mt Ideal.span_singleton_eq_bot.mp hπa_ne) (mt Ideal.span_singleton_eq_bot.mp hr),
      ← Ideal.span_singleton_pow, vP_pow p (mt Ideal.span_singleton_eq_bot.mp hπ_ne),
      hπ_val, mul_one]
    omega

/-- Quotient fiber size of `𝓞 K ⧸ p^e → 𝓞 K ⧸ p^m` for `m ≤ e` is `N(p)^(e - m)`. -/
lemma card_quot_pow_fiber {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) {m e : ℕ} (hme : m ≤ e) (c : 𝓞 K ⧸ p.asIdeal ^ m) :
    Nat.card {x : 𝓞 K ⧸ p.asIdeal ^ e // Ideal.Quotient.factor (Ideal.pow_le_pow_right hme) x = c} =
      Ideal.absNorm p.asIdeal ^ (e - m) := by
  classical
  have mkFin : ∀ n : ℕ, Finite (𝓞 K ⧸ p.asIdeal ^ n) := fun n => by
    apply Nat.finite_of_card_ne_zero
    change Submodule.cardQuot (p.asIdeal ^ n) ≠ 0
    rw [← Ideal.absNorm_apply, map_pow]
    exact pow_ne_zero n (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
  have hfe := mkFin e
  have hfm := mkFin m
  letI : Fintype (𝓞 K ⧸ p.asIdeal ^ e) := Fintype.ofFinite _
  letI : Fintype (𝓞 K ⧸ p.asIdeal ^ m) := Fintype.ofFinite _
  let π : 𝓞 K ⧸ p.asIdeal ^ e →+* 𝓞 K ⧸ p.asIdeal ^ m :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hme)
  have hsurj : Function.Surjective π := Ideal.Quotient.factor_surjective _
  have hfib_eq : ∀ y : 𝓞 K ⧸ p.asIdeal ^ m,
      (Finset.univ.filter (fun x : 𝓞 K ⧸ p.asIdeal ^ e => π x = y)).card =
      (Finset.univ.filter (fun x : 𝓞 K ⧸ p.asIdeal ^ e => π x = c)).card := by
    intro y
    obtain ⟨x_y, rfl⟩ := hsurj y
    obtain ⟨x_c, hxc⟩ := hsurj c
    refine Finset.card_bij (fun x _ => x - x_y + x_c) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [map_add, map_sub, hx.2, sub_self, zero_add, hxc]⟩
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp (add_right_cancel h)
    · intro z hz
      refine ⟨z - x_c + x_y, ?_, by ring⟩
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ _, by rw [map_add, map_sub, hz.2, hxc, sub_self, zero_add]⟩
  have hmul : Fintype.card (𝓞 K ⧸ p.asIdeal ^ e) =
      (Finset.univ.filter (fun x : 𝓞 K ⧸ p.asIdeal ^ e => π x = c)).card *
      Fintype.card (𝓞 K ⧸ p.asIdeal ^ m) := by
    calc
      Fintype.card (𝓞 K ⧸ p.asIdeal ^ e) = (Finset.univ : Finset (𝓞 K ⧸ p.asIdeal ^ e)).card := rfl
      _ = ∑ y : 𝓞 K ⧸ p.asIdeal ^ m, (Finset.univ.filter (fun x => π x = y)).card :=
          Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      _ = ∑ _y : 𝓞 K ⧸ p.asIdeal ^ m, (Finset.univ.filter (fun x => π x = c)).card :=
          Finset.sum_congr rfl fun y _ => hfib_eq y
      _ = (Finset.univ.filter (fun x => π x = c)).card * Fintype.card (𝓞 K ⧸ p.asIdeal ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hc1 : Fintype.card (𝓞 K ⧸ p.asIdeal ^ e) = Ideal.absNorm p.asIdeal ^ e := by
    rw [← Nat.card_eq_fintype_card]; change Submodule.cardQuot _ = _; rw [← Ideal.absNorm_apply, map_pow]
  have hc2 : Fintype.card (𝓞 K ⧸ p.asIdeal ^ m) = Ideal.absNorm p.asIdeal ^ m := by
    rw [← Nat.card_eq_fintype_card]; change Submodule.cardQuot _ = _; rw [← Ideal.absNorm_apply, map_pow]
  rw [hc1, hc2] at hmul
  have hqe : Ideal.absNorm p.asIdeal ^ e = Ideal.absNorm p.asIdeal ^ (e - m) * Ideal.absNorm p.asIdeal ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hme]
  rw [hqe] at hmul
  have hqpos : 0 < Ideal.absNorm p.asIdeal ^ m :=
    pow_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)) m
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Nat.eq_of_mul_eq_mul_right hqpos hmul.symm

open Classical in
/-- Prime-power fourth-root bound (Step 4(1), local factor):
if `v_p(s) ≤ 4a` (when `2e > 4a`), then the number of `ξ ∈ 𝓞 K ⧸ p^(2e)` with `ξ ∈ p^a` and
`ξ^4 ≡ s (mod p^(2e))` is at most `N(p)^(4a) * C_p(4)`. -/
lemma count_fourth_roots_prime_pow {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (a e : ℕ) (he : 1 ≤ e) (s : 𝓞 K) (hs : s ≠ 0)
    (hmin : min (vP p (Ideal.span ({s} : Set (𝓞 K)))) (2 * e) ≤ 4 * a) :
    let q := Ideal.absNorm p.asIdeal
    let C4p := if (4 : 𝓞 K) ∈ p.asIdeal then
      q ^ (2 * ((Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span ({(4 : 𝓞 K)} : Set (𝓞 K)))).factors) + 1) else 4
    Nat.card {ξ : 𝓞 K ⧸ p.asIdeal ^ (2 * e) //
      ξ ^ 4 = Ideal.Quotient.mk (p.asIdeal ^ (2 * e)) s ∧
      ∃ r : 𝓞 K, Ideal.Quotient.mk (p.asIdeal ^ (2 * e)) r = ξ ∧ r ∈ p.asIdeal ^ a} ≤
      q ^ (4 * a) * C4p := by
  classical
  intro q C4p
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
  have hC4p_pos : 1 ≤ C4p := by
    dsimp only [C4p]; split_ifs
    · exact Nat.one_le_pow _ _ hq_pos
    · omega
  have hfin2e : Finite (𝓞 K ⧸ p.asIdeal ^ (2 * e)) := by
    apply Nat.finite_of_card_ne_zero
    change Submodule.cardQuot (p.asIdeal ^ (2 * e)) ≠ 0
    rw [← Ideal.absNorm_apply, map_pow]; exact pow_ne_zero _ (ne_of_gt hq_pos)
  by_cases hsmall : 2 * e ≤ 4 * a
  · calc
      Nat.card {ξ : 𝓞 K ⧸ p.asIdeal ^ (2 * e) // _} ≤ Nat.card (𝓞 K ⧸ p.asIdeal ^ (2 * e)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = q ^ (2 * e) := by change Submodule.cardQuot _ = _; rw [← Ideal.absNorm_apply, map_pow]
      _ ≤ q ^ (4 * a) := Nat.pow_le_pow_right hq_pos hsmall
      _ ≤ q ^ (4 * a) * C4p := Nat.le_mul_of_pos_right _ hC4p_pos
  · push Not at hsmall
    -- Here `4a < 2e`, so `v_p(s) ≤ 4a < 2e`. If nonempty, `v_p(s) = 4a` and every solution has `v_p(r) = a`.
    let Sol := {ξ : 𝓞 K ⧸ p.asIdeal ^ (2 * e) //
      ξ ^ 4 = Ideal.Quotient.mk (p.asIdeal ^ (2 * e)) s ∧
      ∃ r : 𝓞 K, Ideal.Quotient.mk (p.asIdeal ^ (2 * e)) r = ξ ∧ r ∈ p.asIdeal ^ a}
    by_cases hne : Nonempty Sol
    · rcases hne with ⟨⟨ξ₀, hξ₀_pow, r₀, hr₀_eq, hr₀_mem⟩⟩
      have hvs_le : vP p (Ideal.span ({s} : Set (𝓞 K))) ≤ 4 * a := by omega
      have hsr₀ : r₀ ^ 4 - s ∈ p.asIdeal ^ (2 * e) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hr₀_eq, hξ₀_pow, sub_self]
      have hr₀4_mem : r₀ ^ 4 ∈ p.asIdeal ^ (4 * a) := by
        simpa only [show 4 * a = a * 4 by ring, pow_mul] using Ideal.pow_mem_pow hr₀_mem 4
      have hs_mem : s ∈ p.asIdeal ^ (4 * a) := by
        have h1 : s = r₀ ^ 4 - (r₀ ^ 4 - s) := by ring
        rw [h1]
        exact Ideal.sub_mem _ hr₀4_mem (Ideal.pow_le_pow_right (le_of_lt hsmall) hsr₀)
      have hvs_eq : vP p (Ideal.span ({s} : Set (𝓞 K))) = 4 * a :=
        le_antisymm hvs_le ((mem_pow_iff_le_vP_span p hs (4 * a)).mp hs_mem)
      obtain ⟨π, hπ_ne, hπ_mem, hπ_val, hπ_div, hπ_cancel⟩ := exists_uniformizer_mod_pow p
      obtain ⟨s', hs'_eq⟩ := hπ_div (4 * a) (2 * e) (le_of_lt hsmall) s hs_mem
      have hs'_not_p : s' ∉ p.asIdeal := by
        intro hs'p
        have hs_mem2 : s ∈ p.asIdeal ^ (4 * a + 1) := by
          have h1 : s = π ^ (4 * a) * s' + (s - π ^ (4 * a) * s') := by ring
          rw [h1]
          refine Ideal.add_mem _ ?_ (Ideal.pow_le_pow_right (by omega) hs'_eq)
          rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ_mem (4 * a)) hs'p
        have := (mem_pow_iff_le_vP_span p hs (4 * a + 1)).mp hs_mem2
        omega
      let m := 2 * e - 4 * a
      have hm_pos : 1 ≤ m := by omega
      have hfin_m : Finite (𝓞 K ⧸ p.asIdeal ^ m) := by
        apply Nat.finite_of_card_ne_zero
        change Submodule.cardQuot (p.asIdeal ^ m) ≠ 0
        rw [← Ideal.absNorm_apply, map_pow]; exact pow_ne_zero _ (ne_of_gt hq_pos)
      -- Helper: any `x ∉ p` is a unit in `𝓞 K ⧸ p^m`!
      have mkUnit_of_not_mem : ∀ x : 𝓞 K, x ∉ p.asIdeal → IsUnit (Ideal.Quotient.mk (p.asIdeal ^ m) x) := by
        intro x hx
        have hcop : IsCoprime (Ideal.span ({x} : Set (𝓞 K))) (p.asIdeal ^ m) := by
          have h1 : IsCoprime (Ideal.span ({x} : Set (𝓞 K))) p.asIdeal := by
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra hne_top
            have hle := p.isMaximal.eq_of_le hne_top le_sup_right
            have hmem : x ∈ Ideal.span ({x} : Set (𝓞 K)) ⊔ p.asIdeal := Ideal.mem_sup_left (Ideal.subset_span rfl)
            rw [← hle] at hmem; exact hx hmem
          exact h1.pow_right
        rw [Ideal.isCoprime_iff_exists] at hcop
        rcases hcop with ⟨u, hu, v, hv, huv⟩
        rw [Ideal.mem_span_singleton] at hu
        rcases hu with ⟨c, rfl⟩
        rw [isUnit_iff_exists_inv]
        refine ⟨Ideal.Quotient.mk (p.asIdeal ^ m) c, ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem (I := p.asIdeal ^ m)] at hv
        have h1 : Ideal.Quotient.mk (p.asIdeal ^ m) (x * c) + Ideal.Quotient.mk (p.asIdeal ^ m) v = 1 := by
          rw [← map_add, huv, map_one]
        rw [hv, add_zero] at h1
        rwa [map_mul] at h1
      let u_s : (𝓞 K ⧸ p.asIdeal ^ m)ˣ := (mkUnit_of_not_mem s' hs'_not_p).unit
      -- For every `ξ ∈ Sol`, lift `r ∈ p^a` to `η` with `r - π^a η ∈ p^(2e)`, so `η^4 ≡ s' (mod p^m)`!
      let SolU := {u : (𝓞 K ⧸ p.asIdeal ^ m)ˣ // u ^ 4 = u_s}
      have hchoose_eta : ∀ ξ : Sol, ∃ η : 𝓞 K,
          Ideal.Quotient.mk (p.asIdeal ^ (2 * e)) (π ^ a * η) = ξ.1 ∧
          η ∉ p.asIdeal ∧
          (Ideal.Quotient.mk (p.asIdeal ^ m) η) ^ 4 = Ideal.Quotient.mk (p.asIdeal ^ m) s' := by
        intro ⟨ξ, hξ_pow, r, hr_eq, hr_mem⟩
        obtain ⟨η, hη_sub⟩ := hπ_div a (2 * e) (by omega) r hr_mem
        have hmk_eq : Ideal.Quotient.mk (p.asIdeal ^ (2 * e)) (π ^ a * η) = ξ := by
          rw [← hr_eq]; symm; exact Ideal.Quotient.eq.mpr hη_sub
        have hpow_mem : π ^ (4 * a) * (η ^ 4 - s') ∈ p.asIdeal ^ (2 * e) := by
          have h1 : (π ^ a * η) ^ 4 - s ∈ p.asIdeal ^ (2 * e) := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hmk_eq, hξ_pow, sub_self]
          have h2 : π ^ (4 * a) * (η ^ 4 - s') = ((π ^ a * η) ^ 4 - s) + (s - π ^ (4 * a) * s') := by
            rw [mul_pow, ← pow_mul, show a * 4 = 4 * a by ring]; ring
          rw [h2]; exact Ideal.add_mem _ h1 hs'_eq
        have hη4_s' : η ^ 4 - s' ∈ p.asIdeal ^ m := (hπ_cancel (4 * a) (2 * e) (η ^ 4 - s')).mp hpow_mem
        have hη_not_p : η ∉ p.asIdeal := by
          intro hηp
          have hη4_p : η ^ 4 ∈ p.asIdeal := Ideal.pow_mem_of_mem p.asIdeal hηp 4 (by omega)
          have hdiff_p : η ^ 4 - s' ∈ p.asIdeal := Ideal.pow_le_self (by omega) hη4_s'
          have hs'eq : s' = η ^ 4 - (η ^ 4 - s') := by ring
          exact hs'_not_p (hs'eq ▸ Ideal.sub_mem _ hη4_p hdiff_p)
        refine ⟨η, hmk_eq, hη_not_p, ?_⟩
        rw [← map_pow]; exact Ideal.Quotient.eq.mpr hη4_s'
      choose etaOf heta_eq heta_notp heta_pow using hchoose_eta
      let toU : Sol → SolU := fun ξ =>
        ⟨(mkUnit_of_not_mem (etaOf ξ) (heta_notp ξ)).unit, by
          apply Units.ext
          change (Ideal.Quotient.mk (p.asIdeal ^ m) (etaOf ξ)) ^ 4 = Ideal.Quotient.mk (p.asIdeal ^ m) s'
          exact heta_pow ξ⟩
      -- Each fiber of `toU` has size `≤ q ^ (3a)`: if `toU ξ₁ = toU ξ₂`, then `η₁ - η₂ ∈ p^m`,
      -- so `π^a η₁ - π^a η₂ ∈ p^(m + a) = p^(2e - 3a)`!
      let m' := 2 * e - 3 * a
      have hm'_le : m' ≤ 2 * e := Nat.sub_le _ _
      let π_m' : 𝓞 K ⧸ p.asIdeal ^ (2 * e) →+* 𝓞 K ⧸ p.asIdeal ^ m' :=
        Ideal.Quotient.factor (Ideal.pow_le_pow_right hm'_le)
      letI : Fintype Sol := Fintype.ofFinite _
      letI : Fintype SolU := Fintype.ofFinite _
      have hfib_le : ∀ u : SolU, (Finset.univ.filter (fun ξ : Sol => toU ξ = u)).card ≤ q ^ (3 * a) := by
        intro u
        by_cases hne_u : (Finset.univ.filter (fun ξ : Sol => toU ξ = u)).Nonempty
        · rcases hne_u with ⟨ξ₁, hξ₁⟩
          have hξ₁_u : toU ξ₁ = u := (Finset.mem_filter.mp hξ₁).2
          have hsame : ∀ ξ ∈ Finset.univ.filter (fun ξ : Sol => toU ξ = u),
              π_m' ξ.1 = π_m' ξ₁.1 := by
            intro ξ hξ
            have hξ_u : toU ξ = u := (Finset.mem_filter.mp hξ).2
            have heta_mod : Ideal.Quotient.mk (p.asIdeal ^ m) (etaOf ξ) =
                Ideal.Quotient.mk (p.asIdeal ^ m) (etaOf ξ₁) :=
              congrArg (fun w : SolU => w.1.1) (hξ_u.trans hξ₁_u.symm)
            have hdiff_m : etaOf ξ - etaOf ξ₁ ∈ p.asIdeal ^ m := Ideal.Quotient.eq.mp heta_mod
            have hmul_m' : π ^ a * (etaOf ξ - etaOf ξ₁) ∈ p.asIdeal ^ m' := by
              have : p.asIdeal ^ a * p.asIdeal ^ m = p.asIdeal ^ m' := by
                rw [← pow_add]; congr 1; dsimp only [m, m']; omega
              rw [← this]
              exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ_mem a) hdiff_m
            have h1 : π_m' ξ.1 = Ideal.Quotient.mk (p.asIdeal ^ m') (π ^ a * etaOf ξ) := by
              rw [← heta_eq ξ]; rfl
            have h2 : π_m' ξ₁.1 = Ideal.Quotient.mk (p.asIdeal ^ m') (π ^ a * etaOf ξ₁) := by
              rw [← heta_eq ξ₁]; rfl
            rw [h1, h2, Ideal.Quotient.eq]
            simpa only [mul_sub] using hmul_m'
          have hcard_fib : Nat.card {x : 𝓞 K ⧸ p.asIdeal ^ (2 * e) // π_m' x = π_m' ξ₁.1} = q ^ (3 * a) := by
            have := card_quot_pow_fiber p hm'_le (π_m' ξ₁.1)
            rwa [show 2 * e - m' = 3 * a by dsimp only [m']; omega] at this
          rw [← hcard_fib]
          have hcard_eq : (Finset.univ.filter (fun ξ : Sol => toU ξ = u)).card =
              Nat.card {ξ : Sol // toU ξ = u} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hcard_eq]
          refine Nat.card_le_card_of_injective
            (fun ξ : {ξ : Sol // toU ξ = u} =>
              (⟨ξ.1.1, hsame ξ.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ξ.2⟩)⟩ :
                {x : 𝓞 K ⧸ p.asIdeal ^ (2 * e) // π_m' x = π_m' ξ₁.1})) ?_
          intro x y hxy
          dsimp only at hxy
          exact Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_u, Finset.card_empty]; exact Nat.zero_le _
      have hSolU_le : Fintype.card SolU ≤ C4p := by
        rw [← Nat.card_eq_fintype_card]
        have h1 : Nat.card SolU ≤ Nat.card {u : (𝓞 K ⧸ p.asIdeal ^ m)ˣ // u ^ 4 = 1} := by
          refine Nat.card_le_card_of_injective
            (fun u : SolU => (⟨u.1 * (toU ⟨ξ₀, hξ₀_pow, r₀, hr₀_eq, hr₀_mem⟩).1⁻¹, by
              rw [mul_pow, inv_pow, u.2, (toU ⟨ξ₀, hξ₀_pow, r₀, hr₀_eq, hr₀_mem⟩).2, mul_inv_cancel]⟩ :
              {u : (𝓞 K ⧸ p.asIdeal ^ m)ˣ // u ^ 4 = 1})) ?_
          intro x y hxy
          exact Subtype.ext (mul_right_cancel (congrArg Subtype.val hxy))
        exact h1.trans (card_units_pow_eq_one_prime_pow p 4 m (by norm_num) hm_pos)
      calc
        Nat.card Sol = (Finset.univ : Finset Sol).card := Nat.card_eq_fintype_card
        _ = ∑ u : SolU, (Finset.univ.filter (fun ξ : Sol => toU ξ = u)).card :=
            Finset.card_eq_sum_card_fiberwise (f := toU) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        _ ≤ ∑ _u : SolU, q ^ (3 * a) := Finset.sum_le_sum fun u _ => hfib_le u
        _ = Fintype.card SolU * q ^ (3 * a) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ C4p * q ^ (3 * a) := Nat.mul_le_mul_right _ hSolU_le
        _ ≤ C4p * q ^ (4 * a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq_pos (by omega))
        _ = q ^ (4 * a) * C4p := mul_comm _ _
    · haveI : IsEmpty Sol := not_nonempty_iff.mp hne
      simp

open Classical in
/-- Prime-power square-root bound (Step 4(2), local factor):
the number of `r ∈ 𝓞 K ⧸ p^e` with `3 r^2 ≡ -s (mod p^e)` is at most
`q ^ v_p(3) * C2p * q ^ (min(e, v_p(s)) / 2)`. -/
lemma count_sq_roots_prime_pow {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (e : ℕ) (he : 1 ≤ e) (s : 𝓞 K) (hs : s ≠ 0) :
    let q := Ideal.absNorm p.asIdeal
    let t3 := vP p (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)))
    let C2p := if (2 : 𝓞 K) ∈ p.asIdeal then
      q ^ (2 * ((Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K)))).factors) + 1) else 2
    let j := min e (vP p (Ideal.span ({s} : Set (𝓞 K)))) / 2
    Nat.card {r : 𝓞 K ⧸ p.asIdeal ^ e //
      3 * r ^ 2 = -Ideal.Quotient.mk (p.asIdeal ^ e) s} ≤
      q ^ t3 * C2p * q ^ j := by
  classical
  intro q t3 C2p j
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
  have hC2p_pos : 1 ≤ C2p := by
    dsimp only [C2p]; split_ifs
    · exact Nat.one_le_pow _ _ hq_pos
    · omega
  have h3_ne : (3 : 𝓞 K) ≠ 0 := by norm_num
  have hfin_e : Finite (𝓞 K ⧸ p.asIdeal ^ e) := by
    apply Nat.finite_of_card_ne_zero
    change Submodule.cardQuot (p.asIdeal ^ e) ≠ 0
    rw [← Ideal.absNorm_apply, map_pow]; exact pow_ne_zero _ (ne_of_gt hq_pos)
  let Sol := {r : 𝓞 K ⧸ p.asIdeal ^ e // 3 * r ^ 2 = -Ideal.Quotient.mk (p.asIdeal ^ e) s}
  by_cases hvs_ge : e ≤ vP p (Ideal.span ({s} : Set (𝓞 K)))
  · -- Subcase A: `s ∈ p^e`, so `3 r^2 ∈ p^e ⇒ r ∈ p^m` where `m = (e - t3 + 1) / 2`
    let m : ℕ := (e - t3 + 1) / 2
    have hm_le : m ≤ e := by omega
    have hmem_m : ∀ r : Sol, Ideal.Quotient.factor (Ideal.pow_le_pow_right hm_le) r.1 = 0 := by
      intro ⟨r, hr⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      change Ideal.Quotient.mk (p.asIdeal ^ m) x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_cases hx0 : x = 0
      · rw [hx0]; exact Ideal.zero_mem _
      have hs_pe : s ∈ p.asIdeal ^ e := (mem_pow_iff_le_vP_span p hs e).mpr hvs_ge
      have h3x2_pe : (3 : 𝓞 K) * x ^ 2 ∈ p.asIdeal ^ e := by
        have h1 : (3 : 𝓞 K) * x ^ 2 + s ∈ p.asIdeal ^ e := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul, map_pow, map_ofNat, hr, neg_add_cancel]
        have h2 : (3 : 𝓞 K) * x ^ 2 = ((3 : 𝓞 K) * x ^ 2 + s) - s := by ring
        rw [h2]; exact Ideal.sub_mem _ h1 hs_pe
      have hval := (mem_pow_iff_le_vP_span p (mul_ne_zero h3_ne (pow_ne_zero 2 hx0)) e).mp h3x2_pe
      rw [← Ideal.span_singleton_mul_span_singleton,
        vP_mul p (mt Ideal.span_singleton_eq_bot.mp h3_ne) (mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero 2 hx0)),
        ← Ideal.span_singleton_pow, vP_pow p (mt Ideal.span_singleton_eq_bot.mp hx0)] at hval
      exact (mem_pow_iff_le_vP_span p hx0 m).mpr (by dsimp only [m, t3] at hval ⊢; omega)
    have hle_fib : Nat.card Sol ≤ q ^ (e - m) := by
      rw [← card_quot_pow_fiber p hm_le 0]
      refine Nat.card_le_card_of_injective (fun r : Sol => (⟨r.1, hmem_m r⟩ :
        {x : 𝓞 K ⧸ p.asIdeal ^ e // Ideal.Quotient.factor (Ideal.pow_le_pow_right hm_le) x = 0})) ?_
      intro x y hxy; dsimp only at hxy; exact Subtype.ext (Subtype.mk.inj hxy)
    have hexp : e - m ≤ t3 + j := by
      have hj_eq : j = e / 2 := by dsimp only [j]; rw [min_eq_left hvs_ge]
      dsimp only [m]; omega
    calc
      Nat.card Sol ≤ q ^ (e - m) := hle_fib
      _ ≤ q ^ (t3 + j) := Nat.pow_le_pow_right hq_pos hexp
      _ = q ^ t3 * q ^ j := pow_add q t3 j
      _ ≤ q ^ t3 * C2p * q ^ j := by
        rw [mul_assoc, mul_comm C2p, ← mul_assoc]
        exact Nat.le_mul_of_pos_right _ hC2p_pos
  · -- Subcase B: `v := v_p(s) < e`
    push Not at hvs_ge
    set v := vP p (Ideal.span ({s} : Set (𝓞 K)))
    by_cases hne : Nonempty Sol
    · rcases hne with ⟨⟨r₀, hr₀⟩⟩
      obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective r₀
      have h3x0_ne : (3 : 𝓞 K) * x₀ ^ 2 ≠ 0 := by
        intro h0
        have hs_pe : s ∈ p.asIdeal ^ e := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          have h1 : Ideal.Quotient.mk (p.asIdeal ^ e) ((3 : 𝓞 K) * x₀ ^ 2) =
              -Ideal.Quotient.mk (p.asIdeal ^ e) s := by simpa only [map_mul, map_pow, map_ofNat] using hr₀
          rw [h0, map_zero] at h1
          exact neg_eq_zero.mp h1.symm
        exact absurd ((mem_pow_iff_le_vP_span p hs e).mp hs_pe) (by omega)
      have hx0_ne : x₀ ≠ 0 := fun h0 => h3x0_ne (by simp [h0])
      -- `v_p(3 x₀^2) = v`, so `v = t3 + 2 * m` for `m = v_p(x₀) ≤ j`!
      have hv_eq : t3 + 2 * vP p (Ideal.span ({x₀} : Set (𝓞 K))) = v := by
        have hsum_pe : (3 : 𝓞 K) * x₀ ^ 2 + s ∈ p.asIdeal ^ e := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul, map_pow, map_ofNat, hr₀, neg_add_cancel]
        have hval_eq : vP p (Ideal.span ({(3 : 𝓞 K) * x₀ ^ 2} : Set (𝓞 K))) = v := by
          apply le_antisymm
          · by_contra hgt; push Not at hgt
            have h1 : (3 : 𝓞 K) * x₀ ^ 2 ∈ p.asIdeal ^ (v + 1) :=
              (mem_pow_iff_le_vP_span p h3x0_ne (v + 1)).mpr hgt
            have h2 : s ∈ p.asIdeal ^ (v + 1) := by
              have : s = ((3 : 𝓞 K) * x₀ ^ 2 + s) - (3 : 𝓞 K) * x₀ ^ 2 := by ring
              rw [this]; exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) hsum_pe) h1
            have := (mem_pow_iff_le_vP_span p hs (v + 1)).mp h2
            omega
          · have h1 : s ∈ p.asIdeal ^ v := (mem_pow_iff_le_vP_span p hs v).mpr le_rfl
            have h2 : (3 : 𝓞 K) * x₀ ^ 2 ∈ p.asIdeal ^ v := by
              have : (3 : 𝓞 K) * x₀ ^ 2 = ((3 : 𝓞 K) * x₀ ^ 2 + s) - s := by ring
              rw [this]; exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (le_of_lt hvs_ge) hsum_pe) h1
            exact (mem_pow_iff_le_vP_span p h3x0_ne v).mp h2
        rw [← Ideal.span_singleton_mul_span_singleton,
          vP_mul p (mt Ideal.span_singleton_eq_bot.mp h3_ne) (mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero 2 hx0_ne)),
          ← Ideal.span_singleton_pow, vP_pow p (mt Ideal.span_singleton_eq_bot.mp hx0_ne)] at hval_eq
        exact hval_eq
      set m := vP p (Ideal.span ({x₀} : Set (𝓞 K)))
      have hm_le_j : m ≤ j := by
        have hj_eq : j = v / 2 := by dsimp only [j]; rw [min_eq_right (le_of_lt hvs_ge)]
        omega
      -- Uniformizer factorization mod `p^e`: `3 = π^t3 * u3`, `-s = π^v * us`, `r = π^m * η`
      obtain ⟨π, hπ_ne, hπ_mem, hπ_val, hπ_div, hπ_cancel⟩ := exists_uniformizer_mod_pow p
      have h3_mem : (3 : 𝓞 K) ∈ p.asIdeal ^ t3 := (mem_pow_iff_le_vP_span p h3_ne t3).mpr le_rfl
      have hns_mem : -s ∈ p.asIdeal ^ v :=
        Submodule.neg_mem _ ((mem_pow_iff_le_vP_span p hs v).mpr le_rfl)
      obtain ⟨u3, hu3_eq⟩ := hπ_div t3 e (by omega) 3 h3_mem
      obtain ⟨us, hus_eq⟩ := hπ_div v e (le_of_lt hvs_ge) (-s) hns_mem
      have hu3_notp : u3 ∉ p.asIdeal := by
        intro hp
        have h1 : (3 : 𝓞 K) ∈ p.asIdeal ^ (t3 + 1) := by
          have : (3 : 𝓞 K) = π ^ t3 * u3 + ((3 : 𝓞 K) - π ^ t3 * u3) := by ring
          rw [this]; refine Ideal.add_mem _ ?_ (Ideal.pow_le_pow_right (by omega) hu3_eq)
          rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ_mem t3) hp
        have := (mem_pow_iff_le_vP_span p h3_ne (t3 + 1)).mp h1
        omega
      have hus_notp : us ∉ p.asIdeal := by
        intro hp
        have h1 : -s ∈ p.asIdeal ^ (v + 1) := by
          have : -s = π ^ v * us + (-s - π ^ v * us) := by ring
          rw [this]; refine Ideal.add_mem _ ?_ (Ideal.pow_le_pow_right (by omega) hus_eq)
          rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ_mem v) hp
        have h2 : s ∈ p.asIdeal ^ (v + 1) := by simpa using Submodule.neg_mem _ h1
        have := (mem_pow_iff_le_vP_span p hs (v + 1)).mp h2
        omega
      let k := e - v
      have hk_pos : 1 ≤ k := by omega
      have hfin_k : Finite (𝓞 K ⧸ p.asIdeal ^ k) := by
        apply Nat.finite_of_card_ne_zero
        change Submodule.cardQuot (p.asIdeal ^ k) ≠ 0
        rw [← Ideal.absNorm_apply, map_pow]; exact pow_ne_zero _ (ne_of_gt hq_pos)
      have mkUnit : ∀ x : 𝓞 K, x ∉ p.asIdeal → IsUnit (Ideal.Quotient.mk (p.asIdeal ^ k) x) := by
        intro x hx
        have hcop : IsCoprime (Ideal.span ({x} : Set (𝓞 K))) (p.asIdeal ^ k) := by
          have h1 : IsCoprime (Ideal.span ({x} : Set (𝓞 K))) p.asIdeal := by
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra hne_top
            have hle := p.isMaximal.eq_of_le hne_top le_sup_right
            have hmem : x ∈ Ideal.span ({x} : Set (𝓞 K)) ⊔ p.asIdeal := Ideal.mem_sup_left (Ideal.subset_span rfl)
            rw [← hle] at hmem; exact hx hmem
          exact h1.pow_right
        rw [Ideal.isCoprime_iff_exists] at hcop
        rcases hcop with ⟨u, hu, w, hw, huw⟩
        rw [Ideal.mem_span_singleton] at hu
        rcases hu with ⟨c, rfl⟩
        rw [isUnit_iff_exists_inv]
        refine ⟨Ideal.Quotient.mk (p.asIdeal ^ k) c, ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem (I := p.asIdeal ^ k)] at hw
        have h1 : Ideal.Quotient.mk (p.asIdeal ^ k) (x * c) + Ideal.Quotient.mk (p.asIdeal ^ k) w = 1 := by
          rw [← map_add, huw, map_one]
        rw [hw, add_zero] at h1
        rwa [map_mul] at h1
      let u3U : (𝓞 K ⧸ p.asIdeal ^ k)ˣ := (mkUnit u3 hu3_notp).unit
      let usU : (𝓞 K ⧸ p.asIdeal ^ k)ˣ := (mkUnit us hus_notp).unit
      let SolU := {u : (𝓞 K ⧸ p.asIdeal ^ k)ˣ // u ^ 2 = usU * u3U⁻¹}
      have hchoose_eta : ∀ r : Sol, ∃ η : 𝓞 K,
          Ideal.Quotient.mk (p.asIdeal ^ e) (π ^ m * η) = r.1 ∧
          η ∉ p.asIdeal ∧
          Ideal.Quotient.mk (p.asIdeal ^ k) u3 * (Ideal.Quotient.mk (p.asIdeal ^ k) η) ^ 2 =
            Ideal.Quotient.mk (p.asIdeal ^ k) us := by
        intro ⟨r, hr⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
        have hx_mem : x ∈ p.asIdeal ^ m := by
          by_cases hx0 : x = 0
          · rw [hx0]; exact Ideal.zero_mem _
          have hsum_pe : (3 : 𝓞 K) * x ^ 2 + s ∈ p.asIdeal ^ e := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul, map_pow, map_ofNat, hr, neg_add_cancel]
          have h1 : s ∈ p.asIdeal ^ v := (mem_pow_iff_le_vP_span p hs v).mpr le_rfl
          have h2 : (3 : 𝓞 K) * x ^ 2 ∈ p.asIdeal ^ v := by
            have : (3 : 𝓞 K) * x ^ 2 = ((3 : 𝓞 K) * x ^ 2 + s) - s := by ring
            rw [this]; exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (le_of_lt hvs_ge) hsum_pe) h1
          have hval := (mem_pow_iff_le_vP_span p (mul_ne_zero h3_ne (pow_ne_zero 2 hx0)) v).mp h2
          rw [← Ideal.span_singleton_mul_span_singleton,
            vP_mul p (mt Ideal.span_singleton_eq_bot.mp h3_ne) (mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero 2 hx0)),
            ← Ideal.span_singleton_pow, vP_pow p (mt Ideal.span_singleton_eq_bot.mp hx0)] at hval
          exact (mem_pow_iff_le_vP_span p hx0 m).mpr (by omega)
        obtain ⟨η, hη_sub⟩ := hπ_div m e (by omega) x hx_mem
        have hmk_eq : Ideal.Quotient.mk (p.asIdeal ^ e) (π ^ m * η) = Ideal.Quotient.mk (p.asIdeal ^ e) x :=
          (Ideal.Quotient.eq.mpr hη_sub).symm
        have hpow_mem : π ^ v * (u3 * η ^ 2 - us) ∈ p.asIdeal ^ e := by
          have h1 : (3 : 𝓞 K) * (π ^ m * η) ^ 2 - (-s) ∈ p.asIdeal ^ e := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, map_ofNat, map_neg,
              hmk_eq, hr, sub_self]
          have h2 : π ^ v * (u3 * η ^ 2 - us) =
              ((3 : 𝓞 K) * (π ^ m * η) ^ 2 - (-s)) + (-s - π ^ v * us) -
              ((3 : 𝓞 K) - π ^ t3 * u3) * (π ^ m * η) ^ 2 := by
            have hvpow : π ^ v = π ^ t3 * (π ^ m) ^ 2 := by
              rw [← pow_mul, ← pow_add, ← hv_eq, mul_comm m 2]
            rw [hvpow]; ring
          rw [h2]
          exact Ideal.sub_mem _ (Ideal.add_mem _ h1 hus_eq) (Ideal.mul_mem_right _ _ hu3_eq)
        have hdiff_k : u3 * η ^ 2 - us ∈ p.asIdeal ^ k := (hπ_cancel v e (u3 * η ^ 2 - us)).mp hpow_mem
        have hη_notp : η ∉ p.asIdeal := by
          intro hηp
          have h1 : u3 * η ^ 2 ∈ p.asIdeal := Ideal.mul_mem_left _ u3 (Ideal.pow_mem_of_mem p.asIdeal hηp 2 (by omega))
          have h2 : u3 * η ^ 2 - us ∈ p.asIdeal := Ideal.pow_le_self (by omega) hdiff_k
          have huseq : us = u3 * η ^ 2 - (u3 * η ^ 2 - us) := by ring
          exact hus_notp (huseq ▸ Ideal.sub_mem _ h1 h2)
        refine ⟨η, hmk_eq, hη_notp, ?_⟩
        rw [← map_pow, ← map_mul]; exact Ideal.Quotient.eq.mpr hdiff_k
      choose etaOf heta_eq heta_notp heta_sq using hchoose_eta
      let toU : Sol → SolU := fun r =>
        ⟨(mkUnit (etaOf r) (heta_notp r)).unit, by
          apply Units.ext
          have h1 : (u3U : 𝓞 K ⧸ p.asIdeal ^ k) * ((mkUnit (etaOf r) (heta_notp r)).unit : 𝓞 K ⧸ p.asIdeal ^ k) ^ 2 =
              (usU : 𝓞 K ⧸ p.asIdeal ^ k) := heta_sq r
          have h2 : u3U * (mkUnit (etaOf r) (heta_notp r)).unit ^ 2 = usU := Units.ext (by
            simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using h1)
          have h3 : (mkUnit (etaOf r) (heta_notp r)).unit ^ 2 = usU * u3U⁻¹ := by
            rw [← h2, mul_comm u3U, mul_assoc, mul_inv_cancel, mul_one]
          exact congrArg Units.val h3⟩
      let k' := e - (m + t3)
      have hk'_le : k' ≤ e := Nat.sub_le _ _
      let π_k' : 𝓞 K ⧸ p.asIdeal ^ e →+* 𝓞 K ⧸ p.asIdeal ^ k' :=
        Ideal.Quotient.factor (Ideal.pow_le_pow_right hk'_le)
      letI : Fintype Sol := Fintype.ofFinite _
      letI : Fintype SolU := Fintype.ofFinite _
      have hfib_le : ∀ u : SolU, (Finset.univ.filter (fun r : Sol => toU r = u)).card ≤ q ^ (m + t3) := by
        intro u
        by_cases hne_u : (Finset.univ.filter (fun r : Sol => toU r = u)).Nonempty
        · rcases hne_u with ⟨r₁, hr₁⟩
          have hr₁_u : toU r₁ = u := (Finset.mem_filter.mp hr₁).2
          have hsame : ∀ r ∈ Finset.univ.filter (fun r : Sol => toU r = u), π_k' r.1 = π_k' r₁.1 := by
            intro r hr
            have hr_u : toU r = u := (Finset.mem_filter.mp hr).2
            have heta_mod : Ideal.Quotient.mk (p.asIdeal ^ k) (etaOf r) =
                Ideal.Quotient.mk (p.asIdeal ^ k) (etaOf r₁) :=
              congrArg (fun w : SolU => w.1.1) (hr_u.trans hr₁_u.symm)
            have hdiff_k : etaOf r - etaOf r₁ ∈ p.asIdeal ^ k := Ideal.Quotient.eq.mp heta_mod
            have hmul_k' : π ^ m * (etaOf r - etaOf r₁) ∈ p.asIdeal ^ k' := by
              have : p.asIdeal ^ m * p.asIdeal ^ k = p.asIdeal ^ k' := by
                rw [← pow_add]; congr 1; dsimp only [k, k']; omega
              rw [← this]
              exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hπ_mem m) hdiff_k
            have h1 : π_k' r.1 = Ideal.Quotient.mk (p.asIdeal ^ k') (π ^ m * etaOf r) := by
              rw [← heta_eq r]; rfl
            have h2 : π_k' r₁.1 = Ideal.Quotient.mk (p.asIdeal ^ k') (π ^ m * etaOf r₁) := by
              rw [← heta_eq r₁]; rfl
            rw [h1, h2, Ideal.Quotient.eq]
            simpa only [mul_sub] using hmul_k'
          have hcard_fib : Nat.card {x : 𝓞 K ⧸ p.asIdeal ^ e // π_k' x = π_k' r₁.1} = q ^ (m + t3) := by
            have := card_quot_pow_fiber p hk'_le (π_k' r₁.1)
            rwa [show e - k' = m + t3 by dsimp only [k']; omega] at this
          rw [← hcard_fib]
          have hcard_eq : (Finset.univ.filter (fun r : Sol => toU r = u)).card =
              Nat.card {r : Sol // toU r = u} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hcard_eq]
          refine Nat.card_le_card_of_injective
            (fun r : {r : Sol // toU r = u} =>
              (⟨r.1.1, hsame r.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)⟩ :
                {x : 𝓞 K ⧸ p.asIdeal ^ e // π_k' x = π_k' r₁.1})) ?_
          intro x y hxy
          dsimp only at hxy
          exact Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_u, Finset.card_empty]; exact Nat.zero_le _
      have hSolU_le : Fintype.card SolU ≤ C2p := by
        rw [← Nat.card_eq_fintype_card]
        let r₀Sol : Sol := ⟨Ideal.Quotient.mk (p.asIdeal ^ e) x₀, hr₀⟩
        have h1 : Nat.card SolU ≤ Nat.card {u : (𝓞 K ⧸ p.asIdeal ^ k)ˣ // u ^ 2 = 1} := by
          refine Nat.card_le_card_of_injective
            (fun u : SolU => (⟨u.1 * (toU r₀Sol).1⁻¹, by
              rw [mul_pow, inv_pow, u.2, (toU r₀Sol).2, mul_inv_cancel]⟩ :
              {u : (𝓞 K ⧸ p.asIdeal ^ k)ˣ // u ^ 2 = 1})) ?_
          intro x y hxy; exact Subtype.ext (mul_right_cancel (congrArg Subtype.val hxy))
        exact h1.trans (card_units_pow_eq_one_prime_pow p 2 k (by norm_num) hk_pos)
      calc
        Nat.card Sol = (Finset.univ : Finset Sol).card := Nat.card_eq_fintype_card
        _ = ∑ u : SolU, (Finset.univ.filter (fun r : Sol => toU r = u)).card :=
            Finset.card_eq_sum_card_fiberwise (f := toU) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        _ ≤ ∑ _u : SolU, q ^ (m + t3) := Finset.sum_le_sum fun u _ => hfib_le u
        _ = Fintype.card SolU * q ^ (m + t3) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ C2p * q ^ (m + t3) := Nat.mul_le_mul_right _ hSolU_le
        _ ≤ C2p * q ^ (j + t3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq_pos (by omega))
        _ = q ^ t3 * C2p * q ^ j := by rw [pow_add]; ring
    · haveI : IsEmpty Sol := not_nonempty_iff.mp hne
      simp

/-! ### Section 3: Global CRT Wrappers for Step 4 -/

/-- Helper: factorization of a nonzero ideal `I` as `⨅ p : P, p ^ e_p` with pairwise coprime factors. -/
private lemma ideal_eq_iInf_prime_pow {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    let P : Finset (Ideal (𝓞 K)) := (normalizedFactors I).toFinset
    let f : P → Ideal (𝓞 K) := fun p => p.1 ^ Multiset.count p.1 (normalizedFactors I)
    Pairwise (Function.onFun IsCoprime f) ∧ I = ⨅ p : P, f p := by
  classical
  intro P f
  have hp_isPrime : ∀ p : P, p.1.IsPrime := fun p =>
    Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2))
  have hp_ne_bot : ∀ p : P, p.1 ≠ ⊥ := fun p =>
    (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)).ne_zero
  have hp_isMax : ∀ p : P, p.1.IsMaximal := fun p => (hp_isPrime p).isMaximal (hp_ne_bot p)
  have hcop : Pairwise (Function.onFun IsCoprime f) := by
    intro p₁ p₂ hne
    have hne' : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
    have hcop1 : IsCoprime p₁.1 p₂.1 :=
      Ideal.isCoprime_iff_sup_eq.mpr ((hp_isMax p₁).coprime_of_ne (hp_isMax p₂) hne')
    exact (hcop1.pow_left).pow_right
  refine ⟨hcop, ?_⟩
  have hprod_eq : I = ∏ p ∈ P, p ^ Multiset.count p (normalizedFactors I) := by
    have h1 := associated_iff_eq.mp (prod_normalizedFactors hI)
    suffices ∀ s : Multiset (Ideal (𝓞 K)), s.prod = ∏ p ∈ s.toFinset, p ^ Multiset.count p s by
      exact h1.symm.trans (this (normalizedFactors I))
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
      by_cases ha : a ∈ s.toFinset
      · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha,
          ← Finset.mul_prod_erase _ _ ha, Multiset.count_cons_self, pow_succ', mul_assoc]
        congr 2; refine Finset.prod_congr rfl fun b hb => ?_
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hb).1]
      · rw [Finset.prod_insert ha, Multiset.count_cons_self,
          Multiset.count_eq_zero.mpr (by simpa using ha), pow_one]
        congr 1; refine Finset.prod_congr rfl fun b hb => ?_
        rw [Multiset.count_cons_of_ne (fun h => by rw [h] at hb; exact ha hb)]
  have hcop_fin : (P : Set (Ideal (𝓞 K))).Pairwise
      (Function.onFun IsCoprime fun p => p ^ Multiset.count p (normalizedFactors I)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    exact @hcop ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ (fun h => hne (congrArg Subtype.val h))
  rw [hprod_eq, Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop_fin, iInf_subtype']

/-- Global fourth-root count modulo `v^2` (Step 4(1) of Theorem 2.5):
for any nonzero `a_i, v, s` with `a_i^4 ≤ span {s} ⊔ span {v^2}`, the number of
`ξ ∈ 𝓞 K ⧸ span {v^2}` with `ξ^4 = mk s` and `ξ` liftable to `a_i` is
`≤ C₄(K) * N(a_i)^4 * 4^ω(v)`. -/
lemma count_fourth_roots_mod_sq {K : Type} [Field K] [NumberField K] :
    ∃ C₄ : ℝ, 1 ≤ C₄ ∧ ∀ (a_i : Ideal (𝓞 K)), a_i ≠ ⊥ → ∀ (v s : 𝓞 K), v ≠ 0 → s ≠ 0 →
      a_i ^ 4 ≤ Ideal.span ({s} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K)) →
      (Nat.card {ξ : 𝓞 K ⧸ Ideal.span ({v ^ 2} : Set (𝓞 K)) //
        ξ ^ 4 = Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) s ∧
        ∃ r : 𝓞 K, Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) r = ξ ∧ r ∈ a_i} : ℝ) ≤
        C₄ * (Ideal.absNorm a_i : ℝ) ^ 4 * (4 : ℝ) ^ omegaIdeal (Ideal.span ({v} : Set (𝓞 K))) := by
  classical
  have h4_ne : (4 : 𝓞 K) ≠ 0 := by norm_num
  have h4_sp_ne : Ideal.span ({(4 : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h4_ne
  let Bad4 : Finset (Ideal (𝓞 K)) := (normalizedFactors (Ideal.span ({(4 : 𝓞 K)} : Set (𝓞 K)))).toFinset
  let C₄ : ℝ := ∏ p ∈ Bad4, ((Ideal.absNorm p : ℝ) ^
    (2 * ((Associates.mk p).count
      (Associates.mk (Ideal.span ({(4 : 𝓞 K)} : Set (𝓞 K)))).factors) + 1))
  have hC4_ge1 : 1 ≤ C₄ := by
    have h1 : (∏ _p ∈ Bad4, (1 : ℝ)) ≤ C₄ :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
        have hp_ne : p ≠ ⊥ := (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
        have hpos : 1 ≤ Ideal.absNorm p := Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hp_ne)
        exact one_le_pow₀ (by exact_mod_cast hpos)
    simpa using h1
  refine ⟨C₄, hC4_ge1, ?_⟩
  intro a_i ha_ne v s hv hs ha4_le
  have hv_sp : Ideal.span ({v} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hv
  have hv2_sp : Ideal.span ({v ^ 2} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero 2 hv)
  let Pv : Finset (Ideal (𝓞 K)) := (normalizedFactors (Ideal.span ({v} : Set (𝓞 K)))).toFinset
  have hnf_v2 : normalizedFactors (Ideal.span ({v ^ 2} : Set (𝓞 K))) =
      2 • normalizedFactors (Ideal.span ({v} : Set (𝓞 K))) := by
    rw [← Ideal.span_singleton_pow, normalizedFactors_pow]
  have hPv2_eq : (normalizedFactors (Ideal.span ({v ^ 2} : Set (𝓞 K)))).toFinset = Pv := by
    ext q; simp [Pv, hnf_v2, Multiset.mem_nsmul]
  let f : Pv → Ideal (𝓞 K) := fun p => p.1 ^ (2 * Multiset.count p.1 (normalizedFactors (Ideal.span ({v} : Set (𝓞 K)))))
  have hp_isPrime : ∀ p : Pv, p.1.IsPrime := fun p =>
    Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2))
  have hp_ne : ∀ p : Pv, p.1 ≠ ⊥ := fun p =>
    (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)).ne_zero
  have hp_isMax : ∀ p : Pv, p.1.IsMaximal := fun p => (hp_isPrime p).isMaximal (hp_ne p)
  have hcop : Pairwise (Function.onFun IsCoprime f) := by
    intro p₁ p₂ hne
    have hne' : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
    exact ((Ideal.isCoprime_iff_sup_eq.mpr ((hp_isMax p₁).coprime_of_ne (hp_isMax p₂) hne')).pow_left).pow_right
  have hv2_eq_iInf : Ideal.span ({v ^ 2} : Set (𝓞 K)) = ⨅ p : Pv, f p := by
    obtain ⟨_, hinf⟩ := ideal_eq_iInf_prime_pow hv2_sp
    rw [hinf]
    -- Match index sets `(nf (span {v^2})).toFinset` and `Pv`
    have hcnt_all : ∀ q : Ideal (𝓞 K),
        Multiset.count q (normalizedFactors (Ideal.span ({v ^ 2} : Set (𝓞 K)))) =
        2 * Multiset.count q (normalizedFactors (Ideal.span ({v} : Set (𝓞 K)))) := fun q => by
      rw [hnf_v2, Multiset.count_nsmul]
    apply le_antisymm
    · refine le_iInf fun p => ?_
      have hp2 : p.1 ∈ (normalizedFactors (Ideal.span ({v ^ 2} : Set (𝓞 K)))).toFinset := by
        rw [hPv2_eq]; exact p.2
      refine (iInf_le _ ⟨p.1, hp2⟩).trans (le_of_eq ?_)
      dsimp only [f]; rw [hcnt_all p.1]
    · refine le_iInf fun p => ?_
      have hp1 : p.1 ∈ Pv := by rw [← hPv2_eq]; exact p.2
      refine (iInf_le _ ⟨p.1, hp1⟩).trans (le_of_eq ?_)
      dsimp only [f]; rw [hcnt_all p.1]
  let eRing : (𝓞 K ⧸ Ideal.span ({v ^ 2} : Set (𝓞 K))) ≃+* ∀ p : Pv, 𝓞 K ⧸ f p :=
    (Ideal.quotEquivOfEq hv2_eq_iInf).trans (Ideal.quotientInfRingEquivPiQuotient f hcop)
  -- Inject global solutions into `∏ p : Pv, LocalSol p`
  let hpSpec : Pv → HeightOneSpectrum (𝓞 K) := fun p => ⟨p.1, hp_isPrime p, hp_ne p⟩
  let aOf : Pv → ℕ := fun p => vP (hpSpec p) a_i
  let eOf : Pv → ℕ := fun p => Multiset.count p.1 (normalizedFactors (Ideal.span ({v} : Set (𝓞 K))))
  let LocalSol : Pv → Type := fun p =>
    {ξ : 𝓞 K ⧸ (hpSpec p).asIdeal ^ (2 * eOf p) //
      ξ ^ 4 = Ideal.Quotient.mk ((hpSpec p).asIdeal ^ (2 * eOf p)) s ∧
      ∃ r : 𝓞 K, Ideal.Quotient.mk ((hpSpec p).asIdeal ^ (2 * eOf p)) r = ξ ∧ r ∈ (hpSpec p).asIdeal ^ aOf p}
  have hfin_v2 : Finite (𝓞 K ⧸ Ideal.span ({v ^ 2} : Set (𝓞 K))) := by
    apply Nat.finite_of_card_ne_zero
    change Submodule.cardQuot _ ≠ 0; rw [← Ideal.absNorm_apply]; exact mt Ideal.absNorm_eq_zero_iff.mp hv2_sp
  have hfin_loc : ∀ p : Pv, Finite (LocalSol p) := fun p => by
    have : Finite (𝓞 K ⧸ (hpSpec p).asIdeal ^ (2 * eOf p)) := by
      apply Nat.finite_of_card_ne_zero
      change Submodule.cardQuot _ ≠ 0; rw [← Ideal.absNorm_apply, map_pow]
      exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp (hp_ne p))
    exact Subtype.finite
  let toLoc : {ξ : 𝓞 K ⧸ Ideal.span ({v ^ 2} : Set (𝓞 K)) //
      ξ ^ 4 = Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) s ∧
      ∃ r : 𝓞 K, Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) r = ξ ∧ r ∈ a_i} →
      ∀ p : Pv, LocalSol p := fun ⟨ξ, hξ4, hlift⟩ p =>
    ⟨eRing ξ p, by
      have h1 : (eRing ξ p) ^ 4 = eRing (Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) s) p := by
        have := congrArg (fun g : ∀ q : Pv, 𝓞 K ⧸ f q => g p) (congrArg eRing hξ4)
        simpa only [map_pow, Pi.pow_apply] using this
      exact h1, by
      rcases hlift with ⟨r, rfl, hr_ai⟩
      refine ⟨r, rfl, ?_⟩
      exact ((le_pow_iff_le_vP (hpSpec p) ha_ne (aOf p)).mpr le_rfl) hr_ai⟩
  have htoLoc_inj : Function.Injective toLoc := by
    intro ⟨ξ₁, _⟩ ⟨ξ₂, _⟩ h
    apply Subtype.ext
    apply eRing.injective
    funext p
    exact congrArg Subtype.val (congrFun h p)
  have hcard_le : Nat.card {ξ : 𝓞 K ⧸ Ideal.span ({v ^ 2} : Set (𝓞 K)) //
      ξ ^ 4 = Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) s ∧
      ∃ r : 𝓞 K, Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) r = ξ ∧ r ∈ a_i} ≤
      ∏ p : Pv, Nat.card (LocalSol p) := by
    rw [← Nat.card_pi]
    exact Nat.card_le_card_of_injective toLoc htoLoc_inj
  -- Apply `count_fourth_roots_prime_pow` at every `p : Pv`
  let C4p : Pv → ℝ := fun p =>
    if (4 : 𝓞 K) ∈ p.1 then
      (Ideal.absNorm p.1 : ℝ) ^ (2 * ((Associates.mk p.1).count
        (Associates.mk (Ideal.span ({(4 : 𝓞 K)} : Set (𝓞 K)))).factors) + 1)
    else 4
  have hloc_bd : ∀ p : Pv, (Nat.card (LocalSol p) : ℝ) ≤ (Ideal.absNorm p.1 : ℝ) ^ (4 * aOf p) * C4p p := by
    intro p
    have he_pos : 1 ≤ eOf p := Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp p.2))
    have hmin : min (vP (hpSpec p) (Ideal.span ({s} : Set (𝓞 K)))) (2 * eOf p) ≤ 4 * aOf p := by
      have hs_ne : Ideal.span ({s} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hs
      have hsup_ne : Ideal.span ({s} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K)) ≠ ⊥ :=
        fun h => hs_ne (le_bot_iff.mp (le_sup_left.trans h.le))
      have hdvd : Ideal.span ({s} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K)) ∣ a_i ^ 4 :=
        Ideal.dvd_iff_le.mpr ha4_le
      have hle_nf := (dvd_iff_normalizedFactors_le_normalizedFactors hsup_ne (pow_ne_zero 4 ha_ne)).mp hdvd
      have hvc : vP (hpSpec p) (Ideal.span ({s} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K))) ≤
          vP (hpSpec p) (a_i ^ 4) := Multiset.count_le_of_le p.1 hle_nf
      rw [vP_sup (hpSpec p) hs_ne hv2_sp, vP_pow (hpSpec p) ha_ne 4,
        ← Ideal.span_singleton_pow, vP_pow (hpSpec p) hv_sp 2] at hvc
      exact hvc
    have hbd := count_fourth_roots_prime_pow (hpSpec p) (aOf p) (eOf p) he_pos s hs hmin
    dsimp only [C4p] at hbd ⊢
    split_ifs with h4p
    · rw [if_pos h4p] at hbd; exact_mod_cast hbd
    · rw [if_neg h4p] at hbd; exact_mod_cast hbd
  -- Multiply the local bounds
  have hprod_ai : (∏ p : Pv, (Ideal.absNorm p.1 : ℝ) ^ (4 * aOf p)) ≤ (Ideal.absNorm a_i : ℝ) ^ 4 := by
    have hdvd : (∏ p : Pv, p.1 ^ aOf p) ∣ a_i := by
      have hsub : (∏ p : Pv, p.1 ^ aOf p) = (∏ q ∈ Pv, q ^ Multiset.count q (normalizedFactors a_i)) :=
        Finset.prod_coe_sort Pv (fun q => q ^ Multiset.count q (normalizedFactors a_i))
      rw [hsub]
      -- `∏ q ∈ Pv, q ^ count q (nf a_i) ∣ ∏ q ∈ (nf a_i).toFinset, q ^ count q (nf a_i) = a_i`
      have ha_prod : a_i = ∏ q ∈ (normalizedFactors a_i).toFinset, q ^ Multiset.count q (normalizedFactors a_i) := by
        have h1 := associated_iff_eq.mp (prod_normalizedFactors ha_ne)
        suffices ∀ s : Multiset (Ideal (𝓞 K)), s.prod = ∏ q ∈ s.toFinset, q ^ Multiset.count q s by
          exact h1.symm.trans (this (normalizedFactors a_i))
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
          by_cases ha : a ∈ s.toFinset
          · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha,
              ← Finset.mul_prod_erase _ _ ha, Multiset.count_cons_self, pow_succ', mul_assoc]
            congr 2; refine Finset.prod_congr rfl fun b hb => ?_
            rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hb).1]
          · rw [Finset.prod_insert ha, Multiset.count_cons_self,
              Multiset.count_eq_zero.mpr (by simpa using ha), pow_one]
            congr 1; refine Finset.prod_congr rfl fun b hb => ?_
            rw [Multiset.count_cons_of_ne (fun h => by rw [h] at hb; exact ha hb)]
      let Pinter := Pv ∩ (normalizedFactors a_i).toFinset
      have heq1 : (∏ q ∈ Pv, q ^ Multiset.count q (normalizedFactors a_i)) =
          ∏ q ∈ Pinter, q ^ Multiset.count q (normalizedFactors a_i) := by
        symm
        refine Finset.prod_subset Finset.inter_subset_left fun q hqPv hqnot => ?_
        have hnot : q ∉ (normalizedFactors a_i).toFinset := fun h => hqnot (Finset.mem_inter.mpr ⟨hqPv, h⟩)
        rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot), pow_zero]
      rw [heq1]
      exact (Finset.prod_dvd_prod_of_subset Pinter (normalizedFactors a_i).toFinset
        (fun q => q ^ Multiset.count q (normalizedFactors a_i)) Finset.inter_subset_right).trans
        (dvd_of_eq ha_prod.symm)
    rcases hdvd with ⟨J, hJ⟩
    have hndvd : Ideal.absNorm (∏ p : Pv, p.1 ^ aOf p) ∣ Ideal.absNorm a_i := ⟨Ideal.absNorm J, by rw [hJ, map_mul]⟩
    have hle : Ideal.absNorm (∏ p : Pv, p.1 ^ aOf p) ≤ Ideal.absNorm a_i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ha_ne)) hndvd
    have hmap : Ideal.absNorm (∏ p : Pv, p.1 ^ aOf p) = ∏ p : Pv, Ideal.absNorm p.1 ^ aOf p := by
      rw [map_prod]; refine Finset.prod_congr rfl fun p _ => map_pow _ _ _
    rw [hmap] at hle
    have hle_r : (∏ p : Pv, (Ideal.absNorm p.1 : ℝ) ^ aOf p) ≤ (Ideal.absNorm a_i : ℝ) := by exact_mod_cast hle
    have hpow4 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hle_r 4
    rw [← Finset.prod_pow] at hpow4
    refine le_trans (le_of_eq ?_) hpow4
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have hprod_C4p : (∏ p : Pv, C4p p) ≤ C₄ * (4 : ℝ) ^ omegaIdeal (Ideal.span ({v} : Set (𝓞 K))) := by
    have hbad_sub : ∀ p : Pv, (4 : 𝓞 K) ∈ p.1 → p.1 ∈ Bad4 := by
      intro p h4p
      rw [Multiset.mem_toFinset]
      have hdvd : p.1 ∣ Ideal.span ({(4 : 𝓞 K)} : Set (𝓞 K)) :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h4p))
      have hpr := prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)
      have hmem := (dvd_iff_normalizedFactors_le_normalizedFactors hpr.ne_zero h4_sp_ne).mp hdvd
      have h1 : p.1 ∈ normalizedFactors p.1 := by
        rw [normalizedFactors_irreducible hpr.irreducible, Multiset.mem_singleton]
        exact (associated_iff_eq.mp (normalize_associated p.1)).symm
      exact Multiset.mem_of_le hmem h1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Pv => (4 : 𝓞 K) ∈ p.1) C4p]
    have hpart1 : (∏ p ∈ Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∈ p.1), C4p p) ≤ C₄ := by
      let g4 : Ideal (𝓞 K) → ℝ := fun q => (Ideal.absNorm q : ℝ) ^
        (2 * ((Associates.mk q).count (Associates.mk (Ideal.span ({(4 : 𝓞 K)} : Set (𝓞 K)))).factors) + 1)
      have heq1 : (∏ p ∈ Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∈ p.1), C4p p) =
          ∏ q ∈ (Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∈ p.1)).image Subtype.val, g4 q := by
        rw [Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
        refine Finset.prod_congr rfl fun p hp => by dsimp only [C4p, g4]; rw [if_pos (Finset.mem_filter.mp hp).2]
      rw [heq1]
      have hsub : (Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∈ p.1)).image Subtype.val ⊆ Bad4 := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hbad_sub p (Finset.mem_filter.mp hp).2
      have hge1 : ∀ q ∈ Bad4, 1 ≤ g4 q := fun q hq => by
        have hq_ne := (prime_of_normalized_factor q (Multiset.mem_toFinset.mp hq)).ne_zero
        exact one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq_ne))
      have hsdiff : C₄ = (∏ q ∈ (Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∈ p.1)).image Subtype.val, g4 q) *
          (∏ q ∈ Bad4 \ ((Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∈ p.1)).image Subtype.val), g4 q) := by
        change ∏ q ∈ Bad4, g4 q = _
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
      rw [hsdiff]
      have hnn : 0 ≤ ∏ q ∈ (Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∈ p.1)).image Subtype.val, g4 q :=
        Finset.prod_nonneg fun q hq => zero_le_one.trans (hge1 q (hsub hq))
      have hge1' : 1 ≤ ∏ q ∈ Bad4 \ ((Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∈ p.1)).image Subtype.val), g4 q := by
        have := Finset.prod_le_prod₀ (s := Bad4 \ ((Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∈ p.1)).image Subtype.val))
          (f := fun _ => (1 : ℝ)) (g := g4) (fun _ _ => zero_le_one) (fun q hq => hge1 q (Finset.mem_sdiff.mp hq).1)
        simpa using this
      nlinarith
    have hpart2 : (∏ p ∈ Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∉ p.1), C4p p) ≤
        (4 : ℝ) ^ omegaIdeal (Ideal.span ({v} : Set (𝓞 K))) := by
      have heq2 : (∏ p ∈ Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∉ p.1), C4p p) =
          (4 : ℝ) ^ (Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∉ p.1)).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun p hp => by dsimp only [C4p]; rw [if_neg (Finset.mem_filter.mp hp).2]
      rw [heq2]
      have hcard : (Finset.univ.filter (fun p : Pv => (4 : 𝓞 K) ∉ p.1)).card ≤ omegaIdeal (Ideal.span ({v} : Set (𝓞 K))) :=
        (Finset.card_filter_le _ _).trans (by simp [omegaIdeal, Pv])
      exact pow_le_pow_right₀ (by norm_num) hcard
    exact mul_le_mul hpart1 hpart2
      (Finset.prod_nonneg fun p _ => by dsimp only [C4p]; split_ifs <;> positivity) (by linarith)
  calc
    (Nat.card {ξ : 𝓞 K ⧸ Ideal.span ({v ^ 2} : Set (𝓞 K)) //
        ξ ^ 4 = Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) s ∧
        ∃ r : 𝓞 K, Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) r = ξ ∧ r ∈ a_i} : ℝ)
        ≤ ∏ p : Pv, (Nat.card (LocalSol p) : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∏ p : Pv, ((Ideal.absNorm p.1 : ℝ) ^ (4 * aOf p) * C4p p) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p _ => hloc_bd p)
    _ = (∏ p : Pv, (Ideal.absNorm p.1 : ℝ) ^ (4 * aOf p)) * (∏ p : Pv, C4p p) := Finset.prod_mul_distrib
    _ ≤ (Ideal.absNorm a_i : ℝ) ^ 4 * (C₄ * (4 : ℝ) ^ omegaIdeal (Ideal.span ({v} : Set (𝓞 K)))) :=
      mul_le_mul hprod_ai hprod_C4p
        (Finset.prod_nonneg fun p _ => by dsimp only [C4p]; split_ifs <;> positivity) (by positivity)
    _ = C₄ * (Ideal.absNorm a_i : ℝ) ^ 4 * (4 : ℝ) ^ omegaIdeal (Ideal.span ({v} : Set (𝓞 K))) := by ring

/-- Maximal integral ideal `d` whose square divides `span {s} ⊔ span {w}` (for `w, s ≠ 0`). -/
noncomputable def maxSqIdeal {K : Type} [Field K] [NumberField K] (w s : 𝓞 K) : Ideal (𝓞 K) :=
  ∏ p ∈ (normalizedFactors (Ideal.span ({w} : Set (𝓞 K)))).toFinset,
    p ^ (min (Multiset.count p (normalizedFactors (Ideal.span ({w} : Set (𝓞 K)))))
      (Multiset.count p (normalizedFactors (Ideal.span ({s} : Set (𝓞 K))))) / 2)

lemma maxSqIdeal_props {K : Type} [Field K] [NumberField K] {w s : 𝓞 K} (hw : w ≠ 0) (hs : s ≠ 0) :
    maxSqIdeal w s ≠ ⊥ ∧
    Ideal.span ({w} : Set (𝓞 K)) ≤ (maxSqIdeal w s) ^ 2 ∧
    Ideal.span ({s} : Set (𝓞 K)) ≤ (maxSqIdeal w s) ^ 2 ∧
    (Ideal.absNorm (maxSqIdeal w s) : ℝ) ^ 2 ≤ (Ideal.absNorm (Ideal.span ({s} : Set (𝓞 K))) : ℝ) := by
  classical
  have hw_sp : Ideal.span ({w} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hw
  have hs_sp : Ideal.span ({s} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hs
  let Pw := (normalizedFactors (Ideal.span ({w} : Set (𝓞 K)))).toFinset
  let expD : Ideal (𝓞 K) → ℕ := fun p =>
    min (Multiset.count p (normalizedFactors (Ideal.span ({w} : Set (𝓞 K)))))
      (Multiset.count p (normalizedFactors (Ideal.span ({s} : Set (𝓞 K))))) / 2
  have hd_eq : maxSqIdeal w s = ∏ p ∈ Pw, p ^ expD p := rfl
  have hd_ne : maxSqIdeal w s ≠ ⊥ := by
    rw [hd_eq, ← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    intro p hp
    rw [Ideal.zero_eq_bot]
    exact pow_ne_zero _ (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
  have hd2_dvd : ∀ {I : Ideal (𝓞 K)}, I ≠ ⊥ →
      (∀ p ∈ Pw, 2 * expD p ≤ Multiset.count p (normalizedFactors I)) →
      I ≤ (maxSqIdeal w s) ^ 2 := by
    intro I hI hle_c
    rw [← Ideal.dvd_iff_le, hd_eq, ← Finset.prod_pow]
    have hI_prod : I = ∏ q ∈ (normalizedFactors I).toFinset, q ^ Multiset.count q (normalizedFactors I) := by
      have h1 := associated_iff_eq.mp (prod_normalizedFactors hI)
      suffices ∀ s' : Multiset (Ideal (𝓞 K)), s'.prod = ∏ q ∈ s'.toFinset, q ^ Multiset.count q s' by
        exact h1.symm.trans (this (normalizedFactors I))
      intro s'
      induction s' using Multiset.induction_on with
      | empty => simp
      | cons a s' ih =>
        rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
        by_cases ha : a ∈ s'.toFinset
        · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha,
            ← Finset.mul_prod_erase _ _ ha, Multiset.count_cons_self, pow_succ', mul_assoc]
          congr 2; refine Finset.prod_congr rfl fun b hb => ?_
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hb).1]
        · rw [Finset.prod_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (by simpa using ha), pow_one]
          congr 1; refine Finset.prod_congr rfl fun b hb => ?_
          rw [Multiset.count_cons_of_ne (fun h => by rw [h] at hb; exact ha hb)]
    rw [hI_prod]
    let Pinter := Pw ∩ (normalizedFactors I).toFinset
    have heq1 : (∏ p ∈ Pw, (p ^ expD p) ^ 2) = ∏ p ∈ Pinter, p ^ (2 * expD p) := by
      have hpow_rw : ∀ p, (p ^ expD p) ^ 2 = p ^ (2 * expD p) := fun p => by
        rw [← pow_mul, mul_comm]
      simp_rw [hpow_rw]
      symm
      refine Finset.prod_subset Finset.inter_subset_left fun p hpPw hpnot => ?_
      have hnot : p ∉ (normalizedFactors I).toFinset := fun h => hpnot (Finset.mem_inter.mpr ⟨hpPw, h⟩)
      have hc0 : Multiset.count p (normalizedFactors I) = 0 :=
        Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot)
      have h0 := hle_c p hpPw
      rw [hc0] at h0
      have : 2 * expD p = 0 := by omega
      rw [this, pow_zero]
    rw [heq1]
    have hdvd1 : (∏ p ∈ Pinter, p ^ (2 * expD p)) ∣
        ∏ p ∈ Pinter, p ^ Multiset.count p (normalizedFactors I) := by
      have hpoint : ∀ p ∈ Pinter, p ^ (2 * expD p) ∣ p ^ Multiset.count p (normalizedFactors I) :=
        fun p hp => pow_dvd_pow p (hle_c p (Finset.mem_inter.mp hp).1)
      clear hle_c heq1
      revert hpoint
      induction Pinter using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hpoint
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_dvd_mul (hpoint a (Finset.mem_insert_self a s))
          (ih fun p hp => hpoint p (Finset.mem_insert_of_mem hp))
    exact hdvd1.trans (Finset.prod_dvd_prod_of_subset Pinter (normalizedFactors I).toFinset
      (fun q => q ^ Multiset.count q (normalizedFactors I)) Finset.inter_subset_right)
  have hw_le : Ideal.span ({w} : Set (𝓞 K)) ≤ (maxSqIdeal w s) ^ 2 :=
    hd2_dvd hw_sp fun p _ => by dsimp only [expD]; omega
  have hs_le : Ideal.span ({s} : Set (𝓞 K)) ≤ (maxSqIdeal w s) ^ 2 :=
    hd2_dvd hs_sp fun p _ => by dsimp only [expD]; omega
  have hnorm_le : (Ideal.absNorm (maxSqIdeal w s) : ℝ) ^ 2 ≤ (Ideal.absNorm (Ideal.span ({s} : Set (𝓞 K))) : ℝ) := by
    rcases Ideal.dvd_iff_le.mpr hs_le with ⟨J, hJ⟩
    have hndvd : Ideal.absNorm ((maxSqIdeal w s) ^ 2) ∣ Ideal.absNorm (Ideal.span ({s} : Set (𝓞 K))) :=
      ⟨Ideal.absNorm J, by rw [hJ, map_mul]⟩
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hs_sp)) hndvd
    rw [map_pow] at hle
    exact_mod_cast hle
  exact ⟨hd_ne, hw_le, hs_le, hnorm_le⟩

/-- Global square-root count modulo `w` (Step 4(2) of Theorem 2.5):
for nonzero `w, s`, `#{r ∈ 𝓞 K ⧸ span {w} | 3 r^2 = -mk s} ≤ C_sq(K) * 2^ω(w) * N(maxSqIdeal w s)`. -/
lemma count_sq_roots_mod_w {K : Type} [Field K] [NumberField K] :
    ∃ C_sq : ℝ, 1 ≤ C_sq ∧ ∀ (w s : 𝓞 K), w ≠ 0 → s ≠ 0 →
      (Nat.card {r : 𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K)) //
        3 * r ^ 2 = -Ideal.Quotient.mk (Ideal.span ({w} : Set (𝓞 K))) s} : ℝ) ≤
        C_sq * (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) * (Ideal.absNorm (maxSqIdeal w s) : ℝ) := by
  classical
  have h2_ne : (2 : 𝓞 K) ≠ 0 := by norm_num
  have h2_sp_ne : Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h2_ne
  have h3_ne : (3 : 𝓞 K) ≠ 0 := by norm_num
  let Bad2 : Finset (Ideal (𝓞 K)) := (normalizedFactors (Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K)))).toFinset
  let C2 : ℝ := ∏ p ∈ Bad2, ((Ideal.absNorm p : ℝ) ^
    (2 * ((Associates.mk p).count
      (Associates.mk (Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K)))).factors) + 1))
  have hC2_ge1 : 1 ≤ C2 := by
    have h1 : (∏ _p ∈ Bad2, (1 : ℝ)) ≤ C2 :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
        have hp_ne : p ≠ ⊥ := (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
        have hpos : 1 ≤ Ideal.absNorm p := Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hp_ne)
        exact one_le_pow₀ (by exact_mod_cast hpos)
    simpa using h1
  have hN3_ge1 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K))) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp h3_ne))
  refine ⟨(Ideal.absNorm (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K))) : ℝ) * C2, by nlinarith, ?_⟩
  intro w s hw hs
  have hw_sp : Ideal.span ({w} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hw
  let Pw : Finset (Ideal (𝓞 K)) := (normalizedFactors (Ideal.span ({w} : Set (𝓞 K)))).toFinset
  let eOf : Pw → ℕ := fun p => Multiset.count p.1 (normalizedFactors (Ideal.span ({w} : Set (𝓞 K))))
  let f : Pw → Ideal (𝓞 K) := fun p => p.1 ^ eOf p
  obtain ⟨hcop, hw_eq_iInf⟩ := ideal_eq_iInf_prime_pow hw_sp
  have hp_isPrime : ∀ p : Pw, p.1.IsPrime := fun p =>
    Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2))
  have hp_ne : ∀ p : Pw, p.1 ≠ ⊥ := fun p =>
    (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)).ne_zero
  let hpSpec : Pw → HeightOneSpectrum (𝓞 K) := fun p => ⟨p.1, hp_isPrime p, hp_ne p⟩
  let eRing : (𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K))) ≃+* ∀ p : Pw, 𝓞 K ⧸ f p :=
    (Ideal.quotEquivOfEq hw_eq_iInf).trans (Ideal.quotientInfRingEquivPiQuotient f hcop)
  let LocalSol : Pw → Type := fun p =>
    {r : 𝓞 K ⧸ (hpSpec p).asIdeal ^ eOf p //
      3 * r ^ 2 = -Ideal.Quotient.mk ((hpSpec p).asIdeal ^ eOf p) s}
  have hfin_loc : ∀ p : Pw, Finite (LocalSol p) := fun p => by
    have : Finite (𝓞 K ⧸ (hpSpec p).asIdeal ^ eOf p) := by
      apply Nat.finite_of_card_ne_zero
      change Submodule.cardQuot _ ≠ 0; rw [← Ideal.absNorm_apply, map_pow]
      exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp (hp_ne p))
    exact Subtype.finite
  let toLoc : {r : 𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K)) //
      3 * r ^ 2 = -Ideal.Quotient.mk (Ideal.span ({w} : Set (𝓞 K))) s} →
      ∀ p : Pw, LocalSol p := fun ⟨r, hr⟩ p =>
    ⟨eRing r p, by
      have h1 := congrArg (fun g : ∀ q : Pw, 𝓞 K ⧸ f q => g p) (congrArg eRing hr)
      have hmk : eRing (Ideal.Quotient.mk (Ideal.span ({w} : Set (𝓞 K))) s) p =
          Ideal.Quotient.mk ((hpSpec p).asIdeal ^ eOf p) s := rfl
      simpa only [map_mul, map_pow, map_neg, map_ofNat, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply,
        Pi.ofNat_apply, hmk] using h1⟩
  have htoLoc_inj : Function.Injective toLoc := by
    intro ⟨r₁, _⟩ ⟨r₂, _⟩ h
    apply Subtype.ext; apply eRing.injective; funext p
    exact congrArg Subtype.val (congrFun h p)
  have hcard_le : Nat.card {r : 𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K)) //
      3 * r ^ 2 = -Ideal.Quotient.mk (Ideal.span ({w} : Set (𝓞 K))) s} ≤
      ∏ p : Pw, Nat.card (LocalSol p) := by
    rw [← Nat.card_pi]
    exact Nat.card_le_card_of_injective toLoc htoLoc_inj
  let t3 : Pw → ℕ := fun p => vP (hpSpec p) (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)))
  let jOf : Pw → ℕ := fun p => min (eOf p) (vP (hpSpec p) (Ideal.span ({s} : Set (𝓞 K)))) / 2
  let C2p : Pw → ℝ := fun p =>
    if (2 : 𝓞 K) ∈ p.1 then
      (Ideal.absNorm p.1 : ℝ) ^ (2 * ((Associates.mk p.1).count
        (Associates.mk (Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K)))).factors) + 1)
    else 2
  have hloc_bd : ∀ p : Pw, (Nat.card (LocalSol p) : ℝ) ≤
      ((Ideal.absNorm p.1 : ℝ) ^ t3 p * C2p p) * (Ideal.absNorm p.1 : ℝ) ^ jOf p := by
    intro p
    have he_pos : 1 ≤ eOf p := Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp p.2))
    have hbd := count_sq_roots_prime_pow (hpSpec p) (eOf p) he_pos s hs
    dsimp only [C2p, t3, jOf] at hbd ⊢
    split_ifs with h2p
    · rw [if_pos h2p] at hbd; exact_mod_cast hbd
    · rw [if_neg h2p] at hbd; exact_mod_cast hbd
  have hprod_t3 : (∏ p : Pw, (Ideal.absNorm p.1 : ℝ) ^ t3 p) ≤
      (Ideal.absNorm (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K))) : ℝ) := by
    have hdvd : (∏ p : Pw, p.1 ^ t3 p) ∣ Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)) := by
      have hcoe := Finset.prod_coe_sort Pw (fun q => q ^ Multiset.count q (normalizedFactors (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)))))
      change (∏ p : Pw, p.1 ^ Multiset.count p.1 (normalizedFactors (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K))))) ∣ _
      rw [hcoe]
      have h3_sp_ne : Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h3_ne
      have h3_prod : Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)) =
          ∏ q ∈ (normalizedFactors (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)))).toFinset,
            q ^ Multiset.count q (normalizedFactors (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)))) := by
        have h1 := associated_iff_eq.mp (prod_normalizedFactors h3_sp_ne)
        suffices ∀ s' : Multiset (Ideal (𝓞 K)), s'.prod = ∏ q ∈ s'.toFinset, q ^ Multiset.count q s' by
          exact h1.symm.trans (this _)
        intro s'
        induction s' using Multiset.induction_on with
        | empty => simp
        | cons a s' ih =>
          rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
          by_cases ha : a ∈ s'.toFinset
          · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha,
              ← Finset.mul_prod_erase _ _ ha, Multiset.count_cons_self, pow_succ', mul_assoc]
            congr 2; refine Finset.prod_congr rfl fun b hb => ?_
            rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hb).1]
          · rw [Finset.prod_insert ha, Multiset.count_cons_self,
              Multiset.count_eq_zero.mpr (by simpa using ha), pow_one]
            congr 1; refine Finset.prod_congr rfl fun b hb => ?_
            rw [Multiset.count_cons_of_ne (fun h => by rw [h] at hb; exact ha hb)]
      let Pinter := Pw ∩ (normalizedFactors (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)))).toFinset
      have heq1 : (∏ q ∈ Pw, q ^ Multiset.count q (normalizedFactors (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K))))) =
          ∏ q ∈ Pinter, q ^ Multiset.count q (normalizedFactors (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)))) := by
        symm; refine Finset.prod_subset Finset.inter_subset_left fun q hqPw hqnot => ?_
        have hnot : q ∉ (normalizedFactors (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)))).toFinset :=
          fun h => hqnot (Finset.mem_inter.mpr ⟨hqPw, h⟩)
        rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot), pow_zero]
      rw [heq1]
      exact (Finset.prod_dvd_prod_of_subset Pinter
        (normalizedFactors (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)))).toFinset
        (fun q => q ^ Multiset.count q (normalizedFactors (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K)))))
        Finset.inter_subset_right).trans (dvd_of_eq h3_prod.symm)
    rcases hdvd with ⟨J, hJ⟩
    have hndvd : Ideal.absNorm (∏ p : Pw, p.1 ^ t3 p) ∣ Ideal.absNorm (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K))) :=
      ⟨Ideal.absNorm J, by rw [hJ, map_mul]⟩
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp h3_ne))) hndvd
    rw [map_prod] at hle
    simp_rw [map_pow] at hle
    exact_mod_cast hle
  have hprod_C2p : (∏ p : Pw, C2p p) ≤ C2 * (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) := by
    have hbad_sub : ∀ p : Pw, (2 : 𝓞 K) ∈ p.1 → p.1 ∈ Bad2 := by
      intro p h2p
      rw [Multiset.mem_toFinset]
      have hdvd : p.1 ∣ Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K)) :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2p))
      have hpr := prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)
      have hmem := (dvd_iff_normalizedFactors_le_normalizedFactors hpr.ne_zero h2_sp_ne).mp hdvd
      have h1 : p.1 ∈ normalizedFactors p.1 := by
        rw [normalizedFactors_irreducible hpr.irreducible, Multiset.mem_singleton]
        exact (associated_iff_eq.mp (normalize_associated p.1)).symm
      exact Multiset.mem_of_le hmem h1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Pw => (2 : 𝓞 K) ∈ p.1) C2p]
    have hpart1 : (∏ p ∈ Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∈ p.1), C2p p) ≤ C2 := by
      let g2 : Ideal (𝓞 K) → ℝ := fun q => (Ideal.absNorm q : ℝ) ^
        (2 * ((Associates.mk q).count (Associates.mk (Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K)))).factors) + 1)
      have heq1 : (∏ p ∈ Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∈ p.1), C2p p) =
          ∏ q ∈ (Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∈ p.1)).image Subtype.val, g2 q := by
        rw [Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
        refine Finset.prod_congr rfl fun p hp => by dsimp only [C2p, g2]; rw [if_pos (Finset.mem_filter.mp hp).2]
      rw [heq1]
      have hsub : (Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∈ p.1)).image Subtype.val ⊆ Bad2 := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hbad_sub p (Finset.mem_filter.mp hp).2
      have hge1 : ∀ q ∈ Bad2, 1 ≤ g2 q := fun q hq => by
        have hq_ne := (prime_of_normalized_factor q (Multiset.mem_toFinset.mp hq)).ne_zero
        exact one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq_ne))
      have hsdiff : C2 = (∏ q ∈ (Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∈ p.1)).image Subtype.val, g2 q) *
          (∏ q ∈ Bad2 \ ((Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∈ p.1)).image Subtype.val), g2 q) := by
        change ∏ q ∈ Bad2, g2 q = _
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
      rw [hsdiff]
      have hnn : 0 ≤ ∏ q ∈ (Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∈ p.1)).image Subtype.val, g2 q :=
        Finset.prod_nonneg fun q hq => zero_le_one.trans (hge1 q (hsub hq))
      have hge1' : 1 ≤ ∏ q ∈ Bad2 \ ((Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∈ p.1)).image Subtype.val), g2 q := by
        have := Finset.prod_le_prod₀ (s := Bad2 \ ((Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∈ p.1)).image Subtype.val))
          (f := fun _ => (1 : ℝ)) (g := g2) (fun _ _ => zero_le_one) (fun q hq => hge1 q (Finset.mem_sdiff.mp hq).1)
        simpa using this
      nlinarith
    have hpart2 : (∏ p ∈ Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∉ p.1), C2p p) ≤
        (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) := by
      have heq2 : (∏ p ∈ Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∉ p.1), C2p p) =
          (2 : ℝ) ^ (Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∉ p.1)).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun p hp => by dsimp only [C2p]; rw [if_neg (Finset.mem_filter.mp hp).2]
      rw [heq2]
      have hcard : (Finset.univ.filter (fun p : Pw => (2 : 𝓞 K) ∉ p.1)).card ≤ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) :=
        (Finset.card_filter_le _ _).trans (by simp [omegaIdeal, Pw])
      exact pow_le_pow_right₀ (by norm_num) hcard
    exact mul_le_mul hpart1 hpart2
      (Finset.prod_nonneg fun p _ => by dsimp only [C2p]; split_ifs <;> positivity) (by linarith)
  have hprod_d : (∏ p : Pw, (Ideal.absNorm p.1 : ℝ) ^ jOf p) = (Ideal.absNorm (maxSqIdeal w s) : ℝ) := by
    unfold maxSqIdeal
    rw [map_prod, Nat.cast_prod, ← Finset.prod_coe_sort Pw]
    refine Finset.prod_congr rfl fun p _ => by rw [map_pow, Nat.cast_pow]; rfl
  calc
    (Nat.card {r : 𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K)) //
        3 * r ^ 2 = -Ideal.Quotient.mk (Ideal.span ({w} : Set (𝓞 K))) s} : ℝ)
        ≤ ∏ p : Pw, (Nat.card (LocalSol p) : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∏ p : Pw, (((Ideal.absNorm p.1 : ℝ) ^ t3 p * C2p p) * (Ideal.absNorm p.1 : ℝ) ^ jOf p) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p _ => hloc_bd p)
    _ = ((∏ p : Pw, (Ideal.absNorm p.1 : ℝ) ^ t3 p) * (∏ p : Pw, C2p p)) *
          (∏ p : Pw, (Ideal.absNorm p.1 : ℝ) ^ jOf p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ ≤ ((Ideal.absNorm (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K))) : ℝ) *
          (C2 * (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))))) *
          (Ideal.absNorm (maxSqIdeal w s) : ℝ) := by
      rw [hprod_d]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact mul_le_mul hprod_t3 hprod_C2p
        (Finset.prod_nonneg fun p _ => by dsimp only [C2p]; split_ifs <;> positivity) (by positivity)
    _ = (Ideal.absNorm (Ideal.span ({(3 : 𝓞 K)} : Set (𝓞 K))) : ℝ) * C2 *
          (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) * (Ideal.absNorm (maxSqIdeal w s) : ℝ) := by ring

/-! ### Section 4: Mordell Quartic Identities and Local Divisibility (Steps 1 & 2 of Theorem 2.5) -/

/-- Shifted Mordell quartic invariants `(r, w, s)` for `(c₄, c₆, u, v)`. -/
def mordellR {R : Type*} [CommRing R] (c₄ u v : R) : R := u ^ 2 - c₄ * v ^ 2
def mordellW {R : Type*} [CommRing R] (c₄ c₆ u v : R) : R := u ^ 3 - 3 * c₄ * u * v ^ 2 + 2 * c₆ * v ^ 3
def mordellS {R : Type*} [CommRing R] (c₄ c₆ u v : R) : R :=
  u ^ 4 - 6 * c₄ * u ^ 2 * v ^ 2 + 8 * c₆ * u * v ^ 3 - 3 * c₄ ^ 2 * v ^ 4

lemma mordell_syzygy {R : Type*} [CommRing R] (c₄ c₆ u v : R) :
    mordellS c₄ c₆ u v = 4 * u * mordellW c₄ c₆ u v - 3 * (mordellR c₄ u v) ^ 2 := by
  unfold mordellR mordellW mordellS; ring

lemma mordell_cong_v3 {R : Type*} [CommRing R] (c₄ c₆ u v ξ t : R) (hξ : u = ξ + t * v ^ 2) :
    ∃ q : R, 6 * mordellR c₄ u v * ξ ^ 2 - (ξ ^ 4 + 8 * mordellW c₄ c₆ u v * ξ - 3 * mordellS c₄ c₆ u v) =
      v ^ 3 * q := by
  refine ⟨3 * t ^ 4 * v ^ 5 + 4 * t ^ 3 * ξ * v ^ 3
      - 18 * c₄ * t ^ 2 * v ^ 3 - 12 * c₄ * t * ξ * v + 24 * c₆ * t * v ^ 2
      + 8 * c₆ * ξ - 9 * c₄ ^ 2 * v, ?_⟩
  unfold mordellR mordellW mordellS
  rw [hξ]; ring

lemma mordell_gamma_identities {R : Type*} [CommRing R] (c₄ c₆ u v α : R) (hα : α ^ 2 = c₄) :
    let γ := u - v * α
    mordellR c₄ u v = γ * (u + v * α) ∧
    mordellW c₄ c₆ u v = γ ^ 2 * (u + 2 * v * α) - 2 * (α ^ 3 - c₆) * v ^ 3 ∧
    mordellS c₄ c₆ u v = γ ^ 3 * (u + 3 * v * α) - 8 * (α ^ 3 - c₆) * u * v ^ 3 := by
  intro γ
  unfold mordellR mordellW mordellS
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [γ]; rw [← hα]; ring
  · dsimp only [γ]; rw [← hα]; ring
  · dsimp only [γ]; rw [← hα]; ring

/-- Step 2 of Theorem 2.5: local divisibility control at the ideal class representative `a_i`. -/
lemma mordell_local_divisibility {K : Type} [Field K] [NumberField K]
    {a_i : Ideal (𝓞 K)} (ha_ne : a_i ≠ ⊥) {c₄ c₆ u v : 𝓞 K} (hv : v ≠ 0)
    (huv : Ideal.span ({u, v} : Set (𝓞 K)) = a_i) :
    let w := mordellW c₄ c₆ u v
    let s := mordellS c₄ c₆ u v
    (w = 0 ∨ s = 0 → a_i ^ 2 ≤ Ideal.span ({v} : Set (𝓞 K))) ∧
    (w ≠ 0 → a_i ^ 6 ≤ Ideal.span ({w} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K))) ∧
    (s ≠ 0 → a_i ^ 4 ≤ Ideal.span ({s} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K))) ∧
    (∀ ξ : 𝓞 K, u - ξ ∈ Ideal.span ({v ^ 2} : Set (𝓞 K)) →
      Ideal.span ({(6 : 𝓞 K)} : Set (𝓞 K)) * a_i ^ 3 ≤
        Ideal.span ({6 * ξ ^ 2} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K))) := by
  classical
  intro w s
  have hv_sp : Ideal.span ({v} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hv
  have hv2_sp : Ideal.span ({v ^ 2} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero 2 hv)
  have hv3_sp : Ideal.span ({v ^ 3} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero 3 hv)
  have hu_mem_ai : u ∈ a_i := huv ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hv_mem_ai : v ∈ a_i := huv ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  -- Key prime-valuation helper: for every prime `p`, if `v_p(v) > v_p(a_i)`, then `u ≠ 0` and `v_p(u) = v_p(a_i)`!
  have hvp_u : ∀ p : HeightOneSpectrum (𝓞 K),
      vP p a_i < vP p (Ideal.span ({v} : Set (𝓞 K))) →
      u ≠ 0 ∧ vP p (Ideal.span ({u} : Set (𝓞 K))) = vP p a_i := by
    intro p hlt
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hv_eq_ai : Ideal.span ({v} : Set (𝓞 K)) = a_i := by
        rw [← huv, hu0]
        apply le_antisymm
        · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
        · rw [Ideal.span_le]; intro x hx; rcases hx with rfl | rfl
          · exact Ideal.zero_mem _
          · exact Ideal.subset_span rfl
      rw [hv_eq_ai] at hlt; omega
    refine ⟨hu_ne, ?_⟩
    have hsup_eq : Ideal.span ({u} : Set (𝓞 K)) ⊔ Ideal.span ({v} : Set (𝓞 K)) = a_i := by
      rw [← huv, ← Ideal.span_union, Set.singleton_union, Set.pair_comm]
    have hmin := vP_sup p (mt Ideal.span_singleton_eq_bot.mp hu_ne) hv_sp
    rw [hsup_eq] at hmin
    omega
  -- Helper to prove `A ≤ B` for nonzero ideals via `v_p(B) ≤ v_p(A)` for all primes `p`
  have hle_of_vP : ∀ {A B : Ideal (𝓞 K)}, A ≠ ⊥ → B ≠ ⊥ →
      (∀ p : HeightOneSpectrum (𝓞 K), vP p B ≤ vP p A) → A ≤ B := by
    intro A B hA hB hle
    rw [← Ideal.dvd_iff_le, dvd_iff_normalizedFactors_le_normalizedFactors hB hA, Multiset.le_iff_count]
    intro q
    by_cases hq : q ∈ normalizedFactors B
    · have hpr := prime_of_normalized_factor q hq
      exact hle ⟨q, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩
    · rw [Multiset.count_eq_zero.mpr hq]; exact Nat.zero_le _
  have hw_mod : w - u ^ 3 ∈ Ideal.span ({v ^ 2} : Set (𝓞 K)) := by
    rw [Ideal.mem_span_singleton]
    refine ⟨-3 * c₄ * u + 2 * c₆ * v, ?_⟩
    dsimp only [w, mordellW]; ring
  have hs_mod : s - u ^ 4 ∈ Ideal.span ({v ^ 2} : Set (𝓞 K)) := by
    rw [Ideal.mem_span_singleton]
    refine ⟨-6 * c₄ * u ^ 2 + 8 * c₆ * u * v - 3 * c₄ ^ 2 * v ^ 2, ?_⟩
    dsimp only [s, mordellS]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `w = 0 ∨ s = 0 → a_i^2 ≤ span {v}`
    intro hws0
    refine hle_of_vP (pow_ne_zero 2 ha_ne) hv_sp fun p => ?_
    rw [vP_pow p ha_ne 2]
    set a := vP p a_i
    set e := vP p (Ideal.span ({v} : Set (𝓞 K)))
    by_cases hle : e ≤ 2 * a
    · exact hle
    · push Not at hle
      have hlt : a < e := by omega
      obtain ⟨hu_ne, hvu⟩ := hvp_u p hlt
      rcases hws0 with hw0 | hs0
      · have hu3_v2 : u ^ 3 ∈ Ideal.span ({v ^ 2} : Set (𝓞 K)) := by
          have : u ^ 3 = -(w - u ^ 3) := by rw [hw0]; ring
          rw [this]; exact Submodule.neg_mem _ hw_mod
        have hu3_pe : u ^ 3 ∈ p.asIdeal ^ (2 * e) := by
          have h1 : Ideal.span ({v ^ 2} : Set (𝓞 K)) ≤ p.asIdeal ^ (2 * e) := by
            rw [le_pow_iff_le_vP p hv2_sp, ← Ideal.span_singleton_pow, vP_pow p hv_sp 2]
          exact h1 hu3_v2
        have hval := (mem_pow_iff_le_vP_span p (pow_ne_zero 3 hu_ne) (2 * e)).mp hu3_pe
        rw [← Ideal.span_singleton_pow, vP_pow p (mt Ideal.span_singleton_eq_bot.mp hu_ne) 3, hvu] at hval
        omega
      · have hu4_v2 : u ^ 4 ∈ Ideal.span ({v ^ 2} : Set (𝓞 K)) := by
          have : u ^ 4 = -(s - u ^ 4) := by rw [hs0]; ring
          rw [this]; exact Submodule.neg_mem _ hs_mod
        have hu4_pe : u ^ 4 ∈ p.asIdeal ^ (2 * e) := by
          have h1 : Ideal.span ({v ^ 2} : Set (𝓞 K)) ≤ p.asIdeal ^ (2 * e) := by
            rw [le_pow_iff_le_vP p hv2_sp, ← Ideal.span_singleton_pow, vP_pow p hv_sp 2]
          exact h1 hu4_v2
        have hval := (mem_pow_iff_le_vP_span p (pow_ne_zero 4 hu_ne) (2 * e)).mp hu4_pe
        rw [← Ideal.span_singleton_pow, vP_pow p (mt Ideal.span_singleton_eq_bot.mp hu_ne) 4, hvu] at hval
        omega
  · -- (2) `w ≠ 0 → a_i^6 ≤ span {w} ⊔ span {v^3}`
    intro hw_ne
    have hw_sp : Ideal.span ({w} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hw_ne
    have hsup_ne : Ideal.span ({w} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K)) ≠ ⊥ :=
      fun h => hw_sp (le_bot_iff.mp (le_sup_left.trans h.le))
    refine hle_of_vP (pow_ne_zero 6 ha_ne) hsup_ne fun p => ?_
    rw [vP_pow p ha_ne 6, vP_sup p hw_sp hv3_sp, ← Ideal.span_singleton_pow, vP_pow p hv_sp 3]
    set a := vP p a_i
    set e := vP p (Ideal.span ({v} : Set (𝓞 K)))
    by_cases hle : e ≤ 2 * a
    · exact (min_le_right _ _).trans (by omega)
    · push Not at hle
      obtain ⟨hu_ne, hvu⟩ := hvp_u p (by omega)
      -- Here `2e > 4a ≥ 3a = v_p(u^3)`, so `v_p(w) = 3a ≤ 6a`!
      have hvw_le : vP p (Ideal.span ({w} : Set (𝓞 K))) ≤ 3 * a := by
        by_contra hgt; push Not at hgt
        have hw_mem : w ∈ p.asIdeal ^ (3 * a + 1) := (mem_pow_iff_le_vP_span p hw_ne (3 * a + 1)).mpr hgt
        have hdiff_mem : w - u ^ 3 ∈ p.asIdeal ^ (3 * a + 1) := by
          have h1 : Ideal.span ({v ^ 2} : Set (𝓞 K)) ≤ p.asIdeal ^ (3 * a + 1) := by
            rw [le_pow_iff_le_vP p hv2_sp, ← Ideal.span_singleton_pow, vP_pow p hv_sp 2]; omega
          exact h1 hw_mod
        have hu3_mem : u ^ 3 ∈ p.asIdeal ^ (3 * a + 1) := by
          have : u ^ 3 = w - (w - u ^ 3) := by ring
          rw [this]; exact Ideal.sub_mem _ hw_mem hdiff_mem
        have hval := (mem_pow_iff_le_vP_span p (pow_ne_zero 3 hu_ne) (3 * a + 1)).mp hu3_mem
        rw [← Ideal.span_singleton_pow, vP_pow p (mt Ideal.span_singleton_eq_bot.mp hu_ne) 3, hvu] at hval
        omega
      exact (min_le_left _ _).trans (by omega)
  · -- (3) `s ≠ 0 → a_i^4 ≤ span {s} ⊔ span {v^2}`
    intro hs_ne
    have hs_sp : Ideal.span ({s} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hs_ne
    have hsup_ne : Ideal.span ({s} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K)) ≠ ⊥ :=
      fun h => hs_sp (le_bot_iff.mp (le_sup_left.trans h.le))
    refine hle_of_vP (pow_ne_zero 4 ha_ne) hsup_ne fun p => ?_
    rw [vP_pow p ha_ne 4, vP_sup p hs_sp hv2_sp, ← Ideal.span_singleton_pow, vP_pow p hv_sp 2]
    set a := vP p a_i
    set e := vP p (Ideal.span ({v} : Set (𝓞 K)))
    by_cases hle : e ≤ 2 * a
    · exact (min_le_right _ _).trans (by omega)
    · push Not at hle
      obtain ⟨hu_ne, hvu⟩ := hvp_u p (by omega)
      have hvs_le : vP p (Ideal.span ({s} : Set (𝓞 K))) ≤ 4 * a := by
        by_contra hgt; push Not at hgt
        have hs_mem : s ∈ p.asIdeal ^ (4 * a + 1) := (mem_pow_iff_le_vP_span p hs_ne (4 * a + 1)).mpr hgt
        have hdiff_mem : s - u ^ 4 ∈ p.asIdeal ^ (4 * a + 1) := by
          have h1 : Ideal.span ({v ^ 2} : Set (𝓞 K)) ≤ p.asIdeal ^ (4 * a + 1) := by
            rw [le_pow_iff_le_vP p hv2_sp, ← Ideal.span_singleton_pow, vP_pow p hv_sp 2]; omega
          exact h1 hs_mod
        have hu4_mem : u ^ 4 ∈ p.asIdeal ^ (4 * a + 1) := by
          have : u ^ 4 = s - (s - u ^ 4) := by ring
          rw [this]; exact Ideal.sub_mem _ hs_mem hdiff_mem
        have hval := (mem_pow_iff_le_vP_span p (pow_ne_zero 4 hu_ne) (4 * a + 1)).mp hu4_mem
        rw [← Ideal.span_singleton_pow, vP_pow p (mt Ideal.span_singleton_eq_bot.mp hu_ne) 4, hvu] at hval
        omega
      exact (min_le_left _ _).trans hvs_le
  · -- (4) `span {6} * a_i^3 ≤ span {6 ξ^2} ⊔ span {v^3}` whenever `u - ξ ∈ span {v^2}`
    intro ξ huξ
    have h6_ne : (6 : 𝓞 K) ≠ 0 := by norm_num
    have h6_sp : Ideal.span ({(6 : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h6_ne
    have hsup_ne : Ideal.span ({6 * ξ ^ 2} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K)) ≠ ⊥ :=
      fun h => hv3_sp (le_bot_iff.mp (le_sup_right.trans h.le))
    refine hle_of_vP (mul_ne_zero h6_sp (pow_ne_zero 3 ha_ne)) hsup_ne fun p => ?_
    rw [vP_mul p h6_sp (pow_ne_zero 3 ha_ne), vP_pow p ha_ne 3]
    set a := vP p a_i
    set e := vP p (Ideal.span ({v} : Set (𝓞 K)))
    by_cases hle : e ≤ a
    · have h1 : vP p (Ideal.span ({6 * ξ ^ 2} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K))) ≤ 3 * e := by
        have hdvd : Ideal.span ({6 * ξ ^ 2} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K)) ∣
            Ideal.span ({v ^ 3} : Set (𝓞 K)) := Ideal.dvd_iff_le.mpr le_sup_right
        have hle_nf := (dvd_iff_normalizedFactors_le_normalizedFactors hsup_ne hv3_sp).mp hdvd
        have hc : vP p (Ideal.span ({6 * ξ ^ 2} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K))) ≤
            vP p (Ideal.span ({v ^ 3} : Set (𝓞 K))) := Multiset.count_le_of_le p.asIdeal hle_nf
        exact hc.trans (le_of_eq (by rw [← Ideal.span_singleton_pow, vP_pow p hv_sp 3]))
      omega
    · push Not at hle
      obtain ⟨hu_ne, hvu⟩ := hvp_u p hle
      -- Since `u - ξ ∈ span {v^2} ≤ p^(2e) ≤ p^(a + 1)` and `v_p(u) = a`, we have `ξ ≠ 0` and `v_p(ξ) = a`!
      have hξ_ne : ξ ≠ 0 := by
        intro hξ0
        have hu_mem : u ∈ p.asIdeal ^ (a + 1) := by
          have h1 : Ideal.span ({v ^ 2} : Set (𝓞 K)) ≤ p.asIdeal ^ (a + 1) := by
            rw [le_pow_iff_le_vP p hv2_sp, ← Ideal.span_singleton_pow, vP_pow p hv_sp 2]; omega
          have : u = u - ξ := by rw [hξ0, sub_zero]
          rw [this]; exact h1 huξ
        have := (mem_pow_iff_le_vP_span p hu_ne (a + 1)).mp hu_mem
        omega
      have hvξ : vP p (Ideal.span ({ξ} : Set (𝓞 K))) ≤ a := by
        by_contra hgt; push Not at hgt
        have hξ_mem : ξ ∈ p.asIdeal ^ (a + 1) := (mem_pow_iff_le_vP_span p hξ_ne (a + 1)).mpr hgt
        have hdiff_mem : u - ξ ∈ p.asIdeal ^ (a + 1) := by
          have h1 : Ideal.span ({v ^ 2} : Set (𝓞 K)) ≤ p.asIdeal ^ (a + 1) := by
            rw [le_pow_iff_le_vP p hv2_sp, ← Ideal.span_singleton_pow, vP_pow p hv_sp 2]; omega
          exact h1 huξ
        have hu_mem : u ∈ p.asIdeal ^ (a + 1) := by
          have : u = (u - ξ) + ξ := by ring
          rw [this]; exact Ideal.add_mem _ hdiff_mem hξ_mem
        have := (mem_pow_iff_le_vP_span p hu_ne (a + 1)).mp hu_mem
        omega
      have h6ξ2_ne : (6 : 𝓞 K) * ξ ^ 2 ≠ 0 := mul_ne_zero h6_ne (pow_ne_zero 2 hξ_ne)
      rw [vP_sup p (mt Ideal.span_singleton_eq_bot.mp h6ξ2_ne) hv3_sp,
        ← Ideal.span_singleton_mul_span_singleton,
        vP_mul p h6_sp (mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero 2 hξ_ne)),
        ← Ideal.span_singleton_pow, vP_pow p (mt Ideal.span_singleton_eq_bot.mp hξ_ne) 2]
      exact (min_le_left _ _).trans (by omega)

end Faye261207466
