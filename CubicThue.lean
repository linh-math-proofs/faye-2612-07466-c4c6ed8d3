module

public import CubicCusp
public import UniversalHeight

/-! # CubicThue: `𝓞 K` Chan–Koymans Cusp Bound (Theorem 2.4) and Cubic 100% Conjecture

Proves Theorem 2.4 (`cusp_dyadic_count`, the `𝓞 K` Chan–Koymans cusp bound for arbitrary class
number `h_K ≥ 1`) and combines it with `UniversalHeight.cubic_hessian_cap` (Theorem 1.3(2),
using only the explicit `LineHeightWith` hypothesis `SharpMordell.SharpMordellLineHeight`) to establish
Conjecture 1.1 (`thue_conj_degree_three`) for binary cubic forms over `ℚ` and every imaginary
quadratic field. -/

@[expose] public section

namespace Faye261207466

open scoped NumberField
open IsDedekindDomain UniqueFactorizationMonoid Filter Topology

/-! ### Section 1: Helpers for Elementary Counting over `𝓞 K` -/

/-- Number of elements of `𝓞 K` generating a fixed nonzero principal ideal is at most `3^d`. -/
private lemma card_generators_le {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ({x : 𝓞 K | Ideal.span ({x} : Set (𝓞 K)) = I}).Finite ∧
    (({x : 𝓞 K | Ideal.span ({x} : Set (𝓞 K)) = I}).ncard : ℝ) ≤ (3 : ℝ) ^ Module.finrank ℚ K := by
  classical
  by_cases hne : ({x : 𝓞 K | Ideal.span ({x} : Set (𝓞 K)) = I}).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hx₀_ne : x₀ ≠ 0 := fun h0 => hI (hx₀ ▸ (Ideal.span_singleton_eq_bot.mpr h0))
    have hx₀_norm_pos : 0 < ‖ι (x₀ : K)‖ :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hK ι hx₀_ne)
    -- Every `x` with `span {x} = span {x₀}` satisfies `x = u * x₀` for a unit `u ∈ ballSet ι 1`!
    have hsub : {x : 𝓞 K | Ideal.span ({x} : Set (𝓞 K)) = I} ⊆
        (fun u : 𝓞 K => u * x₀) '' ballSet ι 1 := by
      intro x hx
      have hsp : Ideal.span ({x} : Set (𝓞 K)) = Ideal.span ({x₀} : Set (𝓞 K)) := hx.trans hx₀.symm
      have hdvd : x₀ ∣ x := Ideal.mem_span_singleton.mp (hsp ▸ Ideal.subset_span rfl)
      rcases hdvd with ⟨u, rfl⟩
      refine ⟨u, ?_, mul_comm u x₀⟩
      change ‖ι (u : K)‖ ≤ 1
      have hnorm_eq : Ideal.absNorm (Ideal.span ({x₀ * u} : Set (𝓞 K))) =
          Ideal.absNorm (Ideal.span ({x₀} : Set (𝓞 K))) := congrArg Ideal.absNorm hsp
      have hpow : ‖ι (x₀ : K)‖ ^ Module.finrank ℚ K * ‖ι (u : K)‖ ^ Module.finrank ℚ K =
          ‖ι (x₀ : K)‖ ^ Module.finrank ℚ K := by
        rw [← mul_pow, ← norm_mul, ← map_mul]
        have hcoe : ((x₀ * u : 𝓞 K) : K) = (x₀ : K) * (u : K) := map_mul _ _ _
        rw [← hcoe, norm_pow_finrank_eq_absNorm_span hK ι (x₀ * u),
          norm_pow_finrank_eq_absNorm_span hK ι x₀]
        exact_mod_cast hnorm_eq
      have hu_pow : ‖ι (u : K)‖ ^ Module.finrank ℚ K = 1 := by
        have hpos : 0 < ‖ι (x₀ : K)‖ ^ Module.finrank ℚ K := pow_pos hx₀_norm_pos _
        nlinarith
      by_contra hgt; push Not at hgt
      have h1 : 1 < ‖ι (u : K)‖ ^ Module.finrank ℚ K :=
        one_lt_pow₀ hgt (Nat.ne_of_gt (finrank_pos_of_isQOrIQ hK))
      linarith
    have hfin_img : ((fun u : 𝓞 K => u * x₀) '' ballSet ι 1).Finite :=
      (ballSet_finite hK ι 1).image _
    refine ⟨hfin_img.subset hsub, ?_⟩
    have hcard : ({x : 𝓞 K | Ideal.span ({x} : Set (𝓞 K)) = I}).ncard ≤ (ballSet ι 1).ncard :=
      (Set.ncard_le_ncard hsub hfin_img).trans (Set.ncard_image_le (ballSet_finite hK ι 1))
    exact le_trans (Nat.cast_le.mpr hcard) (by simpa using ballCount_le_three_pow hK ι le_rfl)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨Set.finite_empty, by simp⟩

/-- Sum of `‖ι x‖^(-d)` over nonzero `x ∈ J` with `‖ι x‖ ≤ R`:
bounded by `C * N(J)⁻¹ * (1 + log (R^d))` for `R ≥ 1`. -/
private lemma sum_inv_norm_ideal_elements {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Ideal (𝓞 K)), J ≠ ⊥ → ∀ (R : ℝ), 1 ≤ R →
      ∀ (S : Finset (𝓞 K)), (∀ x ∈ S, x ≠ 0 ∧ x ∈ J ∧ ‖ι (x : K)‖ ≤ R) →
        ∑ x ∈ S, (‖ι (x : K)‖ ^ Module.finrank ℚ K)⁻¹ ≤
          C * (Ideal.absNorm J : ℝ)⁻¹ * (1 + Real.log (R ^ Module.finrank ℚ K)) := by
  classical
  let d := Module.finrank ℚ K
  obtain ⟨C1, hC1_pos, hsum1⟩ := sum_ideals_rpow_le hK ι 1 zero_le_one
  refine ⟨(3 : ℝ) ^ d * C1, by positivity, ?_⟩
  intro J hJ R hR S hS
  have hRd_ge1 : 1 ≤ R ^ d := one_le_pow₀ hR
  -- Map each `x ∈ S` to the quotient ideal `b(x)` with `span {x} = J * b(x)`!
  have hex_b : ∀ x ∈ S, ∃ b : Ideal (𝓞 K), b ≠ ⊥ ∧ Ideal.span ({x} : Set (𝓞 K)) = J * b := by
    intro x hx
    have hx_ne : x ≠ 0 := (hS x hx).1
    have hx_J : x ∈ J := (hS x hx).2.1
    have hdvd : J ∣ Ideal.span ({x} : Set (𝓞 K)) :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_J))
    rcases hdvd with ⟨b, hb⟩
    have hb_ne : b ≠ ⊥ := by
      intro hb0; rw [hb0, Ideal.mul_bot] at hb; exact mt Ideal.span_singleton_eq_bot.mp hx_ne hb
    exact ⟨b, hb_ne, hb⟩
  let toB : 𝓞 K → Ideal (𝓞 K) := fun x =>
    if hx : x ∈ S then (hex_b x hx).choose else ⊤
  let BSet : Finset (Ideal (𝓞 K)) := S.image toB
  have hBSet_prop : ∀ b ∈ BSet, b ≠ ⊥ ∧ (Ideal.absNorm b : ℝ) ≤ R ^ d := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
    dsimp only [toB]; rw [dif_pos hx]
    set b₀ := (hex_b x hx).choose
    have hb₀_ne : b₀ ≠ ⊥ := (hex_b x hx).choose_spec.1
    have hb₀_eq : Ideal.span ({x} : Set (𝓞 K)) = J * b₀ := (hex_b x hx).choose_spec.2
    refine ⟨hb₀_ne, ?_⟩
    have hNJ : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ)
    have hprod : (Ideal.absNorm J : ℝ) * (Ideal.absNorm b₀ : ℝ) ≤ R ^ d := by
      have h1 : (Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K))) : ℝ) =
          (Ideal.absNorm J : ℝ) * (Ideal.absNorm b₀ : ℝ) := by
        rw [hb₀_eq, map_mul, Nat.cast_mul]
      rw [← h1, ← norm_pow_finrank_eq_absNorm_span hK ι x]
      exact pow_le_pow_left₀ (norm_nonneg _) (hS x hx).2.2 d
    nlinarith [Nat.cast_nonneg (α := ℝ) (Ideal.absNorm b₀)]
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem toB hx)]
  have hfib_bd : ∀ b ∈ BSet,
      ∑ x ∈ S.filter (fun x => toB x = b), (‖ι (x : K)‖ ^ d)⁻¹ ≤
        (3 : ℝ) ^ d * (Ideal.absNorm J : ℝ)⁻¹ * (Ideal.absNorm b : ℝ) ^ (-(1 : ℝ)) := by
    intro b hb
    have hb_ne := (hBSet_prop b hb).1
    have hterm : ∀ x ∈ S.filter (fun x => toB x = b),
        (‖ι (x : K)‖ ^ d)⁻¹ = (Ideal.absNorm J : ℝ)⁻¹ * (Ideal.absNorm b : ℝ) ^ (-(1 : ℝ)) := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hxb := (Finset.mem_filter.mp hx).2
      dsimp only [toB] at hxb; rw [dif_pos hxS] at hxb
      have hsp : Ideal.span ({x} : Set (𝓞 K)) = J * b := by
        rw [← hxb]; exact (hex_b x hxS).choose_spec.2
      rw [norm_pow_finrank_eq_absNorm_span hK ι x, hsp, map_mul, Nat.cast_mul, mul_inv,
        Real.rpow_neg_one]
    have hcard_fib : ((S.filter (fun x => toB x = b)).card : ℝ) ≤ (3 : ℝ) ^ d := by
      have hsub : ((S.filter (fun x => toB x = b)) : Set (𝓞 K)) ⊆
          {x : 𝓞 K | Ideal.span ({x} : Set (𝓞 K)) = J * b} := by
        intro x hx
        have hxS := (Finset.mem_filter.mp hx).1
        have hxb := (Finset.mem_filter.mp hx).2
        dsimp only [toB] at hxb; rw [dif_pos hxS] at hxb
        change Ideal.span ({x} : Set (𝓞 K)) = J * b
        rw [← hxb]; exact (hex_b x hxS).choose_spec.2
      have hgen := card_generators_le hK ι (J * b) (mul_ne_zero hJ hb_ne)
      have hnc : (S.filter (fun x => toB x = b)).card ≤
          ({x : 𝓞 K | Ideal.span ({x} : Set (𝓞 K)) = J * b}).ncard := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub hgen.1
      exact le_trans (by exact_mod_cast hnc) hgen.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    calc
      ((S.filter (fun x => toB x = b)).card : ℝ) * ((Ideal.absNorm J : ℝ)⁻¹ * (Ideal.absNorm b : ℝ) ^ (-(1 : ℝ)))
          ≤ (3 : ℝ) ^ d * ((Ideal.absNorm J : ℝ)⁻¹ * (Ideal.absNorm b : ℝ) ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_fib (by positivity)
      _ = (3 : ℝ) ^ d * (Ideal.absNorm J : ℝ)⁻¹ * (Ideal.absNorm b : ℝ) ^ (-(1 : ℝ)) := by ring
  have hsum_B := hsum1 (R ^ d) BSet hRd_ge1 hBSet_prop
  simp only [lt_self_iff_false, ↓reduceIte] at hsum_B
  calc
    ∑ b ∈ BSet, ∑ x ∈ S.filter (fun x => toB x = b), (‖ι (x : K)‖ ^ d)⁻¹
        ≤ ∑ b ∈ BSet, (3 : ℝ) ^ d * (Ideal.absNorm J : ℝ)⁻¹ * (Ideal.absNorm b : ℝ) ^ (-(1 : ℝ)) :=
      Finset.sum_le_sum hfib_bd
    _ = (3 : ℝ) ^ d * (Ideal.absNorm J : ℝ)⁻¹ * ∑ b ∈ BSet, (Ideal.absNorm b : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Finset.mul_sum]
    _ ≤ (3 : ℝ) ^ d * (Ideal.absNorm J : ℝ)⁻¹ * (C1 * (1 + Real.log (R ^ d))) :=
      mul_le_mul_of_nonneg_left hsum_B (by positivity)
    _ = (3 : ℝ) ^ d * C1 * (Ideal.absNorm J : ℝ)⁻¹ * (1 + Real.log (R ^ d)) := by ring

/-- Elementary power-vs-log bound: for any `δ > 0`, `1 + log T ≤ (1 + 1 / δ) * T^δ` for `T ≥ 1`. -/
private lemma one_add_log_le_rpow {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) :
    1 + Real.log T ≤ (1 + 1 / δ) * T ^ δ := by
  have hT_pos : 0 < T := by linarith
  have h1 : δ * Real.log T + 1 ≤ Real.exp (δ * Real.log T) := Real.add_one_le_exp _
  have h2 : T ^ δ = Real.exp (δ * Real.log T) := by
    rw [Real.rpow_def_of_pos hT_pos, mul_comm]
  rw [← h2] at h1
  have hge1 : 1 ≤ T ^ δ := Real.one_le_rpow hT (le_of_lt hδ)
  have hlog : Real.log T ≤ (1 / δ) * T ^ δ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
  nlinarith

/-! ### Section 2: Step 1 Approximation Setup for Chan–Koymans -/

private lemma exists_cusp_alpha {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) {B Z : ℝ} (hB : 1 ≤ B) (hZ_ge : 256 * B ^ ((2 : ℝ) / 3) ≤ Z)
    {c₄ c₆ : 𝓞 K} (hdiff : ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B)
    (hZ_lo : Z ≤ ‖ι (c₄ : K)‖) :
    ∃ α : ℂ, α ^ 2 = ι (c₄ : K) ∧
      ‖α ^ 3 - ι (c₆ : K)‖ ≤ B / Z ^ ((3 : ℝ) / 2) ∧ (Module.finrank ℚ K = 1 → α.im = 0) := by
  have hB_pos : 0 < B := by linarith
  have hZ_ge256 : 256 ≤ Z := by
    have : 1 ≤ B ^ ((2 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
    nlinarith
  have hZ_pos : 0 < Z := by linarith
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_pow_nat_eq (ι (c₄ : K)) (show 0 < 2 by omega)
  have hα₀_real : Module.finrank ℚ K = 1 → α₀.im = 0 := by
    intro hd1
    have hc4_im : (ι (c₄ : K)).im = 0 := im_eq_zero_of_finrank_one hd1 ι (c₄ : K)
    have hc6_im : (ι (c₆ : K)).im = 0 := im_eq_zero_of_finrank_one hd1 ι (c₆ : K)
    have hc4_re_pos : 0 < (ι (c₄ : K)).re := by
      by_contra hle; push Not at hle
      have hc4_norm : ‖ι (c₄ : K)‖ = -(ι (c₄ : K)).re := by
        rw [Complex.norm_def, Complex.normSq_apply, hc4_im, mul_zero, add_zero, ← sq,
          Real.sqrt_sq_eq_abs, abs_of_nonpos hle]
      have hre_le : (ι (c₄ : K)).re ≤ -Z := by linarith
      have hdiff_re : (ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)).re =
          (ι (c₄ : K)).re ^ 3 - (ι (c₆ : K)).re ^ 2 := by
        simp only [map_sub, map_pow, Complex.sub_re]
        have h3 : (ι (c₄ : K) ^ 3).re = (ι (c₄ : K)).re ^ 3 := by
          rw [pow_succ, pow_two]; simp [Complex.mul_re, Complex.mul_im, hc4_im]; ring
        have h2 : (ι (c₆ : K) ^ 2).re = (ι (c₆ : K)).re ^ 2 := by
          rw [pow_two]; simp [Complex.mul_re, hc6_im]; ring
        rw [h3, h2]
      have hneg : (ι (c₄ : K)).re ^ 3 - (ι (c₆ : K)).re ^ 2 ≤ -Z ^ 3 := by
        have hsq : 0 ≤ (ι (c₆ : K)).re ^ 2 := sq_nonneg _
        have hpos_neg : Z ≤ -(ι (c₄ : K)).re := by linarith
        have hcub' : Z ^ 3 ≤ (-(ι (c₄ : K)).re) ^ 3 := pow_le_pow_left₀ (le_of_lt hZ_pos) hpos_neg 3
        have hcub : (ι (c₄ : K)).re ^ 3 ≤ -Z ^ 3 := by
          linarith [show (-(ι (c₄ : K)).re) ^ 3 = -((ι (c₄ : K)).re ^ 3) by ring]
        linarith
      have hnorm_ge : Z ^ 3 ≤ ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ := by
        have hZ3_pos : 0 < Z ^ 3 := pow_pos hZ_pos 3
        calc
          Z ^ 3 ≤ |(ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)).re| := by
            rw [hdiff_re, abs_of_nonpos (by linarith)]; linarith
          _ ≤ ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ := Complex.abs_re_le_norm _
      have hZ3_gt : B < Z ^ 3 := by
        have h1 : B ^ 2 ≤ (Z / 256) ^ 3 := by
          have h2 := pow_le_pow_left₀ (by positivity) (show B ^ ((2 : ℝ) / 3) ≤ Z / 256 by linarith) 3
          rw [← Real.rpow_natCast (B ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (le_of_lt hB_pos)] at h2
          norm_num at h2
          exact h2
        have hB2 : B ≤ B ^ 2 := by nlinarith
        have h256 : (Z / 256) ^ 3 < Z ^ 3 := by
          have hZ3_pos : 0 < Z ^ 3 := pow_pos hZ_pos 3
          rw [div_pow, div_lt_iff₀ (by norm_num)]
          linarith
        linarith
      linarith
    have hre_sq : α₀.re ^ 2 - α₀.im ^ 2 = (ι (c₄ : K)).re := by
      have := congrArg Complex.re hα₀
      simpa [sq, Complex.mul_re] using this
    have him_sq : 2 * α₀.re * α₀.im = 0 := by
      have := congrArg Complex.im hα₀
      rw [hc4_im] at this
      simp only [sq, Complex.mul_im] at this
      linarith
    by_contra him_ne
    have hre0 : α₀.re = 0 := by
      rcases mul_eq_zero.mp him_sq with h1 | h2
      · linarith
      · exact absurd h2 him_ne
    rw [hre0] at hre_sq
    nlinarith [sq_nonneg α₀.im]
  have hprod : ‖α₀ ^ 3 - ι (c₆ : K)‖ * ‖(-α₀) ^ 3 - ι (c₆ : K)‖ ≤ B := by
    rw [← norm_mul]
    have hfac : (α₀ ^ 3 - ι (c₆ : K)) * ((-α₀) ^ 3 - ι (c₆ : K)) =
        -ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K) := by
      have hc4_3 : ι ((c₄ ^ 3 : 𝓞 K) : K) = α₀ ^ 6 := by
        simp only [map_pow, ← hα₀, ← pow_mul]
      have hsub : ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K) = ι ((c₄ ^ 3 : 𝓞 K) : K) - ι (c₆ : K) ^ 2 := by
        simp only [map_sub, map_pow]
      rw [hsub, hc4_3]; ring
    rw [hfac, norm_neg]; exact hdiff
  have hα₀_norm : Z ^ ((3 : ℝ) / 2) ≤ ‖α₀ ^ 3‖ := by
    have h1 : ‖α₀‖ ^ 2 = ‖ι (c₄ : K)‖ := by rw [← norm_pow, hα₀]
    have h2 : ‖α₀ ^ 3‖ ^ 2 = ‖ι (c₄ : K)‖ ^ 3 := by
      rw [norm_pow, ← pow_mul, mul_comm 3 2, pow_mul, h1]
    have h3 : (Z ^ ((3 : ℝ) / 2)) ^ 2 ≤ ‖α₀ ^ 3‖ ^ 2 := by
      rw [h2, ← Real.rpow_natCast (Z ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (le_of_lt hZ_pos)]
      norm_num
      exact pow_le_pow_left₀ (le_of_lt hZ_pos) hZ_lo 3
    exact le_of_sq_le_sq h3 (norm_nonneg _)
  have hsum : 2 * ‖α₀ ^ 3‖ ≤ ‖α₀ ^ 3 - ι (c₆ : K)‖ + ‖(-α₀) ^ 3 - ι (c₆ : K)‖ := by
    have htri := norm_sub_le (α₀ ^ 3 - ι (c₆ : K)) ((-α₀) ^ 3 - ι (c₆ : K))
    have heq : (α₀ ^ 3 - ι (c₆ : K)) - ((-α₀) ^ 3 - ι (c₆ : K)) = (2 : ℂ) * α₀ ^ 3 := by ring
    rw [heq, norm_mul, Complex.norm_ofNat] at htri
    linarith
  by_cases hle : ‖α₀ ^ 3 - ι (c₆ : K)‖ ≤ ‖(-α₀) ^ 3 - ι (c₆ : K)‖
  · refine ⟨α₀, hα₀, ?_, hα₀_real⟩
    rw [le_div_iff₀ (by positivity)]
    have hge : Z ^ ((3 : ℝ) / 2) ≤ ‖(-α₀) ^ 3 - ι (c₆ : K)‖ := by linarith
    exact (mul_le_mul_of_nonneg_left hge (norm_nonneg _)).trans hprod
  · refine ⟨-α₀, by rw [neg_sq]; exact hα₀, ?_, fun hd1 => by simp [hα₀_real hd1]⟩
    rw [le_div_iff₀ (by positivity)]
    have hge : Z ^ ((3 : ℝ) / 2) ≤ ‖α₀ ^ 3 - ι (c₆ : K)‖ := by linarith
    exact (mul_le_mul_of_nonneg_left hge (norm_nonneg _)).trans (by rw [mul_comm]; exact hprod)

/-- For `(c₄, c₆)` in the dyadic cusp range `Z ≤ |c₄| < 2Z` with `0 < |c₄³ - c₆²| ≤ B` and
`Z ≥ C₀ B^(2/3)`, produces the shifted Mordell tuple `(i, u, v, α, r, w, s)` satisfying
all size bounds (2.7)–(2.12) and local divisibility (2.13). -/
private lemma cusp_mordell_witness {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {hK_num M : ℕ} {a : Fin hK_num → Ideal (𝓞 K)}
    (hM1 : 1 ≤ M)
    (ha_prop : ∀ i, a i ≠ ⊥ ∧ Ideal.absNorm (a i) ≤ M)
    (ha_cls : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      ∃ (i : Fin hK_num) (x y : 𝓞 K), x ≠ 0 ∧ y ≠ 0 ∧
        Ideal.span ({x} : Set (𝓞 K)) * I = Ideal.span ({y} : Set (𝓞 K)) * a i)
    {lam : ℝ} (hlam1 : 1 ≤ lam)
    (hmink : ∀ (α : ℂ), (Module.finrank ℚ K = 1 → α.im = 0) → ∀ (V : ℝ), 1 ≤ V →
      ∃ u₀ v₀ : 𝓞 K, (u₀ ≠ 0 ∨ v₀ ≠ 0) ∧ ‖ι (v₀ : K)‖ ≤ lam * V ∧
        ‖ι (u₀ : K) - ι (v₀ : K) * α‖ ≤ lam * V⁻¹)
    {B Z : ℝ} (hB : 1 ≤ B)
    (hZ : (16 * (lam * (M : ℝ) ^ ((1 : ℝ) / (Module.finrank ℚ K : ℝ))) ^ 2) ^ 2 * B ^ ((2 : ℝ) / 3) ≤ Z)
    {c₄ c₆ : 𝓞 K} (hne : c₄ ^ 3 - c₆ ^ 2 ≠ 0)
    (hdiff : ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B)
    (hZ_lo : Z ≤ ‖ι (c₄ : K)‖) (hZ_hi : ‖ι (c₄ : K)‖ < 2 * Z) :
    let d := Module.finrank ℚ K
    let Λ : ℝ := lam * (M : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let V : ℝ := Z ^ ((1 : ℝ) / 4) / B ^ ((1 : ℝ) / 6)
    ∃ (i : Fin hK_num) (u v : 𝓞 K) (α : ℂ),
      α ^ 2 = ι (c₄ : K) ∧
      ‖α ^ 3 - ι (c₆ : K)‖ ≤ B / Z ^ ((3 : ℝ) / 2) ∧
      Ideal.span ({u, v} : Set (𝓞 K)) = a i ∧
      v ≠ 0 ∧ 1 ≤ ‖ι (v : K)‖ ∧ ‖ι (v : K)‖ ≤ Λ * V ∧
      ‖ι (u : K) - ι (v : K) * α‖ ≤ Λ * V⁻¹ ∧
      ‖ι (u : K) - ι (v : K) * α‖ ≤ 1 / 4 ∧
      (∀ j : Fin 4, (1 / 2 : ℝ) * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) ≤ ‖ι (u : K) + (j.1 : ℂ) * ι (v : K) * α‖ ∧
        ‖ι (u : K) + (j.1 : ℂ) * ι (v : K) * α‖ ≤ 6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2)) ∧
      ‖ι (mordellR c₄ u v : K)‖ ≤ 6 * Λ * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 4) ∧
      ‖ι (mordellW c₄ c₆ u v : K)‖ ≤ (6 * Λ ^ 2 + 2) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) ∧
      ‖ι (mordellS c₄ c₆ u v : K)‖ ≤ (6 * Λ ^ 3 + 48 * Λ ^ 3) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) := by
  classical
  intro d Λ V
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hB_pos : 0 < B := by linarith
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hΛ_ge1 : 1 ≤ Λ := by
    have : 1 ≤ (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Real.one_le_rpow hM_ge1 (by positivity)
    nlinarith
  let C₀ : ℝ := (16 * Λ ^ 2) ^ 2
  have hC₀_ge : 256 ≤ C₀ := by
    have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
    dsimp only [C₀]; nlinarith
  have hZ_ge : 256 * B ^ ((2 : ℝ) / 3) ≤ Z := le_trans (mul_le_mul_of_nonneg_right hC₀_ge (by positivity)) hZ
  have hZ_ge256 : 256 ≤ Z := by
    have : 1 ≤ B ^ ((2 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
    nlinarith
  have hZ_pos : 0 < Z := by linarith
  have hV_ge : 4 * Λ ≤ V := by
    have h1 : (4 * Λ) ^ 4 * B ^ ((2 : ℝ) / 3) ≤ Z := by
      have : (4 * Λ) ^ 4 = C₀ := by dsimp only [C₀]; ring
      rw [this]; exact hZ
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (4 * Λ) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (le_of_lt hB_pos)] at h2
    norm_num at h2
    dsimp only [V]
    rw [le_div_iff₀ (by positivity)]
    exact h2
  have hV_ge1 : 1 ≤ V := by linarith
  obtain ⟨α, hα_sq, hα_diff, hα_real⟩ := exists_cusp_alpha ι hB hZ_ge hdiff hZ_lo
  -- Apply Dirichlet–Minkowski and class-group scaling
  obtain ⟨u₀, v₀, huv₀_ne, hv₀_bd, hγ₀_bd⟩ := hmink α hα_real V hV_ge1
  let I₀ := Ideal.span ({u₀, v₀} : Set (𝓞 K))
  have hI₀_ne : I₀ ≠ ⊥ := by
    intro h0
    rcases huv₀_ne with hu | hv
    · exact hu (Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span (Set.mem_insert _ _)))
    · exact hv (Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨i, x, y, hx_ne, hy_ne, hcls⟩ := ha_cls I₀ hI₀_ne
  obtain ⟨u, v, huv_span, hu_eq, hv_eq, hxy_bd⟩ :=
    scale_pair_to_class_rep hK ι hI₀_ne (ha_prop i).1 hx_ne hy_ne hcls rfl
  have hβ_le : ‖ι ((x : K) / (y : K))‖ ≤ (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    hxy_bd.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (ha_prop i).2) (by positivity))
  have hv_bd : ‖ι (v : K)‖ ≤ Λ * V := by
    rw [hv_eq, map_mul, norm_mul]
    calc
      ‖ι ((x : K) / (y : K))‖ * ‖ι (v₀ : K)‖
          ≤ (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (lam * V) :=
        mul_le_mul hβ_le hv₀_bd (norm_nonneg _) (by positivity)
      _ = Λ * V := by dsimp only [Λ]; ring
  have hγ_bd : ‖ι (u : K) - ι (v : K) * α‖ ≤ Λ * V⁻¹ := by
    have hfac : ι (u : K) - ι (v : K) * α = ι ((x : K) / (y : K)) * (ι (u₀ : K) - ι (v₀ : K) * α) := by
      rw [hu_eq, hv_eq, map_mul, map_mul]; ring
    rw [hfac, norm_mul]
    calc
      ‖ι ((x : K) / (y : K))‖ * ‖ι (u₀ : K) - ι (v₀ : K) * α‖
          ≤ (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (lam * V⁻¹) :=
        mul_le_mul hβ_le hγ₀_bd (norm_nonneg _) (by positivity)
      _ = Λ * V⁻¹ := by dsimp only [Λ]; ring
  have hγ_le_quarter : ‖ι (u : K) - ι (v : K) * α‖ ≤ 1 / 4 := by
    refine hγ_bd.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hu_ne : u ≠ 0 := by
      intro hu0
      have : a i = ⊥ := by
        rw [← huv_span, hu0, hv0]
        rw [Ideal.span_eq_bot]; intro t ht; rcases ht with rfl | rfl <;> rfl
      exact (ha_prop i).1 this
    have h1 := one_le_norm_of_ne_zero hK ι hu_ne
    rw [hv0] at hγ_le_quarter
    simp only [map_zero, zero_mul, sub_zero] at hγ_le_quarter
    linarith
  have hv_ge1 : 1 ≤ ‖ι (v : K)‖ := one_le_norm_of_ne_zero hK ι hv_ne
  -- Bounds on `‖α‖` and `‖u + j v α‖` (2.8)
  have hα_lo : Z ^ ((1 : ℝ) / 2) ≤ ‖α‖ := by
    have h1 : (Z ^ ((1 : ℝ) / 2)) ^ 2 ≤ ‖α‖ ^ 2 := by
      rw [← norm_pow, hα_sq, ← Real.rpow_natCast (Z ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul (le_of_lt hZ_pos)]
      norm_num; exact hZ_lo
    exact le_of_sq_le_sq h1 (norm_nonneg α)
  have hZ12_ge16 : 16 ≤ Z ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (by norm_num) hZ_ge256 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h2 : (256 : ℝ) ^ ((1 : ℝ) / 2) = 16 := by
      have : (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast (16 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hprod_ge16 : 16 ≤ ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) := by
    simpa only [one_mul] using mul_le_mul hv_ge1 hZ12_ge16 (by norm_num) (norm_nonneg _)
  have hmain_lo_bound : ∀ j : Fin 4,
      (1 / 2 : ℝ) * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) ≤ ‖ι (u : K) + (j.1 : ℂ) * ι (v : K) * α‖ ∧
      ‖ι (u : K) + (j.1 : ℂ) * ι (v : K) * α‖ ≤ 6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) := by
    have hα_hi' : ‖α‖ ≤ (29 / 20 : ℝ) * Z ^ ((1 : ℝ) / 2) := by
      have hsq1 : (Z ^ ((1 : ℝ) / 2)) ^ 2 = Z := by
        rw [← Real.rpow_natCast (Z ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (le_of_lt hZ_pos)]; norm_num
      have h1 : ‖α‖ ^ 2 ≤ ((29 / 20 : ℝ) * Z ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [← norm_pow, hα_sq, mul_pow, hsq1]; linarith
      exact le_of_sq_le_sq h1 (by positivity)
    intro j
    have heq : ι (u : K) + (j.1 : ℂ) * ι (v : K) * α =
        ((j.1 + 1 : ℕ) : ℂ) * (ι (v : K) * α) + (ι (u : K) - ι (v : K) * α) := by
      push_cast; ring
    rw [heq]
    have hj_lo : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.1
    have hj_hi : ((j.1 + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show j.1 + 1 ≤ 4 by omega)
    have hmain_lo : ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) ≤ ‖((j.1 + 1 : ℕ) : ℂ) * (ι (v : K) * α)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h1 : 1 * (‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2)) ≤ ((j.1 + 1 : ℕ) : ℝ) * (‖ι (v : K)‖ * ‖α‖) :=
        mul_le_mul hj_lo (mul_le_mul_of_nonneg_left hα_lo (norm_nonneg _)) (by positivity) (by positivity)
      linarith
    have hmain_hi : ‖((j.1 + 1 : ℕ) : ℂ) * (ι (v : K) * α)‖ ≤ 6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) - 1 := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have h1 : ((j.1 + 1 : ℕ) : ℝ) * (‖ι (v : K)‖ * ‖α‖) ≤ 4 * (‖ι (v : K)‖ * ((29 / 20 : ℝ) * Z ^ ((1 : ℝ) / 2))) :=
        mul_le_mul hj_hi (mul_le_mul_of_nonneg_left hα_hi' (norm_nonneg _)) (by positivity) (by positivity)
      linarith
    constructor
    · have htri := norm_add_le (((j.1 + 1 : ℕ) : ℂ) * (ι (v : K) * α) + (ι (u : K) - ι (v : K) * α))
        (-(ι (u : K) - ι (v : K) * α))
      simp only [add_neg_cancel_right, norm_neg] at htri
      linarith
    · have htri := norm_add_le (((j.1 + 1 : ℕ) : ℂ) * (ι (v : K) * α)) (ι (u : K) - ι (v : K) * α)
      linarith
  have huj_bd := hmain_lo_bound
  -- Size bounds on `(r, w, s)` (2.12)
  have hmid := mordell_gamma_identities (ι (c₄ : K)) (ι (c₆ : K)) (ι (u : K)) (ι (v : K)) α hα_sq
  have hr_eq : ι (mordellR c₄ u v : K) = mordellR (ι (c₄ : K)) (ι (u : K)) (ι (v : K)) := by
    unfold mordellR; simp only [map_sub, map_mul, map_pow]
  have hw_eq : ι (mordellW c₄ c₆ u v : K) = mordellW (ι (c₄ : K)) (ι (c₆ : K)) (ι (u : K)) (ι (v : K)) := by
    unfold mordellW; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hs_eq : ι (mordellS c₄ c₆ u v : K) = mordellS (ι (c₄ : K)) (ι (c₆ : K)) (ι (u : K)) (ι (v : K)) := by
    unfold mordellS; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hV_inv_eq : V⁻¹ = B ^ ((1 : ℝ) / 6) / Z ^ ((1 : ℝ) / 4) := by
    dsimp only [V]; rw [inv_div]
  have hV_pow3 : V ^ 3 = Z ^ ((3 : ℝ) / 4) / B ^ ((1 : ℝ) / 2) := by
    dsimp only [V]
    rw [div_pow, ← Real.rpow_natCast (Z ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (le_of_lt hZ_pos),
      ← Real.rpow_natCast (B ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul (le_of_lt hB_pos)]
    norm_num
  have hV_pow2 : V ^ 2 = Z ^ ((1 : ℝ) / 2) / B ^ ((1 : ℝ) / 3) := by
    dsimp only [V]
    rw [div_pow, ← Real.rpow_natCast (Z ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul (le_of_lt hZ_pos),
      ← Real.rpow_natCast (B ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul (le_of_lt hB_pos)]
    norm_num
  have hr_bd : ‖ι (mordellR c₄ u v : K)‖ ≤ 6 * Λ * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 4) := by
    rw [hr_eq, hmid.1, norm_mul]
    have hu1 : ‖ι (u : K) + ι (v : K) * α‖ ≤ 6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) := by
      simpa using (huj_bd ⟨1, by omega⟩).2
    calc
      ‖ι (u : K) - ι (v : K) * α‖ * ‖ι (u : K) + ι (v : K) * α‖
          ≤ (Λ * V⁻¹) * (6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2)) :=
        mul_le_mul hγ_bd hu1 (norm_nonneg _) (by positivity)
      _ = 6 * Λ * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * (Z ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4)) := by
        rw [hV_inv_eq]; ring
      _ = 6 * Λ * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 4) := by
        congr 1; rw [← Real.rpow_sub hZ_pos]; norm_num
  have hterm_diff_v3 : ‖α ^ 3 - ι (c₆ : K)‖ * ‖ι (v : K)‖ ^ 3 ≤ 1 := by
    have hv3 : ‖ι (v : K)‖ ^ 3 ≤ (Λ * V) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hv_bd 3
    have hC₀_34 : Λ ^ 3 * B ^ ((1 : ℝ) / 2) / Z ^ ((3 : ℝ) / 4) ≤ 1 := by
      have h1 : (4 * Λ) ^ 3 * B ^ ((1 : ℝ) / 2) ≤ Z ^ ((3 : ℝ) / 4) := by
        have h2 := Real.rpow_le_rpow (by positivity) hZ (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hB_pos)] at h2
        have h3 : ((16 * Λ ^ 2) ^ 2) ^ ((3 : ℝ) / 4) = (4 * Λ) ^ 3 := by
          have : (16 * Λ ^ 2) ^ 2 = (4 * Λ) ^ 4 := by ring
          rw [this, ← Real.rpow_natCast (4 * Λ) 4, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h3] at h2
        norm_num at h2
        exact h2
      rw [div_le_one (by positivity)]
      nlinarith [Real.rpow_nonneg (le_of_lt hB_pos) ((1 : ℝ) / 2), pow_nonneg (by linarith : 0 ≤ Λ) 3]
    calc
      ‖α ^ 3 - ι (c₆ : K)‖ * ‖ι (v : K)‖ ^ 3
          ≤ (B / Z ^ ((3 : ℝ) / 2)) * (Λ * V) ^ 3 :=
        mul_le_mul hα_diff hv3 (by positivity) (by positivity)
      _ = Λ ^ 3 * (B / B ^ ((1 : ℝ) / 2)) * (Z ^ ((3 : ℝ) / 4) / Z ^ ((3 : ℝ) / 2)) := by
        rw [mul_pow, hV_pow3]; ring
      _ = Λ ^ 3 * B ^ ((1 : ℝ) / 2) / Z ^ ((3 : ℝ) / 4) := by
        have hB12 : B / B ^ ((1 : ℝ) / 2) = B ^ ((1 : ℝ) / 2) := by
          rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hB_pos _)), ← Real.rpow_add hB_pos]
          norm_num
        have hZ34 : Z ^ ((3 : ℝ) / 4) / Z ^ ((3 : ℝ) / 2) = (Z ^ ((3 : ℝ) / 4))⁻¹ := by
          rw [← Real.rpow_sub hZ_pos, show (3 : ℝ) / 4 - 3 / 2 = -((3 : ℝ) / 4) by ring,
            Real.rpow_neg (le_of_lt hZ_pos)]
        rw [hB12, hZ34]; ring
      _ ≤ 1 := hC₀_34
  have hw_bd : ‖ι (mordellW c₄ c₆ u v : K)‖ ≤ (6 * Λ ^ 2 + 2) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) := by
    rw [hw_eq, hmid.2.1]
    have hu2 : ‖ι (u : K) + 2 * ι (v : K) * α‖ ≤ 6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) := by
      simpa using (huj_bd ⟨2, by omega⟩).2
    have hpart1 : ‖(ι (u : K) - ι (v : K) * α) ^ 2 * (ι (u : K) + 2 * ι (v : K) * α)‖ ≤
        6 * Λ ^ 2 * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) := by
      rw [norm_mul, norm_pow]
      calc
        ‖ι (u : K) - ι (v : K) * α‖ ^ 2 * ‖ι (u : K) + 2 * ι (v : K) * α‖
            ≤ (Λ * V⁻¹) ^ 2 * (6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hγ_bd 2) hu2 (norm_nonneg _) (by positivity)
        _ = 6 * Λ ^ 2 * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) := by
          rw [mul_pow, inv_pow, hV_pow2]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hZ_pos ((1 : ℝ) / 2))]
    have hpart2 : ‖2 * (α ^ 3 - ι (c₆ : K)) * ι (v : K) ^ 3‖ ≤ 2 * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
      have h1 : 1 ≤ ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) :=
        one_le_mul_of_one_le_of_one_le hv_ge1 (Real.one_le_rpow hB (by norm_num))
      have h2 : 2 * ‖α ^ 3 - ι (c₆ : K)‖ * ‖ι (v : K)‖ ^ 3 ≤ 2 := by
        rw [mul_assoc]; linarith [hterm_diff_v3]
      linarith
    have htri := norm_sub_le ((ι (u : K) - ι (v : K) * α) ^ 2 * (ι (u : K) + 2 * ι (v : K) * α))
      (2 * (α ^ 3 - ι (c₆ : K)) * ι (v : K) ^ 3)
    linarith
  have hs_bd : ‖ι (mordellS c₄ c₆ u v : K)‖ ≤
      (6 * Λ ^ 3 + 48 * Λ ^ 3) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) := by
    rw [hs_eq, hmid.2.2]
    have hu3 : ‖ι (u : K) + 3 * ι (v : K) * α‖ ≤ 6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) := by
      simpa using (huj_bd ⟨3, by omega⟩).2
    have hu0 : ‖ι (u : K)‖ ≤ 6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) := by
      simpa using (huj_bd ⟨0, by omega⟩).2
    have hpart1 : ‖(ι (u : K) - ι (v : K) * α) ^ 3 * (ι (u : K) + 3 * ι (v : K) * α)‖ ≤
        6 * Λ ^ 3 * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) := by
      rw [norm_mul, norm_pow]
      calc
        ‖ι (u : K) - ι (v : K) * α‖ ^ 3 * ‖ι (u : K) + 3 * ι (v : K) * α‖
            ≤ (Λ * V⁻¹) ^ 3 * (6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hγ_bd 3) hu3 (norm_nonneg _) (by positivity)
        _ = 6 * Λ ^ 3 * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) * (Z ^ ((1 : ℝ) / 2) / Z ^ ((3 : ℝ) / 4)) := by
          rw [mul_pow, inv_pow, hV_pow3, inv_div]; ring
        _ = 6 * Λ ^ 3 * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) := by
          have hZ14 : Z ^ ((1 : ℝ) / 2) / Z ^ ((3 : ℝ) / 4) = (Z ^ ((1 : ℝ) / 4))⁻¹ := by
            rw [← Real.rpow_sub hZ_pos, show (1 : ℝ) / 2 - 3 / 4 = -((1 : ℝ) / 4) by ring,
              Real.rpow_neg (le_of_lt hZ_pos)]
          rw [hZ14]; ring
    have hpart2 : ‖8 * (α ^ 3 - ι (c₆ : K)) * ι (u : K) * ι (v : K) ^ 3‖ ≤
        48 * Λ ^ 3 * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
      have hv3 : ‖ι (v : K)‖ ^ 3 ≤ (Λ * V) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hv_bd 3
      calc
        8 * ‖α ^ 3 - ι (c₆ : K)‖ * ‖ι (u : K)‖ * ‖ι (v : K)‖ ^ 3
            ≤ 8 * (B / Z ^ ((3 : ℝ) / 2)) * (6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2)) * (Λ * V) ^ 3 := by
          have h1 : 8 * ‖α ^ 3 - ι (c₆ : K)‖ * ‖ι (u : K)‖ ≤
              8 * (B / Z ^ ((3 : ℝ) / 2)) * (6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hα_diff (by norm_num)) hu0 (norm_nonneg _) (by positivity)
          exact mul_le_mul h1 hv3 (by positivity) (by positivity)
        _ = 48 * Λ ^ 3 * ‖ι (v : K)‖ * (B / B ^ ((1 : ℝ) / 2)) *
              (Z ^ ((1 : ℝ) / 2) * Z ^ ((3 : ℝ) / 4) / Z ^ ((3 : ℝ) / 2)) := by
          rw [mul_pow, hV_pow3]; ring
        _ = 48 * Λ ^ 3 * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) := by
          have hB12 : B / B ^ ((1 : ℝ) / 2) = B ^ ((1 : ℝ) / 2) := by
            rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hB_pos _)), ← Real.rpow_add hB_pos]
            norm_num
          have hZ14 : Z ^ ((1 : ℝ) / 2) * Z ^ ((3 : ℝ) / 4) / Z ^ ((3 : ℝ) / 2) = (Z ^ ((1 : ℝ) / 4))⁻¹ := by
            rw [← Real.rpow_add hZ_pos, ← Real.rpow_sub hZ_pos,
              show (1 : ℝ) / 2 + 3 / 4 - 3 / 2 = -((1 : ℝ) / 4) by ring,
              Real.rpow_neg (le_of_lt hZ_pos)]
          rw [hB12, hZ14]; ring
    have htri := norm_sub_le ((ι (u : K) - ι (v : K) * α) ^ 3 * (ι (u : K) + 3 * ι (v : K) * α))
      (8 * (α ^ 3 - ι (c₆ : K)) * ι (u : K) * ι (v : K) ^ 3)
    calc
      ‖(ι (u : K) - ι (v : K) * α) ^ 3 * (ι (u : K) + 3 * ι (v : K) * α) -
          8 * (α ^ 3 - ι (c₆ : K)) * ι (u : K) * ι (v : K) ^ 3‖
          ≤ 6 * Λ ^ 3 * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) +
            48 * Λ ^ 3 * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) := by linarith
      _ = (6 * Λ ^ 3 + 48 * Λ ^ 3) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) := by ring
  exact ⟨i, u, v, α, hα_sq, hα_diff, huv_span, hv_ne, hv_ge1, hv_bd, hγ_bd, hγ_le_quarter, huj_bd, hr_bd, hw_bd, hs_bd⟩

/-! ### Section 3: Helper Lemmas and Step 3 (Degenerate Case `w * s = 0`) -/

private lemma absNorm_le_of_le {K : Type} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hle : I ≤ J) :
    Ideal.absNorm J ≤ Ideal.absNorm I := by
  rcases Ideal.dvd_iff_le.mpr hle with ⟨Q, hQ⟩
  have hndvd : Ideal.absNorm J ∣ Ideal.absNorm I := ⟨Ideal.absNorm Q, by rw [hQ, map_mul]⟩
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)) hndvd

private lemma quotFinite_of_ne_bot {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : Finite (𝓞 K ⧸ I) := by
  apply Nat.finite_of_card_ne_zero
  change Submodule.cardQuot I ≠ 0
  rw [← Ideal.absNorm_apply]
  exact mt Ideal.absNorm_eq_zero_iff.mp hI

private lemma add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    (a + b) ^ d ≤ (2 : ℝ) ^ d * (a ^ d + b ^ d) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ d ≤ (2 * max a b) ^ d := pow_le_pow_left₀ (by linarith) h1 d
  rw [mul_pow] at h2
  have h3 : (max a b) ^ d ≤ a ^ d + b ^ d := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha d]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb d]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- Uniqueness of `(c₄, c₆)` from `(v, u, r, w)` when `v ≠ 0`. -/
private lemma mordell_unique_from_vurw {K : Type} [Field K] [NumberField K]
    {c₄ c₆ c₄' c₆' u v : 𝓞 K} (hv : v ≠ 0)
    (hr : mordellR c₄ u v = mordellR c₄' u v)
    (hw : mordellW c₄ c₆ u v = mordellW c₄' c₆' u v) :
    c₄ = c₄' ∧ c₆ = c₆' := by
  have hc4 : c₄ = c₄' := by
    unfold mordellR at hr
    have h1 : (c₄ - c₄') * v ^ 2 = 0 := by linear_combination -hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hv))
  refine ⟨hc4, ?_⟩
  subst hc4
  unfold mordellW at hw
  have h2 : (c₆ - c₆') * (2 * v ^ 3) = 0 := by linear_combination hw
  have h2v3 : (2 : 𝓞 K) * v ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hv)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right h2v3)

private lemma map_mordellR {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (c₄ u v : 𝓞 K) :
    ι ((mordellR c₄ u v : 𝓞 K) : K) = mordellR (ι (c₄ : K)) (ι (u : K)) (ι (v : K)) := by
  unfold mordellR; push_cast; simp only [map_sub, map_mul, map_pow]

private lemma map_mordellW {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (c₄ c₆ u v : 𝓞 K) :
    ι ((mordellW c₄ c₆ u v : 𝓞 K) : K) = mordellW (ι (c₄ : K)) (ι (c₆ : K)) (ι (u : K)) (ι (v : K)) := by
  unfold mordellW; push_cast; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma map_mordellS {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (c₄ c₆ u v : 𝓞 K) :
    ι ((mordellS c₄ c₆ u v : 𝓞 K) : K) = mordellS (ι (c₄ : K)) (ι (c₆ : K)) (ι (u : K)) (ι (v : K)) := by
  unfold mordellS; push_cast; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- Uniqueness of `(c₄, c₆)` from `(v, r, w, s)` when `v ≠ 0` and `w ≠ 0`. -/
private lemma mordell_unique_from_vrws {K : Type} [Field K] [NumberField K]
    {c₄ c₆ c₄' c₆' u u' v : 𝓞 K} (hv : v ≠ 0) (hw_ne : mordellW c₄ c₆ u v ≠ 0)
    (hr : mordellR c₄ u v = mordellR c₄' u' v)
    (hw : mordellW c₄ c₆ u v = mordellW c₄' c₆' u' v)
    (hs : mordellS c₄ c₆ u v = mordellS c₄' c₆' u' v) :
    c₄ = c₄' ∧ c₆ = c₆' := by
  have hu : u = u' := by
    have h1 := mordell_syzygy c₄ c₆ u v
    have h2 := mordell_syzygy c₄' c₆' u' v
    have h3 : (u - u') * (4 * mordellW c₄ c₆ u v) = 0 := by
      rw [← hr, ← hw] at h2
      linear_combination hs - h1 + h2
    have h4w : (4 : 𝓞 K) * mordellW c₄ c₆ u v ≠ 0 := mul_ne_zero (by norm_num) hw_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right h4w)
  subst hu
  exact mordell_unique_from_vurw hv hr hw

/-- Step 3 of Theorem 2.5: degenerate pairs `(c₄, c₆)` with `w = 0` or `s = 0` number `≤ C_deg * B^(2d/3)`. -/
private lemma cusp_degenerate_count {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {hK_num M : ℕ} {a : Fin hK_num → Ideal (𝓞 K)}
    (hM1 : 1 ≤ M)
    (ha_prop : ∀ i, a i ≠ ⊥ ∧ Ideal.absNorm (a i) ≤ M)
    (ha_cls : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      ∃ (i : Fin hK_num) (x y : 𝓞 K), x ≠ 0 ∧ y ≠ 0 ∧
        Ideal.span ({x} : Set (𝓞 K)) * I = Ideal.span ({y} : Set (𝓞 K)) * a i)
    {lam : ℝ} (hlam1 : 1 ≤ lam)
    (hmink : ∀ (α : ℂ), (Module.finrank ℚ K = 1 → α.im = 0) → ∀ (V : ℝ), 1 ≤ V →
      ∃ u₀ v₀ : 𝓞 K, (u₀ ≠ 0 ∨ v₀ ≠ 0) ∧ ‖ι (v₀ : K)‖ ≤ lam * V ∧
        ‖ι (u₀ : K) - ι (v₀ : K) * α‖ ≤ lam * V⁻¹) :
    let d := Module.finrank ℚ K
    let Λ : ℝ := lam * (M : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    ∃ C_deg : ℝ, 0 < C_deg ∧ ∀ (B Z : ℝ), 1 ≤ B →
      (16 * Λ ^ 2) ^ 2 * B ^ ((2 : ℝ) / 3) ≤ Z →
      ∀ (S_deg : Finset (𝓞 K × 𝓞 K)),
        (∀ p ∈ S_deg,
          p.1 ^ 3 - p.2 ^ 2 ≠ 0 ∧ ‖ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K)‖ ≤ B ∧
          Z ≤ ‖ι (p.1 : K)‖ ∧ ‖ι (p.1 : K)‖ < 2 * Z ∧
          ∃ (i : Fin hK_num) (u v : 𝓞 K) (α : ℂ),
            α ^ 2 = ι (p.1 : K) ∧
            ‖α ^ 3 - ι (p.2 : K)‖ ≤ B / Z ^ ((3 : ℝ) / 2) ∧
            Ideal.span ({u, v} : Set (𝓞 K)) = a i ∧
            v ≠ 0 ∧ 1 ≤ ‖ι (v : K)‖ ∧
            (∀ j : Fin 4, (1 / 2 : ℝ) * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) ≤ ‖ι (u : K) + (j.1 : ℂ) * ι (v : K) * α‖ ∧
              ‖ι (u : K) + (j.1 : ℂ) * ι (v : K) * α‖ ≤ 6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2)) ∧
            (mordellW p.1 p.2 u v = 0 ∨ mordellS p.1 p.2 u v = 0)) →
        (S_deg.card : ℝ) ≤ C_deg * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
  classical
  intro d Λ
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  obtain ⟨C_tau, hCtau_pos, htau⟩ := tauIdeal_bound hK ι (ε := (1 : ℝ) / 6) (by norm_num)
  let C_w0 : ℝ := (3 * (M : ℝ) ^ 2) ^ d * (3 * (6 * (M : ℝ) ^ 2)) ^ d * (3 * (12 * (M : ℝ) ^ 4)) ^ d
  let C_s0 : ℝ := (3 * (M : ℝ) ^ 2) ^ d * (3 * (30 * (M : ℝ) ^ 4)) ^ d *
    ((3 : ℝ) ^ d * C_tau * ((3 : ℝ) ^ d * (30 * (M : ℝ) ^ 4) ^ (2 * d)) ^ ((1 : ℝ) / 6))
  refine ⟨C_w0 + C_s0, by positivity, ?_⟩
  intro B Z hB hZ S_deg hS_deg
  have hB_pos : 0 < B := by linarith
  have hΛ_ge1 : 1 ≤ Λ := by
    have : 1 ≤ (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Real.one_le_rpow hM_ge1 (by positivity)
    nlinarith
  have hZ_ge256 : 256 ≤ Z := by
    have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ_ge1
    have h1 : 256 ≤ (16 * Λ ^ 2) ^ 2 := by nlinarith
    have h2 : 1 ≤ B ^ ((2 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
    nlinarith
  have hZ_pos : 0 < Z := by linarith
  -- Choose witness `(i, u, v, α)` for each `p ∈ S_deg`
  have hwit : ∀ p : {p // p ∈ S_deg},
      ∃ (i : Fin hK_num) (u v : 𝓞 K) (α : ℂ),
        α ^ 2 = ι (p.1.1 : K) ∧
        ‖α ^ 3 - ι (p.1.2 : K)‖ ≤ B / Z ^ ((3 : ℝ) / 2) ∧
        Ideal.span ({u, v} : Set (𝓞 K)) = a i ∧
        v ≠ 0 ∧ 1 ≤ ‖ι (v : K)‖ ∧
        (∀ j : Fin 4, (1 / 2 : ℝ) * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2) ≤ ‖ι (u : K) + (j.1 : ℂ) * ι (v : K) * α‖ ∧
          ‖ι (u : K) + (j.1 : ℂ) * ι (v : K) * α‖ ≤ 6 * ‖ι (v : K)‖ * Z ^ ((1 : ℝ) / 2)) ∧
        (mordellW p.1.1 p.1.2 u v = 0 ∨ mordellS p.1.1 p.1.2 u v = 0) :=
    fun p => (hS_deg p.1 p.2).2.2.2.2
  choose iof uof vof αof hα_sq hα_diff huv_sp hv_ne hv_ge1 huj_bd hws0 using hwit
  -- Common bounds: `‖ι (vof p)‖ ≤ M^2` and `mordellR ≠ 0`
  have hv_le_M2 : ∀ p : {p // p ∈ S_deg}, ‖ι (vof p : K)‖ ≤ (M : ℝ) ^ 2 := by
    intro p
    have hloc := (mordell_local_divisibility (ha_prop (iof p)).1 (hv_ne p) (huv_sp p)).1 (hws0 p)
    have hnv : Ideal.absNorm (Ideal.span ({vof p} : Set (𝓞 K))) ≤ Ideal.absNorm (a (iof p) ^ 2) :=
      absNorm_le_of_le (pow_ne_zero 2 (ha_prop (iof p)).1) hloc
    rw [map_pow] at hnv
    have hnorm_d : ‖ι (vof p : K)‖ ^ d ≤ ((M : ℝ) ^ 2) ^ d := by
      rw [norm_pow_finrank_eq_absNorm_span hK ι (vof p)]
      have h1 : (Ideal.absNorm (Ideal.span ({vof p} : Set (𝓞 K))) : ℝ) ≤ (M : ℝ) ^ 2 := by
        calc
          (Ideal.absNorm (Ideal.span ({vof p} : Set (𝓞 K))) : ℝ)
              ≤ (Ideal.absNorm (a (iof p)) : ℝ) ^ 2 := by exact_mod_cast hnv
          _ ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (ha_prop (iof p)).2) 2
      have h2 : (M : ℝ) ^ 2 ≤ ((M : ℝ) ^ 2) ^ d :=
        le_self_pow₀ (by nlinarith) (Nat.ne_of_gt hd_pos)
      exact h1.trans h2
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hd_pos)
    linarith
  have hr_ne0 : ∀ p : {p // p ∈ S_deg}, mordellR p.1.1 (uof p) (vof p) ≠ 0 := by
    intro p hr0
    have hmid := mordell_gamma_identities (ι (p.1.1 : K)) (ι (p.1.2 : K)) (ι (uof p : K)) (ι (vof p : K)) (αof p) (hα_sq p)
    have hrC : mordellR (ι (p.1.1 : K)) (ι (uof p : K)) (ι (vof p : K)) = 0 := by
      rw [← map_mordellR, hr0]; simp
    rw [hmid.1] at hrC
    have hu1_pos : (0 : ℝ) < ‖ι (uof p : K) + ι (vof p : K) * αof p‖ := by
      have h1 := (huj_bd p ⟨1, by omega⟩).1
      have h2 : (0 : ℝ) < (1 / 2 : ℝ) * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2) := by
        have := hv_ge1 p; positivity
      simpa only [Nat.cast_one, one_mul] using lt_of_lt_of_le h2 h1
    have hγ0 : ι (uof p : K) - ι (vof p : K) * αof p = 0 :=
      (mul_eq_zero.mp hrC).resolve_right (norm_pos_iff.mp hu1_pos)
    have hα3_ne : αof p ^ 3 - ι (p.1.2 : K) ≠ 0 := by
      intro h0
      have hsq : (αof p ^ 3) ^ 2 = ι (p.1.2 : K) ^ 2 := by rw [sub_eq_zero.mp h0]
      have hc4_3 : (αof p ^ 3) ^ 2 = ι (p.1.1 : K) ^ 3 := by
        rw [← pow_mul, mul_comm 3 2, pow_mul, hα_sq p]
      rw [hc4_3] at hsq
      have hsub0 : ι ((p.1.1 ^ 3 - p.1.2 ^ 2 : 𝓞 K) : K) = ι ((0 : 𝓞 K) : K) := by
        push_cast; simp only [map_sub, map_pow, map_zero, hsq, sub_self]
      have h0' : p.1.1 ^ 3 - p.1.2 ^ 2 = 0 := Subtype.ext (ι.injective hsub0)
      exact (hS_deg p.1 p.2).1 h0'
    have hvC : ι (vof p : K) ≠ 0 := by
      intro h0
      exact hv_ne p (Subtype.ext (ι.injective (h0.trans (map_zero ι).symm)))
    have huC : ι (uof p : K) ≠ 0 := by
      have h1 := (huj_bd p ⟨0, by omega⟩).1
      have h2 : (0 : ℝ) < (1 / 2 : ℝ) * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2) := by
        have := hv_ge1 p; positivity
      exact norm_pos_iff.mp (by simpa only [Nat.cast_zero, zero_mul, add_zero] using lt_of_lt_of_le h2 h1)
    rcases hws0 p with hw0 | hs0
    · have hwC : mordellW (ι (p.1.1 : K)) (ι (p.1.2 : K)) (ι (uof p : K)) (ι (vof p : K)) = 0 := by
        rw [← map_mordellW, hw0]; simp
      rw [hmid.2.1, hγ0] at hwC
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_sub, neg_eq_zero] at hwC
      exact mul_ne_zero (mul_ne_zero (by norm_num) hα3_ne) (pow_ne_zero 3 hvC) hwC
    · have hsC : mordellS (ι (p.1.1 : K)) (ι (p.1.2 : K)) (ι (uof p : K)) (ι (vof p : K)) = 0 := by
        rw [← map_mordellS, hs0]; simp
      rw [hmid.2.2, hγ0] at hsC
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_sub, neg_eq_zero] at hsC
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα3_ne) huC) (pow_ne_zero 3 hvC) hsC
  -- Split `S_deg.attach` into `Sw0` (`w = 0`) and `Ss0` (`w ≠ 0 ∧ s = 0`)
  let Sw0 := S_deg.attach.filter (fun p => mordellW p.1.1 p.1.2 (uof p) (vof p) = 0)
  let Ss0 := S_deg.attach.filter (fun p => mordellW p.1.1 p.1.2 (uof p) (vof p) ≠ 0)
  have hcard_split : S_deg.card = Sw0.card + Ss0.card := by
    rw [← Finset.card_attach (s := S_deg)]
    exact (Finset.card_filter_add_card_filter_not (s := S_deg.attach)
      (p := fun p => mordellW p.1.1 p.1.2 (uof p) (vof p) = 0)).symm
  -- Subcase 1: `Sw0.card ≤ C_w0 * B^(2d/3)`
  have hSw0_bd : (Sw0.card : ℝ) ≤ C_w0 * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
    let R_r : ℝ := 12 * (M : ℝ) ^ 4 * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 2)
    have hr_bound_w0 : ∀ p : {p // p ∈ S_deg}, mordellW p.1.1 p.1.2 (uof p) (vof p) = 0 →
        ‖ι ((mordellR p.1.1 (uof p) (vof p) : 𝓞 K) : K)‖ ≤ R_r := by
      intro p hw0
      have hmid := mordell_gamma_identities (ι (p.1.1 : K)) (ι (p.1.2 : K)) (ι (uof p : K)) (ι (vof p : K)) (αof p) (hα_sq p)
      have hwC : mordellW (ι (p.1.1 : K)) (ι (p.1.2 : K)) (ι (uof p : K)) (ι (vof p : K)) = 0 := by
        rw [← map_mordellW, hw0]; simp
      rw [hmid.2.1, sub_eq_zero] at hwC
      have hnorm_eq := congrArg norm hwC
      rw [norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow] at hnorm_eq
      have hu2 : (1 / 2 : ℝ) * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2) ≤ ‖ι (uof p : K) + 2 * ι (vof p : K) * αof p‖ := by
        simpa only [Nat.cast_ofNat] using (huj_bd p ⟨2, by omega⟩).1
      have hγ_sq : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 2 ≤ (2 * (M : ℝ) ^ 2 * B ^ ((1 : ℝ) / 2) / Z) ^ 2 := by
        have hlo : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 2 * ((1 / 2 : ℝ) * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2)) ≤
            2 * (B / Z ^ ((3 : ℝ) / 2)) * ‖ι (vof p : K)‖ ^ 3 := by
          calc
            ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 2 * ((1 / 2 : ℝ) * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2))
                ≤ ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 2 * ‖ι (uof p : K) + 2 * ι (vof p : K) * αof p‖ :=
              mul_le_mul_of_nonneg_left hu2 (sq_nonneg _)
            _ = 2 * ‖αof p ^ 3 - ι (p.1.2 : K)‖ * ‖ι (vof p : K)‖ ^ 3 := hnorm_eq
            _ ≤ 2 * (B / Z ^ ((3 : ℝ) / 2)) * ‖ι (vof p : K)‖ ^ 3 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_diff p) (by norm_num)) (by positivity)
        have hv_pos : 0 < ‖ι (vof p : K)‖ := lt_of_lt_of_le zero_lt_one (hv_ge1 p)
        have hdiv : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 2 ≤ 4 * ‖ι (vof p : K)‖ ^ 2 * B / Z ^ 2 := by
          have hZ2 : Z ^ ((3 : ℝ) / 2) * Z ^ ((1 : ℝ) / 2) = Z ^ 2 := by
            rw [← Real.rpow_add hZ_pos, show (3 : ℝ) / 2 + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
          have h1 : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 2 * (‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2)) ≤
              4 * (B / Z ^ ((3 : ℝ) / 2)) * ‖ι (vof p : K)‖ ^ 3 := by linarith
          rw [le_div_iff₀ (pow_pos hZ_pos 2)]
          have h2 : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 2 * Z ^ 2 * ‖ι (vof p : K)‖ ≤
              (4 * ‖ι (vof p : K)‖ ^ 2 * B) * ‖ι (vof p : K)‖ := by
            have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hZ_pos) ((3 : ℝ) / 2))
            have hL : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 2 * (‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2)) *
                Z ^ ((3 : ℝ) / 2) = ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 2 * Z ^ 2 * ‖ι (vof p : K)‖ := by
              rw [← hZ2]; ring
            have hR : 4 * (B / Z ^ ((3 : ℝ) / 2)) * ‖ι (vof p : K)‖ ^ 3 * Z ^ ((3 : ℝ) / 2) =
                4 * ‖ι (vof p : K)‖ ^ 2 * B * ‖ι (vof p : K)‖ := by
              field_simp [ne_of_gt (Real.rpow_pos_of_pos hZ_pos ((3 : ℝ) / 2))]
            linarith
          exact le_of_mul_le_mul_right h2 hv_pos
        refine hdiv.trans ?_
        have hB12 : (B ^ ((1 : ℝ) / 2)) ^ 2 = B := by
          rw [← Real.rpow_natCast (B ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (le_of_lt hB_pos)]; norm_num
        have hM4 : ‖ι (vof p : K)‖ ^ 2 ≤ ((M : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv_le_M2 p) 2
        rw [div_pow, mul_pow, mul_pow, hB12]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg Z)
        have : 4 * ‖ι (vof p : K)‖ ^ 2 * B ≤ 4 * ((M : ℝ) ^ 2) ^ 2 * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM4 (by norm_num)) (le_of_lt hB_pos)
        linarith
      have hγ_le : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ≤ 2 * (M : ℝ) ^ 2 * B ^ ((1 : ℝ) / 2) / Z :=
        le_of_sq_le_sq hγ_sq (by positivity)
      rw [map_mordellR, hmid.1, norm_mul]
      have hu1_hi : ‖ι (uof p : K) + ι (vof p : K) * αof p‖ ≤ 6 * (M : ℝ) ^ 2 * Z ^ ((1 : ℝ) / 2) := by
        have h1 : ‖ι (uof p : K) + ι (vof p : K) * αof p‖ ≤ 6 * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2) := by
          simpa only [Nat.cast_one, one_mul] using (huj_bd p ⟨1, by omega⟩).2
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv_le_M2 p) (by norm_num : (0 : ℝ) ≤ 6))
          (Real.rpow_nonneg (le_of_lt hZ_pos) ((1 : ℝ) / 2))
        linarith
      calc
        ‖ι (uof p : K) - ι (vof p : K) * αof p‖ * ‖ι (uof p : K) + ι (vof p : K) * αof p‖
            ≤ (2 * (M : ℝ) ^ 2 * B ^ ((1 : ℝ) / 2) / Z) * (6 * (M : ℝ) ^ 2 * Z ^ ((1 : ℝ) / 2)) :=
          mul_le_mul hγ_le hu1_hi (norm_nonneg _) (by positivity)
        _ = 12 * (M : ℝ) ^ 4 * B ^ ((1 : ℝ) / 2) * (Z ^ ((1 : ℝ) / 2) / Z) := by ring
        _ = R_r := by
          have hZ12 : Z ^ ((1 : ℝ) / 2) / Z = (Z ^ ((1 : ℝ) / 2))⁻¹ := by
            rw [div_eq_iff (ne_of_gt hZ_pos), inv_mul_eq_div, eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hZ_pos _)),
              ← Real.rpow_add hZ_pos]; norm_num
          dsimp only [R_r]; rw [hZ12]; ring
    by_cases hRr_lt : R_r < 1
    · have hemp : Sw0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hr_le := hr_bound_w0 p (Finset.mem_filter.mp hp).2
        have hr_ge1 := one_le_norm_of_ne_zero hK ι (hr_ne0 p)
        linarith
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · push Not at hRr_lt
      -- Inject `Sw0` into `ballSet (M^2) × ballSet (6 M^2 Z^(1/2)) × ballSet R_r`
      let finV := (ballSet_finite hK ι ((M : ℝ) ^ 2)).toFinset
      let finU := (ballSet_finite hK ι (6 * (M : ℝ) ^ 2 * Z ^ ((1 : ℝ) / 2))).toFinset
      let finR := (ballSet_finite hK ι R_r).toFinset
      let toTri : {p // p ∈ S_deg} → 𝓞 K × 𝓞 K × 𝓞 K :=
        fun p => (vof p, uof p, mordellR p.1.1 (uof p) (vof p))
      have hinj : Set.InjOn toTri (Sw0 : Set _) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hw1 : mordellW p₁.1.1 p₁.1.2 (uof p₁) (vof p₁) = 0 := (Finset.mem_filter.mp hp₁).2
        have hw2 : mordellW p₂.1.1 p₂.1.2 (uof p₂) (vof p₂) = 0 := (Finset.mem_filter.mp hp₂).2
        have hv_eq : vof p₁ = vof p₂ := congrArg Prod.fst heq
        have hu_eq : uof p₁ = uof p₂ := congrArg (fun t => t.2.1) heq
        have hr_eq : mordellR p₁.1.1 (uof p₁) (vof p₁) = mordellR p₂.1.1 (uof p₂) (vof p₂) :=
          congrArg (fun t => t.2.2) heq
        rw [← hv_eq, ← hu_eq] at hr_eq hw2
        obtain ⟨hc4, hc6⟩ := mordell_unique_from_vurw (hv_ne p₁) hr_eq (hw1.trans hw2.symm)
        exact Subtype.ext (Prod.ext hc4 hc6)
      have hsub : Sw0.image toTri ⊆ finV ×ˢ (finU ×ˢ finR) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
        rw [Finset.mem_product, Finset.mem_product]
        refine ⟨(ballSet_finite hK ι _).mem_toFinset.mpr (hv_le_M2 p),
                (ballSet_finite hK ι _).mem_toFinset.mpr ?_,
                (ballSet_finite hK ι _).mem_toFinset.mpr (hr_bound_w0 p (Finset.mem_filter.mp hp).2)⟩
        have hu0 : ‖ι (uof p : K)‖ ≤ 6 * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2) := by
          simpa only [Nat.cast_zero, zero_mul, add_zero] using (huj_bd p ⟨0, by omega⟩).2
        exact hu0.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hv_le_M2 p) (by norm_num : (0 : ℝ) ≤ 6))
          (Real.rpow_nonneg (le_of_lt hZ_pos) ((1 : ℝ) / 2)))
      have hcard_le : Sw0.card ≤ finV.card * finU.card * finR.card := by
        calc
          Sw0.card = (Sw0.image toTri).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (finV ×ˢ (finU ×ˢ finR)).card := Finset.card_le_card hsub
          _ = finV.card * finU.card * finR.card := by simp [Finset.card_product, mul_assoc]
      have hV_c : (finV.card : ℝ) ≤ (3 * (M : ℝ) ^ 2) ^ d := by
        have h1 : finV.card = (ballSet ι ((M : ℝ) ^ 2)).ncard := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        rw [h1]; exact ballCount_le_three_pow hK ι (by nlinarith)
      have hU_c : (finU.card : ℝ) ≤ (3 * (6 * (M : ℝ) ^ 2 * Z ^ ((1 : ℝ) / 2))) ^ d := by
        have h1 : finU.card = (ballSet ι (6 * (M : ℝ) ^ 2 * Z ^ ((1 : ℝ) / 2))).ncard := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        rw [h1]
        have hge1 : 1 ≤ 6 * (M : ℝ) ^ 2 * Z ^ ((1 : ℝ) / 2) := by
          have : 1 ≤ Z ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
          have : 1 ≤ (M : ℝ) ^ 2 := by nlinarith
          nlinarith
        exact ballCount_le_three_pow hK ι hge1
      have hR_c : (finR.card : ℝ) ≤ (3 * R_r) ^ d := by
        have h1 : finR.card = (ballSet ι R_r).ncard := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        rw [h1]; exact ballCount_le_three_pow hK ι hRr_lt
      calc
        (Sw0.card : ℝ) ≤ (finV.card : ℝ) * (finU.card : ℝ) * (finR.card : ℝ) := by exact_mod_cast hcard_le
        _ ≤ (3 * (M : ℝ) ^ 2) ^ d * (3 * (6 * (M : ℝ) ^ 2 * Z ^ ((1 : ℝ) / 2))) ^ d * (3 * R_r) ^ d :=
          mul_le_mul (mul_le_mul hV_c hU_c (Nat.cast_nonneg _) (by positivity)) hR_c (Nat.cast_nonneg _) (by positivity)
        _ = C_w0 * (B ^ ((1 : ℝ) / 2)) ^ d := by
          dsimp only [C_w0, R_r]
          have hZ_ne : Z ^ ((1 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hZ_pos _)
          rw [show 3 * (6 * (M : ℝ) ^ 2 * Z ^ ((1 : ℝ) / 2)) = (3 * (6 * (M : ℝ) ^ 2)) * Z ^ ((1 : ℝ) / 2) by ring,
            show 3 * (12 * (M : ℝ) ^ 4 * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 2)) =
              (3 * (12 * (M : ℝ) ^ 4)) * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 2) by ring,
            mul_pow, div_pow, mul_pow]
          field_simp [hZ_ne]
          ring
        _ = C_w0 * B ^ ((d : ℝ) / 2) := by
          rw [← Real.rpow_natCast (B ^ ((1 : ℝ) / 2)) d, ← Real.rpow_mul (le_of_lt hB_pos)]; ring_nf
        _ ≤ C_w0 * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB ?_) (by positivity)
          have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          linarith
  -- Subcase 2: `Ss0.card ≤ C_s0 * B^(2d/3)` (here `s = 0` and `w ≠ 0`)
  have hSs0_bd : (Ss0.card : ℝ) ≤ C_s0 * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
    let R_r2 : ℝ := 30 * (M : ℝ) ^ 4 * B ^ ((1 : ℝ) / 3)
    have hRr2_ge1 : 1 ≤ R_r2 := by
      have h1 : 1 ≤ B ^ ((1 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
      have h2 : 1 ≤ (M : ℝ) ^ 4 := one_le_pow₀ hM_ge1
      dsimp only [R_r2]; nlinarith
    let finV := (ballSet_finite hK ι ((M : ℝ) ^ 2)).toFinset
    let finR := (ballSet_finite hK ι R_r2).toFinset
    let toVR : {p // p ∈ S_deg} → 𝓞 K × 𝓞 K := fun p => (vof p, mordellR p.1.1 (uof p) (vof p))
    have hmaps : ∀ p ∈ Ss0, toVR p ∈ finV ×ˢ finR := by
      intro p hp
      have hw_ne : mordellW p.1.1 p.1.2 (uof p) (vof p) ≠ 0 := (Finset.mem_filter.mp hp).2
      have hs0 : mordellS p.1.1 p.1.2 (uof p) (vof p) = 0 := (hws0 p).resolve_left hw_ne
      rw [Finset.mem_product]
      refine ⟨(ballSet_finite hK ι _).mem_toFinset.mpr (hv_le_M2 p),
              (ballSet_finite hK ι _).mem_toFinset.mpr ?_⟩
      have hmid := mordell_gamma_identities (ι (p.1.1 : K)) (ι (p.1.2 : K)) (ι (uof p : K)) (ι (vof p : K)) (αof p) (hα_sq p)
      have hsC : mordellS (ι (p.1.1 : K)) (ι (p.1.2 : K)) (ι (uof p : K)) (ι (vof p : K)) = 0 := by
        rw [← map_mordellS, hs0]; simp
      rw [hmid.2.2, sub_eq_zero] at hsC
      have hnorm_eq := congrArg norm hsC
      rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow] at hnorm_eq
      have hu3 : (1 / 2 : ℝ) * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2) ≤ ‖ι (uof p : K) + 3 * ι (vof p : K) * αof p‖ := by
        simpa only [Nat.cast_ofNat] using (huj_bd p ⟨3, by omega⟩).1
      have hu0 : ‖ι (uof p : K)‖ ≤ 6 * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2) := by
        simpa only [Nat.cast_zero, zero_mul, add_zero] using (huj_bd p ⟨0, by omega⟩).2
      have hγ_cub : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 3 ≤ (5 * (M : ℝ) ^ 2 * B ^ ((1 : ℝ) / 3) / Z ^ ((1 : ℝ) / 2)) ^ 3 := by
        have hlo : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 3 * ((1 / 2 : ℝ) * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2)) ≤
            8 * (B / Z ^ ((3 : ℝ) / 2)) * (6 * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2)) * ‖ι (vof p : K)‖ ^ 3 := by
          calc
            ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 3 * ((1 / 2 : ℝ) * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2))
                ≤ ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 3 * ‖ι (uof p : K) + 3 * ι (vof p : K) * αof p‖ :=
              mul_le_mul_of_nonneg_left hu3 (pow_nonneg (norm_nonneg _) 3)
            _ = 8 * ‖αof p ^ 3 - ι (p.1.2 : K)‖ * ‖ι (uof p : K)‖ * ‖ι (vof p : K)‖ ^ 3 := hnorm_eq
            _ ≤ 8 * (B / Z ^ ((3 : ℝ) / 2)) * (6 * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2)) * ‖ι (vof p : K)‖ ^ 3 := by
              have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hα_diff p) (by norm_num : (0 : ℝ) ≤ 8)) hu0
                (norm_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hpos_fac : 0 < ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2) :=
          mul_pos (lt_of_lt_of_le zero_lt_one (hv_ge1 p)) (Real.rpow_pos_of_pos hZ_pos _)
        have hγ3 : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 3 ≤ 96 * ‖ι (vof p : K)‖ ^ 3 * B / Z ^ ((3 : ℝ) / 2) := by
          have h1 : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ^ 3 * (‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2)) ≤
              (96 * ‖ι (vof p : K)‖ ^ 3 * B / Z ^ ((3 : ℝ) / 2)) * (‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2)) := by
            have : (96 * ‖ι (vof p : K)‖ ^ 3 * B / Z ^ ((3 : ℝ) / 2)) * (‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2)) =
                2 * (8 * (B / Z ^ ((3 : ℝ) / 2)) * (6 * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2)) * ‖ι (vof p : K)‖ ^ 3) := by ring
            linarith
          exact le_of_mul_le_mul_right h1 hpos_fac
        refine hγ3.trans ?_
        have hB13 : (B ^ ((1 : ℝ) / 3)) ^ 3 = B := by
          rw [← Real.rpow_natCast (B ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (le_of_lt hB_pos)]; norm_num
        have hZ12 : (Z ^ ((1 : ℝ) / 2)) ^ 3 = Z ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (Z ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul (le_of_lt hZ_pos)]; norm_num
        rw [div_pow, mul_pow, mul_pow, hB13, hZ12]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hZ_pos) _)
        have hv3 : ‖ι (vof p : K)‖ ^ 3 ≤ ((M : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hv_le_M2 p) 3
        have h1 : 96 * ‖ι (vof p : K)‖ ^ 3 * B ≤ 96 * ((M : ℝ) ^ 2) ^ 3 * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv3 (by norm_num)) (le_of_lt hB_pos)
        have h2 : (96 : ℝ) ≤ 5 ^ 3 := by norm_num
        have h3 : 96 * ((M : ℝ) ^ 2) ^ 3 * B ≤ 5 ^ 3 * ((M : ℝ) ^ 2) ^ 3 * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (le_of_lt hB_pos)
        linarith
      have hγ_le : ‖ι (uof p : K) - ι (vof p : K) * αof p‖ ≤ 5 * (M : ℝ) ^ 2 * B ^ ((1 : ℝ) / 3) / Z ^ ((1 : ℝ) / 2) := by
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by positivity) (show 3 ≠ 0 by omega)
        linarith
      change ‖ι ((mordellR p.1.1 (uof p) (vof p) : 𝓞 K) : K)‖ ≤ R_r2
      rw [map_mordellR, hmid.1, norm_mul]
      have hu1_hi : ‖ι (uof p : K) + ι (vof p : K) * αof p‖ ≤ 6 * (M : ℝ) ^ 2 * Z ^ ((1 : ℝ) / 2) := by
        have h1 : ‖ι (uof p : K) + ι (vof p : K) * αof p‖ ≤ 6 * ‖ι (vof p : K)‖ * Z ^ ((1 : ℝ) / 2) := by
          simpa only [Nat.cast_one, one_mul] using (huj_bd p ⟨1, by omega⟩).2
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv_le_M2 p) (by norm_num : (0 : ℝ) ≤ 6))
          (Real.rpow_nonneg (le_of_lt hZ_pos) ((1 : ℝ) / 2))
        linarith
      calc
        ‖ι (uof p : K) - ι (vof p : K) * αof p‖ * ‖ι (uof p : K) + ι (vof p : K) * αof p‖
            ≤ (5 * (M : ℝ) ^ 2 * B ^ ((1 : ℝ) / 3) / Z ^ ((1 : ℝ) / 2)) * (6 * (M : ℝ) ^ 2 * Z ^ ((1 : ℝ) / 2)) :=
          mul_le_mul hγ_le hu1_hi (norm_nonneg _) (by positivity)
        _ = R_r2 := by
          dsimp only [R_r2]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hZ_pos ((1 : ℝ) / 2))]; ring
    -- Bound each fiber over `(v, r) ∈ finV ×ˢ finR` via `4 u w = 3 r^2` → `span {u} ∣ span {3 r^2}`!
    have hfib_bd : ∀ vr ∈ finV ×ˢ finR,
        ((Ss0.filter (fun p => toVR p = vr)).card : ℝ) ≤
          (3 : ℝ) ^ d * C_tau * ((3 : ℝ) ^ d * (30 * (M : ℝ) ^ 4) ^ (2 * d)) ^ ((1 : ℝ) / 6) *
            B ^ ((d : ℝ) / 9) := by
      intro vr hvr
      rcases vr with ⟨v₀, r₀⟩
      by_cases hne : (Ss0.filter (fun p => toVR p = (v₀, r₀))).Nonempty
      · rcases hne with ⟨p₀, hp₀⟩
        have hp₀_S := (Finset.mem_filter.mp hp₀).1
        have hp₀_eq := (Finset.mem_filter.mp hp₀).2
        have hv₀_eq : vof p₀ = v₀ := congrArg Prod.fst hp₀_eq
        have hr₀_eq : mordellR p₀.1.1 (uof p₀) (vof p₀) = r₀ := congrArg Prod.snd hp₀_eq
        have hv₀_ne : v₀ ≠ 0 := by rw [← hv₀_eq]; exact hv_ne p₀
        have hr₀_ne : r₀ ≠ 0 := by rw [← hr₀_eq]; exact hr_ne0 p₀
        have h3r2_ne : (3 : 𝓞 K) * r₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hr₀_ne)
        have hI_ne : Ideal.span ({(3 : 𝓞 K) * r₀ ^ 2} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h3r2_ne
        -- Map `p` in fiber to `uof p`, which is injective on the fiber!
        have hinj_u : Set.InjOn uof ((Ss0.filter (fun p => toVR p = (v₀, r₀))) : Set _) := by
          intro p₁ hp₁ p₂ hp₂ hu_eq
          have hS1 := (Finset.mem_filter.mp hp₁).1
          have hS2 := (Finset.mem_filter.mp hp₂).1
          have hv1 : vof p₁ = v₀ := congrArg Prod.fst (Finset.mem_filter.mp hp₁).2
          have hv2 : vof p₂ = v₀ := congrArg Prod.fst (Finset.mem_filter.mp hp₂).2
          have hr1 : mordellR p₁.1.1 (uof p₁) (vof p₁) = r₀ := congrArg Prod.snd (Finset.mem_filter.mp hp₁).2
          have hr2 : mordellR p₂.1.1 (uof p₂) (vof p₂) = r₀ := congrArg Prod.snd (Finset.mem_filter.mp hp₂).2
          have hs1 : mordellS p₁.1.1 p₁.1.2 (uof p₁) (vof p₁) = 0 :=
            (hws0 p₁).resolve_left (Finset.mem_filter.mp hS1).2
          have hs2 : mordellS p₂.1.1 p₂.1.2 (uof p₂) (vof p₂) = 0 :=
            (hws0 p₂).resolve_left (Finset.mem_filter.mp hS2).2
          have hsyz1 := mordell_syzygy p₁.1.1 p₁.1.2 (uof p₁) (vof p₁)
          have hsyz2 := mordell_syzygy p₂.1.1 p₂.1.2 (uof p₂) (vof p₂)
          rw [hs1, hr1] at hsyz1
          rw [hs2, hr2, ← hu_eq] at hsyz2
          have hu_ne : uof p₁ ≠ 0 := by
            intro hu0; rw [hu0] at hsyz1; exact h3r2_ne (by linear_combination hsyz1)
          have hw_eq : mordellW p₁.1.1 p₁.1.2 (uof p₁) (vof p₁) = mordellW p₂.1.1 p₂.1.2 (uof p₂) (vof p₂) := by
            have h4u : (4 : 𝓞 K) * uof p₁ ≠ 0 := mul_ne_zero (by norm_num) hu_ne
            have hdiff : (4 * uof p₁) * (mordellW p₁.1.1 p₁.1.2 (uof p₁) (vof p₁) - mordellW p₂.1.1 p₂.1.2 (uof p₂) (vof p₂)) = 0 := by
              rw [← hu_eq]; linear_combination -hsyz1 + hsyz2
            exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h4u)
          rw [hv1] at hr1 hw_eq
          rw [hv2, ← hu_eq] at hr2 hw_eq
          obtain ⟨hc4, hc6⟩ := mordell_unique_from_vurw hv₀_ne (hr1.trans hr2.symm) hw_eq
          exact Subtype.ext (Prod.ext hc4 hc6)
        -- Every `uof p` in the fiber generates a divisor of `span {3 r₀^2}`!
        let Uimg := (Ss0.filter (fun p => toVR p = (v₀, r₀))).image uof
        let DivSet := Uimg.image (fun u => Ideal.span ({u} : Set (𝓞 K)))
        have hDiv_sub : (DivSet : Set (Ideal (𝓞 K))) ⊆ {J : Ideal (𝓞 K) | J ∣ Ideal.span ({(3 : 𝓞 K) * r₀ ^ 2} : Set (𝓞 K))} := by
          intro J hJ
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hJ) with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
          have hS1 := (Finset.mem_filter.mp hp).1
          have hr1 : mordellR p.1.1 (uof p) (vof p) = r₀ := congrArg Prod.snd (Finset.mem_filter.mp hp).2
          have hs1 : mordellS p.1.1 p.1.2 (uof p) (vof p) = 0 :=
            (hws0 p).resolve_left (Finset.mem_filter.mp hS1).2
          have hsyz := mordell_syzygy p.1.1 p.1.2 (uof p) (vof p)
          rw [hs1, hr1] at hsyz
          have hdvd_el : uof p ∣ (3 : 𝓞 K) * r₀ ^ 2 :=
            ⟨4 * mordellW p.1.1 p.1.2 (uof p) (vof p), by linear_combination hsyz⟩
          exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
            (Ideal.mem_span_singleton.mpr hdvd_el)))
        have hDiv_card : (DivSet.card : ℝ) ≤ C_tau * (Ideal.absNorm (Ideal.span ({(3 : 𝓞 K) * r₀ ^ 2} : Set (𝓞 K))) : ℝ) ^ ((1 : ℝ) / 6) := by
          have htau_I := htau (Ideal.span ({(3 : 𝓞 K) * r₀ ^ 2} : Set (𝓞 K))) hI_ne
          have hnc : DivSet.card ≤ ({J : Ideal (𝓞 K) | J ∣ Ideal.span ({(3 : 𝓞 K) * r₀ ^ 2} : Set (𝓞 K))}).ncard := by
            rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hDiv_sub htau_I.1
          exact (Nat.cast_le.mpr hnc).trans htau_I.2
        have hU_card : (Uimg.card : ℝ) ≤ (3 : ℝ) ^ d * (DivSet.card : ℝ) := by
          rw [Finset.card_eq_sum_card_fiberwise (f := fun u => Ideal.span ({u} : Set (𝓞 K)))
            (fun u hu => Finset.mem_image_of_mem (fun u => Ideal.span ({u} : Set (𝓞 K))) hu), Nat.cast_sum]
          have hgen_le : ∀ J ∈ DivSet, ((Uimg.filter (fun u => Ideal.span ({u} : Set (𝓞 K)) = J)).card : ℝ) ≤ (3 : ℝ) ^ d := by
            intro J hJ
            have hJ_ne : J ≠ ⊥ := by
              intro hbot
              have hdvd : J ∣ Ideal.span ({(3 : 𝓞 K) * r₀ ^ 2} : Set (𝓞 K)) := hDiv_sub (Finset.mem_coe.mpr hJ)
              rcases hdvd with ⟨q, hq⟩
              rw [hbot, Ideal.bot_mul] at hq
              exact hI_ne hq
            have hgen := card_generators_le hK ι J hJ_ne
            have hsub : ((Uimg.filter (fun u => Ideal.span ({u} : Set (𝓞 K)) = J)) : Set (𝓞 K)) ⊆
                {x : 𝓞 K | Ideal.span ({x} : Set (𝓞 K)) = J} :=
              fun u hu => (Finset.mem_filter.mp hu).2
            have hnc : (Uimg.filter (fun u => Ideal.span ({u} : Set (𝓞 K)) = J)).card ≤
                ({x : 𝓞 K | Ideal.span ({x} : Set (𝓞 K)) = J}).ncard := by
              rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub hgen.1
            exact (Nat.cast_le.mpr hnc).trans hgen.2
          calc
            ∑ J ∈ DivSet, ((Uimg.filter (fun u => Ideal.span ({u} : Set (𝓞 K)) = J)).card : ℝ)
                ≤ ∑ _J ∈ DivSet, (3 : ℝ) ^ d := Finset.sum_le_sum hgen_le
            _ = (DivSet.card : ℝ) * (3 : ℝ) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = (3 : ℝ) ^ d * (DivSet.card : ℝ) := by ring
        have hN3r2 : (Ideal.absNorm (Ideal.span ({(3 : 𝓞 K) * r₀ ^ 2} : Set (𝓞 K))) : ℝ) ≤
            ((3 : ℝ) ^ d * (30 * (M : ℝ) ^ 4) ^ (2 * d)) * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
          rw [← norm_pow_finrank_eq_absNorm_span hK ι ((3 : 𝓞 K) * r₀ ^ 2)]
          have hr₀_bd : ‖ι (r₀ : K)‖ ≤ R_r2 :=
            (ballSet_finite hK ι R_r2).mem_toFinset.mp (Finset.mem_product.mp hvr).2
          have hnorm : ‖ι (((3 : 𝓞 K) * r₀ ^ 2 : 𝓞 K) : K)‖ ≤ 3 * R_r2 ^ 2 := by
            simp only [map_mul, map_ofNat, map_pow, norm_mul, Complex.norm_ofNat, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr₀_bd 2) (by norm_num)
          calc
            ‖ι (((3 : 𝓞 K) * r₀ ^ 2 : 𝓞 K) : K)‖ ^ d ≤ (3 * R_r2 ^ 2) ^ d :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm d
            _ = (3 : ℝ) ^ d * (30 * (M : ℝ) ^ 4) ^ (2 * d) * (B ^ ((1 : ℝ) / 3)) ^ (2 * d) := by
              dsimp only [R_r2]; rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
            _ = ((3 : ℝ) ^ d * (30 * (M : ℝ) ^ 4) ^ (2 * d)) * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
              congr 1
              rw [← Real.rpow_natCast (B ^ ((1 : ℝ) / 3)) (2 * d), ← Real.rpow_mul (le_of_lt hB_pos)]
              push_cast; ring_nf
        have hfib_eq : (Ss0.filter (fun p => toVR p = (v₀, r₀))).card = Uimg.card :=
          (Finset.card_image_of_injOn hinj_u).symm
        rw [hfib_eq]
        calc
          (Uimg.card : ℝ) ≤ (3 : ℝ) ^ d * (DivSet.card : ℝ) := hU_card
          _ ≤ (3 : ℝ) ^ d * (C_tau * (Ideal.absNorm (Ideal.span ({(3 : 𝓞 K) * r₀ ^ 2} : Set (𝓞 K))) : ℝ) ^ ((1 : ℝ) / 6)) :=
            mul_le_mul_of_nonneg_left hDiv_card (by positivity)
          _ ≤ (3 : ℝ) ^ d * (C_tau * (((3 : ℝ) ^ d * (30 * (M : ℝ) ^ 4) ^ (2 * d)) * B ^ ((2 : ℝ) * (d : ℝ) / 3)) ^ ((1 : ℝ) / 6)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hN3r2 (by norm_num)) (le_of_lt hCtau_pos)) (by positivity)
          _ = (3 : ℝ) ^ d * C_tau * ((3 : ℝ) ^ d * (30 * (M : ℝ) ^ 4) ^ (2 * d)) ^ ((1 : ℝ) / 6) * B ^ ((d : ℝ) / 9) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hB_pos)]
            ring_nf
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hV_c : (finV.card : ℝ) ≤ (3 * (M : ℝ) ^ 2) ^ d := by
      have h1 : finV.card = (ballSet ι ((M : ℝ) ^ 2)).ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [h1]; exact ballCount_le_three_pow hK ι (by nlinarith)
    have hR2_c : (finR.card : ℝ) ≤ (3 * R_r2) ^ d := by
      have h1 : finR.card = (ballSet ι R_r2).ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [h1]; exact ballCount_le_three_pow hK ι hRr2_ge1
    calc
      (Ss0.card : ℝ) = ∑ vr ∈ finV ×ˢ finR, ((Ss0.filter (fun p => toVR p = vr)).card : ℝ) := by
        rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise hmaps]
      _ ≤ ∑ _vr ∈ finV ×ˢ finR,
            ((3 : ℝ) ^ d * C_tau * ((3 : ℝ) ^ d * (30 * (M : ℝ) ^ 4) ^ (2 * d)) ^ ((1 : ℝ) / 6) * B ^ ((d : ℝ) / 9)) :=
        Finset.sum_le_sum hfib_bd
      _ = ((finV.card : ℝ) * (finR.card : ℝ)) *
            ((3 : ℝ) ^ d * C_tau * ((3 : ℝ) ^ d * (30 * (M : ℝ) ^ 4) ^ (2 * d)) ^ ((1 : ℝ) / 6) * B ^ ((d : ℝ) / 9)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
      _ ≤ ((3 * (M : ℝ) ^ 2) ^ d * (3 * R_r2) ^ d) *
            ((3 : ℝ) ^ d * C_tau * ((3 : ℝ) ^ d * (30 * (M : ℝ) ^ 4) ^ (2 * d)) ^ ((1 : ℝ) / 6) * B ^ ((d : ℝ) / 9)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hV_c hR2_c (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = C_s0 * (B ^ ((d : ℝ) / 3) * B ^ ((d : ℝ) / 9)) := by
        have hB13d : (B ^ ((1 : ℝ) / 3)) ^ d = B ^ ((d : ℝ) / 3) := by
          rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hB_pos)]; ring_nf
        have hRr2_pow : (3 * R_r2) ^ d = (3 * (30 * (M : ℝ) ^ 4)) ^ d * B ^ ((d : ℝ) / 3) := by
          dsimp only [R_r2]
          rw [show 3 * (30 * (M : ℝ) ^ 4 * B ^ ((1 : ℝ) / 3)) = (3 * (30 * (M : ℝ) ^ 4)) * B ^ ((1 : ℝ) / 3) by ring,
            mul_pow, hB13d]
        rw [hRr2_pow]; dsimp only [C_s0]; ring
      _ = C_s0 * B ^ ((4 : ℝ) * (d : ℝ) / 9) := by
        rw [← Real.rpow_add hB_pos]; congr 2; ring
      _ ≤ C_s0 * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB ?_) (by positivity)
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        linarith
  calc
    (S_deg.card : ℝ) = (Sw0.card : ℝ) + (Ss0.card : ℝ) := by exact_mod_cast hcard_split
    _ ≤ C_w0 * B ^ ((2 : ℝ) * (d : ℝ) / 3) + C_s0 * B ^ ((2 : ℝ) * (d : ℝ) / 3) := add_le_add hSw0_bd hSs0_bd
    _ = (C_w0 + C_s0) * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by ring

/-! ### Section 4: Step 5 (Non-Degenerate Case `w * s ≠ 0`) and Theorem 2.5 -/

/-- Fiber bound for `r` given fixed `(a_i, v, s, ξ₀, w)` (Step 5 inner loop). -/
private lemma cusp_r_fiber_bound {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {C_sq : ℝ} (hCsq : 1 ≤ C_sq)
    (hsq_mod : ∀ (w s : 𝓞 K), w ≠ 0 → s ≠ 0 →
      (Nat.card {r : 𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K)) //
        3 * r ^ 2 = -Ideal.Quotient.mk (Ideal.span ({w} : Set (𝓞 K))) s} : ℝ) ≤
        C_sq * (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) * (Ideal.absNorm (maxSqIdeal w s) : ℝ))
    {M : ℕ} (hM1 : 1 ≤ M) {a_i : Ideal (𝓞 K)} (ha_ne : a_i ≠ ⊥) (ha_M : Ideal.absNorm a_i ≤ M)
    {v s ξ₀ w c_rhs : 𝓞 K} (hv : v ≠ 0) (hs : s ≠ 0) (hw : w ≠ 0)
    (hdiv_w : a_i ^ 6 ≤ Ideal.span ({w} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K)))
    (hdiv_ξ : Ideal.span ({(6 : 𝓞 K)} : Set (𝓞 K)) * a_i ^ 3 ≤
      Ideal.span ({6 * ξ₀ ^ 2} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K)))
    {R_r : ℝ} (hRr : 0 ≤ R_r)
    (RSet : Finset (𝓞 K))
    (hRSet : ∀ r ∈ RSet, ‖ι (r : K)‖ ≤ R_r ∧
      3 * r ^ 2 + s ∈ Ideal.span ({w} : Set (𝓞 K)) ∧
      6 * r * ξ₀ ^ 2 - c_rhs ∈ Ideal.span ({v ^ 3} : Set (𝓞 K))) :
    let d := Module.finrank ℚ K
    (RSet.card : ℝ) ≤
      C_sq * (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) * (Ideal.absNorm (maxSqIdeal w s) : ℝ) *
        ((2 : ℝ) ^ d * ((2 * R_r) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9 /
          (‖ι (v : K)‖ ^ (3 * d) * ‖ι (w : K)‖ ^ d) + 1)) := by
  classical
  intro d
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hv3_ne : v ^ 3 ≠ 0 := pow_ne_zero 3 hv
  have hv3_sp : Ideal.span ({v ^ 3} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hv3_ne
  have hw_sp : Ideal.span ({w} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hw
  have h6_ne : (6 : 𝓞 K) ≠ 0 := by norm_num
  have h6a3_ne : Ideal.span ({(6 : 𝓞 K)} : Set (𝓞 K)) * a_i ^ 3 ≠ ⊥ :=
    mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp h6_ne) (pow_ne_zero 3 ha_ne)
  -- Define `J_v = (span {v^3}).colon {6 * ξ₀^2}` and lower-bound `N(J_v)`
  let J_v : Ideal (𝓞 K) := (Ideal.span ({v ^ 3} : Set (𝓞 K))).colon {6 * ξ₀ ^ 2}
  have hv3_le_Jv : Ideal.span ({v ^ 3} : Set (𝓞 K)) ≤ J_v := by
    intro z hz
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hz
  have hJv_ne : J_v ≠ ⊥ := fun h0 => hv3_sp (le_bot_iff.mp (h0 ▸ hv3_le_Jv))
  let G : Ideal (𝓞 K) := Ideal.span ({6 * ξ₀ ^ 2} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K))
  have hG_ne : G ≠ ⊥ := fun h0 => hv3_sp (le_bot_iff.mp (h0 ▸ le_sup_right))
  have hNG_le : Ideal.absNorm G ≤ 6 ^ d * M ^ 3 := by
    have h1 := absNorm_le_of_le h6a3_ne hdiv_ξ
    rw [map_mul, map_pow] at h1
    have hN6 : Ideal.absNorm (Ideal.span ({(6 : 𝓞 K)} : Set (𝓞 K))) = 6 ^ d := by
      have h2 := norm_pow_finrank_eq_absNorm_span hK ι (6 : 𝓞 K)
      simp only [map_ofNat, Complex.norm_ofNat] at h2
      exact_mod_cast h2.symm
    rw [hN6] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha_M 3))
  have hNJv_ge : (Ideal.absNorm (Ideal.span ({v ^ 3} : Set (𝓞 K))) : ℝ) ≤
      (6 : ℝ) ^ d * (M : ℝ) ^ 3 * (Ideal.absNorm J_v : ℝ) := by
    rcases Ideal.dvd_iff_le.mpr (le_sup_right : Ideal.span ({v ^ 3} : Set (𝓞 K)) ≤ G) with ⟨Q, hQ⟩
    have hJv_le_Q : J_v ≤ Q := by
      intro z hz
      have hmul_le : G * Ideal.span ({z} : Set (𝓞 K)) ≤ G * Q := by
        rw [← hQ]
        dsimp only [G]
        rw [← Ideal.add_eq_sup, add_mul, Ideal.add_eq_sup, sup_le_iff]
        constructor
        · rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_le, Set.singleton_subset_iff]
          rw [mul_comm]
          exact (Submodule.mem_colon_singleton.mp hz)
        · rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_le, Set.singleton_subset_iff]
          exact Ideal.mul_mem_right z _ (Ideal.subset_span rfl)
      have hdvd_mul : G * Q ∣ G * Ideal.span ({z} : Set (𝓞 K)) := Ideal.dvd_iff_le.mpr hmul_le
      have hdvd_Q : Q ∣ Ideal.span ({z} : Set (𝓞 K)) := (mul_dvd_mul_iff_left hG_ne).mp hdvd_mul
      exact Ideal.span_le.mp (Ideal.dvd_iff_le.mp hdvd_Q) rfl
    have hNQ_le : Ideal.absNorm Q ≤ Ideal.absNorm J_v := absNorm_le_of_le hJv_ne hJv_le_Q
    have hprod : Ideal.absNorm (Ideal.span ({v ^ 3} : Set (𝓞 K))) = Ideal.absNorm G * Ideal.absNorm Q := by
      rw [hQ, map_mul]
    have hnat : Ideal.absNorm (Ideal.span ({v ^ 3} : Set (𝓞 K))) ≤ (6 ^ d * M ^ 3) * Ideal.absNorm J_v := by
      rw [hprod]; exact Nat.mul_le_mul hNG_le hNQ_le
    exact_mod_cast hnat
  -- Intersection ideal `I_m = J_v ⊓ span {w}`
  let I_m : Ideal (𝓞 K) := J_v ⊓ Ideal.span ({w} : Set (𝓞 K))
  have hIm_ne : I_m ≠ ⊥ := by
    intro h0
    have hmem : v ^ 3 * w ∈ I_m :=
      ⟨Ideal.mul_mem_right w _ (hv3_le_Jv (Ideal.subset_span rfl)),
       Ideal.mul_mem_left _ (v ^ 3) (Ideal.subset_span rfl)⟩
    rw [h0, Ideal.mem_bot] at hmem
    exact mul_ne_zero hv3_ne hw hmem
  have hNIm_ge : ‖ι (v : K)‖ ^ (3 * d) * ‖ι (w : K)‖ ^ d ≤
      (6 : ℝ) ^ d * (M : ℝ) ^ 9 * (Ideal.absNorm I_m : ℝ) := by
    have hsup_inf := ideal_absNorm_sup_mul_inf hJv_ne hw_sp
    have hsup_le : a_i ^ 6 ≤ J_v ⊔ Ideal.span ({w} : Set (𝓞 K)) :=
      hdiv_w.trans (sup_le le_sup_right (hv3_le_Jv.trans le_sup_left))
    have hNsup : Ideal.absNorm (J_v ⊔ Ideal.span ({w} : Set (𝓞 K))) ≤ M ^ 6 :=
      (absNorm_le_of_le (pow_ne_zero 6 ha_ne) hsup_le).trans (by rw [map_pow]; exact Nat.pow_le_pow_left ha_M 6)
    have hNv3 : (Ideal.absNorm (Ideal.span ({v ^ 3} : Set (𝓞 K))) : ℝ) = ‖ι (v : K)‖ ^ (3 * d) := by
      rw [← norm_pow_finrank_eq_absNorm_span hK ι (v ^ 3)]; push_cast; rw [map_pow, norm_pow, ← pow_mul]
    have hNw : (Ideal.absNorm (Ideal.span ({w} : Set (𝓞 K))) : ℝ) = ‖ι (w : K)‖ ^ d :=
      (norm_pow_finrank_eq_absNorm_span hK ι w).symm
    have h1 : (Ideal.absNorm J_v : ℝ) * (Ideal.absNorm (Ideal.span ({w} : Set (𝓞 K))) : ℝ) ≤
        (M : ℝ) ^ 6 * (Ideal.absNorm I_m : ℝ) := by
      have hsi : (Ideal.absNorm (J_v ⊔ Ideal.span ({w} : Set (𝓞 K))) : ℝ) * (Ideal.absNorm I_m : ℝ) =
          (Ideal.absNorm J_v : ℝ) * (Ideal.absNorm (Ideal.span ({w} : Set (𝓞 K))) : ℝ) := by
        exact_mod_cast hsup_inf
      rw [← hsi]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNsup) (Nat.cast_nonneg _)
    calc
      ‖ι (v : K)‖ ^ (3 * d) * ‖ι (w : K)‖ ^ d
          = (Ideal.absNorm (Ideal.span ({v ^ 3} : Set (𝓞 K))) : ℝ) * (Ideal.absNorm (Ideal.span ({w} : Set (𝓞 K))) : ℝ) := by
        rw [hNv3, hNw]
      _ ≤ ((6 : ℝ) ^ d * (M : ℝ) ^ 3 * (Ideal.absNorm J_v : ℝ)) * (Ideal.absNorm (Ideal.span ({w} : Set (𝓞 K))) : ℝ) :=
        mul_le_mul_of_nonneg_right hNJv_ge (Nat.cast_nonneg _)
      _ = (6 : ℝ) ^ d * (M : ℝ) ^ 3 * ((Ideal.absNorm J_v : ℝ) * (Ideal.absNorm (Ideal.span ({w} : Set (𝓞 K))) : ℝ)) := by ring
      _ ≤ (6 : ℝ) ^ d * (M : ℝ) ^ 3 * ((M : ℝ) ^ 6 * (Ideal.absNorm I_m : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (6 : ℝ) ^ d * (M : ℝ) ^ 9 * (Ideal.absNorm I_m : ℝ) := by ring
  -- Partition `RSet` by image in `𝓞 K ⧸ span {w}`
  haveI : Finite (𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K))) := quotFinite_of_ne_bot hw_sp
  let qmk := Ideal.Quotient.mk (Ideal.span ({w} : Set (𝓞 K)))
  let QImg := RSet.image qmk
  have hQImg_card : (QImg.card : ℝ) ≤
      C_sq * (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) * (Ideal.absNorm (maxSqIdeal w s) : ℝ) := by
    let SolSub := {x : 𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K)) // 3 * x ^ 2 = -qmk s}
    have hmaps_sub : ∀ x ∈ QImg, 3 * x ^ 2 = -qmk s := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      have hmem := (hRSet r hr).2.1
      have h0 : qmk (3 * r ^ 2 + s) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      simp only [map_add, map_mul, map_ofNat, map_pow] at h0
      linear_combination h0
    let f : {x // x ∈ QImg} → SolSub := fun x => ⟨x.1, hmaps_sub x.1 x.2⟩
    have hf_inj : Function.Injective f := fun x y h => Subtype.ext (congrArg (fun z : SolSub => z.1) h)
    have hnc : QImg.card ≤ Nat.card SolSub := by
      rw [← Fintype.card_coe]
      exact (Nat.card_eq_fintype_card (α := {x // x ∈ QImg})).symm.le.trans (Nat.card_le_card_of_injective f hf_inj)
    exact (Nat.cast_le.mpr hnc).trans (hsq_mod w s hw hs)
  -- Each fiber over `q ∈ QImg` lies in a single coset of `I_m`, bounded by `packing_ideal_coset`!
  have hfib_bd : ∀ q ∈ QImg,
      ((RSet.filter (fun r => qmk r = q)).card : ℝ) ≤
        (2 : ℝ) ^ d * ((2 * R_r) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9 /
          (‖ι (v : K)‖ ^ (3 * d) * ‖ι (w : K)‖ ^ d) + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨r₀, hr₀, rfl⟩
    have hpack := packing_ideal_coset hK ι hIm_ne r₀ 0 hRr
    have hsub : ((RSet.filter (fun r => qmk r = qmk r₀)) : Set (𝓞 K)) ⊆
        {z : 𝓞 K | ‖ι (z : K) - 0‖ ≤ R_r ∧ z - r₀ ∈ I_m} := by
      intro r hr
      have hrS := (Finset.mem_filter.mp hr).1
      have hrq := (Finset.mem_filter.mp hr).2
      refine ⟨by simpa only [sub_zero] using (hRSet r hrS).1, ?_, ?_⟩
      · dsimp only [J_v]
        change r - r₀ ∈ Submodule.colon (Ideal.span ({v ^ 3} : Set (𝓞 K))) {6 * ξ₀ ^ 2}
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        have h1 := (hRSet r hrS).2.2
        have h2 := (hRSet r₀ hr₀).2.2
        have hsub_mem := Ideal.sub_mem _ h1 h2
        have heq : (r - r₀) * (6 * ξ₀ ^ 2) = (6 * r * ξ₀ ^ 2 - c_rhs) - (6 * r₀ * ξ₀ ^ 2 - c_rhs) := by ring
        rw [heq]; exact hsub_mem
      · exact Ideal.Quotient.eq.mp hrq
    have hnc : (RSet.filter (fun r => qmk r = qmk r₀)).card ≤
        ({z : 𝓞 K | ‖ι (z : K) - 0‖ ≤ R_r ∧ z - r₀ ∈ I_m}).ncard := by
      rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub hpack.1
    have hNIm_pos : (0 : ℝ) < (Ideal.absNorm I_m : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hIm_ne)
    have hlam_pow : ((Ideal.absNorm I_m : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = (Ideal.absNorm I_m : ℝ) := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hNIm_pos), one_div_mul_cancel (ne_of_gt hd_pos_r),
        Real.rpow_one]
    have hv_pos : 0 < ‖ι (v : K)‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hK ι hv)
    have hw_pos : 0 < ‖ι (w : K)‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hK ι hw)
    have hinv_le : ((Ideal.absNorm I_m : ℝ))⁻¹ ≤
        (6 : ℝ) ^ d * (M : ℝ) ^ 9 / (‖ι (v : K)‖ ^ (3 * d) * ‖ι (w : K)‖ ^ d) := by
      rw [inv_le_iff_one_le_mul₀ hNIm_pos, div_mul_eq_mul_div, one_le_div (by positivity)]
      exact hNIm_ge
    calc
      ((RSet.filter (fun r => qmk r = qmk r₀)).card : ℝ)
          ≤ (2 * R_r / (Ideal.absNorm I_m : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1) ^ d :=
        (Nat.cast_le.mpr hnc).trans hpack.2
      _ ≤ (2 : ℝ) ^ d * ((2 * R_r / (Ideal.absNorm I_m : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d + 1 ^ d) :=
        add_pow_le_two_pow (by positivity) zero_le_one d
      _ = (2 : ℝ) ^ d * ((2 * R_r) ^ d * (Ideal.absNorm I_m : ℝ)⁻¹ + 1) := by
        rw [div_pow, hlam_pow, one_pow, div_eq_mul_inv]
      _ ≤ (2 : ℝ) ^ d * ((2 * R_r) ^ d * ((6 : ℝ) ^ d * (M : ℝ) ^ 9 /
            (‖ι (v : K)‖ ^ (3 * d) * ‖ι (w : K)‖ ^ d)) + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hinv_le (pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * R_r) d)) le_rfl) (by positivity)
      _ = (2 : ℝ) ^ d * ((2 * R_r) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9 /
            (‖ι (v : K)‖ ^ (3 * d) * ‖ι (w : K)‖ ^ d) + 1) := by ring
  calc
    (RSet.card : ℝ) = ∑ q ∈ QImg, ((RSet.filter (fun r => qmk r = q)).card : ℝ) := by
      rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (fun r hr => Finset.mem_image_of_mem qmk hr)]
    _ ≤ ∑ _q ∈ QImg,
          ((2 : ℝ) ^ d * ((2 * R_r) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9 /
            (‖ι (v : K)‖ ^ (3 * d) * ‖ι (w : K)‖ ^ d) + 1)) := Finset.sum_le_sum hfib_bd
    _ = (QImg.card : ℝ) * ((2 : ℝ) ^ d * ((2 * R_r) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9 /
          (‖ι (v : K)‖ ^ (3 * d) * ‖ι (w : K)‖ ^ d) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_sq * (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) * (Ideal.absNorm (maxSqIdeal w s) : ℝ)) *
          ((2 : ℝ) ^ d * ((2 * R_r) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9 /
            (‖ι (v : K)‖ ^ (3 * d) * ‖ι (w : K)‖ ^ d) + 1)) :=
      mul_le_mul_of_nonneg_right hQImg_card (by positivity)

/-- Helper for Step 5 of Theorem 2.5: bound the fiber of `(c₄, c₆)` with fixed `(v, d_id, s)`. -/
private lemma cusp_s_fiber_bound {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {C_sq C₄ C_om2 C_om4 C_inv : ℝ}
    (hCsq_ge1 : 1 ≤ C_sq)
    (hsq_mod : ∀ (w s : 𝓞 K), w ≠ 0 → s ≠ 0 →
      (Nat.card {r : 𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K)) //
        (3 : 𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K))) * r ^ 2 =
          -(Ideal.Quotient.mk (Ideal.span ({w} : Set (𝓞 K))) s)} : ℝ) ≤
        C_sq * (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) *
          (Ideal.absNorm (maxSqIdeal w s) : ℝ))
    (hC4_ge1 : 1 ≤ C₄)
    (h4_mod : ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (v s : 𝓞 K), v ≠ 0 → s ≠ 0 →
      a ^ 4 ≤ Ideal.span ({s} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K)) →
      (Nat.card {ξ : 𝓞 K ⧸ Ideal.span ({v ^ 2} : Set (𝓞 K)) //
        ξ ^ 4 = Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) s ∧
          ∃ r : 𝓞 K, Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) r = ξ ∧ r ∈ a} : ℝ) ≤
        C₄ * (Ideal.absNorm a : ℝ) ^ 4 * (4 : ℝ) ^ omegaIdeal (Ideal.span ({v} : Set (𝓞 K))))
    {δ : ℝ} (hδ : 0 < δ)
    (hCom2_pos : 0 < C_om2)
    (hom2 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (2 : ℝ) ^ omegaIdeal I ≤ C_om2 * (Ideal.absNorm I : ℝ) ^ (δ / (Module.finrank ℚ K : ℝ)))
    (hCom4_pos : 0 < C_om4)
    (hom4 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (4 : ℝ) ^ omegaIdeal I ≤ C_om4 * (Ideal.absNorm I : ℝ) ^ (δ / (Module.finrank ℚ K : ℝ)))
    (hCinv_pos : 0 < C_inv)
    (hinv : ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ (T : ℝ), 1 ≤ T → ∀ (S : Finset (𝓞 K)),
      (∀ x ∈ S, x ≠ 0 ∧ x ∈ I ∧ ‖ι (x : K)‖ ≤ T) →
      ∑ x ∈ S, (‖ι (x : K)‖ ^ Module.finrank ℚ K)⁻¹ ≤
        C_inv * (Ideal.absNorm I : ℝ)⁻¹ * (1 + Real.log (T ^ Module.finrank ℚ K)))
    {M : ℕ} (hM1 : 1 ≤ M) {a_i : Ideal (𝓞 K)} (ha_ne : a_i ≠ ⊥) (ha_M : Ideal.absNorm a_i ≤ M)
    {Λ B Z : ℝ} (hΛ_ge1 : 1 ≤ Λ) (hB : 1 ≤ B) (hZ_ge1 : 1 ≤ Z)
    {v s : 𝓞 K} (hv_ne0 : v ≠ 0) (hs_ne0 : s ≠ 0) (hv_ge1 : 1 ≤ ‖ι (v : K)‖)
    (hv_le : ‖ι (v : K)‖ ≤ Λ * Z)
    {d_id : Ideal (𝓞 K)} (hd_ne : d_id ≠ ⊥)
    (hWv_ge1 : 1 ≤ (6 * Λ ^ 2 + 2) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3))
    (hWv_le : (6 * Λ ^ 2 + 2) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) ≤ (6 * Λ ^ 2 + 2) * Λ * Z)
    (Fs : Finset (𝓞 K × 𝓞 K))
    (hFs : ∀ p ∈ Fs, ∃ u : 𝓞 K,
      Ideal.span ({u, v} : Set (𝓞 K)) = a_i ∧
      mordellW p.1 p.2 u v ≠ 0 ∧
      mordellS p.1 p.2 u v = s ∧
      maxSqIdeal (mordellW p.1 p.2 u v) s = d_id ∧
      ‖ι ((mordellR p.1 u v : 𝓞 K) : K)‖ ≤ (6 * Λ) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 4) ∧
      ‖ι ((mordellW p.1 p.2 u v : 𝓞 K) : K)‖ ≤ (6 * Λ ^ 2 + 2) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3)) :
    let d := Module.finrank ℚ K
    let cR : ℝ := 6 * Λ
    let cW : ℝ := 6 * Λ ^ 2 + 2
    let A_om2 : ℝ := C_om2 * (cW * Λ) ^ δ
    let A_om4 : ℝ := C₄ * (M : ℝ) ^ 4 * C_om4 * Λ ^ δ
    let A_r : ℝ := C_sq * A_om2 * (2 : ℝ) ^ d * max ((2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9) 1
    let A_logW : ℝ := 2 * C_inv * (1 + 1 / δ) * (cW * Λ) ^ δ
    let A_w : ℝ := (2 : ℝ) ^ d * max ((2 * cW) ^ d * (M : ℝ) ^ 4) 1
    (Fs.card : ℝ) ≤
      (A_r * A_om4 * (A_logW + A_w)) * Z ^ (3 * δ) * (Ideal.absNorm d_id : ℝ) *
        (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
         B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1) := by
  classical
  intro d cR cW A_om2 A_om4 A_r A_logW A_w
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hB_pos : 0 < B := by linarith
  have hZ_pos : 0 < Z := by linarith
  have hv_pos : 0 < ‖ι (v : K)‖ := by linarith
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hNd_pos : (0 : ℝ) < (Ideal.absNorm d_id : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hd_ne)
  by_cases hFne : Fs.Nonempty
  · choose uof huv_sp hw_ne hs_eq hd_eq hr_bd hw_bd using fun p : {p // p ∈ Fs} => hFs p.1 p.2
    let rOf : {p // p ∈ Fs} → 𝓞 K := fun p => mordellR p.1.1 (uof p) v
    let wOf : {p // p ∈ Fs} → 𝓞 K := fun p => mordellW p.1.1 p.1.2 (uof p) v
    let R_v : ℝ := cR * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 4)
    let W_v : ℝ := cW * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3)
    haveI : Finite (𝓞 K ⧸ Ideal.span ({v ^ 2} : Set (𝓞 K))) :=
      quotFinite_of_ne_bot (mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero 2 hv_ne0))
    let qv2 := Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K)))
    let FsA := Fs.attach
    let ΞImg := FsA.image (fun p => qv2 (uof p))
    rcases hFne with ⟨p₀, hp₀⟩
    let p_s : {p // p ∈ Fs} := ⟨p₀, hp₀⟩
    have ha4_le : a_i ^ 4 ≤ Ideal.span ({s} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K)) := by
      have h1 := (mordell_local_divisibility ha_ne hv_ne0 (huv_sp p_s)).2.2.1 (by rw [hs_eq p_s]; exact hs_ne0)
      rwa [hs_eq p_s] at h1
    have hΞ_card : (ΞImg.card : ℝ) ≤ A_om4 * Z ^ δ := by
      let Sol4 := {ξ : 𝓞 K ⧸ Ideal.span ({v ^ 2} : Set (𝓞 K)) //
        ξ ^ 4 = qv2 s ∧ ∃ r : 𝓞 K, qv2 r = ξ ∧ r ∈ a_i}
      have hmaps4 : ∀ ξ ∈ ΞImg, ξ ^ 4 = qv2 s ∧ ∃ r : 𝓞 K, qv2 r = ξ ∧ r ∈ a_i := by
        intro ξ hξ
        rcases Finset.mem_image.mp hξ with ⟨p, _, rfl⟩
        constructor
        · rw [← hs_eq p]
          have hsub_mem : (uof p) ^ 4 - mordellS p.1.1 p.1.2 (uof p) v ∈ Ideal.span ({v ^ 2} : Set (𝓞 K)) := by
            have heq : (uof p) ^ 4 - mordellS p.1.1 p.1.2 (uof p) v =
                v ^ 2 * (6 * p.1.1 * (uof p) ^ 2 - 8 * p.1.2 * (uof p) * v + 3 * p.1.1 ^ 2 * v ^ 2) := by
              dsimp only [mordellS]; ring
            rw [heq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
          have h0 : qv2 ((uof p) ^ 4 - mordellS p.1.1 p.1.2 (uof p) v) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hsub_mem
          simp only [map_sub, map_pow] at h0
          exact sub_eq_zero.mp h0
        · exact ⟨uof p, rfl, (huv_sp p) ▸ Ideal.subset_span (Set.mem_insert _ _)⟩
      let f4 : {ξ // ξ ∈ ΞImg} → Sol4 := fun ξ => ⟨ξ.1, hmaps4 ξ.1 ξ.2⟩
      have hf4_inj : Function.Injective f4 := fun x y h => Subtype.ext (congrArg (fun z : Sol4 => z.1) h)
      have hnc4 : ΞImg.card ≤ Nat.card Sol4 := by
        rw [← Fintype.card_coe]
        exact (Nat.card_eq_fintype_card (α := {ξ // ξ ∈ ΞImg})).symm.le.trans
          (Nat.card_le_card_of_injective f4 hf4_inj)
      have h4b := h4_mod a_i ha_ne v s hv_ne0 hs_ne0 ha4_le
      have hom4_v := hom4 (Ideal.span ({v} : Set (𝓞 K))) (mt Ideal.span_singleton_eq_bot.mp hv_ne0)
      have hNv_le : (Ideal.absNorm (Ideal.span ({v} : Set (𝓞 K))) : ℝ) ≤ (Λ * Z) ^ d := by
        rw [← norm_pow_finrank_eq_absNorm_span hK ι v]
        exact pow_le_pow_left₀ (norm_nonneg _) hv_le d
      have hpow_le : (Ideal.absNorm (Ideal.span ({v} : Set (𝓞 K))) : ℝ) ^ (δ / (d : ℝ)) ≤ Λ ^ δ * Z ^ δ := by
        calc
          (Ideal.absNorm (Ideal.span ({v} : Set (𝓞 K))) : ℝ) ^ (δ / (d : ℝ))
              ≤ ((Λ * Z) ^ d) ^ (δ / (d : ℝ)) := Real.rpow_le_rpow (Nat.cast_nonneg _) hNv_le (by positivity)
          _ = (Λ * Z) ^ δ := by
            rw [← Real.rpow_natCast (Λ * Z) d, ← Real.rpow_mul (by positivity),
              mul_div_cancel₀ _ (ne_of_gt hd_pos_r)]
          _ = Λ ^ δ * Z ^ δ := Real.mul_rpow (by positivity) (le_of_lt hZ_pos)
      calc
        (ΞImg.card : ℝ) ≤ C₄ * (Ideal.absNorm a_i : ℝ) ^ 4 * (4 : ℝ) ^ omegaIdeal (Ideal.span ({v} : Set (𝓞 K))) :=
          (Nat.cast_le.mpr hnc4).trans h4b
        _ ≤ C₄ * (M : ℝ) ^ 4 * (C_om4 * (Λ ^ δ * Z ^ δ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha_M) 4) (by positivity))
            (hom4_v.trans (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCom4_pos))) (by positivity) (by positivity)
        _ = A_om4 * Z ^ δ := by dsimp only [A_om4]; ring
    have hξ_fiber_bd : ∀ ξ ∈ ΞImg,
        ((FsA.filter (fun p => qv2 (uof p) = ξ)).card : ℝ) ≤
          (A_r * (A_logW + A_w)) * Z ^ (2 * δ) * (Ideal.absNorm d_id : ℝ) *
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
             B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1) := by
      intro ξ hξ
      rcases Finset.mem_image.mp hξ with ⟨p_ξ, _, rfl⟩
      let ξ₀ : 𝓞 K := uof p_ξ
      let Fξ := FsA.filter (fun p => qv2 (uof p) = qv2 ξ₀)
      let WImg : Finset (𝓞 K) := Fξ.image wOf
      have hw_fiber_bd : ∀ w ∈ WImg,
          ((Fξ.filter (fun p => wOf p = w)).card : ℝ) ≤
            A_r * Z ^ δ * (Ideal.absNorm d_id : ℝ) *
              (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (w : K)‖ ^ d) + 1) := by
        intro w hwW
        rcases Finset.mem_image.mp hwW with ⟨p_w, hp_w, rfl⟩
        have hpw_ξ : qv2 (uof p_w) = qv2 ξ₀ := (Finset.mem_filter.mp hp_w).2
        let Fw := Fξ.filter (fun p => wOf p = wOf p_w)
        let RImg := Fw.image rOf
        have hinj_r : Set.InjOn rOf (Fw : Set _) := by
          intro p₁ hp₁ p₂ hp₂ hr_eq
          have h1w : wOf p₁ = wOf p_w := (Finset.mem_filter.mp hp₁).2
          have h2w : wOf p₂ = wOf p_w := (Finset.mem_filter.mp hp₂).2
          obtain ⟨hc4, hc6⟩ := mordell_unique_from_vrws hv_ne0 (hw_ne p₁) hr_eq
            (h1w.trans h2w.symm) ((hs_eq p₁).trans (hs_eq p₂).symm)
          exact Subtype.ext (Prod.ext hc4 hc6)
        have hFw_eq : Fw.card = RImg.card := (Finset.card_image_of_injOn hinj_r).symm
        let c_rhs : 𝓞 K := ξ₀ ^ 4 + 8 * wOf p_w * ξ₀ - 3 * s
        have hRImg_prop : ∀ r ∈ RImg, ‖ι (r : K)‖ ≤ R_v ∧
            3 * r ^ 2 + s ∈ Ideal.span ({wOf p_w} : Set (𝓞 K)) ∧
            6 * r * ξ₀ ^ 2 - c_rhs ∈ Ideal.span ({v ^ 3} : Set (𝓞 K)) := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
          have hpξ : qv2 (uof p) = qv2 ξ₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hpw : wOf p = wOf p_w := (Finset.mem_filter.mp hp).2
          refine ⟨hr_bd p, ?_, ?_⟩
          · have hsyz := mordell_syzygy p.1.1 p.1.2 (uof p) v
            have heq : 3 * (rOf p) ^ 2 + s = wOf p_w * (4 * uof p) := by
              rw [← hs_eq p, ← hpw]; dsimp only [rOf, wOf]; linear_combination hsyz
            rw [heq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
          · have hdiff_u : uof p - ξ₀ ∈ Ideal.span ({v ^ 2} : Set (𝓞 K)) := Ideal.Quotient.eq.mp hpξ
            rcases Ideal.mem_span_singleton.mp hdiff_u with ⟨t, ht⟩
            have hu_eq : uof p = ξ₀ + t * v ^ 2 := by linear_combination ht
            obtain ⟨q, hq⟩ := mordell_cong_v3 p.1.1 p.1.2 (uof p) v ξ₀ t hu_eq
            have heq : 6 * rOf p * ξ₀ ^ 2 - c_rhs = v ^ 3 * q := by
              dsimp only [c_rhs]; rw [← hpw, ← hs_eq p]; exact hq
            rw [heq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        have hdiv_w : a_i ^ 6 ≤ Ideal.span ({wOf p_w} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K)) :=
          (mordell_local_divisibility ha_ne hv_ne0 (huv_sp p_w)).2.1 (hw_ne p_w)
        have hdiv_ξ : Ideal.span ({(6 : 𝓞 K)} : Set (𝓞 K)) * a_i ^ 3 ≤
            Ideal.span ({6 * ξ₀ ^ 2} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 3} : Set (𝓞 K)) :=
          (mordell_local_divisibility (c₄ := p_w.1.1) (c₆ := p_w.1.2) ha_ne hv_ne0 (huv_sp p_w)).2.2.2 ξ₀
            (Ideal.Quotient.eq.mp hpw_ξ)
        have hrb := cusp_r_fiber_bound hK ι hCsq_ge1 hsq_mod hM1 ha_ne ha_M hv_ne0 hs_ne0 (hw_ne p_w)
          hdiv_w hdiv_ξ (by positivity) RImg hRImg_prop
        rw [hd_eq p_w] at hrb
        have h2om : (2 : ℝ) ^ omegaIdeal (Ideal.span ({wOf p_w} : Set (𝓞 K))) ≤ A_om2 * Z ^ δ := by
          have hom2_w := hom2 (Ideal.span ({wOf p_w} : Set (𝓞 K))) (mt Ideal.span_singleton_eq_bot.mp (hw_ne p_w))
          have hNw_le : (Ideal.absNorm (Ideal.span ({wOf p_w} : Set (𝓞 K))) : ℝ) ≤ (cW * Λ * Z) ^ d := by
            rw [← norm_pow_finrank_eq_absNorm_span hK ι (wOf p_w)]
            exact pow_le_pow_left₀ (norm_nonneg _) ((hw_bd p_w).trans hWv_le) d
          calc
            (2 : ℝ) ^ omegaIdeal (Ideal.span ({wOf p_w} : Set (𝓞 K)))
                ≤ C_om2 * ((cW * Λ * Z) ^ d) ^ (δ / (d : ℝ)) :=
              hom2_w.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hNw_le (by positivity)) (le_of_lt hCom2_pos))
            _ = C_om2 * (cW * Λ * Z) ^ δ := by
              rw [← Real.rpow_natCast (cW * Λ * Z) d, ← Real.rpow_mul (by positivity),
                mul_div_cancel₀ _ (ne_of_gt hd_pos_r)]
            _ = A_om2 * Z ^ δ := by
              dsimp only [A_om2]; rw [Real.mul_rpow (by positivity) (le_of_lt hZ_pos)]; ring
        have hRv_simp : (2 * R_v) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9 / (‖ι (v : K)‖ ^ (3 * d) * ‖ι (wOf p_w : K)‖ ^ d) =
            ((2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9) *
              (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (wOf p_w : K)‖ ^ d)) := by
          dsimp only [R_v]
          have hB16 : (B ^ ((1 : ℝ) / 6)) ^ d = B ^ ((d : ℝ) / 6) := by
            rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hB_pos)]; ring_nf
          have hZ14 : (Z ^ ((1 : ℝ) / 4)) ^ d = Z ^ ((d : ℝ) / 4) := by
            rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hZ_pos)]; ring_nf
          have hv_pow : ‖ι (v : K)‖ ^ (3 * d) = ‖ι (v : K)‖ ^ d * ‖ι (v : K)‖ ^ (2 * d) := by
            rw [← pow_add]; congr 1; omega
          rw [show 2 * (cR * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 4)) =
                (2 * cR) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 4) by ring,
            mul_pow, mul_pow, mul_pow, hB16, hZ14, hv_pow]
          have hv_ne_r : ‖ι (v : K)‖ ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hv_pos)
          field_simp [hv_ne_r]
        rw [hFw_eq]
        refine hrb.trans ?_
        rw [hRv_simp]
        have hMmax : max ((2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9) 1 ≥ 1 := le_max_right _ _
        have hMmax1 : (2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9 ≤ max ((2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9) 1 :=
          le_max_left _ _
        have hbrack : (2 : ℝ) ^ d * (((2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9) *
              (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (wOf p_w : K)‖ ^ d)) + 1) ≤
            ((2 : ℝ) ^ d * max ((2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9) 1) *
              (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (wOf p_w : K)‖ ^ d) + 1) := by
          have h1 := add_le_add (mul_le_mul_of_nonneg_right hMmax1
            (by positivity : (0 : ℝ) ≤ B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (wOf p_w : K)‖ ^ d))) hMmax
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
          linarith
        calc
          C_sq * (2 : ℝ) ^ omegaIdeal (Ideal.span ({wOf p_w} : Set (𝓞 K))) * (Ideal.absNorm d_id : ℝ) *
              ((2 : ℝ) ^ d * (((2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9) *
                (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (wOf p_w : K)‖ ^ d)) + 1))
              ≤ (C_sq * (A_om2 * Z ^ δ) * (Ideal.absNorm d_id : ℝ)) *
                (((2 : ℝ) ^ d * max ((2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9) 1) *
                  (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (wOf p_w : K)‖ ^ d) + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2om (by positivity)) (Nat.cast_nonneg _))
              hbrack (by positivity) (by positivity)
          _ = A_r * Z ^ δ * (Ideal.absNorm d_id : ℝ) *
                (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (wOf p_w : K)‖ ^ d) + 1) := by
            dsimp only [A_r]; ring
      have hW_inv_sum : ∑ w ∈ WImg, (‖ι (w : K)‖ ^ d)⁻¹ ≤
          A_logW * Z ^ δ * ((Ideal.absNorm d_id : ℝ) ^ 2)⁻¹ := by
        have hW_prop : ∀ w ∈ WImg, w ≠ 0 ∧ w ∈ d_id ^ 2 ∧ ‖ι (w : K)‖ ≤ W_v := by
          intro w hwW
          rcases Finset.mem_image.mp hwW with ⟨p, _, rfl⟩
          refine ⟨hw_ne p, ?_, hw_bd p⟩
          have hmem := (maxSqIdeal_props (hw_ne p) hs_ne0).2.1
          rw [hd_eq p] at hmem
          exact hmem (Ideal.subset_span rfl)
        have hsum_inv := hinv (d_id ^ 2) (pow_ne_zero 2 hd_ne) W_v hWv_ge1 WImg hW_prop
        have hlog_bd : 1 + Real.log (W_v ^ d) ≤ 2 * (1 + 1 / δ) * (cW * Λ) ^ δ * Z ^ δ := by
          have hlog_eq : 1 + Real.log (W_v ^ d) ≤ (d : ℝ) * (1 + Real.log W_v) := by
            rw [Real.log_pow]
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
            linarith [Real.log_nonneg hWv_ge1]
          have hd_le2 : (d : ℝ) ≤ 2 := by
            rcases finrank_eq_one_or_two hK with h | h <;> norm_num [d, h]
          have h1' := one_add_log_le_rpow hWv_ge1 hδ
          have h2' : W_v ^ δ ≤ (cW * Λ) ^ δ * Z ^ δ := by
            rw [← Real.mul_rpow (by positivity) (le_of_lt hZ_pos)]
            exact Real.rpow_le_rpow (by positivity) hWv_le (le_of_lt hδ)
          calc
            1 + Real.log (W_v ^ d) ≤ (d : ℝ) * (1 + Real.log W_v) := hlog_eq
            _ ≤ 2 * (1 + Real.log W_v) := mul_le_mul_of_nonneg_right hd_le2 (by linarith [Real.log_nonneg hWv_ge1])
            _ ≤ 2 * ((1 + 1 / δ) * W_v ^ δ) := mul_le_mul_of_nonneg_left h1' (by norm_num)
            _ ≤ 2 * ((1 + 1 / δ) * ((cW * Λ) ^ δ * Z ^ δ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2' (by positivity)) (by norm_num)
            _ = 2 * (1 + 1 / δ) * (cW * Λ) ^ δ * Z ^ δ := by ring
        rw [map_pow, Nat.cast_pow] at hsum_inv
        calc
          ∑ w ∈ WImg, (‖ι (w : K)‖ ^ d)⁻¹
              ≤ C_inv * ((Ideal.absNorm d_id : ℝ) ^ 2)⁻¹ * (1 + Real.log (W_v ^ d)) := hsum_inv
          _ ≤ C_inv * ((Ideal.absNorm d_id : ℝ) ^ 2)⁻¹ * (2 * (1 + 1 / δ) * (cW * Λ) ^ δ * Z ^ δ) :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
          _ = A_logW * Z ^ δ * ((Ideal.absNorm d_id : ℝ) ^ 2)⁻¹ := by dsimp only [A_logW]; ring
      have hW_card : (WImg.card : ℝ) ≤
          A_w * (B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1) := by
        let Iw : Ideal (𝓞 K) := d_id ^ 2 ⊓ Ideal.span ({v ^ 2} : Set (𝓞 K))
        have hv2_ne : v ^ 2 ≠ 0 := pow_ne_zero 2 hv_ne0
        have hv2_sp : Ideal.span ({v ^ 2} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hv2_ne
        have hIw_ne : Iw ≠ ⊥ := by
          intro h0
          have hprod_le : d_id ^ 2 * Ideal.span ({v ^ 2} : Set (𝓞 K)) ≤ Iw :=
            le_inf Ideal.mul_le_left Ideal.mul_le_right
          exact mul_ne_zero (pow_ne_zero 2 hd_ne) hv2_sp (le_bot_iff.mp (h0 ▸ hprod_le))
        have hNIw_ge : (Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d) ≤
            (M : ℝ) ^ 4 * (Ideal.absNorm Iw : ℝ) := by
          have hsi := ideal_absNorm_sup_mul_inf (pow_ne_zero 2 hd_ne) hv2_sp
          have ha4_d2 : a_i ^ 4 ≤ d_id ^ 2 ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K)) := by
            have hs_le : Ideal.span ({s} : Set (𝓞 K)) ≤ d_id ^ 2 := by
              have hmp := (maxSqIdeal_props (hw_ne p_s) hs_ne0).2.2.1
              rwa [hd_eq p_s] at hmp
            exact ha4_le.trans (sup_le (hs_le.trans le_sup_left) le_sup_right)
          have hNsup : Ideal.absNorm (d_id ^ 2 ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K))) ≤ M ^ 4 :=
            (absNorm_le_of_le (pow_ne_zero 4 ha_ne) ha4_d2).trans (by rw [map_pow]; exact Nat.pow_le_pow_left ha_M 4)
          have hNv2 : (Ideal.absNorm (Ideal.span ({v ^ 2} : Set (𝓞 K))) : ℝ) = ‖ι (v : K)‖ ^ (2 * d) := by
            rw [← norm_pow_finrank_eq_absNorm_span hK ι (v ^ 2)]
            push_cast
            rw [map_pow, norm_pow, ← pow_mul]
          have hsi_r : (Ideal.absNorm (d_id ^ 2 ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K))) : ℝ) * (Ideal.absNorm Iw : ℝ) =
              (Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d) := by
            rw [← hNv2, ← Nat.cast_pow, ← map_pow]; exact_mod_cast hsi
          rw [← hsi_r]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNsup) (Nat.cast_nonneg _)
        have hpack := packing_ideal_coset hK ι hIw_ne (wOf p_ξ) 0 (by positivity : (0 : ℝ) ≤ W_v)
        have hsub : (WImg : Set (𝓞 K)) ⊆ {z : 𝓞 K | ‖ι (z : K) - 0‖ ≤ W_v ∧ z - wOf p_ξ ∈ Iw} := by
          intro w hwW
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hwW) with ⟨p, hp, rfl⟩
          have hpξ : qv2 (uof p) = qv2 ξ₀ := (Finset.mem_filter.mp hp).2
          refine ⟨by rw [sub_zero]; exact hw_bd p, ?_, ?_⟩
          · have h1 : wOf p ∈ d_id ^ 2 := by
              have hmp := (maxSqIdeal_props (hw_ne p) hs_ne0).2.1
              rw [hd_eq p] at hmp; exact hmp (Ideal.subset_span rfl)
            have h2 : wOf p_ξ ∈ d_id ^ 2 := by
              have hmp := (maxSqIdeal_props (hw_ne p_ξ) hs_ne0).2.1
              rw [hd_eq p_ξ] at hmp; exact hmp (Ideal.subset_span rfl)
            exact Ideal.sub_mem _ h1 h2
          · have h1 : wOf p - (uof p) ^ 3 ∈ Ideal.span ({v ^ 2} : Set (𝓞 K)) := by
              have heq : wOf p - (uof p) ^ 3 = v ^ 2 * (-3 * p.1.1 * uof p + 2 * p.1.2 * v) := by
                dsimp only [wOf, mordellW]; ring
              rw [heq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
            have h2 : wOf p_ξ - ξ₀ ^ 3 ∈ Ideal.span ({v ^ 2} : Set (𝓞 K)) := by
              have heq : wOf p_ξ - ξ₀ ^ 3 = v ^ 2 * (-3 * p_ξ.1.1 * ξ₀ + 2 * p_ξ.1.2 * v) := by
                dsimp only [wOf, ξ₀, mordellW]; ring
              rw [heq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
            have h3 : (uof p) ^ 3 - ξ₀ ^ 3 ∈ Ideal.span ({v ^ 2} : Set (𝓞 K)) := by
              have hq : qv2 ((uof p) ^ 3 - ξ₀ ^ 3) = 0 := by simp only [map_sub, map_pow, hpξ, sub_self]
              exact Ideal.Quotient.eq_zero_iff_mem.mp hq
            have heq : wOf p - wOf p_ξ = (wOf p - (uof p) ^ 3) + ((uof p) ^ 3 - ξ₀ ^ 3) - (wOf p_ξ - ξ₀ ^ 3) := by ring
            rw [heq]; exact Ideal.sub_mem _ (Ideal.add_mem _ h1 h3) h2
        have hnc : WImg.card ≤ ({z : 𝓞 K | ‖ι (z : K) - 0‖ ≤ W_v ∧ z - wOf p_ξ ∈ Iw}).ncard := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub hpack.1
        have hNIw_pos : (0 : ℝ) < (Ideal.absNorm Iw : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hIw_ne)
        have hlam_pow : ((Ideal.absNorm Iw : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = (Ideal.absNorm Iw : ℝ) := by
          rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hNIw_pos), one_div_mul_cancel (ne_of_gt hd_pos_r),
            Real.rpow_one]
        have hinv_Iw : ((Ideal.absNorm Iw : ℝ))⁻¹ ≤
            (M : ℝ) ^ 4 / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) := by
          rw [inv_le_iff_one_le_mul₀ hNIw_pos, div_mul_eq_mul_div, one_le_div (by positivity)]
          exact hNIw_ge
        have hWv_simp : (2 * W_v) ^ d * ((M : ℝ) ^ 4 / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d))) =
            ((2 * cW) ^ d * (M : ℝ) ^ 4) * (B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d)) := by
          dsimp only [W_v]
          have hB13 : (B ^ ((1 : ℝ) / 3)) ^ d = B ^ ((d : ℝ) / 3) := by
            rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hB_pos)]; ring_nf
          have hv2d : ‖ι (v : K)‖ ^ (2 * d) = ‖ι (v : K)‖ ^ d * ‖ι (v : K)‖ ^ d := by
            rw [← pow_add]; congr 1; omega
          rw [show 2 * (cW * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3)) = (2 * cW) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) by ring,
            mul_pow, mul_pow, hB13, hv2d]
          have hv_ne_r : ‖ι (v : K)‖ ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hv_pos)
          field_simp [hv_ne_r]
        have hMax1 : (2 * cW) ^ d * (M : ℝ) ^ 4 ≤ max ((2 * cW) ^ d * (M : ℝ) ^ 4) 1 := le_max_left _ _
        have hMax2 : (1 : ℝ) ≤ max ((2 * cW) ^ d * (M : ℝ) ^ 4) 1 := le_max_right _ _
        calc
          (WImg.card : ℝ) ≤ (2 * W_v / (Ideal.absNorm Iw : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1) ^ d :=
            (Nat.cast_le.mpr hnc).trans hpack.2
          _ ≤ (2 : ℝ) ^ d * ((2 * W_v / (Ideal.absNorm Iw : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d + 1 ^ d) :=
            add_pow_le_two_pow (by positivity) zero_le_one d
          _ = (2 : ℝ) ^ d * ((2 * W_v) ^ d * (Ideal.absNorm Iw : ℝ)⁻¹ + 1) := by
            rw [div_pow, hlam_pow, one_pow, div_eq_mul_inv]
          _ ≤ (2 : ℝ) ^ d * ((2 * W_v) ^ d * ((M : ℝ) ^ 4 / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d))) + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hinv_Iw (by positivity)) le_rfl) (by positivity)
          _ = (2 : ℝ) ^ d * (((2 * cW) ^ d * (M : ℝ) ^ 4) *
                (B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d)) + 1) := by rw [hWv_simp]
          _ ≤ (2 : ℝ) ^ d * (max ((2 * cW) ^ d * (M : ℝ) ^ 4) 1 *
                (B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d)) +
                max ((2 * cW) ^ d * (M : ℝ) ^ 4) 1) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hMax1 (by positivity)) hMax2) (by positivity)
          _ = A_w * (B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1) := by
            dsimp only [A_w]; ring
      have hZδ_ge1 : 1 ≤ Z ^ δ := Real.one_le_rpow hZ_ge1 (le_of_lt hδ)
      have hW_sum_total : ∑ w ∈ WImg,
          (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (w : K)‖ ^ d) + 1) ≤
          (A_logW + A_w) * Z ^ δ *
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
             B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hterm1 : ∑ w ∈ WImg, B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (w : K)‖ ^ d) =
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ‖ι (v : K)‖ ^ (2 * d)) * ∑ w ∈ WImg, (‖ι (w : K)‖ ^ d)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
        rw [hterm1]
        let T1 : ℝ := B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d))
        let T2 : ℝ := B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1
        have h1 : (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ‖ι (v : K)‖ ^ (2 * d)) * ∑ w ∈ WImg, (‖ι (w : K)‖ ^ d)⁻¹ ≤
            A_logW * Z ^ δ * T1 := by
          calc
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ‖ι (v : K)‖ ^ (2 * d)) * ∑ w ∈ WImg, (‖ι (w : K)‖ ^ d)⁻¹
                ≤ (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ‖ι (v : K)‖ ^ (2 * d)) * (A_logW * Z ^ δ * ((Ideal.absNorm d_id : ℝ) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hW_inv_sum (by positivity)
            _ = A_logW * Z ^ δ * T1 := by dsimp only [T1]; ring
        have h2 : (WImg.card : ℝ) ≤ A_w * Z ^ δ * T2 := by
          calc
            (WImg.card : ℝ) ≤ A_w * T2 := hW_card
            _ ≤ (A_w * Z ^ δ) * T2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hZδ_ge1) (by positivity)
            _ = A_w * Z ^ δ * T2 := by ring
        have h3 : A_logW * Z ^ δ * T1 + A_w * Z ^ δ * T2 ≤ (A_logW + A_w) * Z ^ δ * (T1 + T2) := by
          have ha : 0 ≤ A_logW * Z ^ δ * T2 := by positivity
          have hb : 0 ≤ A_w * Z ^ δ * T1 := by positivity
          have heq : (A_logW + A_w) * Z ^ δ * (T1 + T2) =
              (A_logW * Z ^ δ * T1 + A_w * Z ^ δ * T2) + (A_logW * Z ^ δ * T2 + A_w * Z ^ δ * T1) := by ring
          linarith
        have hT12 : T1 + T2 =
            B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
            B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1 := by
          dsimp only [T1, T2]; ring
        rw [← hT12]; exact (add_le_add h1 h2).trans h3
      have hZ2δ : Z ^ δ * Z ^ δ = Z ^ (2 * δ) := by rw [← Real.rpow_add hZ_pos]; congr 1; ring
      calc
        (Fξ.card : ℝ) = ∑ w ∈ WImg, ((Fξ.filter (fun p => wOf p = w)).card : ℝ) := by
          rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem wOf hp)]
        _ ≤ ∑ w ∈ WImg, (A_r * Z ^ δ * (Ideal.absNorm d_id : ℝ) *
              (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (w : K)‖ ^ d) + 1)) :=
          Finset.sum_le_sum hw_fiber_bd
        _ = A_r * Z ^ δ * (Ideal.absNorm d_id : ℝ) *
              ∑ w ∈ WImg, (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / (‖ι (v : K)‖ ^ (2 * d) * ‖ι (w : K)‖ ^ d) + 1) := by
          rw [← Finset.mul_sum]
        _ ≤ A_r * Z ^ δ * (Ideal.absNorm d_id : ℝ) *
              ((A_logW + A_w) * Z ^ δ *
                (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
                 B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1)) :=
          mul_le_mul_of_nonneg_left hW_sum_total (by positivity)
        _ = (A_r * (A_logW + A_w)) * Z ^ (2 * δ) * (Ideal.absNorm d_id : ℝ) *
              (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
               B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1) := by
          rw [← hZ2δ]; ring
    have hZ3δ : Z ^ δ * Z ^ (2 * δ) = Z ^ (3 * δ) := by rw [← Real.rpow_add hZ_pos]; congr 1; ring
    have hFs_eq : Fs.card = FsA.card := (Finset.card_attach (s := Fs)).symm
    rw [hFs_eq]
    calc
      (FsA.card : ℝ) = ∑ ξ ∈ ΞImg, ((FsA.filter (fun p => qv2 (uof p) = ξ)).card : ℝ) := by
        rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem (fun p => qv2 (uof p)) hp)]
      _ ≤ ∑ _ξ ∈ ΞImg, ((A_r * (A_logW + A_w)) * Z ^ (2 * δ) * (Ideal.absNorm d_id : ℝ) *
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
             B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1)) :=
        Finset.sum_le_sum hξ_fiber_bd
      _ = (ΞImg.card : ℝ) * ((A_r * (A_logW + A_w)) * Z ^ (2 * δ) * (Ideal.absNorm d_id : ℝ) *
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
             B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A_om4 * Z ^ δ) * ((A_r * (A_logW + A_w)) * Z ^ (2 * δ) * (Ideal.absNorm d_id : ℝ) *
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
             B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1)) :=
        mul_le_mul_of_nonneg_right hΞ_card (by positivity)
      _ = (A_r * A_om4 * (A_logW + A_w)) * Z ^ (3 * δ) * (Ideal.absNorm d_id : ℝ) *
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
             B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1) := by
        rw [← hZ3δ]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty, Nat.cast_zero]; positivity

/-- Helper 2 for Step 5 of Theorem 2.5: bound the fiber of `(c₄, c₆)` with fixed `v`. -/
private lemma cusp_v_fiber_bound {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {C_sq C₄ C_om2 C_om4 C_inv C_sum1 C_sum3 : ℝ}
    (hCsq_ge1 : 1 ≤ C_sq)
    (hsq_mod : ∀ (w s : 𝓞 K), w ≠ 0 → s ≠ 0 →
      (Nat.card {r : 𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K)) //
        (3 : 𝓞 K ⧸ Ideal.span ({w} : Set (𝓞 K))) * r ^ 2 =
          -(Ideal.Quotient.mk (Ideal.span ({w} : Set (𝓞 K))) s)} : ℝ) ≤
        C_sq * (2 : ℝ) ^ omegaIdeal (Ideal.span ({w} : Set (𝓞 K))) *
          (Ideal.absNorm (maxSqIdeal w s) : ℝ))
    (hC4_ge1 : 1 ≤ C₄)
    (h4_mod : ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (v s : 𝓞 K), v ≠ 0 → s ≠ 0 →
      a ^ 4 ≤ Ideal.span ({s} : Set (𝓞 K)) ⊔ Ideal.span ({v ^ 2} : Set (𝓞 K)) →
      (Nat.card {ξ : 𝓞 K ⧸ Ideal.span ({v ^ 2} : Set (𝓞 K)) //
        ξ ^ 4 = Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) s ∧
          ∃ r : 𝓞 K, Ideal.Quotient.mk (Ideal.span ({v ^ 2} : Set (𝓞 K))) r = ξ ∧ r ∈ a} : ℝ) ≤
        C₄ * (Ideal.absNorm a : ℝ) ^ 4 * (4 : ℝ) ^ omegaIdeal (Ideal.span ({v} : Set (𝓞 K))))
    {δ : ℝ} (hδ : 0 < δ)
    (hCom2_pos : 0 < C_om2)
    (hom2 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (2 : ℝ) ^ omegaIdeal I ≤ C_om2 * (Ideal.absNorm I : ℝ) ^ (δ / (Module.finrank ℚ K : ℝ)))
    (hCom4_pos : 0 < C_om4)
    (hom4 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (4 : ℝ) ^ omegaIdeal I ≤ C_om4 * (Ideal.absNorm I : ℝ) ^ (δ / (Module.finrank ℚ K : ℝ)))
    (hCinv_pos : 0 < C_inv)
    (hinv : ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ (T : ℝ), 1 ≤ T → ∀ (S : Finset (𝓞 K)),
      (∀ x ∈ S, x ≠ 0 ∧ x ∈ I ∧ ‖ι (x : K)‖ ≤ T) →
      ∑ x ∈ S, (‖ι (x : K)‖ ^ Module.finrank ℚ K)⁻¹ ≤
        C_inv * (Ideal.absNorm I : ℝ)⁻¹ * (1 + Real.log (T ^ Module.finrank ℚ K)))
    (hCsum1_pos : 0 < C_sum1)
    (hsum1 : ∀ (T : ℝ) (S : Finset (Ideal (𝓞 K))), 1 ≤ T →
      (∀ I ∈ S, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ T) →
      ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-(1 : ℝ)) ≤
        if (1 : ℝ) < 1 then C_sum1 * T ^ ((1 : ℝ) - 1) else if (1 : ℝ) = 1 then C_sum1 * (1 + Real.log T) else C_sum1)
    (hCsum3_pos : 0 < C_sum3)
    (hsum3 : ∀ (T : ℝ) (S : Finset (Ideal (𝓞 K))), 1 ≤ T →
      (∀ I ∈ S, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ T) →
      ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-(3 : ℝ)) ≤
        if (3 : ℝ) < 1 then C_sum3 * T ^ ((1 : ℝ) - 3) else if (3 : ℝ) = 1 then C_sum3 * (1 + Real.log T) else C_sum3)
    {M : ℕ} (hM1 : 1 ≤ M) {a_i : Ideal (𝓞 K)} (ha_ne : a_i ≠ ⊥) (ha_M : Ideal.absNorm a_i ≤ M)
    {Λ B Z : ℝ} (hΛ_ge1 : 1 ≤ Λ) (hB : 1 ≤ B) (hZ_ge1 : 1 ≤ Z)
    {v : 𝓞 K} (hv_ne0 : v ≠ 0) (hv_g1 : 1 ≤ ‖ι (v : K)‖) (hv_le_LZ : ‖ι (v : K)‖ ≤ Λ * Z)
    (hWv_ge1 : 1 ≤ (6 * Λ ^ 2 + 2) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3))
    (hWv_le : (6 * Λ ^ 2 + 2) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) ≤ (6 * Λ ^ 2 + 2) * Λ * Z)
    (hSv_le : (6 * Λ ^ 3 + 48 * Λ ^ 3) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) ≤
      (6 * Λ ^ 3 + 48 * Λ ^ 3) * Λ * Z)
    (Fv : Finset (𝓞 K × 𝓞 K))
    (hFv : ∀ p ∈ Fv, ∃ u : 𝓞 K,
      Ideal.span ({u, v} : Set (𝓞 K)) = a_i ∧
      mordellW p.1 p.2 u v ≠ 0 ∧ mordellS p.1 p.2 u v ≠ 0 ∧
      ‖ι ((mordellR p.1 u v : 𝓞 K) : K)‖ ≤ 6 * Λ * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 4) ∧
      ‖ι ((mordellW p.1 p.2 u v : 𝓞 K) : K)‖ ≤ (6 * Λ ^ 2 + 2) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) ∧
      ‖ι ((mordellS p.1 p.2 u v : 𝓞 K) : K)‖ ≤ (6 * Λ ^ 3 + 48 * Λ ^ 3) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4)) :
    let d := Module.finrank ℚ K
    let cR : ℝ := 6 * Λ
    let cW : ℝ := 6 * Λ ^ 2 + 2
    let cS : ℝ := 6 * Λ ^ 3 + 48 * Λ ^ 3
    let A_om2 : ℝ := C_om2 * (cW * Λ) ^ δ
    let A_om4 : ℝ := C₄ * (M : ℝ) ^ 4 * C_om4 * Λ ^ δ
    let A_r : ℝ := C_sq * A_om2 * (2 : ℝ) ^ d * max ((2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9) 1
    let A_logW : ℝ := 2 * C_inv * (1 + 1 / δ) * (cW * Λ) ^ δ
    let A_w : ℝ := (2 : ℝ) ^ d * max ((2 * cW) ^ d * (M : ℝ) ^ 4) 1
    let A_s : ℝ := (2 : ℝ) ^ d * ((2 * cS) ^ d + cS ^ d)
    let A_d : ℝ := max C_sum3 (2 * C_sum1 * (1 + 1 / δ) * (cS * Λ) ^ δ)
    (Fv.card : ℝ) ≤
      (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d * A_d) * Z ^ (4 * δ) *
        (B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
         B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4) +
         ‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) := by
  classical
  intro d cR cW cS A_om2 A_om4 A_r A_logW A_w A_s A_d
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hB_pos : 0 < B := by linarith
  have hZ_pos : 0 < Z := by linarith
  have hv_pos : 0 < ‖ι (v : K)‖ := by linarith
  choose uof huv_sp hw_ne hs_ne hr_bd hw_bd hs_bd using fun p : {p // p ∈ Fv} => hFv p.1 p.2
  let wOf : {p // p ∈ Fv} → 𝓞 K := fun p => mordellW p.1.1 p.1.2 (uof p) v
  let sOf : {p // p ∈ Fv} → 𝓞 K := fun p => mordellS p.1.1 p.1.2 (uof p) v
  let dOf : {p // p ∈ Fv} → Ideal (𝓞 K) := fun p => maxSqIdeal (wOf p) (sOf p)
  let S_v : ℝ := cS * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4)
  let FvA := Fv.attach
  let DImg : Finset (Ideal (𝓞 K)) := FvA.image dOf
  have hDImg_prop : ∀ d_id ∈ DImg, d_id ≠ ⊥ ∧ (Ideal.absNorm d_id : ℝ) ≤ (cS * Λ * Z) ^ d := by
    intro d_id hd
    rcases Finset.mem_image.mp hd with ⟨p, _, rfl⟩
    have hmp := maxSqIdeal_props (hw_ne p) (hs_ne p)
    refine ⟨hmp.1, ?_⟩
    have hNd_le1 : (1 : ℝ) ≤ (Ideal.absNorm (dOf p) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hmp.1)
    have hNd_sq : (Ideal.absNorm (dOf p) : ℝ) ^ 2 ≤ (cS * Λ * Z) ^ d := by
      have hs_n : (Ideal.absNorm (Ideal.span ({sOf p} : Set (𝓞 K))) : ℝ) ≤ (cS * Λ * Z) ^ d := by
        rw [← norm_pow_finrank_eq_absNorm_span hK ι (sOf p)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hs_bd p).trans hSv_le) d
      exact hmp.2.2.2.trans hs_n
    exact (le_self_pow₀ hNd_le1 (by omega)).trans hNd_sq
  have hd_fiber_bd : ∀ d_id ∈ DImg,
      ((FvA.filter (fun p => dOf p = d_id)).card : ℝ) ≤
        (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d) * Z ^ (3 * δ) *
          ((B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
            B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4)) * (Ideal.absNorm d_id : ℝ) ^ (-(3 : ℝ)) +
           (‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) * (Ideal.absNorm d_id : ℝ) ^ (-(1 : ℝ))) := by
    intro d_id hdD
    have hd_ne : d_id ≠ ⊥ := (hDImg_prop d_id hdD).1
    have hNd_pos : (0 : ℝ) < (Ideal.absNorm d_id : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hd_ne)
    let Fd := FvA.filter (fun p => dOf p = d_id)
    let SImg : Finset (𝓞 K) := Fd.image sOf
    have hSImg_card : (SImg.card : ℝ) ≤ A_s * S_v ^ d / (Ideal.absNorm d_id : ℝ) ^ 2 := by
      by_cases hSne : SImg.Nonempty
      · rcases hSne with ⟨s₀, hs₀⟩
        rcases Finset.mem_image.mp hs₀ with ⟨p₀, hp₀, rfl⟩
        have hp₀_d : dOf p₀ = d_id := (Finset.mem_filter.mp hp₀).2
        have hNd2_le : (Ideal.absNorm d_id : ℝ) ^ 2 ≤ S_v ^ d := by
          have h1 := (maxSqIdeal_props (hw_ne p₀) (hs_ne p₀)).2.2.2
          rw [show maxSqIdeal (wOf p₀) (sOf p₀) = d_id from hp₀_d,
            ← norm_pow_finrank_eq_absNorm_span hK ι (sOf p₀)] at h1
          exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) (hs_bd p₀) d)
        have hSv_pos : 0 < S_v := by
          have h1 : 0 < (Ideal.absNorm d_id : ℝ) ^ 2 := sq_pos_of_pos hNd_pos
          have h2 : 0 < S_v ^ d := lt_of_lt_of_le h1 hNd2_le
          by_contra hle; push Not at hle
          have : S_v = 0 := le_antisymm hle (by positivity)
          rw [this, zero_pow (Nat.ne_of_gt hd_pos)] at h2; linarith
        have hpack := packing_ideal_coset hK ι (pow_ne_zero 2 hd_ne) 0 0 (le_of_lt hSv_pos)
        have hsub : (SImg : Set (𝓞 K)) ⊆ {z : 𝓞 K | ‖ι (z : K) - 0‖ ≤ S_v ∧ z - 0 ∈ d_id ^ 2} := by
          intro s hs
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hs) with ⟨p, hp, rfl⟩
          have hpd : dOf p = d_id := (Finset.mem_filter.mp hp).2
          refine ⟨by rw [sub_zero]; exact hs_bd p, ?_⟩
          rw [sub_zero]
          have hmem := (maxSqIdeal_props (hw_ne p) (hs_ne p)).2.2.1
          rw [show maxSqIdeal (wOf p) (sOf p) = d_id from hpd] at hmem
          exact hmem (Ideal.subset_span rfl)
        have hnc : SImg.card ≤ ({z : 𝓞 K | ‖ι (z : K) - 0‖ ≤ S_v ∧ z - 0 ∈ d_id ^ 2}).ncard := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub hpack.1
        have hN2_eq : (Ideal.absNorm (d_id ^ 2) : ℝ) = (Ideal.absNorm d_id : ℝ) ^ 2 := by rw [map_pow, Nat.cast_pow]
        have hlam_pow : ((Ideal.absNorm (d_id ^ 2) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d = (Ideal.absNorm d_id : ℝ) ^ 2 := by
          rw [hN2_eq, ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
            one_div_mul_cancel (ne_of_gt hd_pos_r), Real.rpow_one]
        have h1_le : (1 : ℝ) ≤ S_v ^ d / (Ideal.absNorm d_id : ℝ) ^ 2 := (one_le_div (sq_pos_of_pos hNd_pos)).mpr hNd2_le
        have hcS_ge1 : 1 ≤ cS := by
          have hΛ3 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ_ge1
          dsimp only [cS]; linarith
        have hAs_ge : (2 : ℝ) ^ d * (2 ^ d + 1) ≤ A_s := by
          dsimp only [A_s]
          have h1 : (2 : ℝ) ^ d ≤ (2 * cS) ^ d := pow_le_pow_left₀ (by norm_num) (by linarith) d
          have h2 : (1 : ℝ) ≤ cS ^ d := one_le_pow₀ hcS_ge1
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc
          (SImg.card : ℝ) ≤ (2 * S_v / (Ideal.absNorm (d_id ^ 2) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1) ^ d :=
            (Nat.cast_le.mpr hnc).trans hpack.2
          _ ≤ (2 : ℝ) ^ d * ((2 * S_v / (Ideal.absNorm (d_id ^ 2) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ d + 1 ^ d) :=
            add_pow_le_two_pow (by positivity) zero_le_one d
          _ = (2 : ℝ) ^ d * (2 ^ d * (S_v ^ d / (Ideal.absNorm d_id : ℝ) ^ 2) + 1) := by
            rw [div_pow, mul_pow, hlam_pow, one_pow]; ring
          _ ≤ (2 : ℝ) ^ d * (2 ^ d * (S_v ^ d / (Ideal.absNorm d_id : ℝ) ^ 2) + S_v ^ d / (Ideal.absNorm d_id : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl h1_le) (by positivity)
          _ = ((2 : ℝ) ^ d * (2 ^ d + 1)) * (S_v ^ d / (Ideal.absNorm d_id : ℝ) ^ 2) := by ring
          _ ≤ A_s * (S_v ^ d / (Ideal.absNorm d_id : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hAs_ge (by positivity)
          _ = A_s * S_v ^ d / (Ideal.absNorm d_id : ℝ) ^ 2 := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]; positivity
    have hs_fiber_bd : ∀ s ∈ SImg,
        ((Fd.filter (fun p => sOf p = s)).card : ℝ) ≤
          (A_r * A_om4 * (A_logW + A_w)) * Z ^ (3 * δ) * (Ideal.absNorm d_id : ℝ) *
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
             B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1) := by
      intro s hsS
      rcases Finset.mem_image.mp hsS with ⟨p_s, _, rfl⟩
      let Fs := Fd.filter (fun p => sOf p = sOf p_s)
      let Fs_val := Fs.image Subtype.val
      have hFs_card : Fs.card = Fs_val.card :=
        (Finset.card_image_of_injOn (fun _ _ _ _ h => Subtype.ext h)).symm
      rw [hFs_card]
      refine cusp_s_fiber_bound hK ι hCsq_ge1 hsq_mod hC4_ge1 h4_mod hδ hCom2_pos hom2 hCom4_pos hom4 hCinv_pos hinv
        hM1 ha_ne ha_M hΛ_ge1 hB hZ_ge1 hv_ne0 (hs_ne p_s) hv_g1 hv_le_LZ hd_ne hWv_ge1 hWv_le Fs_val ?_
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hpd : dOf p = d_id := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hps : sOf p = sOf p_s := (Finset.mem_filter.mp hp).2
      refine ⟨uof p, huv_sp p, hw_ne p, hps, ?_, hr_bd p, hw_bd p⟩
      dsimp only [dOf, wOf, sOf] at hpd hps
      rwa [← hps]
    have hSvd_eq : S_v ^ d = cS ^ d * (‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) := by
      dsimp only [S_v]
      have hB12 : (B ^ ((1 : ℝ) / 2)) ^ d = B ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hB_pos)]; ring_nf
      have hZ14 : (Z ^ ((1 : ℝ) / 4)) ^ d = Z ^ ((d : ℝ) / 4) := by
        rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hZ_pos)]; ring_nf
      rw [div_pow, mul_pow, mul_pow, hB12, hZ14]; ring
    have hNd_rpow1 : ((Ideal.absNorm d_id : ℝ))⁻¹ = (Ideal.absNorm d_id : ℝ) ^ (-(1 : ℝ)) :=
      (Real.rpow_neg_one _).symm
    have hNd_rpow3 : ((Ideal.absNorm d_id : ℝ) ^ 3)⁻¹ = (Ideal.absNorm d_id : ℝ) ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hNd_pos), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hB_23 : B ^ ((d : ℝ) / 2) * B ^ ((d : ℝ) / 6) = B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
      rw [← Real.rpow_add hB_pos]; congr 1; ring
    have hB_56 : B ^ ((d : ℝ) / 2) * B ^ ((d : ℝ) / 3) = B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
      rw [← Real.rpow_add hB_pos]; congr 1; ring
    have hv2d : ‖ι (v : K)‖ ^ (2 * d) = ‖ι (v : K)‖ ^ d * ‖ι (v : K)‖ ^ d := by
      rw [← pow_add]; congr 1; omega
    have hZ14_ne : Z ^ ((d : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hZ_pos _)
    have hv_ne_r : ‖ι (v : K)‖ ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hv_pos)
    have hNd_ne : (Ideal.absNorm d_id : ℝ) ≠ 0 := ne_of_gt hNd_pos
    calc
      (Fd.card : ℝ) = ∑ s ∈ SImg, ((Fd.filter (fun p => sOf p = s)).card : ℝ) := by
        rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem sOf hp)]
      _ ≤ ∑ _s ∈ SImg, ((A_r * A_om4 * (A_logW + A_w)) * Z ^ (3 * δ) * (Ideal.absNorm d_id : ℝ) *
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
             B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1)) :=
        Finset.sum_le_sum hs_fiber_bd
      _ = (SImg.card : ℝ) * ((A_r * A_om4 * (A_logW + A_w)) * Z ^ (3 * δ) * (Ideal.absNorm d_id : ℝ) *
            (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
             B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A_s * S_v ^ d / (Ideal.absNorm d_id : ℝ) ^ 2) *
            ((A_r * A_om4 * (A_logW + A_w)) * Z ^ (3 * δ) * (Ideal.absNorm d_id : ℝ) *
              (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ (2 * d)) +
               B ^ ((d : ℝ) / 3) / ((Ideal.absNorm d_id : ℝ) ^ 2 * ‖ι (v : K)‖ ^ d) + 1)) :=
        mul_le_mul_of_nonneg_right hSImg_card (by positivity)
      _ = (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d) * Z ^ (3 * δ) *
            ((B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
              B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4)) * (Ideal.absNorm d_id : ℝ) ^ (-(3 : ℝ)) +
             (‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) * (Ideal.absNorm d_id : ℝ) ^ (-(1 : ℝ))) := by
        rw [hSvd_eq, ← hNd_rpow1, ← hNd_rpow3, ← hB_23, ← hB_56, hv2d]
        field_simp [hZ14_ne, hv_ne_r, hNd_ne]
  have hbase_ge1 : 1 ≤ cS * Λ * Z := by
    have hcS1 : 1 ≤ cS := by
      have hΛ3 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ_ge1
      dsimp only [cS]; linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcS1 hΛ_ge1) hZ_ge1
  have hT_ge1 : 1 ≤ (cS * Λ * Z) ^ d := one_le_pow₀ hbase_ge1
  have hsum_d3 : ∑ d_id ∈ DImg, (Ideal.absNorm d_id : ℝ) ^ (-(3 : ℝ)) ≤ A_d * Z ^ δ := by
    have h3 := hsum3 ((cS * Λ * Z) ^ d) DImg hT_ge1 hDImg_prop
    simp only [show ¬((3 : ℝ) < 1) by norm_num, show ¬((3 : ℝ) = 1) by norm_num, ↓reduceIte] at h3
    have hAd : C_sum3 ≤ A_d := le_max_left _ _
    have hZδ : 1 ≤ Z ^ δ := Real.one_le_rpow hZ_ge1 (le_of_lt hδ)
    calc
      ∑ d_id ∈ DImg, (Ideal.absNorm d_id : ℝ) ^ (-(3 : ℝ)) ≤ C_sum3 := h3
      _ ≤ A_d := hAd
      _ ≤ A_d * Z ^ δ := le_mul_of_one_le_right (by positivity) hZδ
  have hsum_d1 : ∑ d_id ∈ DImg, (Ideal.absNorm d_id : ℝ) ^ (-(1 : ℝ)) ≤ A_d * Z ^ δ := by
    have h1 := hsum1 ((cS * Λ * Z) ^ d) DImg hT_ge1 hDImg_prop
    simp only [lt_self_iff_false, ↓reduceIte] at h1
    have hlog_bd : 1 + Real.log ((cS * Λ * Z) ^ d) ≤ 2 * (1 + 1 / δ) * (cS * Λ) ^ δ * Z ^ δ := by
      have hlog_eq : 1 + Real.log ((cS * Λ * Z) ^ d) ≤ (d : ℝ) * (1 + Real.log (cS * Λ * Z)) := by
        rw [Real.log_pow]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        linarith [Real.log_nonneg hbase_ge1]
      have hd_le2 : (d : ℝ) ≤ 2 := by
        rcases finrank_eq_one_or_two hK with h | h <;> norm_num [d, h]
      have h1' := one_add_log_le_rpow hbase_ge1 hδ
      rw [Real.mul_rpow (by positivity) (le_of_lt hZ_pos)] at h1'
      calc
        1 + Real.log ((cS * Λ * Z) ^ d) ≤ (d : ℝ) * (1 + Real.log (cS * Λ * Z)) := hlog_eq
        _ ≤ 2 * (1 + Real.log (cS * Λ * Z)) := mul_le_mul_of_nonneg_right hd_le2 (by linarith [Real.log_nonneg hbase_ge1])
        _ ≤ 2 * ((1 + 1 / δ) * ((cS * Λ) ^ δ * Z ^ δ)) := mul_le_mul_of_nonneg_left h1' (by norm_num)
        _ = 2 * (1 + 1 / δ) * (cS * Λ) ^ δ * Z ^ δ := by ring
    have hAd : 2 * C_sum1 * (1 + 1 / δ) * (cS * Λ) ^ δ ≤ A_d := le_max_right _ _
    calc
      ∑ d_id ∈ DImg, (Ideal.absNorm d_id : ℝ) ^ (-(1 : ℝ)) ≤ C_sum1 * (1 + Real.log ((cS * Λ * Z) ^ d)) := h1
      _ ≤ C_sum1 * (2 * (1 + 1 / δ) * (cS * Λ) ^ δ * Z ^ δ) :=
        mul_le_mul_of_nonneg_left hlog_bd (le_of_lt hCsum1_pos)
      _ = (2 * C_sum1 * (1 + 1 / δ) * (cS * Λ) ^ δ) * Z ^ δ := by ring
      _ ≤ A_d * Z ^ δ := mul_le_mul_of_nonneg_right hAd (by positivity)
  have hZ4δ : Z ^ (3 * δ) * Z ^ δ = Z ^ (4 * δ) := by
    rw [← Real.rpow_add hZ_pos]; congr 1; ring
  have hD_sum : ∑ d_id ∈ DImg,
      ((B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
        B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4)) * (Ideal.absNorm d_id : ℝ) ^ (-(3 : ℝ)) +
       (‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) * (Ideal.absNorm d_id : ℝ) ^ (-(1 : ℝ))) ≤
      A_d * Z ^ δ *
        (B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
         B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4) +
         ‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hsum_d3
      (by positivity : (0 : ℝ) ≤ B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
        B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4))
    have h2 := mul_le_mul_of_nonneg_left hsum_d1
      (by positivity : (0 : ℝ) ≤ ‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4))
    linarith
  have hFv_eq : Fv.card = FvA.card := (Finset.card_attach (s := Fv)).symm
  rw [hFv_eq]
  calc
    (FvA.card : ℝ) = ∑ d_id ∈ DImg, ((FvA.filter (fun p => dOf p = d_id)).card : ℝ) := by
      rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem dOf hp)]
    _ ≤ ∑ d_id ∈ DImg, ((A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d) * Z ^ (3 * δ) *
          ((B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
            B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4)) * (Ideal.absNorm d_id : ℝ) ^ (-(3 : ℝ)) +
           (‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) * (Ideal.absNorm d_id : ℝ) ^ (-(1 : ℝ)))) :=
      Finset.sum_le_sum hd_fiber_bd
    _ = (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d) * Z ^ (3 * δ) *
          ∑ d_id ∈ DImg, ((B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
            B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4)) * (Ideal.absNorm d_id : ℝ) ^ (-(3 : ℝ)) +
           (‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) * (Ideal.absNorm d_id : ℝ) ^ (-(1 : ℝ))) := by
      rw [← Finset.mul_sum]
    _ ≤ (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d) * Z ^ (3 * δ) *
          (A_d * Z ^ δ *
            (B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
             B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4) +
             ‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4))) :=
      mul_le_mul_of_nonneg_left hD_sum (by positivity)
    _ = (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d * A_d) * Z ^ (4 * δ) *
          (B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
           B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4) +
           ‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) := by
      rw [← hZ4δ]; ring

/-- Step 5 of Theorem 2.5: non-degenerate count for a fixed class representative `a_i`. -/
private lemma cusp_nondegenerate_count_class {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {M : ℕ} (hM1 : 1 ≤ M) {a_i : Ideal (𝓞 K)} (ha_ne : a_i ≠ ⊥) (ha_M : Ideal.absNorm a_i ≤ M)
    {lam : ℝ} (hlam1 : 1 ≤ lam) {ε : ℝ} (hε : 0 < ε) :
    let d := Module.finrank ℚ K
    let Λ : ℝ := lam * (M : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    ∃ C_nd : ℝ, 0 < C_nd ∧ ∀ (B Z : ℝ), 1 ≤ B →
      (16 * Λ ^ 2) ^ 2 * B ^ ((2 : ℝ) / 3) ≤ Z →
      ∀ (S_nd : Finset (𝓞 K × 𝓞 K)),
        (∀ p ∈ S_nd,
          ∃ (u v : 𝓞 K),
            Ideal.span ({u, v} : Set (𝓞 K)) = a_i ∧
            v ≠ 0 ∧ 1 ≤ ‖ι (v : K)‖ ∧ ‖ι (v : K)‖ ≤ Λ * (Z ^ ((1 : ℝ) / 4) / B ^ ((1 : ℝ) / 6)) ∧
            mordellW p.1 p.2 u v ≠ 0 ∧ mordellS p.1 p.2 u v ≠ 0 ∧
            ‖ι ((mordellR p.1 u v : 𝓞 K) : K)‖ ≤ 6 * Λ * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 4) ∧
            ‖ι ((mordellW p.1 p.2 u v : 𝓞 K) : K)‖ ≤ (6 * Λ ^ 2 + 2) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) ∧
            ‖ι ((mordellS p.1 p.2 u v : 𝓞 K) : K)‖ ≤ (6 * Λ ^ 3 + 48 * Λ ^ 3) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4)) →
        (S_nd.card : ℝ) ≤ C_nd * Z ^ ε *
          (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by
  classical
  intro d Λ
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hΛ_ge1 : 1 ≤ Λ := by
    have : 1 ≤ (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Real.one_le_rpow hM_ge1 (by positivity)
    nlinarith
  let δ : ℝ := ε / 5
  have hδ : 0 < δ := by positivity
  obtain ⟨C_sq, hCsq_ge1, hsq_mod⟩ := count_sq_roots_mod_w (K := K)
  obtain ⟨C₄, hC4_ge1, h4_mod⟩ := count_fourth_roots_mod_sq (K := K)
  obtain ⟨C_om2, hCom2_pos, hom2⟩ := omegaIdeal_pow_bound hK ι (C₀ := 2) (ε := δ / (d : ℝ)) (by norm_num) (by positivity)
  obtain ⟨C_om4, hCom4_pos, hom4⟩ := omegaIdeal_pow_bound hK ι (C₀ := 4) (ε := δ / (d : ℝ)) (by norm_num) (by positivity)
  obtain ⟨C_inv, hCinv_pos, hinv⟩ := sum_inv_norm_ideal_elements hK ι
  obtain ⟨C_sum1, hCsum1_pos, hsum1⟩ := sum_ideals_rpow_le hK ι 1 zero_le_one
  obtain ⟨C_sum3, hCsum3_pos, hsum3⟩ := sum_ideals_rpow_le hK ι 3 (by norm_num)
  let cR : ℝ := 6 * Λ
  let cW : ℝ := 6 * Λ ^ 2 + 2
  let cS : ℝ := 6 * Λ ^ 3 + 48 * Λ ^ 3
  -- Assemble an explicit constant `C_nd` cleanly
  let A_om2 : ℝ := C_om2 * (cW * Λ) ^ δ
  let A_om4 : ℝ := C₄ * (M : ℝ) ^ 4 * C_om4 * Λ ^ δ
  let A_r : ℝ := C_sq * A_om2 * (2 : ℝ) ^ d * max ((2 * cR) ^ d * (6 : ℝ) ^ d * (M : ℝ) ^ 9) 1
  let A_logW : ℝ := 2 * C_inv * (1 + 1 / δ) * (cW * Λ) ^ δ
  let A_w : ℝ := (2 : ℝ) ^ d * max ((2 * cW) ^ d * (M : ℝ) ^ 4) 1
  let A_s : ℝ := (2 : ℝ) ^ d * ((2 * cS) ^ d + cS ^ d)
  let A_d : ℝ := max C_sum3 (2 * C_sum1 * (1 + 1 / δ) * (cS * Λ) ^ δ)
  let A_v : ℝ := 2 * C_inv * (1 + 1 / δ) * Λ ^ δ + (3 * Λ) ^ d + (3 * Λ) ^ d * Λ ^ d
  let C_nd : ℝ := A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d * A_d * A_v * 4
  refine ⟨C_nd, by positivity, ?_⟩
  intro B Z hB hZ S_nd hS_nd
  have hB_pos : 0 < B := by linarith
  have hZ_ge256 : 256 ≤ Z := by
    have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ_ge1
    have h1 : 256 ≤ (16 * Λ ^ 2) ^ 2 := by nlinarith
    have h2 : 1 ≤ B ^ ((2 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
    nlinarith
  have hZ_pos : 0 < Z := by linarith
  have hZ_ge1 : 1 ≤ Z := by linarith
  let V : ℝ := Z ^ ((1 : ℝ) / 4) / B ^ ((1 : ℝ) / 6)
  have hV_ge1 : 1 ≤ V := by
    have h1 : (4 * Λ) ^ 4 * B ^ ((2 : ℝ) / 3) ≤ Z := by
      have : (4 * Λ) ^ 4 = (16 * Λ ^ 2) ^ 2 := by ring
      rw [this]; exact hZ
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (4 * Λ) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (le_of_lt hB_pos)] at h2
    norm_num at h2
    dsimp only [V]; rw [le_div_iff₀ (by positivity), one_mul]
    have hB16_nn : 0 ≤ B ^ ((1 : ℝ) / 6) := by positivity
    have h3 : B ^ ((1 : ℝ) / 6) ≤ 4 * Λ * B ^ ((1 : ℝ) / 6) := le_mul_of_one_le_left hB16_nn (by linarith)
    exact h3.trans h2
  have hV_le_Z14 : V ≤ Z ^ ((1 : ℝ) / 4) := by
    dsimp only [V]
    exact div_le_self (by positivity) (Real.one_le_rpow hB (by norm_num))
  have hVB13_le_Z : V * B ^ ((1 : ℝ) / 3) ≤ Z := by
    dsimp only [V]
    have hB16 : B ^ ((1 : ℝ) / 3) / B ^ ((1 : ℝ) / 6) = B ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_sub hB_pos]; norm_num
    have h1 : B ^ ((1 : ℝ) / 6) ≤ Z ^ ((1 : ℝ) / 4) := by
      have := hV_ge1; dsimp only [V] at this; exact (one_le_div (by positivity)).mp this
    have h2 : Z ^ ((1 : ℝ) / 4) * Z ^ ((1 : ℝ) / 4) = Z ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hZ_pos]; norm_num
    have h3 : Z ^ ((1 : ℝ) / 2) ≤ Z := by
      conv_rhs => rw [← Real.rpow_one Z]
      exact Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
    calc
      Z ^ ((1 : ℝ) / 4) / B ^ ((1 : ℝ) / 6) * B ^ ((1 : ℝ) / 3)
          = Z ^ ((1 : ℝ) / 4) * (B ^ ((1 : ℝ) / 3) / B ^ ((1 : ℝ) / 6)) := by ring
      _ = Z ^ ((1 : ℝ) / 4) * B ^ ((1 : ℝ) / 6) := by rw [hB16]
      _ ≤ Z ^ ((1 : ℝ) / 4) * Z ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Z ^ ((1 : ℝ) / 2) := h2
      _ ≤ Z := h3
  have hVB12_Z14_le_Z : V * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) ≤ Z := by
    dsimp only [V]
    have hZne : Z ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hZ_pos _)
    have hB13 : B ^ ((1 : ℝ) / 2) / B ^ ((1 : ℝ) / 6) = B ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_sub hB_pos]; norm_num
    have h1 : B ^ ((1 : ℝ) / 3) ≤ Z ^ ((1 : ℝ) / 2) := by
      have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ_ge1
      have hC01 : 1 ≤ (16 * Λ ^ 2) ^ 2 := by nlinarith
      have hB_le_Z : B ^ ((2 : ℝ) / 3) ≤ Z :=
        (le_mul_of_one_le_left (by positivity) hC01).trans hZ
      have h2 := Real.rpow_le_rpow (by positivity) hB_le_Z (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul (le_of_lt hB_pos)] at h2; norm_num at h2; exact h2
    have h2 : Z ^ ((1 : ℝ) / 2) ≤ Z := by
      conv_rhs => rw [← Real.rpow_one Z]
      exact Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
    calc
      Z ^ ((1 : ℝ) / 4) / B ^ ((1 : ℝ) / 6) * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4)
          = B ^ ((1 : ℝ) / 2) / B ^ ((1 : ℝ) / 6) := by field_simp [hZne]
      _ = B ^ ((1 : ℝ) / 3) := hB13
      _ ≤ Z ^ ((1 : ℝ) / 2) := h1
      _ ≤ Z := h2
  -- Extract witness `(uof, vof)` for each `p ∈ S_nd`
  choose uof vof huv_sp hv_ne hv_ge1 hv_bd hw_ne hs_ne hr_bd hw_bd hs_bd using fun p : {p // p ∈ S_nd} => hS_nd p.1 p.2
  -- Define the coordinate maps on `S_nd.attach`
  let rOf : {p // p ∈ S_nd} → 𝓞 K := fun p => mordellR p.1.1 (uof p) (vof p)
  let wOf : {p // p ∈ S_nd} → 𝓞 K := fun p => mordellW p.1.1 p.1.2 (uof p) (vof p)
  let sOf : {p // p ∈ S_nd} → 𝓞 K := fun p => mordellS p.1.1 p.1.2 (uof p) (vof p)
  let dOf : {p // p ∈ S_nd} → Ideal (𝓞 K) := fun p => maxSqIdeal (wOf p) (sOf p)
  -- For each `v`, fix a canonical representative `ξLift v q` for each `q : 𝓞 K ⧸ span {v^2}`
  let ξClass : ∀ p : {p // p ∈ S_nd}, 𝓞 K ⧸ Ideal.span ({(vof p) ^ 2} : Set (𝓞 K)) :=
    fun p => Ideal.Quotient.mk (Ideal.span ({(vof p) ^ 2} : Set (𝓞 K))) (uof p)
  -- Layer 1: partition `S_nd.attach` by `v = vof p`
  let VImg : Finset (𝓞 K) := S_nd.attach.image vof
  have hVImg_prop : ∀ v ∈ VImg, v ≠ 0 ∧ 1 ≤ ‖ι (v : K)‖ ∧ ‖ι (v : K)‖ ≤ Λ * V := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩
    exact ⟨hv_ne p, hv_ge1 p, hv_bd p⟩
  -- Bound each `v`-fiber `Fv = S_nd.attach.filter (fun p => vof p = v)` via `cusp_v_fiber_bound`!
  have hv_fiber_bd : ∀ v ∈ VImg,
      ((S_nd.attach.filter (fun p => vof p = v)).card : ℝ) ≤
        (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d * A_d) * Z ^ (4 * δ) *
          (B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
           B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4) +
           ‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) := by
    intro v hvV
    have hv_ne0 : v ≠ 0 := (hVImg_prop v hvV).1
    have hv_g1 : 1 ≤ ‖ι (v : K)‖ := (hVImg_prop v hvV).2.1
    have hv_le : ‖ι (v : K)‖ ≤ Λ * V := (hVImg_prop v hvV).2.2
    let Fv := S_nd.attach.filter (fun p => vof p = v)
    let Fv_val := Fv.image Subtype.val
    have hFv_card : Fv.card = Fv_val.card :=
      (Finset.card_image_of_injOn (fun _ _ _ _ h => Subtype.ext h)).symm
    rw [hFv_card]
    have hv_le_LZ : ‖ι (v : K)‖ ≤ Λ * Z := hv_le.trans (mul_le_mul_of_nonneg_left
      (hV_le_Z14.trans (calc Z ^ ((1 : ℝ) / 4) ≤ Z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
        _ = Z := Real.rpow_one Z)) (by positivity))
    have hWv_ge1 : 1 ≤ cW * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) := by
      have hcW1 : 1 ≤ cW := by dsimp only [cW]; have : 0 ≤ Λ ^ 2 := sq_nonneg Λ; linarith
      have hB1 : 1 ≤ B ^ ((1 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcW1 hv_g1) hB1
    have hWv_le : cW * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) ≤ cW * Λ * Z := by
      calc
        cW * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) ≤ cW * (Λ * V) * B ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le (by positivity)) (by positivity)
        _ = cW * Λ * (V * B ^ ((1 : ℝ) / 3)) := by ring
        _ ≤ cW * Λ * Z := mul_le_mul_of_nonneg_left hVB13_le_Z (by positivity)
    have hSv_le : cS * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) ≤ cS * Λ * Z := by
      calc
        cS * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4)
            ≤ cS * (Λ * V) * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le (by positivity)) (by positivity))
            (by positivity)
        _ = cS * Λ * (V * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4)) := by ring
        _ ≤ cS * Λ * Z := mul_le_mul_of_nonneg_left hVB12_Z14_le_Z (by positivity)
    refine cusp_v_fiber_bound hK ι hCsq_ge1 hsq_mod hC4_ge1 h4_mod hδ hCom2_pos hom2 hCom4_pos hom4 hCinv_pos hinv
      hCsum1_pos hsum1 hCsum3_pos hsum3 hM1 ha_ne ha_M hΛ_ge1 hB hZ_ge1 hv_ne0 hv_g1 hv_le_LZ hWv_ge1 hWv_le hSv_le Fv_val ?_
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hpv : vof p = v := (Finset.mem_filter.mp hp).2
    refine ⟨uof p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := huv_sp p; rwa [hpv] at this
    · have := hw_ne p; rwa [hpv] at this
    · have := hs_ne p; rwa [hpv] at this
    · have := hr_bd p; rwa [hpv] at this
    · have := hw_bd p; rwa [hpv] at this
    · have := hs_bd p; rwa [hpv] at this
  -- Sum `hv_fiber_bd` over `v ∈ VImg`!
  have hΛV_ge1 : 1 ≤ Λ * V := one_le_mul_of_one_le_of_one_le hΛ_ge1 hV_ge1
  have hΛV_le_ΛZ : Λ * V ≤ Λ * Z := mul_le_mul_of_nonneg_left
    (hV_le_Z14.trans (calc Z ^ ((1 : ℝ) / 4) ≤ Z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by norm_num)
      _ = Z := Real.rpow_one Z))
    (by positivity)
  have hV_inv : ∑ v ∈ VImg, (‖ι (v : K)‖ ^ d)⁻¹ ≤ (2 * C_inv * (1 + 1 / δ) * Λ ^ δ) * Z ^ δ := by
    have hV_top : ∀ v ∈ VImg, v ≠ 0 ∧ v ∈ (⊤ : Ideal (𝓞 K)) ∧ ‖ι (v : K)‖ ≤ Λ * V :=
      fun v hv => ⟨(hVImg_prop v hv).1, trivial, (hVImg_prop v hv).2.2⟩
    have hsum_v := hinv ⊤ top_ne_bot (Λ * V) hΛV_ge1 VImg hV_top
    rw [Ideal.absNorm_top, Nat.cast_one, inv_one, mul_one] at hsum_v
    have hlog_bd : 1 + Real.log ((Λ * V) ^ d) ≤ 2 * (1 + 1 / δ) * Λ ^ δ * Z ^ δ := by
      have hlog_eq : 1 + Real.log ((Λ * V) ^ d) ≤ (d : ℝ) * (1 + Real.log (Λ * V)) := by
        rw [Real.log_pow]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        linarith [Real.log_nonneg hΛV_ge1]
      have hd_le2 : (d : ℝ) ≤ 2 := by
        rcases finrank_eq_one_or_two hK with h | h <;> norm_num [d, h]
      have h1' := one_add_log_le_rpow hΛV_ge1 hδ
      have h2' : (Λ * V) ^ δ ≤ Λ ^ δ * Z ^ δ := by
        rw [← Real.mul_rpow (by positivity) (le_of_lt hZ_pos)]
        exact Real.rpow_le_rpow (by positivity) hΛV_le_ΛZ (le_of_lt hδ)
      calc
        1 + Real.log ((Λ * V) ^ d) ≤ (d : ℝ) * (1 + Real.log (Λ * V)) := hlog_eq
        _ ≤ 2 * (1 + Real.log (Λ * V)) := mul_le_mul_of_nonneg_right hd_le2 (by linarith [Real.log_nonneg hΛV_ge1])
        _ ≤ 2 * ((1 + 1 / δ) * (Λ * V) ^ δ) := mul_le_mul_of_nonneg_left h1' (by norm_num)
        _ ≤ 2 * ((1 + 1 / δ) * (Λ ^ δ * Z ^ δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2' (by positivity)) (by norm_num)
        _ = 2 * (1 + 1 / δ) * Λ ^ δ * Z ^ δ := by ring
    calc
      ∑ v ∈ VImg, (‖ι (v : K)‖ ^ d)⁻¹ ≤ C_inv * (1 + Real.log ((Λ * V) ^ d)) := hsum_v
      _ ≤ C_inv * (2 * (1 + 1 / δ) * Λ ^ δ * Z ^ δ) := mul_le_mul_of_nonneg_left hlog_bd (le_of_lt hCinv_pos)
      _ = (2 * C_inv * (1 + 1 / δ) * Λ ^ δ) * Z ^ δ := by ring
  have hV_card : (VImg.card : ℝ) ≤ (3 * Λ) ^ d * V ^ d := by
    have hsub : (VImg : Set (𝓞 K)) ⊆ ballSet ι (Λ * V) := fun v hv => (hVImg_prop v hv).2.2
    have hnc : VImg.card ≤ (ballSet ι (Λ * V)).ncard := by
      rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (ballSet_finite hK ι _)
    have hbc := ballCount_le_three_pow hK ι hΛV_ge1
    calc
      (VImg.card : ℝ) ≤ (3 * (Λ * V)) ^ d := (Nat.cast_le.mpr hnc).trans hbc
      _ = (3 * Λ) ^ d * V ^ d := by rw [← mul_assoc, mul_pow]
  have hV_pow_sum : ∑ v ∈ VImg, ‖ι (v : K)‖ ^ d ≤ (3 * Λ) ^ d * Λ ^ d * V ^ (2 * d) := by
    calc
      ∑ v ∈ VImg, ‖ι (v : K)‖ ^ d ≤ ∑ _v ∈ VImg, (Λ * V) ^ d :=
        Finset.sum_le_sum fun v hv => pow_le_pow_left₀ (norm_nonneg _) (hVImg_prop v hv).2.2 d
      _ = (VImg.card : ℝ) * (Λ * V) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 * Λ) ^ d * V ^ d) * (Λ ^ d * V ^ d) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hV_card (by positivity)
      _ = (3 * Λ) ^ d * Λ ^ d * V ^ (2 * d) := by
        rw [show 2 * d = d + d by omega, pow_add]; ring
  -- Evaluate `V^d` and `V^(2d)` algebraically!
  have hVd_eq : V ^ d = Z ^ ((d : ℝ) / 4) / B ^ ((d : ℝ) / 6) := by
    dsimp only [V]
    rw [div_pow, ← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hZ_pos),
      ← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hB_pos)]
    ring_nf
  have hV2d_eq : V ^ (2 * d) = Z ^ ((d : ℝ) / 2) / B ^ ((d : ℝ) / 3) := by
    dsimp only [V]
    rw [div_pow, ← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul (le_of_lt hZ_pos),
      ← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul (le_of_lt hB_pos)]
    push_cast; ring_nf
  have hZδ_ge1 : 1 ≤ Z ^ δ := Real.one_le_rpow hZ_ge1 (le_of_lt hδ)
  have hZ5δ : Z ^ (4 * δ) * Z ^ δ = Z ^ ε := by
    rw [← Real.rpow_add hZ_pos]; congr 1; dsimp only [δ]; ring
  have hterm1_v : B ^ ((2 : ℝ) * (d : ℝ) / 3) * ∑ v ∈ VImg, (‖ι (v : K)‖ ^ d)⁻¹ ≤
      (2 * C_inv * (1 + 1 / δ) * Λ ^ δ) * Z ^ δ * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
    calc
      B ^ ((2 : ℝ) * (d : ℝ) / 3) * ∑ v ∈ VImg, (‖ι (v : K)‖ ^ d)⁻¹
          ≤ B ^ ((2 : ℝ) * (d : ℝ) / 3) * ((2 * C_inv * (1 + 1 / δ) * Λ ^ δ) * Z ^ δ) :=
        mul_le_mul_of_nonneg_left hV_inv (by positivity)
      _ = (2 * C_inv * (1 + 1 / δ) * Λ ^ δ) * Z ^ δ * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by ring
  have hterm2_v : (VImg.card : ℝ) * (B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4)) ≤
      (3 * Λ) ^ d * Z ^ δ * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
    have hB_sub : B ^ ((5 : ℝ) * (d : ℝ) / 6) / B ^ ((d : ℝ) / 6) = B ^ ((2 : ℝ) * (d : ℝ) / 3) := by
      rw [← Real.rpow_sub hB_pos]; congr 1; ring
    have hZ_ne : Z ^ ((d : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hZ_pos _)
    calc
      (VImg.card : ℝ) * (B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4))
          ≤ ((3 * Λ) ^ d * V ^ d) * (B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right hV_card (by positivity)
      _ = (3 * Λ) ^ d * (B ^ ((5 : ℝ) * (d : ℝ) / 6) / B ^ ((d : ℝ) / 6)) := by
        rw [hVd_eq]; field_simp [hZ_ne]
      _ = (3 * Λ) ^ d * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by rw [hB_sub]
      _ ≤ ((3 * Λ) ^ d * Z ^ δ) * B ^ ((2 : ℝ) * (d : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hZδ_ge1) (by positivity)
      _ = (3 * Λ) ^ d * Z ^ δ * B ^ ((2 : ℝ) * (d : ℝ) / 3) := by ring
  have hterm3_v : (∑ v ∈ VImg, ‖ι (v : K)‖ ^ d) * (B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) ≤
      ((3 * Λ) ^ d * Λ ^ d) * Z ^ δ * (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by
    have hB_sub : B ^ ((d : ℝ) / 2) / B ^ ((d : ℝ) / 3) = B ^ ((d : ℝ) / 6) := by
      rw [← Real.rpow_sub hB_pos]; congr 1; ring
    have hZ_sub : Z ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4) = Z ^ ((d : ℝ) / 4) := by
      rw [← Real.rpow_sub hZ_pos]; congr 1; ring
    calc
      (∑ v ∈ VImg, ‖ι (v : K)‖ ^ d) * (B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4))
          ≤ ((3 * Λ) ^ d * Λ ^ d * V ^ (2 * d)) * (B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right hV_pow_sum (by positivity)
      _ = ((3 * Λ) ^ d * Λ ^ d) * ((B ^ ((d : ℝ) / 2) / B ^ ((d : ℝ) / 3)) * (Z ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4))) := by
        rw [hV2d_eq]; ring
      _ = ((3 * Λ) ^ d * Λ ^ d) * (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by rw [hB_sub, hZ_sub]
      _ ≤ (((3 * Λ) ^ d * Λ ^ d) * Z ^ δ) * (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hZδ_ge1) (by positivity)
      _ = ((3 * Λ) ^ d * Λ ^ d) * Z ^ δ * (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by ring
  have hV_sum_total : ∑ v ∈ VImg,
      (B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
       B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4) +
       ‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) ≤
      A_v * Z ^ δ * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hsum3_rw : ∑ v ∈ VImg, ‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4) =
        (∑ v ∈ VImg, ‖ι (v : K)‖ ^ d) * (B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsum3_rw]
    have hcomb : (2 * C_inv * (1 + 1 / δ) * Λ ^ δ) * Z ^ δ * B ^ ((2 : ℝ) * (d : ℝ) / 3) +
        (3 * Λ) ^ d * Z ^ δ * B ^ ((2 : ℝ) * (d : ℝ) / 3) +
        ((3 * Λ) ^ d * Λ ^ d) * Z ^ δ * (B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) ≤
        A_v * Z ^ δ * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by
      dsimp only [A_v]
      let c1 : ℝ := (2 * C_inv * (1 + 1 / δ) * Λ ^ δ) * Z ^ δ
      let c2 : ℝ := (3 * Λ) ^ d * Z ^ δ
      let c3 : ℝ := ((3 * Λ) ^ d * Λ ^ d) * Z ^ δ
      let T1 : ℝ := B ^ ((2 : ℝ) * (d : ℝ) / 3)
      let T2 : ℝ := B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)
      have hc12 : 0 ≤ c1 * T2 := by positivity
      have hc22 : 0 ≤ c2 * T2 := by positivity
      have hc31 : 0 ≤ c3 * T1 := by positivity
      have heq : (2 * C_inv * (1 + 1 / δ) * Λ ^ δ + (3 * Λ) ^ d + (3 * Λ) ^ d * Λ ^ d) * Z ^ δ * (T1 + T2) =
          (c1 * T1 + c2 * T1 + c3 * T2) + (c1 * T2 + c2 * T2 + c3 * T1) := by
        dsimp only [c1, c2, c3]; ring
      change c1 * T1 + c2 * T1 + c3 * T2 ≤ _
      linarith
    linarith
  have hSnd_eq : S_nd.card = S_nd.attach.card := (Finset.card_attach (s := S_nd)).symm
  calc
    (S_nd.card : ℝ) = ∑ v ∈ VImg, ((S_nd.attach.filter (fun p => vof p = v)).card : ℝ) := by
      rw [hSnd_eq, ← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem vof hp)]
    _ ≤ ∑ v ∈ VImg, ((A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d * A_d) * Z ^ (4 * δ) *
          (B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
           B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4) +
           ‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4))) :=
      Finset.sum_le_sum hv_fiber_bd
    _ = (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d * A_d) * Z ^ (4 * δ) *
          ∑ v ∈ VImg, (B ^ ((2 : ℝ) * (d : ℝ) / 3) * (‖ι (v : K)‖ ^ d)⁻¹ +
           B ^ ((5 : ℝ) * (d : ℝ) / 6) / Z ^ ((d : ℝ) / 4) +
           ‖ι (v : K)‖ ^ d * B ^ ((d : ℝ) / 2) / Z ^ ((d : ℝ) / 4)) := by
      rw [← Finset.mul_sum]
    _ ≤ (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d * A_d) * Z ^ (4 * δ) *
          (A_v * Z ^ δ * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4))) :=
      mul_le_mul_of_nonneg_left hV_sum_total (by positivity)
    _ = (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d * A_d * A_v) * Z ^ ε *
          (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by
      rw [← hZ5δ]; ring
    _ ≤ C_nd * Z ^ ε * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by
      dsimp only [C_nd]
      have hpos_all : 0 ≤ (A_r * A_om4 * A_s * (A_logW + A_w) * cS ^ d * A_d * A_v) * Z ^ ε *
          (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by positivity
      linarith

/-- Theorem 2.5 (Cusp bound over `𝓞 K`, arbitrary class number `h_K ≥ 1`):
There exists `C₀ ≥ 1` such that for every `ε > 0`, `∃ C_cusp > 0` with
`#{(c₄, c₆) ∈ (𝓞 K)² | 0 < |c₄³ - c₆²| ≤ B, Z ≤ |c₄| < 2Z} ≤ C_cusp * Z^ε * (B^(2d/3) + B^(d/6) * Z^(d/4))`
for all `B ≥ 1` and `Z ≥ C₀ * B^(2/3)`. -/
theorem cusp_dyadic_count {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) :
    let d := Module.finrank ℚ K
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (ε : ℝ), 0 < ε →
      ∃ C_cusp : ℝ, 0 < C_cusp ∧ ∀ (B Z : ℝ), 1 ≤ B → C₀ * B ^ ((2 : ℝ) / 3) ≤ Z →
        let N_cusp : Set (𝓞 K × 𝓞 K) :=
          {p | p.1 ^ 3 - p.2 ^ 2 ≠ 0 ∧ ‖ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K)‖ ≤ B ∧
            Z ≤ ‖ι (p.1 : K)‖ ∧ ‖ι (p.1 : K)‖ < 2 * Z}
        N_cusp.Finite ∧ (N_cusp.ncard : ℝ) ≤
          C_cusp * Z ^ ε * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by
  classical
  intro d
  have hd_pos := finrank_pos_of_isQOrIQ hK
  obtain ⟨hK_num, a, M, _hhK_pos, hM1, ha_prop, ha_cls, _⟩ := exists_class_reps (K := K)
  obtain ⟨lam, hlam1, hmink⟩ := minkowski_approx_OK hK ι
  let Λ : ℝ := lam * (M : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let C₀ : ℝ := (16 * Λ ^ 2) ^ 2
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hΛ_ge1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hlam1 (Real.one_le_rpow hM_ge1 (by positivity))
  have hC₀_ge1 : 1 ≤ C₀ := by
    have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ_ge1
    dsimp only [C₀]; nlinarith
  refine ⟨C₀, hC₀_ge1, ?_⟩
  intro ε hε
  obtain ⟨C_deg, hCdeg_pos, hdeg⟩ := cusp_degenerate_count hK ι hM1 ha_prop ha_cls hlam1 hmink
  have hex_nd : ∀ i : Fin hK_num, ∃ C_nd : ℝ, 0 < C_nd ∧ ∀ (B Z : ℝ), 1 ≤ B → C₀ * B ^ ((2 : ℝ) / 3) ≤ Z →
      ∀ (S_nd : Finset (𝓞 K × 𝓞 K)),
        (∀ p ∈ S_nd,
          ∃ (u v : 𝓞 K),
            Ideal.span ({u, v} : Set (𝓞 K)) = a i ∧
            v ≠ 0 ∧ 1 ≤ ‖ι (v : K)‖ ∧ ‖ι (v : K)‖ ≤ Λ * (Z ^ ((1 : ℝ) / 4) / B ^ ((1 : ℝ) / 6)) ∧
            mordellW p.1 p.2 u v ≠ 0 ∧ mordellS p.1 p.2 u v ≠ 0 ∧
            ‖ι ((mordellR p.1 u v : 𝓞 K) : K)‖ ≤ 6 * Λ * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 4) ∧
            ‖ι ((mordellW p.1 p.2 u v : 𝓞 K) : K)‖ ≤ (6 * Λ ^ 2 + 2) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 3) ∧
            ‖ι ((mordellS p.1 p.2 u v : 𝓞 K) : K)‖ ≤ (6 * Λ ^ 3 + 48 * Λ ^ 3) * ‖ι (v : K)‖ * B ^ ((1 : ℝ) / 2) / Z ^ ((1 : ℝ) / 4)) →
        (S_nd.card : ℝ) ≤ C_nd * Z ^ ε *
          (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) :=
    fun i => cusp_nondegenerate_count_class hK ι hM1 (ha_prop i).1 (ha_prop i).2 hlam1 hε
  choose C_nd hCnd_pos hnd using hex_nd
  let C_cusp : ℝ := C_deg + ∑ i : Fin hK_num, C_nd i
  refine ⟨C_cusp, by
    have hsum_nn : 0 ≤ ∑ i : Fin hK_num, C_nd i := Finset.sum_nonneg fun i _ => le_of_lt (hCnd_pos i)
    linarith, ?_⟩
  intro B Z hB hZ N_cusp
  have hZ_ge1 : 1 ≤ Z := by
    have : 1 ≤ B ^ ((2 : ℝ) / 3) := Real.one_le_rpow hB (by norm_num)
    nlinarith
  -- Finiteness of `N_cusp`: `|c₄| < 2Z` and `|c₆| ≤ (8 Z^3 + B)^(1/2)`
  have hfin : N_cusp.Finite := by
    refine ((ballSet_finite hK ι (2 * Z)).prod (ballSet_finite hK ι (8 * Z ^ 3 + B + 1))).subset ?_
    intro p hp
    refine ⟨le_of_lt hp.2.2.2, ?_⟩
    have hc6_sq : ‖ι (p.2 : K)‖ ^ 2 ≤ (2 * Z) ^ 3 + B := by
      have htri := norm_sub_le (ι (p.1 : K) ^ 3) (ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K))
      have heq : ι (p.1 : K) ^ 3 - ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K) = ι (p.2 : K) ^ 2 := by
        simp only [map_sub, map_pow]; ring
      rw [heq, norm_pow, norm_pow] at htri
      have hc4_3 : ‖ι (p.1 : K)‖ ^ 3 ≤ (2 * Z) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hp.2.2.2) 3
      linarith [hp.2.1]
    have h1 : ‖ι (p.2 : K)‖ ≤ 8 * Z ^ 3 + B + 1 := by
      have hle : (2 * Z) ^ 3 + B ≤ (8 * Z ^ 3 + B + 1) ^ 2 := by
        have hnn : 0 ≤ 8 * Z ^ 3 + B := by positivity
        nlinarith
      exact le_of_sq_le_sq (hc6_sq.trans hle) (by positivity)
    exact h1
  refine ⟨hfin, ?_⟩
  let SFin : Finset (𝓞 K × 𝓞 K) := hfin.toFinset
  have hwit := fun p : {p // p ∈ SFin} =>
    let hp := hfin.mem_toFinset.mp p.2
    cusp_mordell_witness hK ι hM1 ha_prop ha_cls hlam1 hmink hB hZ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  choose iof uof vof αof hα_sq hα_diff huv_sp hv_ne hv_ge1 hv_bd hγ_bd hγ_q huj_bd hr_bd hw_bd hs_bd using hwit
  -- Partition `SFin` into degenerate `S_deg` and per-class non-degenerate `S_nd i`
  let S_deg : Finset (𝓞 K × 𝓞 K) := SFin.filter (fun p =>
    ∃ (hp : p ∈ SFin), mordellW p.1 p.2 (uof ⟨p, hp⟩) (vof ⟨p, hp⟩) = 0 ∨
      mordellS p.1 p.2 (uof ⟨p, hp⟩) (vof ⟨p, hp⟩) = 0)
  let S_nd : Fin hK_num → Finset (𝓞 K × 𝓞 K) := fun i => SFin.filter (fun p =>
    ∃ (hp : p ∈ SFin), iof ⟨p, hp⟩ = i ∧
      mordellW p.1 p.2 (uof ⟨p, hp⟩) (vof ⟨p, hp⟩) ≠ 0 ∧
      mordellS p.1 p.2 (uof ⟨p, hp⟩) (vof ⟨p, hp⟩) ≠ 0)
  have hcover : SFin ⊆ S_deg ∪ Finset.univ.biUnion S_nd := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hws : mordellW p.1 p.2 (uof ⟨p, hp⟩) (vof ⟨p, hp⟩) = 0 ∨
        mordellS p.1 p.2 (uof ⟨p, hp⟩) (vof ⟨p, hp⟩) = 0
    · left; exact Finset.mem_filter.mpr ⟨hp, hp, hws⟩
    · right
      push Not at hws
      exact ⟨iof ⟨p, hp⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hp, rfl, hws.1, hws.2⟩⟩
  have hcard_le : (SFin.card : ℝ) ≤ (S_deg.card : ℝ) + ∑ i : Fin hK_num, ((S_nd i).card : ℝ) := by
    have h1 : SFin.card ≤ S_deg.card + (Finset.univ.biUnion S_nd).card :=
      (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 : (Finset.univ.biUnion S_nd).card ≤ ∑ i : Fin hK_num, (S_nd i).card :=
      Finset.card_biUnion_le
    exact_mod_cast (h1.trans (Nat.add_le_add_left h2 _))
  have hdeg_bd : (S_deg.card : ℝ) ≤ C_deg * Z ^ ε * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by
    have h1 := hdeg B Z hB hZ S_deg fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpS', hws⟩
      have hpN := hfin.mem_toFinset.mp hpS
      exact ⟨hpN.1, hpN.2.1, hpN.2.2.1, hpN.2.2.2,
        iof ⟨p, hpS'⟩, uof ⟨p, hpS'⟩, vof ⟨p, hpS'⟩, αof ⟨p, hpS'⟩,
        hα_sq ⟨p, hpS'⟩, hα_diff ⟨p, hpS'⟩, huv_sp ⟨p, hpS'⟩, hv_ne ⟨p, hpS'⟩, hv_ge1 ⟨p, hpS'⟩,
        huj_bd ⟨p, hpS'⟩, hws⟩
    have hZε : 1 ≤ Z ^ ε := Real.one_le_rpow hZ_ge1 (le_of_lt hε)
    have hB_le : B ^ ((2 : ℝ) * (d : ℝ) / 3) ≤ B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) := by
      linarith [show 0 ≤ B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4) by positivity]
    calc
      (S_deg.card : ℝ) ≤ C_deg * B ^ ((2 : ℝ) * (d : ℝ) / 3) := h1
      _ ≤ (C_deg * Z ^ ε) * B ^ ((2 : ℝ) * (d : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (le_of_lt hCdeg_pos) hZε) (by positivity)
      _ ≤ C_deg * Z ^ ε * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hB_le (by positivity)
  have hnd_bd : ∀ i : Fin hK_num, ((S_nd i).card : ℝ) ≤
      C_nd i * Z ^ ε * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by
    intro i
    refine hnd i B Z hB hZ (S_nd i) fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨_, hpS', hi_eq, hw_ne, hs_ne⟩
    refine ⟨uof ⟨p, hpS'⟩, vof ⟨p, hpS'⟩, ?_, hv_ne ⟨p, hpS'⟩, hv_ge1 ⟨p, hpS'⟩, hv_bd ⟨p, hpS'⟩,
      hw_ne, hs_ne, hr_bd ⟨p, hpS'⟩, hw_bd ⟨p, hpS'⟩, hs_bd ⟨p, hpS'⟩⟩
    rw [← hi_eq]; exact huv_sp ⟨p, hpS'⟩
  have hnc_eq : (N_cusp.ncard : ℝ) = (SFin.card : ℝ) := by
    congr 1; rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hnc_eq]
  calc
    (SFin.card : ℝ) ≤ (S_deg.card : ℝ) + ∑ i : Fin hK_num, ((S_nd i).card : ℝ) := hcard_le
    _ ≤ C_deg * Z ^ ε * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) +
        ∑ i : Fin hK_num, (C_nd i * Z ^ ε * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4))) :=
      add_le_add hdeg_bd (Finset.sum_le_sum fun i _ => hnd_bd i)
    _ = C_cusp * Z ^ ε * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) := by
      dsimp only [C_cusp]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

/-! ### Section 5: Completing Conjecture 1.1 for Degree `n = 3` -/

/-- Main Theorem for `n = 3` (Section 2.5): for `K = ℚ` or any imaginary quadratic field
(arbitrary class number `h_K ≥ 1`) and any nonzero `h ∈ 𝓞 K`,
`solubleCount ι 3 h X / formsCount ι 3 X → 0` as `X → ∞`. -/
theorem thue_conj_degree_three {K : Type} [Field K] [NumberField K]
    (hAlpoge : SharpMordell.SharpMordellLineHeight) (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {h : 𝓞 K} (hh : h ≠ 0) :
    Filter.Tendsto
      (fun X : ℝ => (solubleCount ι 3 h X : ℝ) / (formsCount ι 3 X : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  let d := Module.finrank ℚ K
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hh_ge1 : 1 ≤ ‖ι (h : K)‖ := one_le_norm_of_ne_zero hK ι hh
  obtain ⟨C_sd, hCsd_pos, hsd⟩ := small_disc_cubic_count hK ι
  obtain ⟨c_low, hclow_pos, hclow⟩ := exists_formsCount_ge hK ι 3
  obtain ⟨C₁, hC1_ge1, hhess⟩ := cubic_hessian_cap hAlpoge hK ι hh
  obtain ⟨C₀, hC0_ge1, hcusp⟩ := cusp_dyadic_count hK ι
  obtain ⟨C_bulk, hCbulk_pos, hbulk⟩ := bulk_cusp_count hK ι hC0_ge1
  obtain ⟨C_cusp, hCcusp_pos, hcusp_e⟩ := hcusp (0.005 * (d : ℝ)) (by positivity)
  -- Use `Metric.tendsto_atTop`: for every `η > 0`, pick small `δ ∈ (0, 1)` with `C_sd * δ^(d/4) ≤ η / 2`
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := min (1 / 2) ((η / (2 * C_sd)) ^ ((4 : ℝ) / (d : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_sd : C_sd * δ ^ ((d : ℝ) / 4) ≤ η / 2 := by
    have h1 : δ ≤ (η / (2 * C_sd)) ^ ((4 : ℝ) / (d : ℝ)) := min_le_right _ _
    have h2 := Real.rpow_le_rpow (le_of_lt hδ_pos) h1 (show (0 : ℝ) ≤ (d : ℝ) / 4 by positivity)
    rw [← Real.rpow_mul (by positivity),
      show (4 : ℝ) / (d : ℝ) * ((d : ℝ) / 4) = 1 by field_simp [ne_of_gt hd_pos_r],
      Real.rpow_one] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hCsd_pos)
    have h4 : C_sd * (η / (2 * C_sd)) = η / 2 := by field_simp [ne_of_gt hCsd_pos]
    linarith
  obtain ⟨M_fib, hfib⟩ := cubic_fiber_bound hK ι hh hδ_pos
  -- Upper bound on `(c₄, c₆)` pairs with `0 < |c₄³ - c₆²| ≤ B` and `|c₄| ≤ C₁ B^(12/5)`: `O(B^(5d/6))`!
  let C_log : ℝ := (1 / Real.log 2 + 2) * (1 + 1 / (0.005 * (d : ℝ))) * C₁ ^ (0.01 * (d : ℝ))
  let C_pairs : ℝ := C_bulk + C_cusp * C_log * (1 + C₁ ^ ((d : ℝ) / 4))
  have hpairs_bd : ∀ B : ℝ, 1 ≤ B →
      let PSet : Set (𝓞 K × 𝓞 K) :=
        {p | p.1 ^ 3 - p.2 ^ 2 ≠ 0 ∧ ‖ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K)‖ ≤ B ∧
          ‖ι (p.1 : K)‖ ≤ C₁ * B ^ ((12 : ℝ) / 5)}
      PSet.Finite ∧ (PSet.ncard : ℝ) ≤ C_pairs * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
    intro B hB PSet
    have hB_pos : 0 < B := by linarith
    let S_bulk : Set (𝓞 K × 𝓞 K) :=
      {p | p.1 ^ 3 - p.2 ^ 2 ≠ 0 ∧ ‖ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K)‖ ≤ B ∧
        ‖ι (p.1 : K)‖ ≤ C₀ * B ^ ((2 : ℝ) / 3)}
    have hbk := hbulk B hB
    -- Number of dyadic shells covering `[C₀ B^(2/3), C₁ B^(12/5)]`
    let L : ℕ := Nat.ceil (Real.log (C₁ * B ^ ((12 : ℝ) / 5)) / Real.log 2) + 1
    let Shell : ℕ → Set (𝓞 K × 𝓞 K) := fun j =>
      let Z := (2 : ℝ) ^ j * (C₀ * B ^ ((2 : ℝ) / 3))
      {p | p.1 ^ 3 - p.2 ^ 2 ≠ 0 ∧ ‖ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K)‖ ≤ B ∧
        ‖ι (p.1 : K)‖ ≤ C₁ * B ^ ((12 : ℝ) / 5) ∧
        Z ≤ ‖ι (p.1 : K)‖ ∧ ‖ι (p.1 : K)‖ < 2 * Z}
    have hShell_fin : ∀ j ∈ Finset.range L, (Shell j).Finite := by
      intro j _
      have hZ_ge : C₀ * B ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ j * (C₀ * B ^ ((2 : ℝ) / 3)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      refine (hcusp_e B ((2 : ℝ) ^ j * (C₀ * B ^ ((2 : ℝ) / 3))) hB hZ_ge).1.subset ?_
      intro p hp
      exact ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    have hP_sub : PSet ⊆ S_bulk ∪ ⋃ j ∈ Finset.range L, Shell j := by
      intro p hp
      by_cases hle : ‖ι (p.1 : K)‖ ≤ C₀ * B ^ ((2 : ℝ) / 3)
      · left; exact ⟨hp.1, hp.2.1, hle⟩
      · right; push Not at hle
        have hhall_p : ‖ι (p.1 : K)‖ ≤ C₁ * B ^ ((12 : ℝ) / 5) := hp.2.2
        have hbase_pos : 0 < C₀ * B ^ ((2 : ℝ) / 3) := by positivity
        have hratio_gt1 : 1 < ‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3)) := (one_lt_div hbase_pos).mpr hle
        set j := Nat.floor (Real.log (‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3))) / Real.log 2)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have harg_nn : 0 ≤ Real.log (‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3))) / Real.log 2 :=
          div_nonneg (Real.log_nonneg (le_of_lt hratio_gt1)) (le_of_lt hlog2_pos)
        have hj_lt_L : j < L := by
          have hrat_le : ‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3)) ≤ C₁ * B ^ ((12 : ℝ) / 5) := by
            have hbase_ge1 : 1 ≤ C₀ * B ^ ((2 : ℝ) / 3) :=
              one_le_mul_of_one_le_of_one_le hC0_ge1 (Real.one_le_rpow hB (by norm_num))
            exact (div_le_self (norm_nonneg _) hbase_ge1).trans hhall_p
          have hlog_le : Real.log (‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3))) / Real.log 2 ≤
              Real.log (C₁ * B ^ ((12 : ℝ) / 5)) / Real.log 2 :=
            div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hrat_le) (le_of_lt hlog2_pos)
          have h1 : (j : ℝ) ≤ Real.log (C₁ * B ^ ((12 : ℝ) / 5)) / Real.log 2 :=
            (Nat.floor_le harg_nn).trans hlog_le
          have h2 : j ≤ Nat.ceil (Real.log (C₁ * B ^ ((12 : ℝ) / 5)) / Real.log 2) :=
            Nat.le_ceil _ |> fun h => by exact_mod_cast (h1.trans h)
          omega
        refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt_L, hp.1, hp.2.1, hp.2.2, ?_, ?_⟩
        · have hj_le : (j : ℝ) * Real.log 2 ≤ Real.log (‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3))) :=
            (le_div_iff₀ hlog2_pos).mp (Nat.floor_le harg_nn)
          have h2j : (2 : ℝ) ^ j ≤ ‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3)) := by
            rw [← Real.rpow_natCast 2 j, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            calc
              Real.exp (Real.log 2 * (j : ℝ)) ≤ Real.exp (Real.log (‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3)))) :=
                Real.exp_le_exp.mpr (by linarith)
              _ = ‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3)) := Real.exp_log (by positivity)
          exact (le_div_iff₀ hbase_pos).mp h2j
        · have hj_gt : Real.log (‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3))) < ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
            have := Nat.lt_floor_add_one (Real.log (‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3))) / Real.log 2)
            push_cast; exact (div_lt_iff₀ hlog2_pos).mp this
          have h2j1 : ‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3)) < (2 : ℝ) ^ (j + 1) := by
            rw [← Real.rpow_natCast 2 (j + 1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            calc
              ‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3))
                  = Real.exp (Real.log (‖ι (p.1 : K)‖ / (C₀ * B ^ ((2 : ℝ) / 3)))) := (Real.exp_log (by positivity)).symm
              _ < Real.exp (Real.log 2 * ((j + 1 : ℕ) : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
          have hlt := (div_lt_iff₀ hbase_pos).mp h2j1
          rw [pow_succ'] at hlt; linarith
    have hP_fin : PSet.Finite :=
      (hbk.1.union ((Finset.range L).finite_toSet.biUnion hShell_fin)).subset hP_sub
    refine ⟨hP_fin, ?_⟩
    -- Notice any nonempty `Shell j` has `Z_j ≤ C₁ * B^(12/5)`!
    have hShell_bd : ∀ j ∈ Finset.range L,
        ((Shell j).ncard : ℝ) ≤
          C_cusp * (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ)) *
            (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * (C₁ * B ^ ((12 : ℝ) / 5)) ^ ((d : ℝ) / 4)) := by
      intro j _
      let Z := (2 : ℝ) ^ j * (C₀ * B ^ ((2 : ℝ) / 3))
      by_cases hne : (Shell j).Nonempty
      · rcases hne with ⟨p₀, hp₀⟩
        have hZ_le : Z ≤ C₁ * B ^ ((12 : ℝ) / 5) := hp₀.2.2.2.1.trans hp₀.2.2.1
        have hZ_ge : C₀ * B ^ ((2 : ℝ) / 3) ≤ Z :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        have hce_pair := hcusp_e B Z hB hZ_ge
        have hsh_sub : Shell j ⊆
            {p | p.1 ^ 3 - p.2 ^ 2 ≠ 0 ∧ ‖ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K)‖ ≤ B ∧
              Z ≤ ‖ι (p.1 : K)‖ ∧ ‖ι (p.1 : K)‖ < 2 * Z} :=
          fun p hp => ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
        have hce : ((Shell j).ncard : ℝ) ≤
            C_cusp * Z ^ (0.005 * (d : ℝ)) * (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * Z ^ ((d : ℝ) / 4)) :=
          (Nat.cast_le.mpr (Set.ncard_le_ncard hsh_sub hce_pair.1)).trans hce_pair.2
        have hZ_pos : 0 < Z := by positivity
        refine hce.trans ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_of_lt hZ_pos) hZ_le (by positivity)) (le_of_lt hCcusp_pos))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (le_of_lt hZ_pos) hZ_le (show (0 : ℝ) ≤ (d : ℝ) / 4 by positivity))
            (by positivity : (0 : ℝ) ≤ B ^ ((d : ℝ) / 6))))
          (by positivity) (by positivity)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty, Nat.cast_zero]; positivity
    have hL_bd : (L : ℝ) * (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ)) ≤
        C_log * B ^ (0.03 * (d : ℝ)) := by
      have hCB_ge1 : 1 ≤ C₁ * B ^ ((12 : ℝ) / 5) :=
        one_le_mul_of_one_le_of_one_le hC1_ge1 (Real.one_le_rpow hB (by norm_num))
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hL_le : (L : ℝ) ≤ (1 / Real.log 2 + 2) * (1 + Real.log (C₁ * B ^ ((12 : ℝ) / 5))) := by
        have hceil : (Nat.ceil (Real.log (C₁ * B ^ ((12 : ℝ) / 5)) / Real.log 2) : ℝ) ≤
            Real.log (C₁ * B ^ ((12 : ℝ) / 5)) / Real.log 2 + 1 :=
          (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hCB_ge1) (le_of_lt hlog2_pos))).le
        have hL_cast : (L : ℝ) = (Nat.ceil (Real.log (C₁ * B ^ ((12 : ℝ) / 5)) / Real.log 2) : ℝ) + 1 := by
          dsimp only [L]; push_cast; ring
        have hlog_nn : 0 ≤ Real.log (C₁ * B ^ ((12 : ℝ) / 5)) := Real.log_nonneg hCB_ge1
        have hinv_pos : 0 ≤ 1 / Real.log 2 := by positivity
        rw [div_eq_mul_inv, ← one_div] at hceil
        rw [hL_cast, div_eq_mul_inv, ← one_div]
        nlinarith
      have hlog_rpow := one_add_log_le_rpow hCB_ge1 (show 0 < 0.005 * (d : ℝ) by positivity)
      have hCB_pow : (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ)) * (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ)) =
          C₁ ^ (0.01 * (d : ℝ)) * B ^ (0.024 * (d : ℝ)) := by
        rw [← Real.rpow_add (by positivity), show 0.005 * (d : ℝ) + 0.005 * (d : ℝ) = 0.01 * (d : ℝ) by ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hB_pos)]
        congr 2; ring
      have hB_exp : B ^ (0.024 * (d : ℝ)) ≤ B ^ (0.03 * (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hB (by linarith)
      calc
        (L : ℝ) * (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ))
            ≤ ((1 / Real.log 2 + 2) * (1 + Real.log (C₁ * B ^ ((12 : ℝ) / 5)))) *
              (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
        _ ≤ ((1 / Real.log 2 + 2) * ((1 + 1 / (0.005 * (d : ℝ))) * (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ)))) *
              (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_rpow (by positivity)) (by positivity)
        _ = (1 / Real.log 2 + 2) * (1 + 1 / (0.005 * (d : ℝ))) *
              ((C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ)) * (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ))) := by ring
        _ = C_log * B ^ (0.024 * (d : ℝ)) := by rw [hCB_pow]; dsimp only [C_log]; ring
        _ ≤ C_log * B ^ (0.03 * (d : ℝ)) := mul_le_mul_of_nonneg_left hB_exp (by positivity)
    -- Combine `S_bulk` and `⋃ j ∈ Finset.range L, Shell j`!
    have hP_card_le : (PSet.ncard : ℝ) ≤ (S_bulk.ncard : ℝ) + ∑ j ∈ Finset.range L, ((Shell j).ncard : ℝ) := by
      have h1 : PSet.ncard ≤ (S_bulk ∪ ⋃ j ∈ Finset.range L, Shell j).ncard :=
        Set.ncard_le_ncard hP_sub (hbk.1.union ((Finset.range L).finite_toSet.biUnion hShell_fin))
      have h2 : (S_bulk ∪ ⋃ j ∈ Finset.range L, Shell j).ncard ≤
          S_bulk.ncard + (⋃ j ∈ Finset.range L, Shell j).ncard := Set.ncard_union_le _ _
      have h3 : (⋃ j ∈ Finset.range L, Shell j).ncard ≤ ∑ j ∈ Finset.range L, (Shell j).ncard := by
        have hbi_eq : (⋃ j ∈ Finset.range L, Shell j) =
            (((Finset.range L).attach.biUnion fun j => (hShell_fin j.1 j.2).toFinset) : Set (𝓞 K × 𝓞 K)) := by
          ext p
          simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Subtype.exists, Set.Finite.mem_toFinset]
        rw [hbi_eq, Set.ncard_coe_finset]
        calc
          ((Finset.range L).attach.biUnion fun j => (hShell_fin j.1 j.2).toFinset).card
              ≤ ∑ j ∈ (Finset.range L).attach, (hShell_fin j.1 j.2).toFinset.card := Finset.card_biUnion_le
          _ = ∑ j ∈ (Finset.range L).attach, (Shell j.1).ncard := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          _ = ∑ j ∈ Finset.range L, (Shell j).ncard :=
            Finset.sum_attach (Finset.range L) (fun j => (Shell j).ncard)
      exact_mod_cast (h1.trans (h2.trans (Nat.add_le_add_left h3 _)))
    have hsum_shells : ∑ j ∈ Finset.range L, ((Shell j).ncard : ℝ) ≤
        C_cusp * C_log * (1 + C₁ ^ ((d : ℝ) / 4)) * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
      have hterm_le : B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * (C₁ * B ^ ((12 : ℝ) / 5)) ^ ((d : ℝ) / 4) ≤
          (1 + C₁ ^ ((d : ℝ) / 4)) * B ^ ((23 : ℝ) * (d : ℝ) / 30) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hB_pos)]
        have hexp1 : B ^ ((2 : ℝ) * (d : ℝ) / 3) ≤ B ^ ((23 : ℝ) * (d : ℝ) / 30) :=
          Real.rpow_le_rpow_of_exponent_le hB (by linarith)
        have hexp2 : B ^ ((d : ℝ) / 6) * B ^ ((12 : ℝ) / 5 * ((d : ℝ) / 4)) = B ^ ((23 : ℝ) * (d : ℝ) / 30) := by
          rw [← Real.rpow_add hB_pos]; congr 1; ring
        calc
          B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * (C₁ ^ ((d : ℝ) / 4) * B ^ ((12 : ℝ) / 5 * ((d : ℝ) / 4)))
              = B ^ ((2 : ℝ) * (d : ℝ) / 3) + C₁ ^ ((d : ℝ) / 4) * B ^ ((23 : ℝ) * (d : ℝ) / 30) := by
            rw [← hexp2]; ring
          _ ≤ B ^ ((23 : ℝ) * (d : ℝ) / 30) + C₁ ^ ((d : ℝ) / 4) * B ^ ((23 : ℝ) * (d : ℝ) / 30) :=
            add_le_add hexp1 le_rfl
          _ = (1 + C₁ ^ ((d : ℝ) / 4)) * B ^ ((23 : ℝ) * (d : ℝ) / 30) := by ring
      have hB_exp_tot : B ^ (0.03 * (d : ℝ)) * B ^ ((23 : ℝ) * (d : ℝ) / 30) ≤ B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
        rw [← Real.rpow_add hB_pos]
        exact Real.rpow_le_rpow_of_exponent_le hB (by linarith)
      calc
        ∑ j ∈ Finset.range L, ((Shell j).ncard : ℝ)
            ≤ ∑ _j ∈ Finset.range L, (C_cusp * (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ)) *
                (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * (C₁ * B ^ ((12 : ℝ) / 5)) ^ ((d : ℝ) / 4))) :=
          Finset.sum_le_sum hShell_bd
        _ = C_cusp * ((L : ℝ) * (C₁ * B ^ ((12 : ℝ) / 5)) ^ (0.005 * (d : ℝ))) *
              (B ^ ((2 : ℝ) * (d : ℝ) / 3) + B ^ ((d : ℝ) / 6) * (C₁ * B ^ ((12 : ℝ) / 5)) ^ ((d : ℝ) / 4)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ C_cusp * (C_log * B ^ (0.03 * (d : ℝ))) * ((1 + C₁ ^ ((d : ℝ) / 4)) * B ^ ((23 : ℝ) * (d : ℝ) / 30)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL_bd (le_of_lt hCcusp_pos)) hterm_le (by positivity) (by positivity)
        _ = C_cusp * C_log * (1 + C₁ ^ ((d : ℝ) / 4)) * (B ^ (0.03 * (d : ℝ)) * B ^ ((23 : ℝ) * (d : ℝ) / 30)) := by ring
        _ ≤ C_cusp * C_log * (1 + C₁ ^ ((d : ℝ) / 4)) * B ^ ((5 : ℝ) * (d : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left hB_exp_tot (by positivity)
    calc
      (PSet.ncard : ℝ) ≤ (S_bulk.ncard : ℝ) + ∑ j ∈ Finset.range L, ((Shell j).ncard : ℝ) := hP_card_le
      _ ≤ C_bulk * B ^ ((5 : ℝ) * (d : ℝ) / 6) +
          C_cusp * C_log * (1 + C₁ ^ ((d : ℝ) / 4)) * B ^ ((5 : ℝ) * (d : ℝ) / 6) :=
        add_le_add hbk.2 hsum_shells
      _ = C_pairs * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by dsimp only [C_pairs]; ring
  -- Now finish `Metric.tendsto_atTop`: pick `X₀` large enough so `C_main * X^(-2d/3) < η / 2`!
  let C_B : ℝ := 23328 * ‖ι (h : K)‖ ^ 2
  have hCB_ge1 : 1 ≤ C_B := by dsimp only [C_B]; nlinarith [one_le_pow₀ hh_ge1 (n := 2)]
  let C_main : ℝ := ((M_fib : ℝ) * C_pairs * C_B ^ ((5 : ℝ) * (d : ℝ) / 6)) / c_low
  let X₀ : ℝ := max (max 1 (δ ^ (-(1 : ℝ) / 4))) ((2 * (C_main + 1) / η) ^ ((3 : ℝ) / (2 * (d : ℝ))) + 1)
  refine ⟨X₀, ?_⟩
  intro X hX
  have hX_ge1 : 1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX_pos : 0 < X := by linarith
  have hX_sd : δ ^ (-(1 : ℝ) / 4) ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX_big : (2 * (C_main + 1) / η) ^ ((3 : ℝ) / (2 * (d : ℝ))) < X :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hX)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  -- Split `solubleSet` into `formsSet \ goodCubicSet` and `solubleSet ∩ goodCubicSet`
  let Sol : Set (Fin 4 → 𝓞 K) := {a ∈ formsSet ι 3 X | ∃ x y : 𝓞 K, evalForm a x y = h}
  let GoodSol : Set (Fin 4 → 𝓞 K) := {a ∈ goodCubicSet ι X δ | ∃ x y : 𝓞 K, evalForm a x y = h}
  have hSol_fin : Sol.Finite := (formsSet_finite hK ι 3 X).subset (fun _ ha => ha.1)
  have hBad_fin : (formsSet ι 3 X \ goodCubicSet ι X δ).Finite :=
    (formsSet_finite hK ι 3 X).subset Set.sdiff_subset
  have hGood_fin : GoodSol.Finite := (formsSet_finite hK ι 3 X).subset (fun _ ha => ha.1.1)
  have hSol_sub : Sol ⊆ (formsSet ι 3 X \ goodCubicSet ι X δ) ∪ GoodSol := by
    intro a ha
    by_cases hg : a ∈ goodCubicSet ι X δ
    · right; exact ⟨hg, ha.2⟩
    · left; exact ⟨ha.1, hg⟩
  have hSol_le : (solubleCount ι 3 h X : ℝ) ≤
      ((formsSet ι 3 X \ goodCubicSet ι X δ).ncard : ℝ) + (GoodSol.ncard : ℝ) := by
    have h1 : solubleCount ι 3 h X ≤ ((formsSet ι 3 X \ goodCubicSet ι X δ) ∪ GoodSol).ncard :=
      Set.ncard_le_ncard hSol_sub (hBad_fin.union hGood_fin)
    have h2 := Set.ncard_union_le (formsSet ι 3 X \ goodCubicSet ι X δ) GoodSol
    exact_mod_cast (h1.trans h2)
  -- Bound `GoodSol.ncard` via `(a, x₀, y₀) ↦ (4 H_a(x₀, y₀), 4 G_a(x₀, y₀))` into `PSet (C_B * X^4)`!
  let B : ℝ := C_B * X ^ 4
  have hB_ge1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hCB_ge1 (one_le_pow₀ hX_ge1)
  have hpB := hpairs_bd B hB_ge1
  have hGood_le : (GoodSol.ncard : ℝ) ≤ (M_fib : ℝ) * C_pairs * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
    let GSFin := hGood_fin.toFinset
    have hex_xy : ∀ a : {a // a ∈ GSFin}, ∃ x y : 𝓞 K, evalForm a.1 x y = h :=
      fun a => (hGood_fin.mem_toFinset.mp a.2).2
    choose xof yof hxy using hex_xy
    let toPair : {a // a ∈ GSFin} → 𝓞 K × 𝓞 K :=
      fun a => (4 * cubicHess a.1 (xof a) (yof a), 4 * cubicJac a.1 (xof a) (yof a))
    let PImg := GSFin.attach.image toPair
    have hPImg_sub : (PImg : Set (𝓞 K × 𝓞 K)) ⊆
        {p | p.1 ^ 3 - p.2 ^ 2 ≠ 0 ∧ ‖ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K)‖ ≤ B ∧
          ‖ι (p.1 : K)‖ ≤ C₁ * B ^ ((12 : ℝ) / 5)} := by
      intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨a, _, rfl⟩
      have ha_good := (hGood_fin.mem_toFinset.mp a.2).1
      have hsyz := cayley_syzygy a.1 (xof a) (yof a)
      have hdiff_eq : (4 * cubicHess a.1 (xof a) (yof a)) ^ 3 - (4 * cubicJac a.1 (xof a) (yof a)) ^ 2 =
          432 * cubicDisc a.1 * h ^ 2 := by
        rw [← hxy a]; linear_combination 16 * hsyz
      have hdisc_ne : cubicDisc a.1 ≠ 0 := by
        intro h0
        have hge := ha_good.2
        rw [h0] at hge
        simp only [map_zero, norm_zero] at hge
        have hpos : 0 < δ * X ^ 4 := by positivity
        linarith
      have hdisc_le := norm_cubicDisc_le ι (le_of_lt hX_pos) ha_good.1
      have hdiff_le_B : ‖ι (((4 * cubicHess a.1 (xof a) (yof a)) ^ 3 -
          (4 * cubicJac a.1 (xof a) (yof a)) ^ 2 : 𝓞 K) : K)‖ ≤ B := by
        rw [hdiff_eq]
        simp only [map_mul, map_ofNat, map_pow, norm_mul, Complex.norm_ofNat, norm_pow]
        calc
          432 * ‖ι ((cubicDisc a.1 : 𝓞 K) : K)‖ * ‖ι (h : K)‖ ^ 2
              ≤ 432 * (54 * X ^ 4) * ‖ι (h : K)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdisc_le (by norm_num)) (sq_nonneg _)
          _ = B := by dsimp only [B, C_B]; ring
      have hdisc_le_B : ‖ι ((cubicDisc a.1 : 𝓞 K) : K)‖ ≤ B := by
        have h1 : 1 ≤ 432 * ‖ι (h : K)‖ ^ 2 := by nlinarith [one_le_pow₀ hh_ge1 (n := 2)]
        calc ‖ι ((cubicDisc a.1 : 𝓞 K) : K)‖
            ≤ 432 * ‖ι ((cubicDisc a.1 : 𝓞 K) : K)‖ * ‖ι (h : K)‖ ^ 2 := by
              nlinarith [norm_nonneg (ι ((cubicDisc a.1 : 𝓞 K) : K))]
          _ ≤ 432 * (54 * X ^ 4) * ‖ι (h : K)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdisc_le (by norm_num)) (sq_nonneg _)
          _ = B := by dsimp only [B, C_B]; ring
      refine ⟨?_, hdiff_le_B, ?_⟩
      · rw [hdiff_eq]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hdisc_ne) (pow_ne_zero 2 hh)
      · exact (hhess a.1 hdisc_ne (xof a) (yof a) (hxy a)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdisc_le_B (by norm_num)) (by positivity))
    have hPImg_card : (PImg.card : ℝ) ≤ C_pairs * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by
      have hnc : PImg.card ≤ ({p : 𝓞 K × 𝓞 K | p.1 ^ 3 - p.2 ^ 2 ≠ 0 ∧
          ‖ι ((p.1 ^ 3 - p.2 ^ 2 : 𝓞 K) : K)‖ ≤ B ∧
          ‖ι (p.1 : K)‖ ≤ C₁ * B ^ ((12 : ℝ) / 5)}).ncard := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hPImg_sub hpB.1
      exact (Nat.cast_le.mpr hnc).trans hpB.2
    have hfib_le : ∀ p ∈ PImg, (GSFin.attach.filter (fun a => toPair a = p)).card ≤ M_fib := by
      intro p _
      have hinj_val : Set.InjOn (Subtype.val : {a // a ∈ GSFin} → Fin 4 → 𝓞 K)
          ((GSFin.attach.filter (fun a => toPair a = p) : Finset {a // a ∈ GSFin}) : Set {a // a ∈ GSFin}) :=
        fun _ _ _ _ h => Subtype.ext h
      have hsub_fib : (((GSFin.attach.filter (fun a => toPair a = p)).image Subtype.val) : Set (Fin 4 → 𝓞 K)) ⊆
          {a ∈ goodCubicSet ι X δ | ∃ x₀ y₀ : 𝓞 K, evalForm a x₀ y₀ = h ∧
            4 * cubicHess a x₀ y₀ = p.1 ∧ 4 * cubicJac a x₀ y₀ = p.2} := by
        intro a ha
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
        have heq := (Finset.mem_filter.mp ha').2
        exact ⟨(hGood_fin.mem_toFinset.mp a'.2).1, xof a', yof a', hxy a',
          congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      have hfib_fin : ({a ∈ goodCubicSet ι X δ | ∃ x₀ y₀ : 𝓞 K, evalForm a x₀ y₀ = h ∧
          4 * cubicHess a x₀ y₀ = p.1 ∧ 4 * cubicJac a x₀ y₀ = p.2}).Finite :=
        (formsSet_finite hK ι 3 X).subset (fun _ ha => ha.1.1)
      calc
        (GSFin.attach.filter (fun a => toPair a = p)).card
            = ((GSFin.attach.filter (fun a => toPair a = p)).image Subtype.val).card :=
          (Finset.card_image_of_injOn hinj_val).symm
        _ = (((GSFin.attach.filter (fun a => toPair a = p)).image Subtype.val : Set (Fin 4 → 𝓞 K))).ncard :=
          (Set.ncard_coe_finset _).symm
        _ ≤ ({a ∈ goodCubicSet ι X δ | ∃ x₀ y₀ : 𝓞 K, evalForm a x₀ y₀ = h ∧
            4 * cubicHess a x₀ y₀ = p.1 ∧ 4 * cubicJac a x₀ y₀ = p.2}).ncard :=
          Set.ncard_le_ncard hsub_fib hfib_fin
        _ ≤ M_fib := hfib X hX_ge1 p.1 p.2
    have hGS_card : GoodSol.ncard ≤ PImg.card * M_fib := by
      have h1 : GoodSol.ncard = GSFin.attach.card := by
        rw [Finset.card_attach, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [h1, Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_image_of_mem toPair ha)]
      calc
        ∑ p ∈ PImg, (GSFin.attach.filter (fun a => toPair a = p)).card
            ≤ ∑ _p ∈ PImg, M_fib := Finset.sum_le_sum hfib_le
        _ = PImg.card * M_fib := by rw [Finset.sum_const, smul_eq_mul]
    calc
      (GoodSol.ncard : ℝ) ≤ (PImg.card : ℝ) * (M_fib : ℝ) := by exact_mod_cast hGS_card
      _ ≤ (C_pairs * B ^ ((5 : ℝ) * (d : ℝ) / 6)) * (M_fib : ℝ) :=
        mul_le_mul_of_nonneg_right hPImg_card (Nat.cast_nonneg _)
      _ = (M_fib : ℝ) * C_pairs * B ^ ((5 : ℝ) * (d : ℝ) / 6) := by ring
  -- Divide by `formsCount ι 3 X ≥ c_low * X^(4d)`!
  have hfc_ge : c_low * X ^ (4 * d) ≤ (formsCount ι 3 X : ℝ) := by
    rw [mul_comm 4 d]
    simpa only [show 3 + 1 = 4 by omega] using hclow X hX_ge1
  have hfc_pos : 0 < (formsCount ι 3 X : ℝ) := lt_of_lt_of_le (by positivity) hfc_ge
  have hterm1 : ((formsSet ι 3 X \ goodCubicSet ι X δ).ncard : ℝ) / (formsCount ι 3 X : ℝ) ≤ η / 2 :=
    (hsd δ hδ_pos hδ_lt1 X hX_sd).trans hδ_sd
  have hterm2 : (GoodSol.ncard : ℝ) / (formsCount ι 3 X : ℝ) < η / 2 := by
    have hB_split : B ^ ((5 : ℝ) * (d : ℝ) / 6) = C_B ^ ((5 : ℝ) * (d : ℝ) / 6) * X ^ ((10 : ℝ) * (d : ℝ) / 3) := by
      dsimp only [B]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast X 4, ← Real.rpow_mul (le_of_lt hX_pos)]
      congr 2; ring
    have hX_ratio : X ^ ((10 : ℝ) * (d : ℝ) / 3) / X ^ (4 * d) = (X ^ ((2 : ℝ) * (d : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_natCast X (4 * d), ← Real.rpow_sub hX_pos,
        show (10 : ℝ) * (d : ℝ) / 3 - ((4 * d : ℕ) : ℝ) = -((2 : ℝ) * (d : ℝ) / 3) by push_cast; ring,
        Real.rpow_neg (le_of_lt hX_pos)]
    have hX_pow_gt : 2 * (C_main + 1) / η < X ^ ((2 : ℝ) * (d : ℝ) / 3) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hX_big (show (0 : ℝ) < 2 * (d : ℝ) / 3 by positivity)
      rw [← Real.rpow_mul (by positivity),
        show (3 : ℝ) / (2 * (d : ℝ)) * (2 * (d : ℝ) / 3) = 1 by field_simp [ne_of_gt hd_pos_r],
        Real.rpow_one] at h1
      exact h1
    have hX_inv_lt : C_main * (X ^ ((2 : ℝ) * (d : ℝ) / 3))⁻¹ < η / 2 := by
      have hC_nn : 0 ≤ C_main := by positivity
      have hXp_pos : 0 < X ^ ((2 : ℝ) * (d : ℝ) / 3) := Real.rpow_pos_of_pos hX_pos _
      rw [← div_eq_mul_inv, div_lt_iff₀ hXp_pos]
      have h1 : 2 * (C_main + 1) < X ^ ((2 : ℝ) * (d : ℝ) / 3) * η := (div_lt_iff₀ hη).mp hX_pow_gt
      linarith
    calc
      (GoodSol.ncard : ℝ) / (formsCount ι 3 X : ℝ)
          ≤ ((M_fib : ℝ) * C_pairs * B ^ ((5 : ℝ) * (d : ℝ) / 6)) / (c_low * X ^ (4 * d)) :=
        div_le_div₀ (by positivity) hGood_le (by positivity) hfc_ge
      _ = C_main * (X ^ ((10 : ℝ) * (d : ℝ) / 3) / X ^ (4 * d)) := by
        rw [hB_split]; dsimp only [C_main]; ring
      _ = C_main * (X ^ ((2 : ℝ) * (d : ℝ) / 3))⁻¹ := by rw [hX_ratio]
      _ < η / 2 := hX_inv_lt
  calc
    (solubleCount ι 3 h X : ℝ) / (formsCount ι 3 X : ℝ)
        ≤ (((formsSet ι 3 X \ goodCubicSet ι X δ).ncard : ℝ) + (GoodSol.ncard : ℝ)) / (formsCount ι 3 X : ℝ) :=
      div_le_div_of_nonneg_right hSol_le (le_of_lt hfc_pos)
    _ = ((formsSet ι 3 X \ goodCubicSet ι X δ).ncard : ℝ) / (formsCount ι 3 X : ℝ) +
        (GoodSol.ncard : ℝ) / (formsCount ι 3 X : ℝ) := add_div _ _ _
    _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt hterm1 hterm2
    _ = η := by ring

end Faye261207466
