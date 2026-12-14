module

public import RingHelpers
public import Alpoge.AbcInequalityFields

@[expose] public section

namespace Faye261207466

open scoped NumberField
open NumberField IsDedekindDomain Real

/-! ### Prime-by-prime valuation bridge and Effective Hall Bound (Lemma 2.3) -/

noncomputable def pVal {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span ({x} : Set (𝓞 K)))).factors

lemma one_lt_absNorm_prime {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm v.asIdeal := by
  have hne0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    intro h1
    have htop := Ideal.absNorm_eq_one_iff.mp h1
    exact v.isPrime.ne_top htop
  omega

lemma log_absNorm_prime_pos {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 0 < Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  apply Real.log_pos
  have h := one_lt_absNorm_prime v
  exact_mod_cast h

lemma finitePlace_mk_coe_int {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0) :
    (NumberField.FinitePlace.mk v (x : K) : ℝ) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(pVal v x : ℤ)) := by
  rw [NumberField.FinitePlace.mk_apply]
  change ‖NumberField.FinitePlace.embedding v (algebraMap (𝓞 K) K x)‖ = _
  rw [NumberField.FinitePlace.norm_embedding_int, v.intValuation_if_neg hx]
  change ((WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
    (WithZero.exp (-(pVal v x : ℤ))) : NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
    (by simp)]
  simp [WithZero.log_exp, zpow_neg]

lemma pVal_mul {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    pVal v (x * y) = pVal v x + pVal v y := by
  have hval : v.intValuation (x * y) = v.intValuation x * v.intValuation y := map_mul _ _ _
  rw [v.intValuation_if_neg (mul_ne_zero hx hy), v.intValuation_if_neg hx,
    v.intValuation_if_neg hy] at hval
  change WithZero.exp (-(pVal v (x * y) : ℤ)) =
    WithZero.exp (-(pVal v x : ℤ)) * WithZero.exp (-(pVal v y : ℤ)) at hval
  rw [← WithZero.exp_add] at hval
  have heq := WithZero.exp_injective hval
  omega

lemma pVal_pow {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0) (k : ℕ) :
    pVal v (x ^ k) = k * pVal v x := by
  induction k with
  | zero =>
    have hval : v.intValuation (1 : 𝓞 K) = 1 := map_one _
    rw [v.intValuation_if_neg one_ne_zero] at hval
    change WithZero.exp (-(pVal v 1 : ℤ)) = WithZero.exp (0 : ℤ) at hval
    have heq := WithZero.exp_injective hval
    simp; omega
  | succ k ih =>
    rw [pow_succ, pVal_mul v (pow_ne_zero k hx) hx, ih, Nat.succ_mul]

lemma min_pVal_le_pVal_sub {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (pVal v x) (pVal v y) ≤ pVal v (x - y) := by
  have hle : v.intValuation (x - y) ≤ max (v.intValuation x) (v.intValuation y) :=
    v.intValuation.map_sub x y
  rw [v.intValuation_if_neg hxy, v.intValuation_if_neg hx, v.intValuation_if_neg hy] at hle
  change WithZero.exp (-(pVal v (x - y) : ℤ)) ≤
    max (WithZero.exp (-(pVal v x : ℤ))) (WithZero.exp (-(pVal v y : ℤ))) at hle
  rcases le_max_iff.mp hle with h | h
  · have h' := WithZero.exp_le_exp.mp h; omega
  · have h' := WithZero.exp_le_exp.mp h; omega

lemma finite_support_pVal {K : Type} [Field K] [NumberField K] {x : 𝓞 K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | pVal v x ≠ 0}.Finite := by
  have hfin : (Function.mulSupport (fun w : NumberField.FinitePlace K => w (x : K))).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport (x := (x : K)) (by exact_mod_cast hx)
  have heq : {v : HeightOneSpectrum (𝓞 K) | pVal v x ≠ 0} =
      NumberField.FinitePlace.mk ⁻¹'
        (Function.mulSupport (fun w : NumberField.FinitePlace K => w (x : K))) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport]
    rw [finitePlace_mk_coe_int v hx]
    have hgt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast one_lt_absNorm_prime v
    constructor
    · intro hp h1
      have hlt : (Ideal.absNorm v.asIdeal : ℝ) ^ (-(pVal v x : ℤ)) < 1 := by
        rw [zpow_neg, inv_lt_one_iff₀]
        right
        exact one_lt_zpow₀ hgt (by omega)
      linarith
    · intro hne hp
      apply hne
      simp [hp]
  rw [heq]
  exact hfin.preimage (NumberField.FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)

lemma sum_pVal_log_absNorm {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) {x : 𝓞 K} (hx : x ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), (pVal v x : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      (Module.finrank ℚ K : ℝ) * Real.log ‖ι (x : K)‖ := by
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx
  have hprod := NumberField.prod_abs_eq_one hxK
  have hinf : (∏ v : NumberField.InfinitePlace K, v (x : K) ^ v.mult) =
      ‖ι (x : K)‖ ^ Module.finrank ℚ K := by
    have hsub := subsingleton_infinitePlace hK
    have hconst : ∀ v : NumberField.InfinitePlace K, v (x : K) = ‖ι (x : K)‖ := fun v => by
      have heq : v = NumberField.InfinitePlace.mk ι := Subsingleton.elim _ _
      rw [heq]
      rfl
    have hsum_mult : ∑ v : NumberField.InfinitePlace K, v.mult = Module.finrank ℚ K :=
      NumberField.InfinitePlace.sum_mult_eq (K := K)
    calc
      ∏ v : NumberField.InfinitePlace K, v (x : K) ^ v.mult
          = ∏ v : NumberField.InfinitePlace K, ‖ι (x : K)‖ ^ v.mult := by
        refine Finset.prod_congr rfl fun v _ => by rw [hconst v]
      _ = ‖ι (x : K)‖ ^ ∑ v : NumberField.InfinitePlace K, v.mult := by
        rw [Finset.prod_pow_eq_pow_sum]
      _ = ‖ι (x : K)‖ ^ Module.finrank ℚ K := by rw [hsum_mult]
  have hfin_prod : (∏ᶠ w : NumberField.FinitePlace K, w (x : K)) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-(pVal v x : ℤ)) := by
    rw [← finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun v => ?_
    exact finitePlace_mk_coe_int v hx
  rw [hinf, hfin_prod] at hprod
  have hpos_x : 0 < ‖ι (x : K)‖ := norm_pos_iff.mpr (map_ne_zero_iff ι ι.injective |>.mpr hxK)
  have hsupp : (Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(pVal v x : ℤ)))).Finite := by
    refine (finite_support_pVal hx).subset ?_
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    intro hp
    apply hv
    simp [hp]
  have hsum_supp : (Function.support (fun v : HeightOneSpectrum (𝓞 K) =>
      (pVal v x : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ))).Finite := by
    refine (finite_support_pVal hx).subset ?_
    intro v hv
    simp only [Function.mem_support] at hv
    intro hp
    apply hv
    simp [hp]
  have hlog : Real.log ((‖ι (x : K)‖ ^ Module.finrank ℚ K) *
      ∏ v ∈ hsupp.toFinset, (Ideal.absNorm v.asIdeal : ℝ) ^ (-(pVal v x : ℤ))) = 0 := by
    rw [← finprod_eq_prod _ hsupp, hprod, Real.log_one]
  have hprod_pos : 0 < ∏ v ∈ hsupp.toFinset, (Ideal.absNorm v.asIdeal : ℝ) ^ (-(pVal v x : ℤ)) :=
    Finset.prod_pos fun v _ => zpow_pos (by exact_mod_cast lt_trans zero_lt_one (one_lt_absNorm_prime v)) _
  rw [Real.log_mul (ne_of_gt (pow_pos hpos_x _)) (ne_of_gt hprod_pos), Real.log_pow,
    Real.log_prod (fun v _ => ne_of_gt (zpow_pos (by exact_mod_cast lt_trans zero_lt_one (one_lt_absNorm_prime v)) _))] at hlog
  have hterm : ∑ v ∈ hsupp.toFinset, Real.log ((Ideal.absNorm v.asIdeal : ℝ) ^ (-(pVal v x : ℤ))) =
      -(∑ᶠ v : HeightOneSpectrum (𝓞 K), (pVal v x : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [finsum_eq_sum _ hsum_supp]
    have hsub : hsum_supp.toFinset ⊆ hsupp.toFinset := by
      intro v hv
      rw [Set.Finite.mem_toFinset] at hv ⊢
      simp only [Function.mem_support, Function.mem_mulSupport] at hv ⊢
      have hp : pVal v x ≠ 0 := by
        intro hp0; apply hv; simp [hp0]
      have hgt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast one_lt_absNorm_prime v
      intro h1
      have hlt : (Ideal.absNorm v.asIdeal : ℝ) ^ (-(pVal v x : ℤ)) < 1 := by
        rw [zpow_neg, inv_lt_one_iff₀]; right; exact one_lt_zpow₀ hgt (by omega)
      linarith
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_subset hsub ?_ |>.trans (Finset.sum_congr rfl fun v _ => ?_)
    · intro v _ hv
      rw [Set.Finite.mem_toFinset] at hv
      simp only [Function.mem_support, not_not] at hv
      rw [hv, neg_zero]
    · rw [Real.log_zpow]
      push_cast
      ring
  linarith

/-! ### Lemma 2.3: Effective Hall Bound via `Alpoge.AbcInequalityFields` -/

theorem effective_hall_bound {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (B : ℝ), 1 ≤ B →
      ∀ (c₄ c₆ : 𝓞 K),
        c₄ ^ 3 - c₆ ^ 2 ≠ 0 →
        ‖ι ((c₄ ^ 3 - c₆ ^ 2 : 𝓞 K) : K)‖ ≤ B →
        ‖ι (c₄ : K)‖ ≤ C₁ * B ^ ((11 : ℝ) / 5) := by
  classical
  let d := Module.finrank ℚ K
  have hd_pos : 0 < d := finrank_pos_of_isQOrIQ hK
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have habc := Alpoge.AbcInequalityFields.statement.2.1 d 99 K rfl
  let C_abc : ℝ := ((2 ^ 2 ^ ((d + 3).factorial ^ 160 * (99 + 2) ^ 2) : ℕ) : ℝ)
  let K_const : ℝ := (1 + 1 / (100 : ℝ)) * (Real.log |(NumberField.discr K : ℝ)| / (d : ℝ) +
    Real.log 2 / 2) + C_abc
  let C₁ : ℝ := max 1 (Real.exp (K_const / ((19 : ℝ) / 40)))
  refine ⟨C₁, le_max_left _ _, ?_⟩
  intro B hB c₄ c₆ hΔ_ne hΔ_le
  by_cases hc4_small : ‖ι (c₄ : K)‖ ≤ B ^ ((1 : ℝ) / 3)
  · have hB_pow : B ^ ((1 : ℝ) / 3) ≤ B ^ ((11 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
    calc
      ‖ι (c₄ : K)‖ ≤ B ^ ((1 : ℝ) / 3) := hc4_small
      _ ≤ 1 * B ^ ((11 : ℝ) / 5) := by linarith
      _ ≤ C₁ * B ^ ((11 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  by_cases hc6_zero : c₆ = 0
  · subst hc6_zero
    have hnorm3 : ‖ι (c₄ : K)‖ ^ 3 ≤ B := by
      simpa using hΔ_le
    have hle1 : ‖ι (c₄ : K)‖ ≤ B ^ ((1 : ℝ) / 3) := by
      have hpos : 0 ≤ ‖ι (c₄ : K)‖ := norm_nonneg _
      have := Real.rpow_le_rpow (pow_nonneg hpos 3) hnorm3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hpos, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at this
    exact absurd hle1 hc4_small
  push Not at hc4_small
  set Δ₀ : 𝓞 K := c₄ ^ 3 - c₆ ^ 2
  have hc4_ne : c₄ ≠ 0 := by
    intro h0
    have hlt : (0 : ℝ) < B ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    simp [h0] at hc4_small
    linarith
  have hc4_norm_pos : 0 < ‖ι (c₄ : K)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff ι ι.injective).mpr (by exact_mod_cast hc4_ne))
  have hc6_norm_pos : 0 < ‖ι (c₆ : K)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff ι ι.injective).mpr (by exact_mod_cast hc6_zero))
  have hΔ_norm_pos : 0 < ‖ι (Δ₀ : K)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff ι ι.injective).mpr (by exact_mod_cast hΔ_ne))
  have hB_lt_c4_cube : B < ‖ι (c₄ : K)‖ ^ 3 := by
    have := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hc4_small (by norm_num : (0 : ℝ) < 3)
    rw [← Real.rpow_mul (by linarith), show ((1 : ℝ) / 3) * 3 = 1 by norm_num, Real.rpow_one,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    exact this
  have hΔ_lt_c4_cube : ‖ι (Δ₀ : K)‖ < ‖ι (c₄ : K)‖ ^ 3 := lt_of_le_of_lt hΔ_le hB_lt_c4_cube
  have hc6_sq_le : ‖ι (c₆ : K)‖ ^ 2 ≤ 2 * ‖ι (c₄ : K)‖ ^ 3 := by
    have heq : ι (c₆ : K) ^ 2 = ι (c₄ : K) ^ 3 - ι (Δ₀ : K) := by
      have : (c₆ : K) ^ 2 = (c₄ : K) ^ 3 - (Δ₀ : K) := by
        dsimp only [Δ₀]; push_cast; ring
      rw [← map_pow, this, map_sub, map_pow]
    calc
      ‖ι (c₆ : K)‖ ^ 2 = ‖ι (c₆ : K) ^ 2‖ := (norm_pow _ 2).symm
      _ = ‖ι (c₄ : K) ^ 3 - ι (Δ₀ : K)‖ := by rw [heq]
      _ ≤ ‖ι (c₄ : K) ^ 3‖ + ‖ι (Δ₀ : K)‖ := norm_sub_le _ _
      _ = ‖ι (c₄ : K)‖ ^ 3 + ‖ι (Δ₀ : K)‖ := by rw [norm_pow]
      _ ≤ 2 * ‖ι (c₄ : K)‖ ^ 3 := by linarith
  -- Apply `Alpoge.AbcInequalityFields` to `z = c₄^3 / Δ₀`
  let z : K := (c₄ : K) ^ 3 / (Δ₀ : K)
  have hΔK_ne : (Δ₀ : K) ≠ 0 := by exact_mod_cast hΔ_ne
  have hz_ne0 : z ≠ 0 := div_ne_zero (pow_ne_zero 3 (by exact_mod_cast hc4_ne)) hΔK_ne
  have hz_sub_one : z - 1 = (c₆ : K) ^ 2 / (Δ₀ : K) := by
    dsimp only [z]
    rw [div_sub_one hΔK_ne]
    congr 1
    dsimp only [Δ₀]; push_cast; ring
  have hz_ne1 : z ≠ 1 := by
    intro h1
    have h0 : z - 1 = 0 := sub_eq_zero.mpr h1
    rw [hz_sub_one] at h0
    exact div_ne_zero (pow_ne_zero 2 (by exact_mod_cast hc6_zero)) hΔK_ne h0
  have habc_z := habc z hz_ne0 hz_ne1
  -- Compute `absoluteLogHeight z` via `NumberField.mulHeight₁_eq`
  let kVal : HeightOneSpectrum (𝓞 K) → ℕ := fun v => min (3 * pVal v c₄) (min (2 * pVal v c₆) (pVal v Δ₀))
  have hk_eq : ∀ v : HeightOneSpectrum (𝓞 K), min (3 * pVal v c₄) (pVal v Δ₀) = kVal v := by
    intro v
    have h1 : min (pVal v (c₄ ^ 3)) (pVal v Δ₀) ≤ pVal v (c₄ ^ 3 - Δ₀) := by
      have hsub_eq : c₄ ^ 3 - Δ₀ = c₆ ^ 2 := by dsimp only [Δ₀]; ring
      exact min_pVal_le_pVal_sub v (pow_ne_zero 3 hc4_ne) hΔ_ne (by rw [hsub_eq]; exact pow_ne_zero 2 hc6_zero)
    have hsub_eq : c₄ ^ 3 - Δ₀ = c₆ ^ 2 := by dsimp only [Δ₀]; ring
    rw [hsub_eq, pVal_pow v hc4_ne 3, pVal_pow v hc6_zero 2] at h1
    dsimp only [kVal]
    omega
  have hfin_max : ∀ v : HeightOneSpectrum (𝓞 K),
      max (NumberField.FinitePlace.mk v z : ℝ) 1 =
        (Ideal.absNorm v.asIdeal : ℝ) ^ ((pVal v Δ₀ : ℤ) - (kVal v : ℤ)) := by
    intro v
    have hmk_z : (NumberField.FinitePlace.mk v z : ℝ) =
        (Ideal.absNorm v.asIdeal : ℝ) ^ ((pVal v Δ₀ : ℤ) - 3 * (pVal v c₄ : ℤ)) := by
      dsimp only [z]
      rw [map_div₀, map_pow, finitePlace_mk_coe_int v hc4_ne, finitePlace_mk_coe_int v hΔ_ne,
        ← zpow_natCast, ← zpow_mul, ← zpow_sub₀ (by exact_mod_cast ne_of_gt (lt_trans zero_lt_one (one_lt_absNorm_prime v)))]
      congr 1; ring
    rw [hmk_z]
    have hgt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast one_lt_absNorm_prime v
    have hk := hk_eq v
    by_cases hle : 3 * pVal v c₄ ≤ pVal v Δ₀
    · have hexp_nonneg : (0 : ℤ) ≤ (pVal v Δ₀ : ℤ) - 3 * (pVal v c₄ : ℤ) := by omega
      have hge1 : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ ((pVal v Δ₀ : ℤ) - 3 * (pVal v c₄ : ℤ)) :=
        one_le_zpow₀ (le_of_lt hgt) hexp_nonneg
      rw [max_eq_left hge1]
      congr 1; omega
    · have hexp_neg : (pVal v Δ₀ : ℤ) - 3 * (pVal v c₄ : ℤ) ≤ 0 := by omega
      have hle1 : (Ideal.absNorm v.asIdeal : ℝ) ^ ((pVal v Δ₀ : ℤ) - 3 * (pVal v c₄ : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (le_of_lt hgt) hexp_neg
      rw [max_eq_right hle1]
      have hdiff0 : (pVal v Δ₀ : ℤ) - (kVal v : ℤ) = 0 := by omega
      rw [hdiff0, zpow_zero]
  have hS_fin : ({v : HeightOneSpectrum (𝓞 K) | pVal v c₄ ≠ 0 ∨ pVal v c₆ ≠ 0 ∨ pVal v Δ₀ ≠ 0}).Finite :=
    (finite_support_pVal hc4_ne).union ((finite_support_pVal hc6_zero).union (finite_support_pVal hΔ_ne))
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hS_fin.toFinset
  have hlogH : Alpoge.AbcInequalityFields.AbcStatement.absoluteLogHeight z =
      3 * Real.log ‖ι (c₄ : K)‖ -
        (∑ v ∈ S, (kVal v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / (d : ℝ) := by
    unfold Alpoge.AbcInequalityFields.AbcStatement.absoluteLogHeight Height.logHeight₁
    rw [NumberField.mulHeight₁_eq]
    have hinf_prod : (∏ v : NumberField.InfinitePlace K, max (v z) 1 ^ v.mult) =
        (‖ι (c₄ : K)‖ ^ 3 / ‖ι (Δ₀ : K)‖) ^ d := by
      have hsub := subsingleton_infinitePlace hK
      have hconst : ∀ v : NumberField.InfinitePlace K, max (v z) 1 = ‖ι (c₄ : K)‖ ^ 3 / ‖ι (Δ₀ : K)‖ := by
        intro v
        have heq : v = NumberField.InfinitePlace.mk ι := Subsingleton.elim _ _
        rw [heq]
        have hvz : NumberField.InfinitePlace.mk ι z = ‖ι (c₄ : K)‖ ^ 3 / ‖ι (Δ₀ : K)‖ := by
          change ‖ι ((c₄ : K) ^ 3 / (Δ₀ : K))‖ = _
          rw [map_div₀, map_pow, norm_div, norm_pow]
        rw [hvz, max_eq_left]
        rw [le_div_iff₀ hΔ_norm_pos, one_mul]
        exact le_of_lt hΔ_lt_c4_cube
      calc
        ∏ v : NumberField.InfinitePlace K, max (v z) 1 ^ v.mult
            = ∏ v : NumberField.InfinitePlace K, (‖ι (c₄ : K)‖ ^ 3 / ‖ι (Δ₀ : K)‖) ^ v.mult :=
          Finset.prod_congr rfl fun v _ => by rw [hconst v]
        _ = (‖ι (c₄ : K)‖ ^ 3 / ‖ι (Δ₀ : K)‖) ^ ∑ v : NumberField.InfinitePlace K, v.mult :=
          Finset.prod_pow_eq_pow_sum _ _ _
        _ = (‖ι (c₄ : K)‖ ^ 3 / ‖ι (Δ₀ : K)‖) ^ d := by rw [NumberField.InfinitePlace.sum_mult_eq]
    have hfin_prod : (∏ᶠ w : NumberField.FinitePlace K, max (w z) 1) =
        ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ ((pVal v Δ₀ : ℤ) - (kVal v : ℤ)) := by
      rw [← finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm]
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
      · exact Finset.prod_congr rfl fun v _ => hfin_max v
      · intro v hv
        simp only [Function.mem_mulSupport] at hv
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hnot
        simp only [Set.mem_ofPred_eq, not_or, not_not] at hnot
        apply hv
        have h1 := hfin_max v
        have hk0 : kVal v = 0 := by dsimp only [kVal]; omega
        change max (NumberField.FinitePlace.mk v z : ℝ) 1 = 1
        rw [h1, hnot.2.2, hk0]
        simp
    rw [hinf_prod, hfin_prod]
    have h1pos : 0 < (‖ι (c₄ : K)‖ ^ 3 / ‖ι (Δ₀ : K)‖) ^ d :=
      pow_pos (div_pos (pow_pos hc4_norm_pos 3) hΔ_norm_pos) d
    have h2pos : 0 < ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ ((pVal v Δ₀ : ℤ) - (kVal v : ℤ)) :=
      Finset.prod_pos fun v _ => zpow_pos (by exact_mod_cast lt_trans zero_lt_one (one_lt_absNorm_prime v)) _
    rw [Real.log_mul (ne_of_gt h1pos) (ne_of_gt h2pos), Real.log_pow,
      Real.log_div (ne_of_gt (pow_pos hc4_norm_pos 3)) (ne_of_gt hΔ_norm_pos), Real.log_pow,
      Real.log_prod (fun v _ => ne_of_gt (zpow_pos (by exact_mod_cast lt_trans zero_lt_one (one_lt_absNorm_prime v)) _))]
    have hsum_Δ : ∑ v ∈ S, (pVal v Δ₀ : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) =
        (d : ℝ) * Real.log ‖ι (Δ₀ : K)‖ := by
      rw [← sum_pVal_log_absNorm hK ι hΔ_ne]
      symm
      refine finsum_eq_sum_of_support_subset _ ?_
      intro v hv
      simp only [Function.mem_support] at hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      right; right
      intro hp0; apply hv; simp [hp0]
    have hsum_split :
        ∑ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℝ) ^ ((pVal v Δ₀ : ℤ) - (kVal v : ℤ))) =
          (d : ℝ) * Real.log ‖ι (Δ₀ : K)‖ -
            ∑ v ∈ S, (kVal v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      rw [← hsum_Δ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Real.log_zpow]
      push_cast; ring
    rw [hsum_split]
    dsimp only [d] at hd_pos_real ⊢
    field_simp [ne_of_gt hd_pos_real]
    ring
  -- Bound `logarithmicRadical z`
  let radI : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v => if v.valuation K z ≠ 1 ∨ v.valuation K (z - 1) ≠ 1 then 1 else 0
  have hrad_eq : Alpoge.AbcInequalityFields.AbcStatement.logarithmicRadical z =
      (∑ v ∈ S, (radI v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / (d : ℝ) := by
    unfold Alpoge.AbcInequalityFields.AbcStatement.logarithmicRadical
    congr 1
    have hsupp_rad : (Function.support (fun v : HeightOneSpectrum (𝓞 K) =>
        ∑ᶠ (_ : v.valuation K z ≠ 1 ∨ v.valuation K (z - 1) ≠ 1),
          Real.log (Ideal.absNorm v.asIdeal : ℝ))) ⊆ (S : Set (HeightOneSpectrum (𝓞 K))) := by
      intro v hv
      simp only [Function.mem_support] at hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_or, not_not] at hnot
      have hval_c4 : v.valuation K (c₄ : K) = 1 := by
        change v.valuation K (algebraMap (𝓞 K) K c₄) = 1
        rw [v.valuation_of_algebraMap, v.intValuation_if_neg hc4_ne]
        change WithZero.exp (-(pVal v c₄ : ℤ)) = 1
        simp [hnot.1]
      have hval_c6 : v.valuation K (c₆ : K) = 1 := by
        change v.valuation K (algebraMap (𝓞 K) K c₆) = 1
        rw [v.valuation_of_algebraMap, v.intValuation_if_neg hc6_zero]
        change WithZero.exp (-(pVal v c₆ : ℤ)) = 1
        simp [hnot.2.1]
      have hval_Δ : v.valuation K (Δ₀ : K) = 1 := by
        change v.valuation K (algebraMap (𝓞 K) K Δ₀) = 1
        rw [v.valuation_of_algebraMap, v.intValuation_if_neg hΔ_ne]
        change WithZero.exp (-(pVal v Δ₀ : ℤ)) = 1
        simp [hnot.2.2]
      have hvz1 : v.valuation K z = 1 := by
        dsimp only [z]; rw [map_div₀, map_pow, hval_c4, hval_Δ]; simp
      have hvz2 : v.valuation K (z - 1) = 1 := by
        rw [hz_sub_one, map_div₀, map_pow, hval_c6, hval_Δ]; simp
      apply hv
      simp [hvz1, hvz2]
    rw [finsum_eq_sum_of_support_subset _ hsupp_rad]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [radI]
    by_cases hp : v.valuation K z ≠ 1 ∨ v.valuation K (z - 1) ≠ 1
    · simp [hp]
    · simp [hp]
  -- Pointwise prime inequality: `kVal v + radI v ≤ pVal v c₄ + pVal v c₆ + pVal v Δ₀`
  have hpointwise : ∀ v ∈ S, kVal v + radI v ≤ pVal v c₄ + pVal v c₆ + pVal v Δ₀ := by
    intro v _
    by_cases hk0 : kVal v = 0
    · dsimp only [radI]
      split_ifs with hp
      · by_contra hlt
        have ha0 : pVal v c₄ = 0 := by omega
        have hb0 : pVal v c₆ = 0 := by omega
        have hc0 : pVal v Δ₀ = 0 := by omega
        have hval_c4 : v.valuation K (c₄ : K) = 1 := by
          change v.valuation K (algebraMap (𝓞 K) K c₄) = 1
          rw [v.valuation_of_algebraMap, v.intValuation_if_neg hc4_ne]
          change WithZero.exp (-(pVal v c₄ : ℤ)) = 1; simp [ha0]
        have hval_c6 : v.valuation K (c₆ : K) = 1 := by
          change v.valuation K (algebraMap (𝓞 K) K c₆) = 1
          rw [v.valuation_of_algebraMap, v.intValuation_if_neg hc6_zero]
          change WithZero.exp (-(pVal v c₆ : ℤ)) = 1; simp [hb0]
        have hval_Δ : v.valuation K (Δ₀ : K) = 1 := by
          change v.valuation K (algebraMap (𝓞 K) K Δ₀) = 1
          rw [v.valuation_of_algebraMap, v.intValuation_if_neg hΔ_ne]
          change WithZero.exp (-(pVal v Δ₀ : ℤ)) = 1; simp [hc0]
        have hvz1 : v.valuation K z = 1 := by
          dsimp only [z]; rw [map_div₀, map_pow, hval_c4, hval_Δ]; simp
        have hvz2 : v.valuation K (z - 1) = 1 := by
          rw [hz_sub_one, map_div₀, map_pow, hval_c6, hval_Δ]; simp
        exact hp.elim (fun h => h hvz1) (fun h => h hvz2)
      · omega
    · have hrad_le1 : radI v ≤ 1 := by dsimp only [radI]; split_ifs <;> omega
      dsimp only [kVal] at hk0 ⊢
      omega
  -- Combine sums
  have hsum_ineq :
      (∑ v ∈ S, (kVal v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / (d : ℝ) +
        (1 + 1 / (100 : ℝ)) *
          ((∑ v ∈ S, (radI v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / (d : ℝ)) ≤
        (1 + 1 / (100 : ℝ)) * (Real.log ‖ι (c₄ : K)‖ + Real.log ‖ι (c₆ : K)‖ + Real.log ‖ι (Δ₀ : K)‖) := by
    have hsum_c4 : (∑ v ∈ S, (pVal v c₄ : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
        (d : ℝ) * Real.log ‖ι (c₄ : K)‖ := by
      rw [← sum_pVal_log_absNorm hK ι hc4_ne]
      symm
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      simp only [Function.mem_support] at hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      left; intro hp0; apply hv; simp [hp0]
    have hsum_c6 : (∑ v ∈ S, (pVal v c₆ : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
        (d : ℝ) * Real.log ‖ι (c₆ : K)‖ := by
      rw [← sum_pVal_log_absNorm hK ι hc6_zero]
      symm
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      simp only [Function.mem_support] at hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      right; left; intro hp0; apply hv; simp [hp0]
    have hsum_Δ : (∑ v ∈ S, (pVal v Δ₀ : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
        (d : ℝ) * Real.log ‖ι (Δ₀ : K)‖ := by
      rw [← sum_pVal_log_absNorm hK ι hΔ_ne]
      symm
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      simp only [Function.mem_support] at hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      right; right; intro hp0; apply hv; simp [hp0]
    have hsum_pt :
        ∑ v ∈ S, ((kVal v : ℝ) + (1 + 1 / (100 : ℝ)) * (radI v : ℝ)) *
            Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
          ∑ v ∈ S, (1 + 1 / (100 : ℝ)) *
            (((pVal v c₄ : ℝ) + (pVal v c₆ : ℝ) + (pVal v Δ₀ : ℝ)) *
              Real.log (Ideal.absNorm v.asIdeal : ℝ)) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hlog_pos := log_absNorm_prime_pos v
      have hpt : (kVal v : ℝ) + (radI v : ℝ) ≤ (pVal v c₄ : ℝ) + (pVal v c₆ : ℝ) + (pVal v Δ₀ : ℝ) := by
        exact_mod_cast hpointwise v hv
      have hk_nonneg : (0 : ℝ) ≤ (kVal v : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hlhs :
        (∑ v ∈ S, (kVal v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / (d : ℝ) +
          (1 + 1 / (100 : ℝ)) *
            ((∑ v ∈ S, (radI v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / (d : ℝ)) =
        (∑ v ∈ S, ((kVal v : ℝ) + (1 + 1 / (100 : ℝ)) * (radI v : ℝ)) *
            Real.log (Ideal.absNorm v.asIdeal : ℝ)) / (d : ℝ) := by
      rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ => by ring
    have hrhs :
        (1 + 1 / (100 : ℝ)) * (Real.log ‖ι (c₄ : K)‖ + Real.log ‖ι (c₆ : K)‖ + Real.log ‖ι (Δ₀ : K)‖) =
        (∑ v ∈ S, (1 + 1 / (100 : ℝ)) *
          (((pVal v c₄ : ℝ) + (pVal v c₆ : ℝ) + (pVal v Δ₀ : ℝ)) *
            Real.log (Ideal.absNorm v.asIdeal : ℝ))) / (d : ℝ) := by
      rw [← Finset.mul_sum]
      have h3 : ∑ v ∈ S, ((pVal v c₄ : ℝ) + (pVal v c₆ : ℝ) + (pVal v Δ₀ : ℝ)) *
          Real.log (Ideal.absNorm v.asIdeal : ℝ) =
          (d : ℝ) * (Real.log ‖ι (c₄ : K)‖ + Real.log ‖ι (c₆ : K)‖ + Real.log ‖ι (Δ₀ : K)‖) := by
        have : ∑ v ∈ S, ((pVal v c₄ : ℝ) + (pVal v c₆ : ℝ) + (pVal v Δ₀ : ℝ)) *
            Real.log (Ideal.absNorm v.asIdeal : ℝ) =
            (∑ v ∈ S, (pVal v c₄ : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) +
            (∑ v ∈ S, (pVal v c₆ : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) +
            (∑ v ∈ S, (pVal v Δ₀ : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) := by
          simp only [add_mul, Finset.sum_add_distrib]
        rw [this, hsum_c4, hsum_c6, hsum_Δ]; ring
      rw [h3]
      field_simp [ne_of_gt hd_pos_real]
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hsum_pt (le_of_lt hd_pos_real)
  -- Substitute log bounds for `c₆` and `Δ₀`
  have hlog_c6 : Real.log ‖ι (c₆ : K)‖ ≤ (3 / 2 : ℝ) * Real.log ‖ι (c₄ : K)‖ + Real.log 2 / 2 := by
    have hlog2 := Real.log_le_log (pow_pos hc6_norm_pos 2) hc6_sq_le
    rw [Real.log_pow, Real.log_mul two_ne_zero (ne_of_gt (pow_pos hc4_norm_pos 3)),
      Real.log_pow] at hlog2
    push_cast at hlog2
    linarith
  have hlog_Δ : Real.log ‖ι (Δ₀ : K)‖ ≤ Real.log B := Real.log_le_log hΔ_norm_pos hΔ_le
  have h100 : (1 : ℝ) / ((99 : ℕ) + 1 : ℝ) = 1 / 100 := by norm_num
  rw [hlogH, hrad_eq, h100] at habc_z
  have hlog_main : ((19 : ℝ) / 40) * Real.log ‖ι (c₄ : K)‖ ≤
      (1 + 1 / (100 : ℝ)) * Real.log B + K_const := by
    dsimp only [K_const, C_abc] at *
    nlinarith
  have hlog_B_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlog_final : Real.log ‖ι (c₄ : K)‖ ≤
      K_const / ((19 : ℝ) / 40) + ((11 : ℝ) / 5) * Real.log B := by
    have h1 : (1 + 1 / (100 : ℝ)) / ((19 : ℝ) / 40) ≤ (11 : ℝ) / 5 := by norm_num
    nlinarith
  calc
    ‖ι (c₄ : K)‖ = Real.exp (Real.log ‖ι (c₄ : K)‖) := (Real.exp_log hc4_norm_pos).symm
    _ ≤ Real.exp (K_const / ((19 : ℝ) / 40) + ((11 : ℝ) / 5) * Real.log B) :=
      Real.exp_le_exp.mpr hlog_final
    _ = Real.exp (K_const / ((19 : ℝ) / 40)) * Real.exp (((11 : ℝ) / 5) * Real.log B) :=
      Real.exp_add _ _
    _ = Real.exp (K_const / ((19 : ℝ) / 40)) * B ^ ((11 : ℝ) / 5) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < B), mul_comm (Real.log B)]
    _ ≤ C₁ * B ^ ((11 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)

end Faye261207466
