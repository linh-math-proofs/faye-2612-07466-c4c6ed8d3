module

public import Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Faye261207466

open scoped NumberField
open MeasureTheory

/-! ### Basic properties of `ℚ` and imaginary quadratic fields -/

lemma finrank_eq_one_or_two {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) :
    Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 2 := by
  rcases hK with h1 | ⟨h2, _⟩
  · exact Or.inl h1
  · exact Or.inr h2

lemma finrank_pos_of_isQOrIQ {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) : 0 < Module.finrank ℚ K := by
  rcases finrank_eq_one_or_two hK with h | h <;> omega

lemma card_infinitePlace_eq_one {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) :
    Fintype.card (NumberField.InfinitePlace K) = 1 := by
  have hcard := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
  have hrank := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  rcases hK with h1 | ⟨h2, hr⟩ <;> omega

lemma subsingleton_infinitePlace {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) :
    Subsingleton (NumberField.InfinitePlace K) :=
  Fintype.card_le_one_iff_subsingleton.mp (by rw [card_infinitePlace_eq_one hK])

lemma norm_embedding_eq {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι φ : K →+* ℂ) (x : K) :
    ‖φ x‖ = ‖ι x‖ := by
  have := subsingleton_infinitePlace hK
  have heq : NumberField.InfinitePlace.mk φ = NumberField.InfinitePlace.mk ι :=
    Subsingleton.elim _ _
  exact congrArg (fun v : NumberField.InfinitePlace K => v x) heq

lemma im_eq_zero_of_finrank_one {K : Type} [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) (ι : K →+* ℂ) (x : K) :
    (ι x).im = 0 := by
  have hspan : (algebraMap ℚ K).range = ⊤ := by
    have hle : Module.finrank ℚ (LinearMap.range (Algebra.linearMap ℚ K)) = 1 := by
      rw [LinearMap.finrank_range_of_inj (RingHom.injective (algebraMap ℚ K)), Module.finrank_self]
    have htop := Submodule.eq_top_of_finrank_eq (hle.trans h1.symm)
    ext y
    constructor
    · intro _; trivial
    · intro _
      have hy : y ∈ LinearMap.range (Algebra.linearMap ℚ K) := by rw [htop]; trivial
      rcases hy with ⟨q, rfl⟩
      exact ⟨q, rfl⟩
  have hx : x ∈ (algebraMap ℚ K).range := by rw [hspan]; trivial
  rcases hx with ⟨q, rfl⟩
  have hcomp : ι (algebraMap ℚ K q) = (q : ℂ) := map_ratCast ι q
  rw [hcomp]
  simp

lemma norm_pow_finrank_eq_abs_norm {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) (x : K) :
    ‖ι x‖ ^ Module.finrank ℚ K = |(Algebra.norm ℚ x : ℝ)| := by
  have hprod := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K) (E := ℂ) x
  have hnorm_prod : ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ =
      ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ := by
    rw [hprod, norm_prod]
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = Module.finrank ℚ K := by
    simp
  have hconst : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ = ‖ι x‖ := fun σ =>
    norm_embedding_eq hK ι σ.toRingHom x
  have hrhs : ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ = ‖ι x‖ ^ Module.finrank ℚ K := by
    rw [Finset.prod_congr rfl (fun σ _ => hconst σ), Finset.prod_const, Finset.card_univ, hcard]
  rw [← hrhs, ← hnorm_prod]
  simp

lemma norm_pow_finrank_eq_absNorm_span {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) (z : 𝓞 K) :
    ‖ι (z : K)‖ ^ Module.finrank ℚ K = (Ideal.absNorm (Ideal.span ({z} : Set (𝓞 K))) : ℝ) := by
  rw [norm_pow_finrank_eq_abs_norm hK ι (z : K), Ideal.absNorm_span_singleton]
  have hcoe : (Algebra.norm ℚ (z : K) : ℚ) = ((Algebra.norm ℤ z : ℤ) : ℚ) :=
    (Algebra.coe_norm_int z).symm
  rw [hcoe]
  rw [show (((Algebra.norm ℤ z : ℤ) : ℚ) : ℝ) = ((Algebra.norm ℤ z : ℤ) : ℝ) by norm_cast]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma one_le_norm_of_ne_zero {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) {z : 𝓞 K} (hz : z ≠ 0) :
    1 ≤ ‖ι (z : K)‖ := by
  have hpos : 0 < Ideal.absNorm (Ideal.span ({z} : Set (𝓞 K))) := by
    refine Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ?_)
    exact mt Ideal.span_singleton_eq_bot.mp hz
  have hpow : (1 : ℝ) ≤ ‖ι (z : K)‖ ^ Module.finrank ℚ K := by
    rw [norm_pow_finrank_eq_absNorm_span hK ι z]
    exact_mod_cast hpos
  by_contra hlt
  push Not at hlt
  have hpow_lt : ‖ι (z : K)‖ ^ Module.finrank ℚ K < 1 :=
    pow_lt_one₀ (norm_nonneg _) hlt (ne_of_gt (finrank_pos_of_isQOrIQ hK))
  linarith

lemma absNorm_le_norm_pow_of_mem {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) {I : Ideal (𝓞 K)} {z : 𝓞 K}
    (hz : z ∈ I) (hz0 : z ≠ 0) :
    (Ideal.absNorm I : ℝ) ≤ ‖ι (z : K)‖ ^ Module.finrank ℚ K := by
  rw [norm_pow_finrank_eq_absNorm_span hK ι z]
  have hdvd : I ∣ Ideal.span ({z} : Set (𝓞 K)) :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz))
  have hne : Ideal.span ({z} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hz0
  have hpos : 0 < Ideal.absNorm (Ideal.span ({z} : Set (𝓞 K))) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne)
  have hndvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span ({z} : Set (𝓞 K))) := by
    rcases hdvd with ⟨J, hJ⟩
    rw [hJ, map_mul]
    exact dvd_mul_right _ _
  exact_mod_cast Nat.le_of_dvd hpos hndvd

/-! ### Packing Lemma in `ℝ`, `ℂ`, and `K_∞` (Faye Lemma 2.1) -/

lemma packing_real {S : Finset ℝ} {c R lam : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    (hmem : ∀ x ∈ S, |x - c| ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → lam ≤ |x - y|) :
    (S.card : ℝ) ≤ 2 * R / lam + 1 := by
  let r : ℝ := lam / 2
  have hr : 0 < r := half_pos hlam
  have hdisj : Set.PairwiseDisjoint (S : Set ℝ) (fun x => Metric.ball x r) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    simp only [Metric.mem_ball, Real.dist_eq] at hzx hzy
    have h1 := hsep x hx y hy hxy
    have htri : |x - y| ≤ |x - z| + |z - y| := by
      have : x - y = (x - z) + (z - y) := by ring
      rw [this]
      exact abs_add_le _ _
    rw [abs_sub_comm x z] at htri
    dsimp only [r] at hzx hzy
    linarith
  have hsub : (⋃ x ∈ (S : Set ℝ), Metric.ball x r) ⊆ Metric.ball c (R + r) := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_ball, Real.dist_eq] at hz ⊢
    rcases hz with ⟨x, hx, hzx⟩
    have hxR := hmem x hx
    have htri : |z - c| ≤ |z - x| + |x - c| := by
      have : z - c = (z - x) + (x - c) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have hmeas : ∑ x ∈ S, volume (Metric.ball x r) ≤ volume (Metric.ball c (R + r)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hsub
  simp only [Real.volume_ball, Finset.sum_const, nsmul_eq_mul] at hmeas
  have h1 : ENNReal.ofReal ((S.card : ℝ) * (2 * r)) ≤ ENNReal.ofReal (2 * (R + r)) := by
    simpa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using hmeas
  have h2 : (S.card : ℝ) * (2 * r) ≤ 2 * (R + r) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have h3 : (S.card : ℝ) * lam ≤ 2 * R + lam := by
    dsimp only [r] at h2
    linarith
  have hdiv : (S.card : ℝ) ≤ (2 * R + lam) / lam := by
    rw [le_div_iff₀ hlam]
    exact h3
  calc
    (S.card : ℝ) ≤ (2 * R + lam) / lam := hdiv
    _ = 2 * R / lam + 1 := by field_simp [ne_of_gt hlam]

lemma packing_complex {S : Finset ℂ} {c : ℂ} {R lam : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    (hmem : ∀ x ∈ S, ‖x - c‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → lam ≤ ‖x - y‖) :
    (S.card : ℝ) ≤ (2 * R / lam + 1) ^ 2 := by
  let r : ℝ := lam / 2
  have hr : 0 < r := half_pos hlam
  have hdisj : Set.PairwiseDisjoint (S : Set ℂ) (fun x => Metric.ball x r) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    simp only [Metric.mem_ball, dist_eq_norm] at hzx hzy
    have h1 := hsep x hx y hy hxy
    have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      have : x - y = (x - z) + (z - y) := by ring
      rw [this]
      exact norm_add_le _ _
    rw [norm_sub_rev x z] at htri
    dsimp only [r] at hzx hzy
    linarith
  have hsub : (⋃ x ∈ (S : Set ℂ), Metric.ball x r) ⊆ Metric.ball c (R + r) := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_ball, dist_eq_norm] at hz ⊢
    rcases hz with ⟨x, hx, hzx⟩
    have hxR := hmem x hx
    have htri : ‖z - c‖ ≤ ‖z - x‖ + ‖x - c‖ := by
      have : z - c = (z - x) + (x - c) := by ring
      rw [this]
      exact norm_add_le _ _
    linarith
  have hmeas : ∑ x ∈ S, volume (Metric.ball x r) ≤ volume (Metric.ball c (R + r)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hsub
  simp only [Complex.volume_ball, Finset.sum_const, nsmul_eq_mul] at hmeas
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : ENNReal.ofReal ((S.card : ℝ) * (r ^ 2 * Real.pi)) ≤
      ENNReal.ofReal ((R + r) ^ 2 * Real.pi) := by
    have hlhs : (S.card : ENNReal) * (ENNReal.ofReal r ^ 2 * ↑NNReal.pi) =
        ENNReal.ofReal ((S.card : ℝ) * (r ^ 2 * Real.pi)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (le_of_lt hr),
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hrhs : ENNReal.ofReal (R + r) ^ 2 * ↑NNReal.pi =
        ENNReal.ofReal ((R + r) ^ 2 * Real.pi) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity)]
    rwa [hlhs, hrhs] at hmeas
  have h2 : (S.card : ℝ) * (r ^ 2 * Real.pi) ≤ (R + r) ^ 2 * Real.pi :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have h3 : (S.card : ℝ) * r ^ 2 ≤ (R + r) ^ 2 := by
    nlinarith [hpi_pos]
  have hdiv : (S.card : ℝ) ≤ ((R + r) / r) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos hr 2)]
    exact h3
  have hratio : (R + r) / r = 2 * R / lam + 1 := by
    dsimp only [r]
    field_simp [ne_of_gt hlam]
  rwa [hratio] at hdiv

lemma packing_K {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {S : Finset K} {c : ℂ} {R lam : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R)
    (hmem : ∀ x ∈ S, ‖ι x - c‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → lam ≤ ‖ι (x - y)‖) :
    (S.card : ℝ) ≤ (2 * R / lam + 1) ^ Module.finrank ℚ K := by
  classical
  rcases finrank_eq_one_or_two hK with h1 | h2
  · rw [h1, pow_one]
    let f : K → ℝ := fun x => (ι x).re
    have hf_inj : Function.Injective f := by
      intro x y hxy
      apply ι.injective
      apply Complex.ext
      · exact hxy
      · rw [im_eq_zero_of_finrank_one h1 ι x, im_eq_zero_of_finrank_one h1 ι y]
    have hcard : S.card = (S.image f).card := (Finset.card_image_of_injective S hf_inj).symm
    rw [hcard]
    refine packing_real (c := c.re) hlam hR ?_ ?_
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      have hre : |f x - c.re| = |(ι x - c).re| := rfl
      rw [hre]
      exact (Complex.abs_re_le_norm (ι x - c)).trans (hmem x hx)
    · intro r₁ hr₁ r₂ hr₂ hne
      rcases Finset.mem_image.mp hr₁ with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h => hne (congrArg f h)
      have hnorm : ‖ι (x - y)‖ = |f x - f y| := by
        rw [map_sub]
        have him : (ι x - ι y).im = 0 := by
          simp [im_eq_zero_of_finrank_one h1 ι x, im_eq_zero_of_finrank_one h1 ι y]
        rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
          Real.sqrt_sq_eq_abs]
        rfl
      rw [← hnorm]
      exact hsep x hx y hy hxy
  · rw [h2]
    have hcard : S.card = (S.image ι).card := (Finset.card_image_of_injective S ι.injective).symm
    rw [hcard]
    refine packing_complex (c := c) hlam hR ?_ ?_
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact hmem x hx
    · intro z₁ hz₁ z₂ hz₂ hne
      rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h => hne (congrArg ι h)
      rw [← map_sub]
      exact hsep x hx y hy hxy

/-! ### Ball counts and `formsCount` bounds -/

def ballSet {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (X : ℝ) : Set (𝓞 K) :=
  {z : 𝓞 K | ‖ι (z : K)‖ ≤ X}

lemma ballSet_finite {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) (X : ℝ) :
    (ballSet ι X).Finite := by
  have hfin : ({x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ X}).Finite :=
    NumberField.Embeddings.finite_of_norm_le (K := K) (A := ℂ) X
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro z hz
  refine ⟨z.2, fun φ => ?_⟩
  rw [norm_embedding_eq hK ι φ (z : K)]
  exact hz

lemma formsSet_eq_pi {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (n : ℕ) (X : ℝ) :
    formsSet ι n X = Set.univ.pi (fun _ : Fin (n + 1) => ballSet ι X) := by
  ext a
  simp only [formsSet, formHeight, ballSet, Set.mem_ofPred_eq, Finset.sup'_le_iff, Finset.mem_univ,
    forall_const, Set.mem_pi, Set.mem_univ]

lemma formsSet_finite {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) (n : ℕ) (X : ℝ) :
    (formsSet ι n X).Finite := by
  rw [formsSet_eq_pi]
  exact Set.Finite.pi (fun _ => ballSet_finite hK ι X)

lemma formsCount_eq_ballCount_pow {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) (n : ℕ) (X : ℝ) :
    formsCount ι n X = (ballSet ι X).ncard ^ (n + 1) := by
  classical
  unfold formsCount
  rw [formsSet_eq_pi]
  have hBfin := ballSet_finite hK ι X
  have hset : Set.univ.pi (fun _ : Fin (n + 1) => ballSet ι X) =
      ((Fintype.piFinset (fun _ : Fin (n + 1) => hBfin.toFinset) :
        Finset (Fin (n + 1) → 𝓞 K)) : Set (Fin (n + 1) → 𝓞 K)) := by
    ext a
    simp
  rw [hset, Set.ncard_coe_finset, Fintype.card_piFinset_const, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset]

lemma ballCount_le {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) {X : ℝ} (hX : 0 ≤ X) :
    ((ballSet ι X).ncard : ℝ) ≤ (2 * X + 1) ^ Module.finrank ℚ K := by
  classical
  have hfin := ballSet_finite hK ι X
  let S : Finset K := hfin.toFinset.image (fun z : 𝓞 K => (z : K))
  have hcard : (ballSet ι X).ncard = S.card := by
    rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]
    exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
  rw [hcard]
  have hpack := packing_K hK ι (S := S) (c := 0) (R := X) (lam := 1) zero_lt_one hX
    (by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      have hz' : z ∈ ballSet ι X := hfin.mem_toFinset.mp hz
      simpa [ballSet] using hz')
    (by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨zx, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨zy, _, rfl⟩
      have hne : zx - zy ≠ 0 := sub_ne_zero.mpr (fun h => hxy (congrArg Subtype.val h))
      simpa using one_le_norm_of_ne_zero hK ι hne)
  simpa using hpack

lemma ballCount_le_three_pow {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) {X : ℝ} (hX : 1 ≤ X) :
    ((ballSet ι X).ncard : ℝ) ≤ (3 * X) ^ Module.finrank ℚ K := by
  calc
    ((ballSet ι X).ncard : ℝ) ≤ (2 * X + 1) ^ Module.finrank ℚ K :=
      ballCount_le hK ι (by linarith)
    _ ≤ (3 * X) ^ Module.finrank ℚ K :=
      pow_le_pow_left₀ (by linarith) (by linarith) _

lemma exists_ballCount_ge {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) :
    ∃ b : ℝ, 0 < b ∧ ∀ X : ℝ, 1 ≤ X → b * X ^ Module.finrank ℚ K ≤ ((ballSet ι X).ncard : ℝ) := by
  classical
  let b_int := NumberField.RingOfIntegers.basis K
  let Idx := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hcard_idx : Fintype.card Idx = Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_basis b_int, NumberField.RingOfIntegers.rank]
  let M : ℝ := (∑ i : Idx, ‖ι (b_int i : K)‖) + 1
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ i : Idx, ‖ι (b_int i : K)‖ :=
      Finset.sum_nonneg (fun i _ => norm_nonneg _)
    linarith
  refine ⟨(1 / (2 * M)) ^ Module.finrank ℚ K, by positivity, ?_⟩
  intro X hX
  let m : ℕ := Nat.floor (X / M)
  let box : Finset (Idx → ℤ) :=
    Fintype.piFinset (fun _ : Idx => Finset.Icc (0 : ℤ) (m : ℤ))
  let φ : (Idx → ℤ) → 𝓞 K := fun c => ∑ i : Idx, c i • b_int i
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ h
    have h0 : ∑ i : Idx, (c₁ i - c₂ i) • b_int i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h
    have hli := (Fintype.linearIndependent_iff.mp b_int.linearIndependent) (fun i => c₁ i - c₂ i) h0
    funext i
    exact sub_eq_zero.mp (hli i)
  have hsub : (box.image φ : Set (𝓞 K)) ⊆ ballSet ι X := by
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨c, hc, rfl⟩
    change ‖ι ((∑ i : Idx, c i • b_int i : 𝓞 K) : K)‖ ≤ X
    have hmap : ι ((∑ i : Idx, c i • b_int i : 𝓞 K) : K) =
        ∑ i : Idx, (c i : ℂ) * ι (b_int i : K) := by
      simp [map_sum, zsmul_eq_mul]
    rw [hmap]
    calc
      ‖∑ i : Idx, (c i : ℂ) * ι (b_int i : K)‖
          ≤ ∑ i : Idx, ‖(c i : ℂ) * ι (b_int i : K)‖ := norm_sum_le _ _
      _ = ∑ i : Idx, |(c i : ℝ)| * ‖ι (b_int i : K)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_intCast]
      _ ≤ ∑ i : Idx, (X / M) * ‖ι (b_int i : K)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hci : c i ∈ Finset.Icc (0 : ℤ) (m : ℤ) := (Fintype.mem_piFinset.mp hc) i
        rw [Finset.mem_Icc] at hci
        have habs : |(c i : ℝ)| ≤ (m : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast hci.1)]
          exact_mod_cast hci.2
        have hmle : (m : ℝ) ≤ X / M := Nat.floor_le (by positivity)
        exact mul_le_mul_of_nonneg_right (habs.trans hmle) (norm_nonneg _)
      _ = (X / M) * ∑ i : Idx, ‖ι (b_int i : K)‖ := by rw [← Finset.mul_sum]
      _ ≤ (X / M) * M := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp only [M]; linarith
      _ = X := div_mul_cancel₀ X (ne_of_gt hM_pos)
  have hcard_box : box.card = (m + 1) ^ Module.finrank ℚ K := by
    dsimp only [box]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_idx]
    congr 1
    simp only [Int.card_Icc, sub_zero]
    omega
  have hcard_le : ((m + 1 : ℕ) : ℝ) ^ Module.finrank ℚ K ≤ ((ballSet ι X).ncard : ℝ) := by
    have h1 : (box.image φ).card ≤ (ballSet ι X).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (ballSet_finite hK ι X)
    rw [Finset.card_image_of_injective _ hφ_inj, hcard_box] at h1
    exact_mod_cast h1
  have hm_ge : X / (2 * M) ≤ (m : ℝ) + 1 := by
    have hlt := Nat.lt_floor_add_one (X / M)
    have : X / (2 * M) ≤ X / M := by
      have : (0 : ℝ) ≤ X / M := by positivity
      calc X / (2 * M) = (X / M) / 2 := by rw [div_div, mul_comm]
        _ ≤ X / M := half_le_self this
    linarith
  calc
    (1 / (2 * M)) ^ Module.finrank ℚ K * X ^ Module.finrank ℚ K
        = (X / (2 * M)) ^ Module.finrank ℚ K := by rw [← mul_pow]; congr 1; ring
    _ ≤ ((m : ℝ) + 1) ^ Module.finrank ℚ K :=
      pow_le_pow_left₀ (by positivity) hm_ge _
    _ = ((m + 1 : ℕ) : ℝ) ^ Module.finrank ℚ K := by push_cast; rfl
    _ ≤ ((ballSet ι X).ncard : ℝ) := hcard_le

lemma exists_formsCount_ge {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 1 ≤ X →
      c * X ^ (Module.finrank ℚ K * (n + 1)) ≤ (formsCount ι n X : ℝ) := by
  obtain ⟨b, hb_pos, hb⟩ := exists_ballCount_ge hK ι
  refine ⟨b ^ (n + 1), pow_pos hb_pos _, ?_⟩
  intro X hX
  rw [formsCount_eq_ballCount_pow hK ι n X, Nat.cast_pow]
  calc
    b ^ (n + 1) * X ^ (Module.finrank ℚ K * (n + 1))
        = (b * X ^ Module.finrank ℚ K) ^ (n + 1) := by rw [mul_pow, pow_mul]
    _ ≤ ((ballSet ι X).ncard : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (hb X hX) (n + 1)

end Faye261207466
