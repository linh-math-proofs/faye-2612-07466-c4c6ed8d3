module

public import RingHelpers
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

@[expose] public section

namespace Faye261207466

open scoped NumberField
open IsDedekindDomain UniqueFactorizationMonoid

/-! ### Section 1: Ideal Packing and Class-Group Representatives -/

lemma packing_ideal_coset {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (r₀ : 𝓞 K) (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    let lam : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / (Module.finrank ℚ K : ℝ))
    ({z : 𝓞 K | ‖ι (z : K) - c‖ ≤ R ∧ z - r₀ ∈ I}).Finite ∧
    (({z : 𝓞 K | ‖ι (z : K) - c‖ ≤ R ∧ z - r₀ ∈ I}).ncard : ℝ) ≤
      (2 * R / lam + 1) ^ Module.finrank ℚ K := by
  classical
  intro lam
  have hd_pos : 0 < Module.finrank ℚ K := finrank_pos_of_isQOrIQ hK
  have hd_pos_r : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd_pos
  have hNI_pos : 0 < Ideal.absNorm I :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by exact_mod_cast hNI_pos) _
  have hfin : ({z : 𝓞 K | ‖ι (z : K) - c‖ ≤ R ∧ z - r₀ ∈ I}).Finite := by
    refine (ballSet_finite hK ι (R + ‖c‖)).subset ?_
    intro z hz
    change ‖ι (z : K)‖ ≤ R + ‖c‖
    have htri := norm_add_le (ι (z : K) - c) c
    simp only [sub_add_cancel] at htri
    linarith [hz.1]
  refine ⟨hfin, ?_⟩
  let S : Finset K := hfin.toFinset.image (fun z : 𝓞 K => (z : K))
  have hcard : ({z : 𝓞 K | ‖ι (z : K) - c‖ ≤ R ∧ z - r₀ ∈ I}).ncard = S.card := by
    rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]
    exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
  rw [hcard]
  refine packing_K hK ι (S := S) (c := c) (R := R) (lam := lam) hlam_pos hR ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact (hfin.mem_toFinset.mp hz).1
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨zx, hzx, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨zy, hzy, rfl⟩
    have hmem_x := (hfin.mem_toFinset.mp hzx).2
    have hmem_y := (hfin.mem_toFinset.mp hzy).2
    have hdiff_mem : zx - zy ∈ I := by
      have : zx - zy = (zx - r₀) - (zy - r₀) := by ring
      rw [this]; exact Ideal.sub_mem I hmem_x hmem_y
    have hdiff_ne : zx - zy ≠ 0 := sub_ne_zero.mpr (fun h => hxy (congrArg Subtype.val h))
    have hpow := absNorm_le_norm_pow_of_mem hK ι hdiff_mem hdiff_ne
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hpow (by positivity : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ))
    rw [← Real.rpow_natCast ‖ι ((zx - zy : 𝓞 K) : K)‖, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel (ne_of_gt hd_pos_r), Real.rpow_one] at h1
    simpa only [AddSubgroupClass.coe_sub, map_sub] using h1

/-- Ideal class representatives for `𝓞 K`: finitely many nonzero integral ideals `a i` covering
every class in `ClassGroup (𝓞 K)`. -/
lemma exists_class_reps {K : Type} [Field K] [NumberField K] :
    ∃ (hK_num : ℕ) (a : Fin hK_num → Ideal (𝓞 K)) (M : ℕ),
      0 < hK_num ∧ 1 ≤ M ∧
      (∀ i, a i ≠ ⊥ ∧ Ideal.absNorm (a i) ≤ M) ∧
      (∀ (I : Ideal (𝓞 K)), I ≠ ⊥ →
        ∃ (i : Fin hK_num) (x y : 𝓞 K), x ≠ 0 ∧ y ≠ 0 ∧
          Ideal.span ({x} : Set (𝓞 K)) * I = Ideal.span ({y} : Set (𝓞 K)) * a i) ∧
      (∀ (I : Ideal (𝓞 K)), I ≠ ⊥ →
        ∃ (i : Fin hK_num) (z : 𝓞 K), z ≠ 0 ∧ I * a i = Ideal.span ({z} : Set (𝓞 K))) := by
  classical
  let e := Fintype.equivFin (ClassGroup (𝓞 K))
  let hK_num := Fintype.card (ClassGroup (𝓞 K))
  have hh_pos : 0 < hK_num := Fintype.card_pos_iff.mpr ⟨1⟩
  choose I_nz hI_eq using (ClassGroup.mk0_surjective (R := 𝓞 K))
  let a : Fin hK_num → Ideal (𝓞 K) := fun i => (I_nz (e.symm i)).1
  let M : ℕ := max 1 (Finset.univ.sup (fun i : Fin hK_num => Ideal.absNorm (a i)))
  refine ⟨hK_num, a, M, hh_pos, le_max_left _ _, ?_, ?_, ?_⟩
  · intro i
    refine ⟨nonZeroDivisors.ne_zero (I_nz (e.symm i)).2, ?_⟩
    exact le_trans (Finset.le_sup (f := fun j : Fin hK_num => Ideal.absNorm (a j)) (Finset.mem_univ i))
      (le_max_right _ _)
  · intro I hI
    let I0 : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
    let i : Fin hK_num := e (ClassGroup.mk0 I0)
    have hcls : ClassGroup.mk0 I0 = ClassGroup.mk0 (I_nz (e.symm i)) := by
      rw [hI_eq, Equiv.symm_apply_apply]
    obtain ⟨x, y, hx, hy, hmul⟩ := ClassGroup.mk0_eq_mk0_iff.mp hcls
    exact ⟨i, x, y, hx, hy, hmul⟩
  · intro I hI
    let I0 : nonZeroDivisors (Ideal (𝓞 K)) := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
    let i : Fin hK_num := e ((ClassGroup.mk0 I0)⁻¹)
    have hcls : ClassGroup.mk0 (I0 * I_nz (e.symm i)) = 1 := by
      rw [map_mul, hI_eq, Equiv.symm_apply_apply, mul_inv_cancel]
    have hprinc := (ClassGroup.mk0_eq_one_iff (I0 * I_nz (e.symm i)).2).mp hcls
    rcases hprinc with ⟨⟨z, hz⟩⟩
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hbot : I * a i = ⊥ := by
        change (I0 * I_nz (e.symm i)).1 = ⊥
        simp [hz, hz0]
      exact mul_ne_zero hI (nonZeroDivisors.ne_zero (I_nz (e.symm i)).2) hbot
    exact ⟨i, z, hz_ne, hz⟩

/-- Scaling a nonzero pair `(u₀, v₀) ∈ (𝓞 K)²` into a fixed class representative `a i` with
factor `|β| ≤ M^(1/d)`. -/
lemma scale_pair_to_class_rep {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hmul : Ideal.span ({x} : Set (𝓞 K)) * I = Ideal.span ({y} : Set (𝓞 K)) * J)
    {u₀ v₀ : 𝓞 K} (hspan : Ideal.span ({u₀, v₀} : Set (𝓞 K)) = I) :
    ∃ (u v : 𝓞 K),
      Ideal.span ({u, v} : Set (𝓞 K)) = J ∧
      (u : K) = ((x : K) / (y : K)) * (u₀ : K) ∧
      (v : K) = ((x : K) / (y : K)) * (v₀ : K) ∧
      ‖ι ((x : K) / (y : K))‖ ≤ (Ideal.absNorm J : ℝ) ^ ((1 : ℝ) / (Module.finrank ℚ K : ℝ)) := by
  have hyK : (y : K) ≠ 0 := by exact_mod_cast hy
  have hmem_div : ∀ w ∈ I, ∃ w' : 𝓞 K, y * w' = x * w := by
    intro w hw
    have hxw : x * w ∈ Ideal.span ({x} : Set (𝓞 K)) * I :=
      Ideal.mul_mem_mul (Ideal.subset_span rfl) hw
    rw [hmul] at hxw
    have hle : Ideal.span ({y} : Set (𝓞 K)) * J ≤ Ideal.span ({y} : Set (𝓞 K)) :=
      Ideal.mul_le_left
    have hyw : x * w ∈ Ideal.span ({y} : Set (𝓞 K)) := hle hxw
    rw [Ideal.mem_span_singleton] at hyw
    rcases hyw with ⟨w', hw'⟩
    exact ⟨w', hw'.symm⟩
  have hu0I : u₀ ∈ I := hspan ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hv0I : v₀ ∈ I := hspan ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨u, hu⟩ := hmem_div u₀ hu0I
  obtain ⟨v, hv⟩ := hmem_div v₀ hv0I
  have huK : (u : K) = ((x : K) / (y : K)) * (u₀ : K) := by
    have h1 : (y : K) * (u : K) = (x : K) * (u₀ : K) := by exact_mod_cast hu
    field_simp [hyK]; linear_combination h1
  have hvK : (v : K) = ((x : K) / (y : K)) * (v₀ : K) := by
    have h1 : (y : K) * (v : K) = (x : K) * (v₀ : K) := by exact_mod_cast hv
    field_simp [hyK]; linear_combination h1
  have hspan_uv : Ideal.span ({u, v} : Set (𝓞 K)) = J := by
    have hmul_uv : Ideal.span ({y} : Set (𝓞 K)) * Ideal.span ({u, v} : Set (𝓞 K)) =
        Ideal.span ({y} : Set (𝓞 K)) * J := by
      have hsp_mul : ∀ (a b c : 𝓞 K),
          Ideal.span ({a} : Set (𝓞 K)) * Ideal.span ({b, c} : Set (𝓞 K)) =
          Ideal.span ({a * b, a * c} : Set (𝓞 K)) := by
        intro a b c
        rw [Ideal.span_mul_span]
        congr 1; ext t; simp [Set.mem_mul]
      rw [← hmul, ← hspan, hsp_mul, hsp_mul, hu, hv]
    exact mul_left_cancel₀ (mt Ideal.span_singleton_eq_bot.mp hy) hmul_uv
  have hnorm_le : ‖ι ((x : K) / (y : K))‖ ≤
      (Ideal.absNorm J : ℝ) ^ ((1 : ℝ) / (Module.finrank ℚ K : ℝ)) := by
    have hd_pos := finrank_pos_of_isQOrIQ hK
    have hd_pos_r : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd_pos
    have hnorm_eq : Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K))) * Ideal.absNorm I =
        Ideal.absNorm (Ideal.span ({y} : Set (𝓞 K))) * Ideal.absNorm J := by
      simpa only [map_mul] using congrArg Ideal.absNorm hmul
    have hNI_pos : 1 ≤ Ideal.absNorm I :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
    have hNy_pos : 0 < Ideal.absNorm (Ideal.span ({y} : Set (𝓞 K))) :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hy))
    have hpow_le : ‖ι ((x : K) / (y : K))‖ ^ Module.finrank ℚ K ≤ (Ideal.absNorm J : ℝ) := by
      rw [map_div₀, norm_div, div_pow, norm_pow_finrank_eq_absNorm_span hK ι x,
        norm_pow_finrank_eq_absNorm_span hK ι y,
        div_le_iff₀ (by exact_mod_cast hNy_pos)]
      have h1 : (Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K))) : ℝ) * (Ideal.absNorm I : ℝ) =
          (Ideal.absNorm (Ideal.span ({y} : Set (𝓞 K))) : ℝ) * (Ideal.absNorm J : ℝ) := by
        exact_mod_cast hnorm_eq
      have h2 : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by exact_mod_cast hNI_pos
      nlinarith [Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span ({x} : Set (𝓞 K))))]
    have h1 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ))
    rwa [← Real.rpow_natCast ‖ι _‖, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel (ne_of_gt hd_pos_r), Real.rpow_one] at h1
  exact ⟨u, v, hspan_uv, huK, hvK, hnorm_le⟩

/-! ### Section 2: Dirichlet–Minkowski Pigeonhole Approximation over `𝓞 K` -/

/-- Every point of `K_∞` lies within a uniform constant distance `M_K` of `ι(𝓞 K)`. -/
private lemma exists_nearest_int {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z : ℂ,
      (Module.finrank ℚ K = 1 → z.im = 0) →
      ∃ u : 𝓞 K, ‖z - ι (u : K)‖ ≤ M := by
  classical
  rcases finrank_eq_one_or_two hK with h1 | h2
  · refine ⟨1, le_refl 1, ?_⟩
    intro z hz
    let k : ℤ := Int.floor z.re
    refine ⟨(k : 𝓞 K), ?_⟩
    have hmap : ι ((k : 𝓞 K) : K) = (k : ℂ) := by
      change ι (algebraMap ℤ K k) = (k : ℂ)
      exact map_intCast ι k
    rw [hmap]
    have him : (z - (k : ℂ)).im = 0 := by simp [hz h1]
    rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
    have hre : (z - (k : ℂ)).re = z.re - (k : ℝ) := by simp
    rw [hre]
    have hlo : 0 ≤ z.re - (k : ℝ) := sub_nonneg.mpr (Int.floor_le z.re)
    have hhi : z.re - (k : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one z.re)
    rw [abs_of_nonneg hlo]
    exact le_of_lt hhi
  · -- `d = 2`: `𝓞 K` has a `ℤ`-basis `{b₀, b₁}` which is `ℝ`-linearly independent in `ℂ`
    let b := NumberField.RingOfIntegers.basis K
    let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 2 :=
      Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank, h2])
    let b0 : 𝓞 K := b (eIdx.symm 0)
    let b1 : 𝓞 K := b (eIdx.symm 1)
    let w0 : ℂ := ι (b0 : K)
    let w1 : ℂ := ι (b1 : K)
    -- `w0, w1` are `ℝ`-linearly independent (otherwise `∃ r ∈ ℝ, w1 = r w0`, impossible for imaginary quadratic)
    have hdet_ne : w0.re * w1.im - w0.im * w1.re ≠ 0 := by
      intro hdet0
      -- If `w0` and `w1` were `ℝ`-collinear, every `z ∈ 𝓞 K` would have `ι z` on a 1D real line `ℝ * w0`.
      -- Since `1 ∈ 𝓞 K`, that line must be `ℝ`, so every `x ∈ K` has `(ι x).im = 0`!
      -- That implies `ι` is a real embedding, contradicting `nrRealPlaces K = 0`!
      have hreal_all : ∀ x : K, (ι x).im = 0 := by
        have h1_span : ∀ z : 𝓞 K, ∃ a c : ℤ, z = a • b0 + c • b1 := by
          intro z
          refine ⟨b.repr z (eIdx.symm 0), b.repr z (eIdx.symm 1), ?_⟩
          have hsum := (b.sum_repr z).symm
          rw [← eIdx.symm.sum_comp, Fin.sum_univ_two] at hsum
          exact hsum
        have hw0_ne : w0 ≠ 0 := by
          intro h0
          have h0' : ι (b0 : K) = ι (0 : K) := by rw [map_zero]; exact h0
          have hb0 : b0 = 0 := Subtype.ext (ι.injective h0')
          exact b.ne_zero (eIdx.symm 0) hb0
        -- Show `∃ u ∈ ℂ, u ≠ 0 ∧ ∀ z : 𝓞 K, (ι z).re * u.im = (ι z).im * u.re`
        have him_O : ∀ z : 𝓞 K, (ι (z : K)).im = 0 := by
          have hcol : ∀ z : 𝓞 K, w0.re * (ι (z : K)).im = w0.im * (ι (z : K)).re := by
            intro z
            obtain ⟨a, c, rfl⟩ := h1_span z
            have hmap : ι ((a • b0 + c • b1 : 𝓞 K) : K) = (a : ℂ) * w0 + (c : ℂ) * w1 := by
              simp [w0, w1, zsmul_eq_mul, map_add, map_mul]
            rw [hmap]
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
            linear_combination (c : ℝ) * hdet0
          have h1_col := hcol 1
          simp only [OneMemClass.coe_one, map_one, Complex.one_im, Complex.one_re, mul_zero,
            mul_one] at h1_col
          have hw0_im : w0.im = 0 := h1_col.symm
          have hw0_re : w0.re ≠ 0 := by
            intro hre0; apply hw0_ne; exact Complex.ext hre0 hw0_im
          intro z
          have hz := hcol z
          rw [hw0_im, zero_mul] at hz
          exact (mul_eq_zero.mp hz).resolve_left hw0_re
        intro x
        obtain ⟨num, den, hden, hfrac⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
        have hden0 : (den : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero hden
        have hdenK : ((den : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hden0
        have hx_eq : ι x = ι (num : K) / ι ((den : 𝓞 K) : K) := by
          rw [← hfrac, map_div₀]
        rw [hx_eq, Complex.div_im, him_O num, him_O den]
        ring
      have hreal_emb : NumberField.InfinitePlace.IsReal (NumberField.InfinitePlace.mk ι) := by
        rw [NumberField.InfinitePlace.isReal_mk_iff]
        ext x
        exact Complex.conj_eq_iff_im.mpr (hreal_all x)
      rcases hK with h1' | ⟨_, hnr0⟩
      · omega
      · have hpos : 0 < NumberField.InfinitePlace.nrRealPlaces K := by
          unfold NumberField.InfinitePlace.nrRealPlaces
          exact Fintype.card_pos_iff.mpr ⟨⟨NumberField.InfinitePlace.mk ι, hreal_emb⟩⟩
        omega
    refine ⟨‖w0‖ + ‖w1‖ + 1, by linarith [norm_nonneg w0, norm_nonneg w1], ?_⟩
    intro z _
    let det : ℝ := w0.re * w1.im - w0.im * w1.re
    have hdet_ne' : det ≠ 0 := hdet_ne
    let x0 : ℝ := (z.re * w1.im - z.im * w1.re) / det
    let x1 : ℝ := (w0.re * z.im - w0.im * z.re) / det
    let k0 : ℤ := Int.floor x0
    let k1 : ℤ := Int.floor x1
    refine ⟨k0 • b0 + k1 • b1, ?_⟩
    have hz_eq : z = (x0 : ℂ) * w0 + (x1 : ℂ) * w1 := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        dsimp only [x0, x1]; field_simp [hdet_ne']; dsimp only [det]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        dsimp only [x0, x1]; field_simp [hdet_ne']; dsimp only [det]; ring
    have hu_eq : ι ((k0 • b0 + k1 • b1 : 𝓞 K) : K) = (k0 : ℂ) * w0 + (k1 : ℂ) * w1 := by
      simp [w0, w1, zsmul_eq_mul, map_add, map_mul]
    rw [hz_eq, hu_eq]
    have hdiff : ((x0 : ℂ) * w0 + (x1 : ℂ) * w1) - ((k0 : ℂ) * w0 + (k1 : ℂ) * w1) =
        (((x0 - (k0 : ℝ)) : ℝ) : ℂ) * w0 + (((x1 - (k1 : ℝ)) : ℝ) : ℂ) * w1 := by
      push_cast; ring
    rw [hdiff]
    have h0_le : |x0 - (k0 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x0))]
      exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x0))
    have h1_le : |x1 - (k1 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x1))]
      exact le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x1))
    calc
      ‖(((x0 - (k0 : ℝ)) : ℝ) : ℂ) * w0 + (((x1 - (k1 : ℝ)) : ℝ) : ℂ) * w1‖
          ≤ ‖(((x0 - (k0 : ℝ)) : ℝ) : ℂ) * w0‖ + ‖(((x1 - (k1 : ℝ)) : ℝ) : ℂ) * w1‖ := norm_add_le _ _
      _ = |x0 - (k0 : ℝ)| * ‖w0‖ + |x1 - (k1 : ℝ)| * ‖w1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * ‖w0‖ + 1 * ‖w1‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_right h0_le (norm_nonneg _))
          (mul_le_mul_of_nonneg_right h1_le (norm_nonneg _))
      _ ≤ ‖w0‖ + ‖w1‖ + 1 := by linarith

/-- Dirichlet–Minkowski approximation in `(𝓞 K)²` via the pigeonhole principle:
there exists `λ_K ≥ 1` such that for any `α ∈ K_∞` and `V ≥ 1`, there is a nonzero pair
`(u₀, v₀) ∈ (𝓞 K)²` with `‖ι v₀‖ ≤ λ_K * V` and `‖ι u₀ - ι v₀ * α‖ ≤ λ_K * V⁻¹`. -/
theorem minkowski_approx_OK {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) :
    ∃ lam : ℝ, 1 ≤ lam ∧ ∀ (α : ℂ), (Module.finrank ℚ K = 1 → α.im = 0) →
      ∀ (V : ℝ), 1 ≤ V →
        ∃ u₀ v₀ : 𝓞 K, (u₀ ≠ 0 ∨ v₀ ≠ 0) ∧
          ‖ι (v₀ : K)‖ ≤ lam * V ∧
          ‖ι (u₀ : K) - ι (v₀ : K) * α‖ ≤ lam * V⁻¹ := by
  classical
  obtain ⟨M, hM1, hnear⟩ := exists_nearest_int hK ι
  let b := NumberField.RingOfIntegers.basis K
  let Idx := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hcard_idx : Fintype.card Idx = Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  let Bnorm : ℝ := (∑ i : Idx, ‖ι (b i : K)‖) + 1
  have hBnorm_ge1 : 1 ≤ Bnorm := by
    have : 0 ≤ ∑ i : Idx, ‖ι (b i : K)‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    linarith
  refine ⟨max Bnorm (12 * M), le_trans hBnorm_ge1 (le_max_left _ _), ?_⟩
  intro α hα V hV
  let m : ℕ := Nat.floor V
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro hm0
    have hlt : V < (m : ℝ) + 1 := Nat.lt_floor_add_one V
    rw [hm0] at hlt; norm_num at hlt; linarith)
  have hm_le : (m : ℝ) ≤ V := Nat.floor_le (by linarith)
  have hV_le_2m : V ≤ 2 * (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one V
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  let box : Finset (Idx → ℤ) := Fintype.piFinset (fun _ : Idx => Finset.Icc (0 : ℤ) (m : ℤ))
  let toO : (Idx → ℤ) → 𝓞 K := fun c => ∑ i : Idx, c i • b i
  have htoO_inj : Function.Injective toO := by
    intro c₁ c₂ h
    have h0 : ∑ i : Idx, (c₁ i - c₂ i) • b i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr h
    have hli := (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i => c₁ i - c₂ i) h0
    funext i; exact sub_eq_zero.mp (hli i)
  have hnear_v : ∀ v : 𝓞 K, ∃ u : 𝓞 K, ‖ι (v : K) * α - ι (u : K)‖ ≤ M := fun v =>
    hnear (ι (v : K) * α) (fun h1 => by
      simp [Complex.mul_im, im_eq_zero_of_finrank_one h1 ι (v : K), hα h1])
  choose uOf huOf using hnear_v
  have hbox_card : box.card = (m + 1) ^ Module.finrank ℚ K := by
    dsimp only [box]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_idx]
    congr 1; simp only [Int.card_Icc, sub_zero]; omega
  -- Helper: given a real `t ∈ [-M, M]`, bin index `⌊m * (t + M) / (2M)⌋₊` clamped to `Fin m`
  let bin1 : ℝ → Fin m := fun t =>
    let k := Nat.floor ((m : ℝ) * (t + M) / (2 * M))
    if hk : k < m then ⟨k, hk⟩ else ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
  have hbin1_dist : ∀ t₁ t₂ : ℝ, |t₁| ≤ M → |t₂| ≤ M → bin1 t₁ = bin1 t₂ →
      |t₁ - t₂| ≤ 2 * M / (m : ℝ) := by
    intro t₁ t₂ ht₁ ht₂ hbeq
    have hM_pos : 0 < M := by linarith
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hcell : ∀ t : ℝ, |t| ≤ M →
        ((bin1 t).1 : ℝ) * (2 * M / (m : ℝ)) - M ≤ t ∧
        t ≤ (((bin1 t).1 : ℝ) + 1) * (2 * M / (m : ℝ)) - M := by
      intro t ht
      have hlo : 0 ≤ t + M := by linarith [(abs_le.mp ht).1]
      have hhi : t + M ≤ 2 * M := by linarith [(abs_le.mp ht).2]
      let x : ℝ := (m : ℝ) * (t + M) / (2 * M)
      have hx0 : 0 ≤ x := by positivity
      have hxm : x ≤ (m : ℝ) := by
        dsimp only [x]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      dsimp only [bin1]
      split_ifs with hk
      · have hf1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
        have hf2 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
        constructor
        · have h1 := mul_le_mul_of_nonneg_right hf1 (show 0 ≤ 2 * M / (m : ℝ) by positivity)
          have hx_mul : x * (2 * M / (m : ℝ)) = t + M := by
            dsimp only [x]; field_simp [ne_of_gt hM_pos, ne_of_gt hm_pos_r]
          linarith
        · have h2 := mul_le_mul_of_nonneg_right (le_of_lt hf2) (show 0 ≤ 2 * M / (m : ℝ) by positivity)
          have hx_mul : x * (2 * M / (m : ℝ)) = t + M := by
            dsimp only [x]; field_simp [ne_of_gt hM_pos, ne_of_gt hm_pos_r]
          linarith
      · push Not at hk
        have hfl_ge : (m : ℝ) ≤ x := le_trans (by exact_mod_cast hk) (Nat.floor_le hx0)
        have hxeq : x = (m : ℝ) := le_antisymm hxm hfl_ge
        have hteq : t = M := by
          have : (m : ℝ) * (t + M) = (m : ℝ) * (2 * M) := by
            dsimp only [x] at hxeq; exact (div_eq_iff (by positivity)).mp hxeq
          nlinarith
        have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          rw [Nat.cast_sub hm_pos]; simp
        rw [hteq]
        constructor
        · have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
          have h1 := mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * M / (m : ℝ) by positivity)
          have hm_mul : (m : ℝ) * (2 * M / (m : ℝ)) = 2 * M := mul_div_cancel₀ _ (ne_of_gt hm_pos_r)
          linarith
        · rw [hm1, mul_div_cancel₀ _ (ne_of_gt hm_pos_r)]; linarith
    have hc1 := hcell t₁ ht₁
    have hc2 := hcell t₂ ht₂
    rw [hbeq] at hc1
    rw [abs_le]
    constructor <;> linarith
  -- Apply pigeonhole depending on `d = 1` vs `d = 2`
  have hex_pair : ∃ c₁ ∈ box, ∃ c₂ ∈ box, c₁ ≠ c₂ ∧
      ‖(ι (toO c₁ : K) * α - ι (uOf (toO c₁) : K)) -
        (ι (toO c₂ : K) * α - ι (uOf (toO c₂) : K))‖ ≤ 4 * M / (m : ℝ) := by
    rcases finrank_eq_one_or_two hK with h1 | h2
    · let tag : (Idx → ℤ) → Fin m := fun c => bin1 (ι (toO c : K) * α - ι (uOf (toO c) : K)).re
      have hcard_lt : (Finset.univ : Finset (Fin m)).card < box.card := by
        rw [Finset.card_univ, Fintype.card_fin, hbox_card, h1, pow_one]; omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hne, htag⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun _ _ => Finset.mem_univ _)
      refine ⟨c₁, hc₁, c₂, hc₂, hne, ?_⟩
      let w₁ := ι (toO c₁ : K) * α - ι (uOf (toO c₁) : K)
      let w₂ := ι (toO c₂ : K) * α - ι (uOf (toO c₂) : K)
      have him₁ : w₁.im = 0 := by
        simp [w₁, Complex.mul_im, im_eq_zero_of_finrank_one h1 ι, hα h1]
      have him₂ : w₂.im = 0 := by
        simp [w₂, Complex.mul_im, im_eq_zero_of_finrank_one h1 ι, hα h1]
      have hnorm_eq : ‖w₁ - w₂‖ = |w₁.re - w₂.re| := by
        have him : (w₁ - w₂).im = 0 := by simp [him₁, him₂]
        rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
        rfl
      rw [show (ι (toO c₁ : K) * α - ι (uOf (toO c₁) : K)) -
          (ι (toO c₂ : K) * α - ι (uOf (toO c₂) : K)) = w₁ - w₂ from rfl, hnorm_eq]
      have hdist := hbin1_dist w₁.re w₂.re
        ((Complex.abs_re_le_norm w₁).trans (huOf (toO c₁)))
        ((Complex.abs_re_le_norm w₂).trans (huOf (toO c₂))) htag
      have h24 : 2 * M / (m : ℝ) ≤ 4 * M / (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact hdist.trans h24
    · let tag : (Idx → ℤ) → Fin m × Fin m := fun c =>
        (bin1 (ι (toO c : K) * α - ι (uOf (toO c) : K)).re,
         bin1 (ι (toO c : K) * α - ι (uOf (toO c) : K)).im)
      have hcard_lt : (Finset.univ : Finset (Fin m × Fin m)).card < box.card := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hbox_card, h2]
        nlinarith
      obtain ⟨c₁, hc₁, c₂, hc₂, hne, htag⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := tag) hcard_lt (fun _ _ => Finset.mem_univ _)
      refine ⟨c₁, hc₁, c₂, hc₂, hne, ?_⟩
      let w₁ := ι (toO c₁ : K) * α - ι (uOf (toO c₁) : K)
      let w₂ := ι (toO c₂ : K) * α - ι (uOf (toO c₂) : K)
      dsimp only [tag] at htag
      have hre_eq : bin1 w₁.re = bin1 w₂.re := congrArg Prod.fst htag
      have him_eq : bin1 w₁.im = bin1 w₂.im := congrArg Prod.snd htag
      have hre := hbin1_dist w₁.re w₂.re
        ((Complex.abs_re_le_norm w₁).trans (huOf (toO c₁)))
        ((Complex.abs_re_le_norm w₂).trans (huOf (toO c₂))) hre_eq
      have him := hbin1_dist w₁.im w₂.im
        ((Complex.abs_im_le_norm w₁).trans (huOf (toO c₁)))
        ((Complex.abs_im_le_norm w₂).trans (huOf (toO c₂))) him_eq
      calc
        ‖w₁ - w₂‖ ≤ |(w₁ - w₂).re| + |(w₁ - w₂).im| := Complex.norm_le_abs_re_add_abs_im (w₁ - w₂)
        _ = |w₁.re - w₂.re| + |w₁.im - w₂.im| := rfl
        _ ≤ 2 * M / (m : ℝ) + 2 * M / (m : ℝ) := add_le_add hre him
        _ = 4 * M / (m : ℝ) := by ring
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, hdist⟩ := hex_pair
  let v₀ : 𝓞 K := toO c₁ - toO c₂
  let u₀ : 𝓞 K := uOf (toO c₁) - uOf (toO c₂)
  have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr (fun h => hne (htoO_inj h))
  refine ⟨u₀, v₀, Or.inr hv₀_ne, ?_, ?_⟩
  · have hmap : ι (v₀ : K) = ∑ i : Idx, ((c₁ i - c₂ i : ℤ) : ℂ) * ι (b i : K) := by
      have hv_eq : v₀ = ∑ i : Idx, (c₁ i - c₂ i) • b i := by
        dsimp only [v₀, toO]; simp only [sub_smul, Finset.sum_sub_distrib]
      rw [hv_eq]; simp [map_sum, zsmul_eq_mul]
    rw [hmap]
    calc
      ‖∑ i : Idx, ((c₁ i - c₂ i : ℤ) : ℂ) * ι (b i : K)‖
          ≤ ∑ i : Idx, ‖((c₁ i - c₂ i : ℤ) : ℂ) * ι (b i : K)‖ := norm_sum_le _ _
      _ = ∑ i : Idx, |(c₁ i - c₂ i : ℝ)| * ‖ι (b i : K)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_intCast]; push_cast; rfl
      _ ≤ ∑ i : Idx, V * ‖ι (b i : K)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hc₁) i)
        have h2 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hc₂) i)
        have habs : |(c₁ i - c₂ i : ℝ)| ≤ (m : ℝ) := by
          have hc1_lo : (0 : ℝ) ≤ (c₁ i : ℝ) := by exact_mod_cast h1.1
          have hc1_hi : (c₁ i : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1.2
          have hc2_lo : (0 : ℝ) ≤ (c₂ i : ℝ) := by exact_mod_cast h2.1
          have hc2_hi : (c₂ i : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2.2
          rw [abs_le]
          constructor <;> linarith
        exact mul_le_mul_of_nonneg_right (habs.trans hm_le) (norm_nonneg _)
      _ = V * ∑ i : Idx, ‖ι (b i : K)‖ := by rw [← Finset.mul_sum]
      _ ≤ Bnorm * V := by dsimp only [Bnorm]; nlinarith
      _ ≤ max Bnorm (12 * M) * V := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · have heq : ι (u₀ : K) - ι (v₀ : K) * α =
        -((ι (toO c₁ : K) * α - ι (uOf (toO c₁) : K)) -
          (ι (toO c₂ : K) * α - ι (uOf (toO c₂) : K))) := by
      dsimp only [u₀, v₀]; push_cast; simp only [map_sub]; ring
    rw [heq, norm_neg]
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hV_inv : 4 * M / (m : ℝ) ≤ 8 * M * V⁻¹ := by
      rw [div_le_iff₀ hm_pos_r]
      have h1 : 8 * M * V⁻¹ * (m : ℝ) = 8 * M * ((m : ℝ) / V) := by ring
      rw [h1]
      have h2 : (1 / 2 : ℝ) ≤ (m : ℝ) / V := by
        rw [div_le_div_iff₀ two_pos (by linarith : 0 < V)]; linarith
      nlinarith
    calc
      ‖(ι (toO c₁ : K) * α - ι (uOf (toO c₁) : K)) -
          (ι (toO c₂ : K) * α - ι (uOf (toO c₂) : K))‖
          ≤ 4 * M / (m : ℝ) := hdist
      _ ≤ 8 * M * V⁻¹ := hV_inv
      _ ≤ 12 * M * V⁻¹ := by nlinarith [inv_pos.mpr (by linarith : 0 < V)]
      _ ≤ max Bnorm (12 * M) * V⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Section 3: Ideal Counting and Divisor Bounds -/

lemma ideals_norm_le_finite_and_count {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) :
    ∃ C_id : ℝ, 0 < C_id ∧ ∀ T : ℝ, 1 ≤ T →
      ({I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ T}).Finite ∧
      (({I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ T}).ncard : ℝ) ≤ C_id * T := by
  classical
  obtain ⟨hK_num, a, M, hh_pos, hM1, ha_prop, _, ha_mul⟩ := exists_class_reps (K := K)
  let d := Module.finrank ℚ K
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  refine ⟨(hK_num : ℝ) * (3 : ℝ) ^ d * (M : ℝ), by positivity, ?_⟩
  intro T hT
  let S_id : Set (Ideal (𝓞 K)) := {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ T}
  let R : ℝ := ((M : ℝ) * T) ^ ((1 : ℝ) / (d : ℝ))
  have hR_ge1 : 1 ≤ R := by
    have hMT : 1 ≤ (M : ℝ) * T := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith
    exact Real.one_le_rpow hMT (by positivity)
  have hBfin := ballSet_finite hK ι R
  -- Map each `I ∈ S_id` to `(i, z) ∈ Fin hK_num × ballSet ι R` with `I * a i = span {z}`
  let f : Ideal (𝓞 K) → Fin hK_num × 𝓞 K := fun I =>
    if hI : I ≠ ⊥ then
      ((ha_mul I hI).choose, (ha_mul I hI).choose_spec.choose)
    else (⟨0, hh_pos⟩, 0)
  have hf_inj : Set.InjOn f S_id := by
    intro I₁ hI₁ I₂ hI₂ heq
    dsimp only [f] at heq
    rw [dif_pos hI₁.1, dif_pos hI₂.1] at heq
    set i₁ := (ha_mul I₁ hI₁.1).choose
    set i₂ := (ha_mul I₂ hI₂.1).choose
    set z₁ := (ha_mul I₁ hI₁.1).choose_spec.choose
    set z₂ := (ha_mul I₂ hI₂.1).choose_spec.choose
    have hi_eq : i₁ = i₂ := congrArg Prod.fst heq
    have hz_eq : z₁ = z₂ := congrArg Prod.snd heq
    have hm1 : I₁ * a i₁ = Ideal.span ({z₁} : Set (𝓞 K)) := (ha_mul I₁ hI₁.1).choose_spec.choose_spec.2
    have hm2 : I₂ * a i₂ = Ideal.span ({z₂} : Set (𝓞 K)) := (ha_mul I₂ hI₂.1).choose_spec.choose_spec.2
    rw [hi_eq, hz_eq] at hm1
    exact mul_right_cancel₀ (ha_prop i₂).1 (hm1.trans hm2.symm)
  let Target : Set (Fin hK_num × 𝓞 K) := Set.univ ×ˢ ballSet ι R
  have hTarget_fin : Target.Finite := Set.finite_univ.prod hBfin
  have hf_maps : Set.MapsTo f S_id Target := by
    intro I hI
    dsimp only [f]
    split_ifs with hne
    · refine ⟨Set.mem_univ _, ?_⟩
      change ‖ι (((ha_mul I hne).choose_spec.choose : 𝓞 K) : K)‖ ≤ R
      set i := (ha_mul I hne).choose
      set z := (ha_mul I hne).choose_spec.choose
      have hmul := (ha_mul I hne).choose_spec.choose_spec.2
      have hpow : ‖ι (z : K)‖ ^ d ≤ (M : ℝ) * T := by
        rw [norm_pow_finrank_eq_absNorm_span hK ι z, ← hmul, map_mul, Nat.cast_mul]
        have h1 : (Ideal.absNorm I : ℝ) ≤ T := hI.2
        have h2 : (Ideal.absNorm (a i) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (ha_prop i).2
        nlinarith [Nat.cast_nonneg (α := ℝ) (Ideal.absNorm I)]
      have hr := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
      rwa [← Real.rpow_natCast ‖ι (z : K)‖, ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel (ne_of_gt hd_pos_r), Real.rpow_one] at hr
    · exact absurd hI.1 hne
  have hS_fin : S_id.Finite := (hTarget_fin.subset hf_maps.image_subset).of_finite_image hf_inj
  refine ⟨hS_fin, ?_⟩
  have hcard_le : S_id.ncard ≤ Target.ncard := by
    have h1 : S_id.ncard = (f '' S_id).ncard := by
      rw [← Set.Finite.coe_toFinset hS_fin, ← Finset.coe_image, Set.ncard_coe_finset,
        Set.ncard_coe_finset, Finset.card_image_of_injOn]
      intro x hx y hy hxy
      exact hf_inj (hS_fin.mem_toFinset.mp hx) (hS_fin.mem_toFinset.mp hy) hxy
    rw [h1]
    exact Set.ncard_le_ncard hf_maps.image_subset hTarget_fin
  have hTarget_card : (Target.ncard : ℝ) ≤ (hK_num : ℝ) * (3 * R) ^ d := by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (ballCount_le_three_pow hK ι hR_ge1) (Nat.cast_nonneg _)
  have hR_pow : (3 * R) ^ d = (3 : ℝ) ^ d * ((M : ℝ) * T) := by
    rw [mul_pow]
    congr 1
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel (ne_of_gt hd_pos_r), Real.rpow_one]
  calc
    (S_id.ncard : ℝ) ≤ (Target.ncard : ℝ) := by exact_mod_cast hcard_le
    _ ≤ (hK_num : ℝ) * (3 * R) ^ d := hTarget_card
    _ = (hK_num : ℝ) * (3 : ℝ) ^ d * (M : ℝ) * T := by rw [hR_pow]; ring

/-- Number of distinct prime ideals dividing a nonzero ideal `I`. -/
noncomputable def omegaIdeal {K : Type} [Field K] [NumberField K] (I : Ideal (𝓞 K)) : ℕ :=
  (normalizedFactors I).toFinset.card

/-- Universal divisor bound: `C₀ ^ ω(I) ≤ C * N(I)^ε` for all nonzero ideals `I`. -/
lemma omegaIdeal_pow_bound {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {C₀ ε : ℝ} (hC₀ : 1 ≤ C₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      C₀ ^ omegaIdeal I ≤ C * (Ideal.absNorm I : ℝ) ^ ε := by
  classical
  let T₀ : ℝ := max 1 (C₀ ^ (1 / ε))
  obtain ⟨C_id, _, hid⟩ := ideals_norm_le_finite_and_count hK ι
  have hfin_small := (hid T₀ (le_max_left _ _)).1
  let Small : Finset (Ideal (𝓞 K)) := hfin_small.toFinset
  refine ⟨C₀ ^ Small.card, pow_pos (by linarith) _, ?_⟩
  intro I hI
  let P := (normalizedFactors I).toFinset
  have hP_pos : ∀ p ∈ P, (1 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by
    intro p hp
    have hp_mem : p ∈ normalizedFactors I := Multiset.mem_toFinset.mp hp
    have hp_ne : p ≠ ⊥ := (prime_of_normalized_factor p hp_mem).ne_zero
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp_ne)
  -- Split `P` into `P ∩ Small` and `P \ Small`
  let P_sm := P.filter (fun p => p ∈ Small)
  let P_lg := P.filter (fun p => p ∉ Small)
  have hcard_split : omegaIdeal I = P_sm.card + P_lg.card := by
    unfold omegaIdeal
    exact (Finset.card_filter_add_card_filter_not (s := P) (fun p => p ∈ Small)).symm
  have hsm_le : P_sm.card ≤ Small.card :=
    Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
  have hlg_bound : C₀ ^ P_lg.card ≤ (∏ p ∈ P_lg, (Ideal.absNorm p : ℝ)) ^ ε := by
    rw [← Real.finsetProd_rpow P_lg (fun p => (Ideal.absNorm p : ℝ))
      (fun p hp => by linarith [hP_pos p (Finset.mem_filter.mp hp).1])]
    rw [← Finset.prod_const (s := P_lg)]
    refine Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun p hp => ?_)
    have hp_mem : p ∈ normalizedFactors I := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1
    have hp_ne : p ≠ ⊥ := (prime_of_normalized_factor p hp_mem).ne_zero
    have hp_not_sm : p ∉ Small := (Finset.mem_filter.mp hp).2
    have hgt : T₀ < (Ideal.absNorm p : ℝ) := by
      by_contra hle; push Not at hle
      exact hp_not_sm (hfin_small.mem_toFinset.mpr ⟨hp_ne, hle⟩)
    have hge : C₀ ^ (1 / ε) ≤ (Ideal.absNorm p : ℝ) := le_trans (le_max_right _ _) (le_of_lt hgt)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hge (le_of_lt hε)
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one] at hr
  have hprod_lg_le : (∏ p ∈ P_lg, (Ideal.absNorm p : ℝ)) ≤ (Ideal.absNorm I : ℝ) := by
    have hdvd : (∏ p ∈ P_lg, p) ∣ I := by
      have hsub : P_lg.val ≤ normalizedFactors I :=
        (Finset.val_le_iff.mpr (Finset.filter_subset _ P)).trans (Multiset.dedup_le _)
      have h1 : (∏ p ∈ P_lg, p) = P_lg.val.prod := by
        change (P_lg.val.map id).prod = P_lg.val.prod; simp
      rw [h1]
      exact (Multiset.prod_dvd_prod_of_le hsub).trans (prod_normalizedFactors hI).dvd
    rcases hdvd with ⟨J, hJ⟩
    have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
    have hndvd : Ideal.absNorm (∏ p ∈ P_lg, p) ∣ Ideal.absNorm I :=
      ⟨Ideal.absNorm J, by rw [hJ, map_mul]⟩
    have hle : Ideal.absNorm (∏ p ∈ P_lg, p) ≤ Ideal.absNorm I := Nat.le_of_dvd hpos hndvd
    have hmap : Ideal.absNorm (∏ p ∈ P_lg, p) = ∏ p ∈ P_lg, Ideal.absNorm p := map_prod _ _ _
    rw [hmap] at hle
    exact_mod_cast hle
  rw [hcard_split, pow_add]
  calc
    C₀ ^ P_sm.card * C₀ ^ P_lg.card
        ≤ C₀ ^ Small.card * (∏ p ∈ P_lg, (Ideal.absNorm p : ℝ)) ^ ε :=
      mul_le_mul (pow_le_pow_right₀ hC₀ hsm_le) hlg_bound (by positivity) (by positivity)
    _ ≤ C₀ ^ Small.card * (Ideal.absNorm I : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.prod_nonneg fun p hp => by linarith [hP_pos p (Finset.mem_filter.mp hp).1])
          hprod_lg_le (le_of_lt hε))
        (by positivity)

/-! ### Section 4: Prime-Power `k`-th Root Congruence Count -/

open Classical in
/-- For a nonzero prime ideal `p` and `k ≥ 1`, the number of `k`-th roots of unity in
`(𝓞 K ⧸ p ^ e)ˣ` is at most `k` if `p ∤ k`, and at most `N(p)^(2 * v_p(k) + 1)` if `p ∣ k`. -/
lemma card_units_pow_eq_one_prime_pow {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (k e : ℕ) (hk : 1 ≤ k) (he : 1 ≤ e) :
    Nat.card {x : (𝓞 K ⧸ p.asIdeal ^ e)ˣ // x ^ k = 1} ≤
      if (k : 𝓞 K) ∈ p.asIdeal then
        (Ideal.absNorm p.asIdeal) ^ (2 * ((Associates.mk p.asIdeal).count
          (Associates.mk (Ideal.span ({(k : 𝓞 K)} : Set (𝓞 K)))).factors) + 1)
      else k := by
  classical
  let q := Ideal.absNorm p.asIdeal
  have hpe_ne : p.asIdeal ^ e ≠ ⊥ := pow_ne_zero e p.ne_bot
  have hfin_pe : Finite (𝓞 K ⧸ p.asIdeal ^ e) := by
    apply Nat.finite_of_card_ne_zero
    change Submodule.cardQuot (p.asIdeal ^ e) ≠ 0
    rw [← Ideal.absNorm_apply, map_pow]
    exact pow_ne_zero e (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
  have hfin_p : Finite (𝓞 K ⧸ p.asIdeal) := by
    apply Nat.finite_of_card_ne_zero
    change Submodule.cardQuot p.asIdeal ≠ 0
    rw [← Ideal.absNorm_apply]
    exact mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot
  letI : Fintype (𝓞 K ⧸ p.asIdeal ^ e) := Fintype.ofFinite _
  letI : Fintype (𝓞 K ⧸ p.asIdeal) := Fintype.ofFinite _
  let T := Finset.univ.filter (fun x : (𝓞 K ⧸ p.asIdeal ^ e)ˣ => x ^ k = 1)
  have hT_eq : Nat.card {x : (𝓞 K ⧸ p.asIdeal ^ e)ˣ // x ^ k = 1} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hT_eq]
  have hk_ne_O : (k : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hpk
  · -- Case `p ∣ k`: binomial-valuation bound `≤ q ^ (2t + 1)`
    set t := (Associates.mk p.asIdeal).count
      (Associates.mk (Ideal.span ({(k : 𝓞 K)} : Set (𝓞 K)))).factors
    by_cases he_small : e ≤ 2 * t + 1
    · calc
        T.card ≤ Fintype.card (𝓞 K ⧸ p.asIdeal ^ e)ˣ := Finset.card_le_univ T
        _ ≤ Fintype.card (𝓞 K ⧸ p.asIdeal ^ e) :=
          Fintype.card_le_of_injective Units.val Units.val_injective
        _ = Ideal.absNorm (p.asIdeal ^ e) := by
          rw [Ideal.absNorm_apply]; exact (Nat.card_eq_fintype_card).symm
        _ = q ^ e := map_pow Ideal.absNorm p.asIdeal e
        _ ≤ q ^ (2 * t + 1) :=
          Nat.pow_le_pow_right (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)) he_small
    · push Not at he_small
      -- Reduction map `π : 𝓞 K ⧸ p^e → 𝓞 K ⧸ p^(t+1)`:
      -- if `x₁, x₂ ∈ T` have `π x₁ = π x₂`, then `x := x₁ * x₂⁻¹ ∈ T` satisfies `x ≡ 1 (mod p^(t+1))`,
      -- which forces `x ≡ 1 (mod p^(e - t))`!
      have hle_et : e - t ≤ e := Nat.sub_le e t
      have hle_t1 : t + 1 ≤ e := by omega
      let π_et : 𝓞 K ⧸ p.asIdeal ^ e →+* 𝓞 K ⧸ p.asIdeal ^ (e - t) :=
        Ideal.Quotient.factor (Ideal.pow_le_pow_right hle_et)
      let π_t1 : 𝓞 K ⧸ p.asIdeal ^ e →+* 𝓞 K ⧸ p.asIdeal ^ (t + 1) :=
        Ideal.Quotient.factor (Ideal.pow_le_pow_right hle_t1)
      haveI hfin_t1 : Finite (𝓞 K ⧸ p.asIdeal ^ (t + 1)) := by
        apply Nat.finite_of_card_ne_zero
        change Submodule.cardQuot (p.asIdeal ^ (t + 1)) ≠ 0
        rw [← Ideal.absNorm_apply, map_pow]
        exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
      letI : Fintype (𝓞 K ⧸ p.asIdeal ^ (t + 1)) := Fintype.ofFinite _
      -- Key valuation claim: if `y ∈ p^(t+1)` and `(1 + y)^k - 1 ∈ p^e`, then `y ∈ p^(e - t)`!
      have hbinom_val : ∀ y : 𝓞 K, y ∈ p.asIdeal ^ (t + 1) →
          (1 + y) ^ k - 1 ∈ p.asIdeal ^ e → y ∈ p.asIdeal ^ (e - t) := by
        intro y hy hpow_mem
        by_cases hy0 : y = 0
        · rw [hy0]; exact Ideal.zero_mem _
        -- Let `m := v_p(y) ≥ t + 1`. Show `m ≥ e - t`!
        have hmem_iff : ∀ (r : 𝓞 K) (n : ℕ), r ≠ 0 →
            (r ∈ p.asIdeal ^ n ↔ n ≤ (Associates.mk p.asIdeal).count
              (Associates.mk (Ideal.span ({r} : Set (𝓞 K)))).factors) := by
          intro r n hr
          have h1 : r ∈ p.asIdeal ^ n ↔ p.asIdeal ^ n ∣ Ideal.span ({r} : Set (𝓞 K)) := by
            rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]; rfl
          have hr_sp : Ideal.span ({r} : Set (𝓞 K)) ≠ 0 := by
            rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hr
          rw [h1, ← Associates.mk_le_mk_iff_dvd, Associates.mk_pow,
            Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hr_sp)
              (Associates.prime_mk.mpr (Ideal.prime_of_isPrime p.ne_bot p.isPrime)).irreducible]
        set m := (Associates.mk p.asIdeal).count
          (Associates.mk (Ideal.span ({y} : Set (𝓞 K)))).factors
        have hm_ge : t + 1 ≤ m := (hmem_iff y (t + 1) hy0).mp hy
        by_contra hnot
        have hm_lt : m < e - t := by
          have := mt (hmem_iff y (e - t) hy0).mpr hnot; omega
        -- Expand `(1 + y)^k - 1 = k * y + y^2 * R`, where `y^2 ∈ p^(2m) ⊆ p^(t + m + 1)`
        have hexp : ∃ R : 𝓞 K, (1 + y) ^ k - 1 = (k : 𝓞 K) * y + y ^ 2 * R := by
          have hb := add_pow 1 y k
          rw [add_comm] at hb
          -- Split `Finset.range (k + 1)` at `0` and `1`
          have hsum : (1 + y) ^ k = 1 + (k : 𝓞 K) * y +
              ∑ i ∈ (Finset.range (k + 1)).filter (fun i => 2 ≤ i),
                y ^ i * 1 ^ (k - i) * (k.choose i : 𝓞 K) := by
            rw [add_comm (1 : 𝓞 K) y, add_pow]
            have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
            have h1 : 1 ∈ (Finset.range (k + 1)).erase 0 :=
              Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
            rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
            simp only [pow_zero, one_pow, mul_one, one_mul, Nat.choose_zero_right, Nat.cast_one,
              pow_one, Nat.choose_one_right, add_assoc]
            congr 1; congr 1
            · ring
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
          refine ⟨∑ i ∈ (Finset.range (k + 1)).filter (fun i => 2 ≤ i),
            y ^ (i - 2) * (k.choose i : 𝓞 K), ?_⟩
          rw [hsum, add_assoc, add_sub_cancel_left]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
          rw [one_pow, mul_one, ← mul_assoc, ← pow_add, show 2 + (i - 2) = i by omega]
        rcases hexp with ⟨R, hR⟩
        have hy2_mem : y ^ 2 * R ∈ p.asIdeal ^ (t + m + 1) := by
          have hy_m : y ∈ p.asIdeal ^ m := (hmem_iff y m hy0).mpr (le_refl m)
          have hy2 : y ^ 2 ∈ p.asIdeal ^ (2 * m) := by
            rw [sq, two_mul, pow_add]; exact Ideal.mul_mem_mul hy_m hy_m
          exact Ideal.mul_mem_right R _ (Ideal.pow_le_pow_right (by omega) hy2)
        have hpow_sub : (1 + y) ^ k - 1 ∈ p.asIdeal ^ (t + m + 1) :=
          Ideal.pow_le_pow_right (by omega) hpow_mem
        have hky_mem : (k : 𝓞 K) * y ∈ p.asIdeal ^ (t + m + 1) := by
          have : (k : 𝓞 K) * y = ((1 + y) ^ k - 1) - y ^ 2 * R := by linear_combination -hR
          rw [this]; exact Ideal.sub_mem _ hpow_sub hy2_mem
        have hky_val := (hmem_iff ((k : 𝓞 K) * y) (t + m + 1) (mul_ne_zero hk_ne_O hy0)).mp hky_mem
        have hcount_mul : (Associates.mk p.asIdeal).count
            (Associates.mk (Ideal.span ({(k : 𝓞 K) * y} : Set (𝓞 K)))).factors = t + m := by
          have hsp : Ideal.span ({(k : 𝓞 K) * y} : Set (𝓞 K)) =
              Ideal.span ({(k : 𝓞 K)} : Set (𝓞 K)) * Ideal.span ({y} : Set (𝓞 K)) := by
            rw [Ideal.span_singleton_mul_span_singleton]
          have hk_sp : Ideal.span ({(k : 𝓞 K)} : Set (𝓞 K)) ≠ 0 := by
            rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hk_ne_O
          have hy_sp : Ideal.span ({y} : Set (𝓞 K)) ≠ 0 := by
            rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp hy0
          rw [hsp, ← Associates.mk_mul_mk,
            Associates.count_mul (Associates.mk_ne_zero.mpr hk_sp)
              (Associates.mk_ne_zero.mpr hy_sp)
              (Associates.prime_mk.mpr (Ideal.prime_of_isPrime p.ne_bot p.isPrime)).irreducible]
        omega
      -- Every fiber of `x ↦ π_t1 x.1` on `T` has size `≤ q ^ t` (since it lies in a single coset mod `p^(e - t)`)
      have hfiber_et : ∀ c : 𝓞 K ⧸ p.asIdeal ^ (t + 1),
          (T.filter (fun x => π_t1 x.1 = c)).card ≤ q ^ t := by
        intro c
        by_cases hne : (T.filter (fun x => π_t1 x.1 = c)).Nonempty
        · rcases hne with ⟨x₀, hx₀⟩
          have hx₀T : x₀ ∈ T := (Finset.mem_filter.mp hx₀).1
          have hx₀c : π_t1 x₀.1 = c := (Finset.mem_filter.mp hx₀).2
          -- Map `x` in fiber to `x * x₀⁻¹` which is `≡ 1 mod p^(e - t)`!
          let Ker := Finset.univ.filter (fun z : 𝓞 K ⧸ p.asIdeal ^ e => π_et z = 0)
          have hsub : (T.filter (fun x => π_t1 x.1 = c)).image (fun x => (x * x₀⁻¹ : (𝓞 K ⧸ p.asIdeal ^ e)ˣ).1 - 1) ⊆ Ker := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
            have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
            have hxc : π_t1 x.1 = c := (Finset.mem_filter.mp hx).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            let u := x * x₀⁻¹
            have hu_pow : u ^ k = 1 := by
              rw [mul_pow, inv_pow, (Finset.mem_filter.mp hxT).2, (Finset.mem_filter.mp hx₀T).2,
                inv_one, mul_one]
            obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective u.1
            have hr_t1 : r - 1 ∈ p.asIdeal ^ (t + 1) := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
              have h1 : π_t1 u.1 = 1 := by
                change π_t1 (x.1 * (x₀⁻¹).1) = 1
                rw [map_mul, hxc, ← hx₀c, ← map_mul]
                have : x₀.1 * (x₀⁻¹).1 = 1 := x₀.mul_inv
                rw [this, map_one]
              have h2 : Ideal.Quotient.mk (p.asIdeal ^ (t + 1)) r = π_t1 u.1 := by
                rw [← hr]; rfl
              rw [h2, h1, sub_self]
            have hr_pow : (1 + (r - 1)) ^ k - 1 ∈ p.asIdeal ^ e := by
              rw [add_sub_cancel, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hr]
              have : (u.1) ^ k = 1 := by rw [← Units.val_pow_eq_pow_val, hu_pow, Units.val_one]
              rw [this, sub_self]
            have hr_et := hbinom_val (r - 1) hr_t1 hr_pow
            have hmk : π_et (u.1 - 1) = Ideal.Quotient.mk (p.asIdeal ^ (e - t)) (r - 1) := by
              rw [map_sub, map_one, ← hr, map_sub, map_one]; rfl
            rw [hmk]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hr_et
          have hinj : Function.Injective (fun x : (𝓞 K ⧸ p.asIdeal ^ e)ˣ => (x * x₀⁻¹).1 - 1) := by
            intro x y hxy
            have h1 : (x * x₀⁻¹).1 = (y * x₀⁻¹).1 := sub_left_inj.mp hxy
            exact mul_right_cancel (Units.ext h1)
          have hker_card : Ker.card = q ^ t := by
            have hsurj : Function.Surjective π_et := Ideal.Quotient.factor_surjective _
            have hfin_et : Finite (𝓞 K ⧸ p.asIdeal ^ (e - t)) := by
              apply Nat.finite_of_card_ne_zero
              change Submodule.cardQuot (p.asIdeal ^ (e - t)) ≠ 0
              rw [← Ideal.absNorm_apply, map_pow]
              exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
            letI : Fintype (𝓞 K ⧸ p.asIdeal ^ (e - t)) := Fintype.ofFinite _
            have hmul_card : Fintype.card (𝓞 K ⧸ p.asIdeal ^ e) =
                Ker.card * Fintype.card (𝓞 K ⧸ p.asIdeal ^ (e - t)) := by
              have hfib : ∀ y : 𝓞 K ⧸ p.asIdeal ^ (e - t),
                  (Finset.univ.filter (fun z : 𝓞 K ⧸ p.asIdeal ^ e => π_et z = y)).card = Ker.card := by
                intro y
                obtain ⟨z₀, rfl⟩ := hsurj y
                refine Finset.card_bij (fun z _ => z - z₀) ?_ ?_ ?_
                · intro z hz
                  rw [Finset.mem_filter] at hz ⊢
                  exact ⟨Finset.mem_univ _, by rw [map_sub, hz.2, sub_self]⟩
                · intro z₁ _ z₂ _ h; exact sub_left_inj.mp h
                · intro w hw
                  refine ⟨w + z₀, ?_, add_sub_cancel_right w z₀⟩
                  rw [Finset.mem_filter] at hw ⊢
                  exact ⟨Finset.mem_univ _, by rw [map_add, hw.2, zero_add]⟩
              calc
                Fintype.card (𝓞 K ⧸ p.asIdeal ^ e) = (Finset.univ : Finset (𝓞 K ⧸ p.asIdeal ^ e)).card := rfl
                _ = ∑ y : 𝓞 K ⧸ p.asIdeal ^ (e - t),
                      (Finset.univ.filter (fun z : 𝓞 K ⧸ p.asIdeal ^ e => π_et z = y)).card := by
                    rw [← Finset.card_eq_sum_card_fiberwise (f := π_et) (t := Finset.univ)
                      (fun _ _ => Finset.mem_univ _)]
                _ = ∑ _y : 𝓞 K ⧸ p.asIdeal ^ (e - t), Ker.card := Finset.sum_congr rfl (fun y _ => hfib y)
                _ = Ker.card * Fintype.card (𝓞 K ⧸ p.asIdeal ^ (e - t)) := by
                    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
            have hc1 : Fintype.card (𝓞 K ⧸ p.asIdeal ^ e) = q ^ e := by
              rw [← Nat.card_eq_fintype_card]
              change Submodule.cardQuot (p.asIdeal ^ e) = q ^ e
              rw [← Ideal.absNorm_apply, map_pow]
            have hc2 : Fintype.card (𝓞 K ⧸ p.asIdeal ^ (e - t)) = q ^ (e - t) := by
              rw [← Nat.card_eq_fintype_card]
              change Submodule.cardQuot (p.asIdeal ^ (e - t)) = q ^ (e - t)
              rw [← Ideal.absNorm_apply, map_pow]
            rw [hc1, hc2] at hmul_card
            have hqe : q ^ e = q ^ t * q ^ (e - t) := by
              rw [← pow_add]; congr 1; omega
            rw [hqe] at hmul_card
            have hqpos : 0 < q ^ (e - t) :=
              pow_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)) _
            exact Nat.eq_of_mul_eq_mul_right hqpos hmul_card.symm
          calc
            (T.filter (fun x => π_t1 x.1 = c)).card
                = ((T.filter (fun x => π_t1 x.1 = c)).image (fun x => (x * x₀⁻¹).1 - 1)).card :=
              (Finset.card_image_of_injective _ hinj).symm
            _ ≤ Ker.card := Finset.card_le_card hsub
            _ = q ^ t := hker_card
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      calc
        T.card = ∑ c : 𝓞 K ⧸ p.asIdeal ^ (t + 1), (T.filter (fun x => π_t1 x.1 = c)).card := by
          exact Finset.card_eq_sum_card_fiberwise (f := fun x : (𝓞 K ⧸ p.asIdeal ^ e)ˣ => π_t1 x.1)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        _ ≤ ∑ _c : 𝓞 K ⧸ p.asIdeal ^ (t + 1), q ^ t := Finset.sum_le_sum fun c _ => hfiber_et c
        _ = Fintype.card (𝓞 K ⧸ p.asIdeal ^ (t + 1)) * q ^ t := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = q ^ (t + 1) * q ^ t := by
          congr 1
          rw [← Nat.card_eq_fintype_card]
          change Submodule.cardQuot (p.asIdeal ^ (t + 1)) = q ^ (t + 1)
          rw [← Ideal.absNorm_apply, map_pow]
        _ = q ^ (2 * t + 1) := by rw [← pow_add]; congr 1; omega
  · -- Case `p ∤ k`: `π_p : (𝓞 K ⧸ p^e)ˣ → (𝓞 K ⧸ p)ˣ` is injective on `k`-torsion!
    -- Indeed, `ker(π_p)` has order `q^(e-1)`, and `p ∤ k` implies `gcd(q, k) = 1`!
    let π_p : 𝓞 K ⧸ p.asIdeal ^ e →+* 𝓞 K ⧸ p.asIdeal :=
      Ideal.Quotient.factor (Ideal.pow_le_self (by omega))
    haveI : Ideal.IsMaximal p.asIdeal := p.isMaximal
    letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    have hcop : Nat.Coprime q k := by
      -- Every prime `r ∣ q` satisfies `(r : 𝓞 K) ∈ p.asIdeal` (since `q = #(𝓞 K / p)` is a power of `char(𝓞 K / p)`),
      -- so if `r ∣ k` then `(k : 𝓞 K) ∈ p.asIdeal`, contradiction!
      by_contra hnc
      obtain ⟨r, hr_prime, hr_q, hr_k⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hr_char : (r : 𝓞 K ⧸ p.asIdeal) = 0 := by
        have hchar : (ringChar (𝓞 K ⧸ p.asIdeal)) ∣ q := by
          have h1 : (q : 𝓞 K ⧸ p.asIdeal) = 0 := by
            have hmem : (q : 𝓞 K) ∈ p.asIdeal := Ideal.absNorm_mem p.asIdeal
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          exact ringChar.dvd h1
        -- Even simpler: `q` is a power of `ringChar (𝓞 K ⧸ p)` (char of finite field is prime!)
        have hpos_q : 0 < q := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
        have hchar_prime : Nat.Prime (ringChar (𝓞 K ⧸ p.asIdeal)) := by
          have hne0 : ringChar (𝓞 K ⧸ p.asIdeal) ≠ 0 := by
            intro h0
            have h1 : (q : 𝓞 K ⧸ p.asIdeal) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem p.asIdeal)
            have := ringChar.dvd h1
            rw [h0, zero_dvd_iff] at this
            omega
          exact (CharP.char_is_prime_or_zero (𝓞 K ⧸ p.asIdeal) (ringChar (𝓞 K ⧸ p.asIdeal))).resolve_right hne0
        have hcard_pow : ∃ n : ℕ, Fintype.card (𝓞 K ⧸ p.asIdeal) = (ringChar (𝓞 K ⧸ p.asIdeal)) ^ n := by
          obtain ⟨n, hcard⟩ := FiniteField.card (𝓞 K ⧸ p.asIdeal) (ringChar (𝓞 K ⧸ p.asIdeal))
          exact ⟨n, hcard.2⟩
        rcases hcard_pow with ⟨n, hn⟩
        have hq_eq : q = (ringChar (𝓞 K ⧸ p.asIdeal)) ^ n := by
          rw [← hn, ← Nat.card_eq_fintype_card]
          change Ideal.absNorm p.asIdeal = Submodule.cardQuot p.asIdeal
          exact Ideal.absNorm_apply p.asIdeal
        rw [hq_eq] at hr_q
        have hr_eq : r = ringChar (𝓞 K ⧸ p.asIdeal) :=
          (Nat.prime_dvd_prime_iff_eq hr_prime hchar_prime).mp (hr_prime.dvd_of_dvd_pow hr_q)
        rw [hr_eq, ringChar.Nat.cast_ringChar]
      obtain ⟨m, rfl⟩ := hr_k
      have hk0 : ((r * m : ℕ) : 𝓞 K ⧸ p.asIdeal) = 0 := by
        rw [Nat.cast_mul, hr_char, zero_mul]
      exact hpk (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hk0))
    have hinj_T : Set.InjOn (fun x : (𝓞 K ⧸ p.asIdeal ^ e)ˣ => π_p x.1) (T : Set _) := by
      intro x hx y hy heq
      let u := x * y⁻¹
      have hu_pow : u ^ k = 1 := by
        rw [mul_pow, inv_pow, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, inv_one, mul_one]
      have hu_one : π_p u.1 = 1 := by
        dsimp only at heq
        change π_p (x.1 * (y⁻¹).1) = 1
        rw [map_mul, heq, ← map_mul, y.mul_inv, map_one]
      -- `u.1 - 1 ∈ ker π_p`, so `(u.1 - 1)^e = 0`, wait: `u` lies in `ker (Units.map π_p)` which has order dividing `q^(e-1)`!
      let KerU : Subgroup (𝓞 K ⧸ p.asIdeal ^ e)ˣ := MonoidHom.ker (Units.map π_p.toMonoidHom)
      have hu_ker : u ∈ KerU := by
        change Units.map π_p.toMonoidHom u = 1
        exact Units.ext hu_one
      -- Cardinality of `KerU` divides `q^(e-1)`: actually `u.1 = 1 + z` with `z ∈ p`, so `z^e = 0`!
      -- Even simpler: `KerU` injects into `ker π_p` (via `u ↦ u.1 - 1`), whose cardinality is `q^(e-1)`!
      -- Wait: `orderOf u` divides `Fintype.card KerU`? Wait: `KerU` is a subgroup of `(𝓞 K / p^e)ˣ` of order `q^(e-1)` (exact bijection `z ↦ 1 + z` with `ker π_p` because `1 + z` is ALWAYS a unit when `z ∈ p / p^e`!).
      have hcard_kerU : Fintype.card KerU = q ^ (e - 1) := by
        let KerA := RingHom.ker π_p
        have hkerA_card : Fintype.card KerA = q ^ (e - 1) := by
          have hsurj : Function.Surjective π_p := Ideal.Quotient.factor_surjective _
          have hfib : ∀ y : 𝓞 K ⧸ p.asIdeal,
              (Finset.univ.filter (fun z : 𝓞 K ⧸ p.asIdeal ^ e => π_p z = y)).card = Fintype.card KerA := by
            intro y
            obtain ⟨z₀, rfl⟩ := hsurj y
            rw [Fintype.card_subtype]
            refine Finset.card_bij (fun z _ => z - z₀) ?_ ?_ ?_
            · intro z hz
              rw [Finset.mem_filter] at hz ⊢
              exact ⟨Finset.mem_univ _, by change π_p (z - z₀) = 0; rw [map_sub, hz.2, sub_self]⟩
            · intro z₁ _ z₂ _ h; exact sub_left_inj.mp h
            · intro w hw
              refine ⟨w + z₀, ?_, add_sub_cancel_right w z₀⟩
              rw [Finset.mem_filter] at hw ⊢
              exact ⟨Finset.mem_univ _, by rw [map_add]; change π_p w + _ = _; rw [hw.2, zero_add]⟩
          have h1 : Fintype.card (𝓞 K ⧸ p.asIdeal ^ e) = Fintype.card KerA * q := by
            have hq : Fintype.card (𝓞 K ⧸ p.asIdeal) = q := by
              rw [← Nat.card_eq_fintype_card]
              change Submodule.cardQuot p.asIdeal = Ideal.absNorm p.asIdeal
              exact (Ideal.absNorm_apply p.asIdeal).symm
            calc
              Fintype.card (𝓞 K ⧸ p.asIdeal ^ e) = (Finset.univ : Finset (𝓞 K ⧸ p.asIdeal ^ e)).card := rfl
              _ = ∑ y : 𝓞 K ⧸ p.asIdeal,
                    (Finset.univ.filter (fun z : 𝓞 K ⧸ p.asIdeal ^ e => π_p z = y)).card :=
                  Finset.card_eq_sum_card_fiberwise (f := π_p) (t := Finset.univ)
                    (fun _ _ => Finset.mem_univ _)
              _ = ∑ _y : 𝓞 K ⧸ p.asIdeal, Fintype.card KerA := Finset.sum_congr rfl (fun y _ => hfib y)
              _ = Fintype.card KerA * q := by
                  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hq]
          have hc1 : Fintype.card (𝓞 K ⧸ p.asIdeal ^ e) = q ^ e := by
            rw [← Nat.card_eq_fintype_card]
            change Submodule.cardQuot (p.asIdeal ^ e) = q ^ e
            rw [← Ideal.absNorm_apply, map_pow]
          rw [hc1] at h1
          have hqe : q ^ e = q ^ (e - 1) * q := by
            rw [← pow_succ]; congr 1; omega
          rw [hqe] at h1
          have hqpos : 0 < q := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
          exact Nat.eq_of_mul_eq_mul_right hqpos h1.symm
        -- Bijection `KerU ≃ KerA` via `u ↦ u.1.1 - 1` and `z ↦ 1 + z` (since `z^e = 0` makes `1 + z` a unit!)
        have hnilp : ∀ z : KerA, (z : 𝓞 K ⧸ p.asIdeal ^ e) ^ e = 0 := by
          intro ⟨z, hz⟩
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
          have hr : r ∈ p.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hz
          rw [← map_pow]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hr e)
        have hbij : Function.Bijective (fun w : KerU => (⟨w.1.1 - 1, by
            change π_p (w.1.1 - 1) = 0
            rw [map_sub, map_one]
            have hw : π_p w.1.1 = 1 := congrArg Units.val w.2
            rw [hw, sub_self]⟩ : KerA)) := by
          constructor
          · intro w₁ w₂ h
            have h1 : w₁.1.1 - 1 = w₂.1.1 - 1 := congrArg Subtype.val h
            exact Subtype.ext (Units.ext (sub_left_inj.mp h1))
          · intro z
            have hisUnit : IsUnit (1 + (z : 𝓞 K ⧸ p.asIdeal ^ e)) :=
              IsNilpotent.isUnit_one_add ⟨e, hnilp z⟩
            refine ⟨⟨hisUnit.unit, ?_⟩, ?_⟩
            · apply Units.ext
              change π_p (1 + (z : 𝓞 K ⧸ p.asIdeal ^ e)) = 1
              rw [map_add, map_one, z.2, add_zero]
            · ext; simp
        rw [Fintype.card_of_bijective hbij, hkerA_card]
      have hord_dvd1 : orderOf (⟨u, hu_ker⟩ : KerU) ∣ q ^ (e - 1) := by
        rw [← hcard_kerU]; exact orderOf_dvd_card
      have hord_dvd2 : orderOf (⟨u, hu_ker⟩ : KerU) ∣ k := by
        rw [orderOf_dvd_iff_pow_eq_one]
        exact Subtype.ext hu_pow
      have hcop_pow : Nat.Coprime (q ^ (e - 1)) k := hcop.pow_left _
      have hord1 : orderOf (⟨u, hu_ker⟩ : KerU) = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop_pow hord_dvd1 hord_dvd2
      have hu1 : u = 1 := congrArg Subtype.val (orderOf_eq_one_iff.mp hord1)
      exact mul_inv_eq_one.mp hu1
    -- Image of `T` under `π_p` lies in roots of `X ^ k - 1` over the field `𝓞 K ⧸ p`
    let P_poly : Polynomial (𝓞 K ⧸ p.asIdeal) := Polynomial.X ^ k - 1
    have hP_ne : P_poly ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial (𝓞 K ⧸ p.asIdeal) => f.coeff k) h0
      simp only [P_poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
        ↓reduceIte, Polynomial.coeff_zero] at hc
      have hk0 : k ≠ 0 := by omega
      simp [hk0] at hc
    have hsub_roots : T.image (fun x : (𝓞 K ⧸ p.asIdeal ^ e)ˣ => π_p x.1) ⊆ P_poly.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P_poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have hx_pow : (x.1) ^ k = 1 := by
        rw [← Units.val_pow_eq_pow_val, (Finset.mem_filter.mp hx).2, Units.val_one]
      rw [← map_pow, hx_pow, map_one, sub_self]
    calc
      T.card = (T.image (fun x : (𝓞 K ⧸ p.asIdeal ^ e)ˣ => π_p x.1)).card :=
        (Finset.card_image_of_injOn hinj_T).symm
      _ ≤ P_poly.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ P_poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ P_poly.natDegree := Polynomial.card_roots' P_poly
      _ ≤ k := by
        dsimp only [P_poly]
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

/-! ### Section 5: CRT `k`-th Root Count, Divisor Function `τ(I)`, and Ideal Sums -/

/-- CRT bound for `x^k = c` in `(𝓞 K ⧸ I)ˣ`: at most `C_k * k ^ ω(I)` solutions. -/
lemma card_units_pow_eq_const_quot {K : Type} [Field K] [NumberField K]
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C_k : ℝ, 1 ≤ C_k ∧ ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ (c : (𝓞 K ⧸ I)ˣ),
      (Nat.card {x : (𝓞 K ⧸ I)ˣ // x ^ k = c} : ℝ) ≤ C_k * (k : ℝ) ^ omegaIdeal I := by
  classical
  have hk_ne : (k : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_sp_ne : Ideal.span ({(k : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hk_ne
  let BadP : Finset (Ideal (𝓞 K)) := (normalizedFactors (Ideal.span ({(k : 𝓞 K)} : Set (𝓞 K)))).toFinset
  let C_k : ℝ := ∏ p ∈ BadP, ((Ideal.absNorm p : ℝ) ^
    (2 * ((Associates.mk p).count
      (Associates.mk (Ideal.span ({(k : 𝓞 K)} : Set (𝓞 K)))).factors) + 1))
  have hCk_ge1 : 1 ≤ C_k := by
    have : (∏ _p ∈ BadP, (1 : ℝ)) ≤ C_k := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
      have hp_ne : p ≠ ⊥ := (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
      have hq1 : (1 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp_ne)
      exact one_le_pow₀ hq1
    simpa using this
  refine ⟨C_k, hCk_ge1, ?_⟩
  intro I hI c
  -- Step 1: reduce `x^k = c` to `u^k = 1`
  have hle_one : Nat.card {x : (𝓞 K ⧸ I)ˣ // x ^ k = c} ≤
      Nat.card {u : (𝓞 K ⧸ I)ˣ // u ^ k = 1} := by
    by_cases hne : Nonempty {x : (𝓞 K ⧸ I)ˣ // x ^ k = c}
    · rcases hne with ⟨⟨x₀, hx₀⟩⟩
      have hfinI : Finite (𝓞 K ⧸ I) := by
        apply Nat.finite_of_card_ne_zero
        change Submodule.cardQuot I ≠ 0
        rw [← Ideal.absNorm_apply]
        exact mt Ideal.absNorm_eq_zero_iff.mp hI
      have hfinU : Finite (𝓞 K ⧸ I)ˣ := Finite.of_injective Units.val Units.val_injective
      refine Nat.card_le_card_of_injective
        (fun x : {x : (𝓞 K ⧸ I)ˣ // x ^ k = c} =>
          (⟨x.1 * x₀⁻¹, by rw [mul_pow, inv_pow, x.2, hx₀, mul_inv_cancel]⟩ :
            {u : (𝓞 K ⧸ I)ˣ // u ^ k = 1})) ?_
      intro x y hxy
      exact Subtype.ext (mul_right_cancel (congrArg Subtype.val hxy))
    · haveI : IsEmpty {x : (𝓞 K ⧸ I)ˣ // x ^ k = c} := not_nonempty_iff.mp hne
      simp [Nat.card_eq_fintype_card]
  -- Step 2: factor `I = ⨅ p : P, p ^ e_p` via CRT
  let P : Finset (Ideal (𝓞 K)) := (normalizedFactors I).toFinset
  let f : P → Ideal (𝓞 K) := fun p => p.1 ^ Multiset.count p.1 (normalizedFactors I)
  have hp_isPrime : ∀ p : P, p.1.IsPrime := fun p =>
    Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2))
  have hp_ne_bot : ∀ p : P, p.1 ≠ ⊥ := fun p =>
    (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)).ne_zero
  have hp_isMax : ∀ p : P, p.1.IsMaximal := fun p =>
    (hp_isPrime p).isMaximal (hp_ne_bot p)
  have he_pos : ∀ p : P, 1 ≤ Multiset.count p.1 (normalizedFactors I) := fun p =>
    Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp p.2))
  have hcop : Pairwise (Function.onFun IsCoprime f) := by
    intro p₁ p₂ hne
    have hne' : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
    have hcop1 : IsCoprime p₁.1 p₂.1 :=
      Ideal.isCoprime_iff_sup_eq.mpr ((hp_isMax p₁).coprime_of_ne (hp_isMax p₂) hne')
    exact (hcop1.pow_left).pow_right
  have hI_eq_iInf : I = ⨅ p : P, f p := by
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
            ← Finset.mul_prod_erase _ _ ha]
          rw [Multiset.count_cons_self, pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun b hb => ?_
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hb).1]
        · rw [Finset.prod_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (by simpa using ha), pow_one]
          congr 1
          refine Finset.prod_congr rfl fun b hb => ?_
          have hba : b ≠ a := fun h => ha (h ▸ hb)
          rw [Multiset.count_cons_of_ne hba]
    have hcop_fin : (P : Set (Ideal (𝓞 K))).Pairwise
        (Function.onFun IsCoprime fun p => p ^ Multiset.count p (normalizedFactors I)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      exact @hcop ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ (fun h => hne (congrArg Subtype.val h))
    rw [hprod_eq, Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop_fin, iInf_subtype']
  -- Ring isomorphism `(𝓞 K ⧸ I) ≃+* ∀ p : P, 𝓞 K ⧸ f p`
  let eRing : (𝓞 K ⧸ I) ≃+* ∀ p : P, 𝓞 K ⧸ f p :=
    (Ideal.quotEquivOfEq hI_eq_iInf).trans (Ideal.quotientInfRingEquivPiQuotient f hcop)
  let eSol : {u : (𝓞 K ⧸ I)ˣ // u ^ k = 1} ≃
      ∀ p : P, {u : (𝓞 K ⧸ f p)ˣ // u ^ k = 1} :=
    { toFun := fun ⟨u, hu⟩ p =>
        ⟨Units.map (Pi.evalRingHom (fun q : P => 𝓞 K ⧸ f q) p |>.comp eRing.toRingHom).toMonoidHom u, by
          rw [← map_pow, hu, map_one]⟩
      invFun := fun g =>
        let u : (𝓞 K ⧸ I)ˣ :=
          { val := eRing.symm (fun p => (g p).1.1)
            inv := eRing.symm (fun p => ((g p).1⁻¹).1)
            val_inv := by
              rw [← map_mul]
              have h1 : (fun p : P => (g p).1.1) * (fun p : P => ((g p).1⁻¹).1) = 1 := by
                funext p; exact (g p).1.val_inv
              rw [h1, map_one]
            inv_val := by
              rw [← map_mul]
              have h1 : (fun p : P => ((g p).1⁻¹).1) * (fun p : P => (g p).1.1) = 1 := by
                funext p; exact (g p).1.inv_val
              rw [h1, map_one] }
        ⟨u, by
          apply Units.ext
          change (eRing.symm (fun p => (g p).1.1)) ^ k = 1
          rw [← map_pow]
          have h1 : (fun p : P => (g p).1.1) ^ k = 1 := by
            funext p
            change ((g p).1.1) ^ k = 1
            rw [← Units.val_pow_eq_pow_val, (g p).2, Units.val_one]
          rw [h1, map_one]⟩
      left_inv := fun ⟨u, _⟩ => by
        apply Subtype.ext; apply Units.ext
        change eRing.symm (fun p => eRing u.1 p) = u.1
        exact eRing.symm_apply_apply u.1
      right_inv := fun g => by
        funext p; apply Subtype.ext; apply Units.ext
        change eRing (eRing.symm (fun q => (g q).1.1)) p = (g p).1.1
        rw [eRing.apply_symm_apply] }
  have hcard_prod : Nat.card {u : (𝓞 K ⧸ I)ˣ // u ^ k = 1} =
      ∏ p : P, Nat.card {u : (𝓞 K ⧸ f p)ˣ // u ^ k = 1} := by
    rw [Nat.card_congr eSol, Nat.card_pi]
  have hcard_bound : (Nat.card {u : (𝓞 K ⧸ I)ˣ // u ^ k = 1} : ℝ) ≤
      C_k * (k : ℝ) ^ omegaIdeal I := by
    rw [hcard_prod, Nat.cast_prod]
    let boundOf : P → ℝ := fun p =>
      if (k : 𝓞 K) ∈ p.1 then
        (Ideal.absNorm p.1 : ℝ) ^ (2 * ((Associates.mk p.1).count
          (Associates.mk (Ideal.span ({(k : 𝓞 K)} : Set (𝓞 K)))).factors) + 1)
      else (k : ℝ)
    have hstep1 : (∏ p : P, (Nat.card {u : (𝓞 K ⧸ f p)ˣ // u ^ k = 1} : ℝ)) ≤
        ∏ p : P, boundOf p := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p _ => ?_)
      let h1spec : HeightOneSpectrum (𝓞 K) := ⟨p.1, hp_isPrime p, hp_ne_bot p⟩
      have hbd := card_units_pow_eq_one_prime_pow h1spec k
        (Multiset.count p.1 (normalizedFactors I)) hk (he_pos p)
      dsimp only [boundOf]
      split_ifs with hpk
      · rw [if_pos hpk] at hbd
        exact_mod_cast hbd
      · rw [if_neg hpk] at hbd
        exact_mod_cast hbd
    have hstep2 : (∏ p : P, boundOf p) ≤ C_k * (k : ℝ) ^ omegaIdeal I := by
      have hbad_sub : ∀ p : P, (k : 𝓞 K) ∈ p.1 → p.1 ∈ BadP := by
        intro p hpk
        rw [Multiset.mem_toFinset]
        have hdvd : p.1 ∣ Ideal.span ({(k : 𝓞 K)} : Set (𝓞 K)) :=
          Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpk))
        have hpr : Prime p.1 := prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)
        have hmem := dvd_iff_normalizedFactors_le_normalizedFactors hpr.ne_zero hk_sp_ne |>.mp hdvd
        have h1 : p.1 ∈ normalizedFactors p.1 := by
          have := normalizedFactors_irreducible hpr.irreducible
          rw [this, Multiset.mem_singleton]
          exact associated_iff_eq.mp (normalize_associated p.1) |>.symm
        exact Multiset.mem_of_le hmem h1
      -- Split product over `P` into `(k ∈ p)` and `(k ∉ p)`
      have hprod_split : (∏ p : P, boundOf p) =
          (∏ p ∈ Finset.univ.filter (fun p : P => (k : 𝓞 K) ∈ p.1), boundOf p) *
          (∏ p ∈ Finset.univ.filter (fun p : P => (k : 𝓞 K) ∉ p.1), boundOf p) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : P => (k : 𝓞 K) ∈ p.1) boundOf).symm
      rw [hprod_split]
      have hpart1 : (∏ p ∈ Finset.univ.filter (fun p : P => (k : 𝓞 K) ∈ p.1), boundOf p) ≤ C_k := by
        let gBad : Ideal (𝓞 K) → ℝ := fun q =>
          (Ideal.absNorm q : ℝ) ^ (2 * ((Associates.mk q).count
            (Associates.mk (Ideal.span ({(k : 𝓞 K)} : Set (𝓞 K)))).factors) + 1)
        have heq1 : (∏ p ∈ Finset.univ.filter (fun p : P => (k : 𝓞 K) ∈ p.1), boundOf p) =
            ∏ q ∈ (Finset.univ.filter (fun p : P => (k : 𝓞 K) ∈ p.1)).image Subtype.val, gBad q := by
          rw [Finset.prod_image (fun x _ y _ h => Subtype.ext h)]
          refine Finset.prod_congr rfl fun p hp => ?_
          dsimp only [boundOf, gBad]
          rw [if_pos (Finset.mem_filter.mp hp).2]
        rw [heq1]
        have hsub_bad : (Finset.univ.filter (fun p : P => (k : 𝓞 K) ∈ p.1)).image Subtype.val ⊆ BadP := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          exact hbad_sub p (Finset.mem_filter.mp hp).2
        have hge1 : ∀ q ∈ BadP, 1 ≤ gBad q := by
          intro q hq
          have hq_ne : q ≠ ⊥ := (prime_of_normalized_factor q (Multiset.mem_toFinset.mp hq)).ne_zero
          exact one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq_ne))
        have hsdiff : C_k =
            (∏ q ∈ (Finset.univ.filter (fun p : P => (k : 𝓞 K) ∈ p.1)).image Subtype.val, gBad q) *
            (∏ q ∈ BadP \ ((Finset.univ.filter (fun p : P => (k : 𝓞 K) ∈ p.1)).image Subtype.val), gBad q) := by
          change ∏ q ∈ BadP, gBad q = _
          rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_bad]
        rw [hsdiff]
        have hnonneg : 0 ≤ ∏ q ∈ (Finset.univ.filter (fun p : P => (k : 𝓞 K) ∈ p.1)).image Subtype.val, gBad q :=
          Finset.prod_nonneg fun q hq => by linarith [hge1 q (hsub_bad hq)]
        have hge1_rest : 1 ≤ ∏ q ∈ BadP \ ((Finset.univ.filter (fun p : P => (k : 𝓞 K) ∈ p.1)).image Subtype.val), gBad q := by
          have := Finset.prod_le_prod₀ (s := BadP \ ((Finset.univ.filter (fun p : P => (k : 𝓞 K) ∈ p.1)).image Subtype.val))
            (f := fun _ => (1 : ℝ)) (g := gBad) (fun _ _ => zero_le_one) (fun q hq => hge1 q (Finset.mem_sdiff.mp hq).1)
          simpa using this
        nlinarith
      have hpart2 : (∏ p ∈ Finset.univ.filter (fun p : P => (k : 𝓞 K) ∉ p.1), boundOf p) ≤
          (k : ℝ) ^ omegaIdeal I := by
        have heq2 : (∏ p ∈ Finset.univ.filter (fun p : P => (k : 𝓞 K) ∉ p.1), boundOf p) =
            (k : ℝ) ^ (Finset.univ.filter (fun p : P => (k : 𝓞 K) ∉ p.1)).card := by
          rw [← Finset.prod_const]
          refine Finset.prod_congr rfl fun p hp => ?_
          dsimp only [boundOf]; rw [if_neg (Finset.mem_filter.mp hp).2]
        rw [heq2]
        have hcard_le : (Finset.univ.filter (fun p : P => (k : 𝓞 K) ∉ p.1)).card ≤ omegaIdeal I := by
          calc
            (Finset.univ.filter (fun p : P => (k : 𝓞 K) ∉ p.1)).card ≤ (Finset.univ : Finset P).card :=
              Finset.card_filter_le _ _
            _ = P.card := by simp
            _ = omegaIdeal I := rfl
        exact pow_le_pow_right₀ (by exact_mod_cast hk) hcard_le
      exact mul_le_mul hpart1 hpart2
        (Finset.prod_nonneg fun p _ => by dsimp only [boundOf]; split_ifs <;> positivity)
        (by linarith)
    exact hstep1.trans hstep2
  exact le_trans (by exact_mod_cast hle_one) hcard_bound

/-- Universal divisor-count bound `τ(I) ≤ C * N(I)^ε` for all nonzero ideals `I`. -/
lemma tauIdeal_bound {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      ({J : Ideal (𝓞 K) | J ∣ I}.Finite ∧
        (({J : Ideal (𝓞 K) | J ∣ I}.ncard : ℝ) ≤ C * (Ideal.absNorm I : ℝ) ^ ε)) := by
  classical
  let T₀ : ℝ := max 2 ((2 : ℝ) ^ (1 / ε))
  obtain ⟨_, _, hid⟩ := ideals_norm_le_finite_and_count hK ι
  have hfin_small := (hid T₀ (by linarith [le_max_left 2 ((2 : ℝ) ^ (1 / ε))])).1
  let Small : Finset (Ideal (𝓞 K)) := hfin_small.toFinset
  let C_sm : ℝ := 1 / (ε * Real.log 2) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCsm_ge1 : 1 ≤ C_sm := by
    dsimp only [C_sm]
    have hpos : 0 < 1 / (ε * Real.log 2) := by positivity
    linarith
  refine ⟨C_sm ^ Small.card, pow_pos (by linarith) _, ?_⟩
  intro I hI
  let P : Finset (Ideal (𝓞 K)) := (normalizedFactors I).toFinset
  let e : P → ℕ := fun p => Multiset.count p.1 (normalizedFactors I)
  -- Every divisor `J ∣ I` is uniquely determined by its exponent tuple `g : P → ℕ` with `g p ≤ e p`
  let Box : Finset (∀ p : P, ℕ) := Fintype.piFinset (fun p : P => Finset.range (e p + 1))
  let toIdeal : (∀ p : P, ℕ) → Ideal (𝓞 K) := fun g => ∏ p : P, p.1 ^ g p
  have hsub_img : {J : Ideal (𝓞 K) | J ∣ I} ⊆ (Box.image toIdeal : Set (Ideal (𝓞 K))) := by
    intro J hJ
    rw [Finset.mem_coe, Finset.mem_image]
    have hJ_ne : J ≠ ⊥ := by
      intro h0
      have hJ' : J ∣ I := hJ
      rw [h0, ← Ideal.zero_eq_bot, zero_dvd_iff] at hJ'
      exact hI (hJ'.trans Ideal.zero_eq_bot)
    have hle_nf : normalizedFactors J ≤ normalizedFactors I :=
      (dvd_iff_normalizedFactors_le_normalizedFactors hJ_ne hI).mp hJ
    refine ⟨fun p => Multiset.count p.1 (normalizedFactors J), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro p
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Multiset.count_le_of_le p.1 hle_nf)
    · -- `∏ p : P, p.1 ^ count p (nf J) = J`
      have h1 := associated_iff_eq.mp (prod_normalizedFactors hJ_ne)
      dsimp only [toIdeal]
      have hsub_P : (normalizedFactors J).toFinset ⊆ P := fun q hq =>
        Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle_nf (Multiset.mem_toFinset.mp hq))
      have hprod_J : (normalizedFactors J).prod =
          ∏ q ∈ (normalizedFactors J).toFinset, q ^ Multiset.count q (normalizedFactors J) := by
        suffices ∀ s : Multiset (Ideal (𝓞 K)), s.prod = ∏ q ∈ s.toFinset, q ^ Multiset.count q s by
          exact this (normalizedFactors J)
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
      have hcoe : (∏ p : P, p.1 ^ Multiset.count p.1 (normalizedFactors J)) =
          ∏ q ∈ P, q ^ Multiset.count q (normalizedFactors J) :=
        Finset.prod_coe_sort P (fun q => q ^ Multiset.count q (normalizedFactors J))
      rw [hcoe]
      refine (Finset.prod_subset hsub_P fun q _ hq_not => ?_).symm.trans (hprod_J.symm.trans h1)
      rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hq_not), pow_zero]
  have hfin : {J : Ideal (𝓞 K) | J ∣ I}.Finite := (Box.image toIdeal).finite_toSet.subset hsub_img
  refine ⟨hfin, ?_⟩
  have hcard_le : {J : Ideal (𝓞 K) | J ∣ I}.ncard ≤ ∏ p : P, (e p + 1) := by
    calc
      {J : Ideal (𝓞 K) | J ∣ I}.ncard ≤ (Box.image toIdeal : Set (Ideal (𝓞 K))).ncard :=
        Set.ncard_le_ncard hsub_img (Box.image toIdeal).finite_toSet
      _ = (Box.image toIdeal).card := Set.ncard_coe_finset _
      _ ≤ Box.card := Finset.card_image_le
      _ = ∏ p : P, (e p + 1) := by
        dsimp only [Box]
        rw [Fintype.card_piFinset]
        refine Finset.prod_congr rfl fun p _ => Finset.card_range _
  -- Bound `∏ (e p + 1) ≤ C_sm ^ Small.card * N(I)^ε`
  have hNI_eq : (Ideal.absNorm I : ℝ) = ∏ p : P, (Ideal.absNorm p.1 : ℝ) ^ e p := by
    have hprod_I : I = ∏ p : P, p.1 ^ e p := by
      have h1 := associated_iff_eq.mp (prod_normalizedFactors hI)
      rw [← h1]
      change (normalizedFactors I).prod = ∏ p : P, p.1 ^ Multiset.count p.1 (normalizedFactors I)
      rw [Finset.prod_coe_sort P (fun q => q ^ Multiset.count q (normalizedFactors I))]
      suffices ∀ s : Multiset (Ideal (𝓞 K)), s.prod = ∏ q ∈ s.toFinset, q ^ Multiset.count q s by
        exact this (normalizedFactors I)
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
    rw [hprod_I, map_prod]
    simp only [map_pow, Nat.cast_prod, Nat.cast_pow]
  have hq_ge2 : ∀ p : P, (2 : ℝ) ≤ (Ideal.absNorm p.1 : ℝ) := by
    intro p
    have hp_pr := Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2))
    have hp_ne := (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)).ne_zero
    have hne1 : Ideal.absNorm p.1 ≠ 1 := by
      intro h1; exact hp_pr.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    have hpos : 0 < Ideal.absNorm p.1 := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp_ne)
    exact_mod_cast (show 2 ≤ Ideal.absNorm p.1 by omega)
  have hterm : ∀ p : P, ((e p + 1 : ℕ) : ℝ) ≤
      (if p.1 ∈ Small then C_sm else 1) * ((Ideal.absNorm p.1 : ℝ) ^ e p) ^ ε := by
    intro p
    have hq2 := hq_ge2 p
    have hpow_eq : ((Ideal.absNorm p.1 : ℝ) ^ e p) ^ ε = ((Ideal.absNorm p.1 : ℝ) ^ ε) ^ e p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm,
        Real.rpow_mul (by linarith), Real.rpow_natCast]
    rw [hpow_eq]
    split_ifs with hsm
    · -- Small prime: `(a + 1) ≤ C_sm * (2^ε)^a ≤ C_sm * (q^ε)^a`
      have h2_le_q : (2 : ℝ) ^ ε ≤ (Ideal.absNorm p.1 : ℝ) ^ ε :=
        Real.rpow_le_rpow (by norm_num) hq2 (le_of_lt hε)
      have h1 : ((e p + 1 : ℕ) : ℝ) ≤ C_sm * ((2 : ℝ) ^ ε) ^ e p := by
        have hexp_eq : ((2 : ℝ) ^ ε) ^ e p = Real.exp (ε * Real.log 2 * (e p : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos two_pos]
          congr 1; ring
        rw [hexp_eq]
        have hlin := Real.add_one_le_exp (ε * Real.log 2 * (e p : ℝ))
        have hge1 : 1 ≤ Real.exp (ε * Real.log 2 * (e p : ℝ)) :=
          Real.one_le_exp (by positivity)
        have hdiv : (e p : ℝ) ≤ (1 / (ε * Real.log 2)) * Real.exp (ε * Real.log 2 * (e p : ℝ)) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        push_cast
        dsimp only [C_sm]
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2_le_q _) (by linarith))
    · -- Large prime: `q > T₀ ≥ 2^(1/ε)`, so `q^ε ≥ 2`, hence `a + 1 ≤ 2^a ≤ (q^ε)^a`
      rw [one_mul]
      have hp_ne := (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)).ne_zero
      have hgt : T₀ < (Ideal.absNorm p.1 : ℝ) := by
        by_contra hle; push Not at hle
        exact hsm (hfin_small.mem_toFinset.mpr ⟨hp_ne, hle⟩)
      have hqeps : (2 : ℝ) ≤ (Ideal.absNorm p.1 : ℝ) ^ ε := by
        have hge : (2 : ℝ) ^ (1 / ε) ≤ (Ideal.absNorm p.1 : ℝ) :=
          le_trans (le_max_right _ _) (le_of_lt hgt)
        have hr := Real.rpow_le_rpow (by positivity) hge (le_of_lt hε)
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one] at hr
      have hnat : e p + 1 ≤ 2 ^ e p := by
        induction (e p) with
        | zero => norm_num
        | succ m ih => rw [pow_succ]; omega
      calc
        ((e p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e p := by exact_mod_cast hnat
        _ ≤ ((Ideal.absNorm p.1 : ℝ) ^ ε) ^ e p := pow_le_pow_left₀ (by norm_num) hqeps _
  calc
    ({J : Ideal (𝓞 K) | J ∣ I}.ncard : ℝ)
        ≤ ∏ p : P, ((e p + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∏ p : P, ((if p.1 ∈ Small then C_sm else 1) * ((Ideal.absNorm p.1 : ℝ) ^ e p) ^ ε) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p _ => hterm p)
    _ = (∏ p : P, if p.1 ∈ Small then C_sm else 1) * (∏ p : P, ((Ideal.absNorm p.1 : ℝ) ^ e p) ^ ε) :=
      Finset.prod_mul_distrib
    _ = (∏ p : P, if p.1 ∈ Small then C_sm else 1) * (Ideal.absNorm I : ℝ) ^ ε := by
      congr 1
      rw [hNI_eq, Real.finsetProd_rpow Finset.univ (fun p : P => (Ideal.absNorm p.1 : ℝ) ^ e p)
        (fun p _ => pow_nonneg (by linarith [hq_ge2 p]) _)]
    _ ≤ C_sm ^ Small.card * (Ideal.absNorm I : ℝ) ^ ε := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hprod_sm : (∏ p : P, if p.1 ∈ Small then C_sm else 1) =
          C_sm ^ (Finset.univ.filter (fun p : P => p.1 ∈ Small)).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : P => p.1 ∈ Small)]
        have h1 : (∏ p ∈ Finset.univ.filter (fun p : P => p.1 ∈ Small), if p.1 ∈ Small then C_sm else 1) =
            C_sm ^ (Finset.univ.filter (fun p : P => p.1 ∈ Small)).card := by
          rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun p hp => if_pos (Finset.mem_filter.mp hp).2
        have h2 : (∏ p ∈ Finset.univ.filter (fun p : P => p.1 ∉ Small), if p.1 ∈ Small then C_sm else 1) = 1 := by
          refine Finset.prod_eq_one fun p hp => if_neg (Finset.mem_filter.mp hp).2
        rw [h1, h2, mul_one]
      rw [hprod_sm]
      have hcard_sm : (Finset.univ.filter (fun p : P => p.1 ∈ Small)).card ≤ Small.card := by
        calc
          (Finset.univ.filter (fun p : P => p.1 ∈ Small)).card
              = ((Finset.univ.filter (fun p : P => p.1 ∈ Small)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ Small.card := Finset.card_le_card (fun q hq => by
            rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact (Finset.mem_filter.mp hp).2)
      exact pow_le_pow_right₀ hCsm_ge1 hcard_sm

/-- Dyadic-shell ideal sum bounds: for any `s : ℝ` and finite set `S` of nonzero ideals with `N(I) ≤ T`:
- if `s = 1`, `∑ N(I)^{-1} ≤ C * (1 + log T)`;
- if `s > 1`, `∑ N(I)^{-s} ≤ C` (uniform in `T`);
- if `0 ≤ s < 1`, `∑ N(I)^{-s} ≤ C * T^(1 - s)`. -/
lemma sum_ideals_rpow_le {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) (s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (S : Finset (Ideal (𝓞 K))), 1 ≤ T →
      (∀ I ∈ S, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ T) →
      ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-s) ≤
        if s < 1 then C * T ^ (1 - s)
        else if s = 1 then C * (1 + Real.log T)
        else C := by
  classical
  obtain ⟨C_id, hCid_pos, hid⟩ := ideals_norm_le_finite_and_count hK ι
  -- Dyadic shells `j = 0, ..., L` covering `[1, T]` where `2^L ≤ T < 2^(L+1)`
  -- Each shell `S_j = {I ∈ S | 2^j ≤ N(I) < 2^(j+1)}` has `#S_j ≤ C_id * 2^(j+1)` and each term `≤ (2^j)^(-s) = (2^(1-s))^j / 2^j`
  -- So each shell contributes `≤ 2 * C_id * (2^(1 - s))^j`!
  have hshell_bound : ∀ (T : ℝ) (S : Finset (Ideal (𝓞 K))), 1 ≤ T →
      (∀ I ∈ S, I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ T) →
      let L : ℕ := Nat.floor (Real.log T / Real.log 2)
      ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-s) ≤
        2 * C_id * ∑ j ∈ Finset.range (L + 1), ((2 : ℝ) ^ (1 - s)) ^ j := by
    intro T S hT hS L
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hT_lt : T < (2 : ℝ) ^ (L + 1) := by
      have h1 : Real.log T / Real.log 2 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : Real.log T < ((L : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp h1
      have h3 : Real.exp (Real.log T) < Real.exp (((L : ℝ) + 1) * Real.log 2) :=
        Real.exp_lt_exp.mpr h2
      rw [Real.exp_log (by linarith)] at h3
      have h4 : Real.exp (((L : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (L + 1) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]; push_cast; rfl
      linarith
    -- Assign each `I ∈ S` to shell `j = Nat.floor (Real.log (N I) / Real.log 2) ∈ range (L + 1)`
    let shellOf : Ideal (𝓞 K) → ℕ := fun I => Nat.floor (Real.log (Ideal.absNorm I : ℝ) / Real.log 2)
    have hmaps : ∀ I ∈ S, shellOf I ∈ Finset.range (L + 1) := by
      intro I hI
      rw [Finset.mem_range]
      have hNI_pos : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hS I hI).1)
      have hlog_le : Real.log (Ideal.absNorm I : ℝ) / Real.log 2 ≤ Real.log T / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (hS I hI).2) (le_of_lt hlog2_pos)
      exact Nat.lt_succ_of_le (Nat.floor_mono hlog_le)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let Sj := S.filter (fun I => shellOf I = j)
    have hSj_sub : (Sj : Set (Ideal (𝓞 K))) ⊆ {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ (2 : ℝ) ^ (j + 1)} := by
      intro I hI
      have hI' := Finset.mem_filter.mp hI
      refine ⟨(hS I hI'.1).1, ?_⟩
      have hNI_pos : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hS I hI'.1).1)
      have hlt : Real.log (Ideal.absNorm I : ℝ) / Real.log 2 < (j : ℝ) + 1 := by
        rw [← hI'.2]; exact Nat.lt_floor_add_one _
      have h2 : Real.log (Ideal.absNorm I : ℝ) < ((j : ℝ) + 1) * Real.log 2 :=
        (div_lt_iff₀ hlog2_pos).mp hlt
      have h3 : (Ideal.absNorm I : ℝ) < (2 : ℝ) ^ (j + 1) := by
        rw [← Real.exp_log (by linarith : 0 < (Ideal.absNorm I : ℝ))]
        have h4 : (2 : ℝ) ^ (j + 1) = Real.exp (((j : ℝ) + 1) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]; push_cast; ring_nf
        rw [h4]; exact Real.exp_lt_exp.mpr h2
      exact le_of_lt h3
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    have hSj_card : (Sj.card : ℝ) ≤ C_id * (2 : ℝ) ^ (j + 1) := by
      have h1 : Sj.card ≤ {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hSj_sub (hid _ h2j_ge1).1
      exact le_trans (by exact_mod_cast h1) (hid _ h2j_ge1).2
    have hterm_le : ∀ I ∈ Sj, (Ideal.absNorm I : ℝ) ^ (-s) ≤ ((2 : ℝ) ^ j) ^ (-s) := by
      intro I hI
      have hI' := Finset.mem_filter.mp hI
      have hNI_pos : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hS I hI'.1).1)
      have hge : (2 : ℝ) ^ j ≤ (Ideal.absNorm I : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (Ideal.absNorm I : ℝ) / Real.log 2 :=
          div_nonneg (Real.log_nonneg hNI_pos) (le_of_lt hlog2_pos)
        have hfl : (j : ℝ) ≤ Real.log (Ideal.absNorm I : ℝ) / Real.log 2 := by
          rw [← hI'.2]; exact Nat.floor_le hlog_nn
        have h2 : (j : ℝ) * Real.log 2 ≤ Real.log (Ideal.absNorm I : ℝ) :=
          (le_div_iff₀ hlog2_pos).mp hfl
        have h3 : Real.exp ((j : ℝ) * Real.log 2) ≤ Real.exp (Real.log (Ideal.absNorm I : ℝ)) :=
          Real.exp_le_exp.mpr h2
        rw [Real.exp_log (by linarith)] at h3
        have h4 : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]; ring_nf
        rwa [h4]
      exact Real.rpow_le_rpow_of_nonpos (pow_pos two_pos j) hge (by linarith)
    calc
      ∑ I ∈ Sj, (Ideal.absNorm I : ℝ) ^ (-s)
          ≤ ∑ _I ∈ Sj, ((2 : ℝ) ^ j) ^ (-s) := Finset.sum_le_sum hterm_le
      _ = (Sj.card : ℝ) * ((2 : ℝ) ^ j) ^ (-s) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_id * (2 : ℝ) ^ (j + 1)) * ((2 : ℝ) ^ j) ^ (-s) :=
        mul_le_mul_of_nonneg_right hSj_card (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)
      _ = 2 * C_id * ((2 : ℝ) ^ (1 - s)) ^ j := by
        rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (1 - s)) j, ← Real.rpow_mul (by norm_num)]
        have hmul : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * -s) = (2 : ℝ) ^ ((1 - s) * (j : ℝ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        calc
          C_id * ((2 : ℝ) ^ (j : ℝ) * 2) * (2 : ℝ) ^ ((j : ℝ) * -s)
              = 2 * C_id * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * -s)) := by ring
          _ = 2 * C_id * (2 : ℝ) ^ ((1 - s) * (j : ℝ)) := by rw [hmul]
  split_ifs with hs_lt hs_eq
  · -- Case `0 ≤ s < 1`: geometric series `∑_{j=0}^L r^j ≤ r^(L+1) / (r - 1) ≤ (r / (r - 1)) * T^(1 - s)`
    let r : ℝ := (2 : ℝ) ^ (1 - s)
    have hr_gt1 : 1 < r := Real.one_lt_rpow one_lt_two (by linarith)
    refine ⟨2 * C_id * (r / (r - 1)), by positivity, fun T S hT hS => ?_⟩
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let L : ℕ := Nat.floor (Real.log T / Real.log 2)
    have hrL_le : r ^ L ≤ T ^ (1 - s) := by
      have hfl : (L : ℝ) ≤ Real.log T / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hT) (le_of_lt hlog2_pos))
      have h2L : (2 : ℝ) ^ L ≤ T := by
        have h2 : (L : ℝ) * Real.log 2 ≤ Real.log T := (le_div_iff₀ hlog2_pos).mp hfl
        have h3 := Real.exp_le_exp.mpr h2
        rw [Real.exp_log (by linarith)] at h3
        have h4 : (2 : ℝ) ^ L = Real.exp ((L : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]; ring_nf
        rwa [h4]
      have hreq : r ^ L = ((2 : ℝ) ^ L) ^ (1 - s) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
      rw [hreq]
      exact Real.rpow_le_rpow (pow_nonneg (by norm_num) _) h2L (by linarith)
    have hgeom : ∑ j ∈ Finset.range (L + 1), r ^ j ≤ r ^ (L + 1) / (r - 1) := by
      rw [geom_sum_eq (ne_of_gt hr_gt1)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc
      ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-s)
          ≤ 2 * C_id * ∑ j ∈ Finset.range (L + 1), r ^ j := hshell_bound T S hT hS
      _ ≤ 2 * C_id * (r ^ (L + 1) / (r - 1)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * C_id * (r / (r - 1)) * r ^ L := by rw [pow_succ]; ring
      _ ≤ 2 * C_id * (r / (r - 1)) * T ^ (1 - s) := mul_le_mul_of_nonneg_left hrL_le (by positivity)
  · -- Case `s = 1`: `(L + 1) ≤ (1 + log T / log 2)`
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨2 * C_id * (1 / Real.log 2 + 1), by positivity, fun T S hT hS => ?_⟩
    let L : ℕ := Nat.floor (Real.log T / Real.log 2)
    have hsum1 : ∑ j ∈ Finset.range (L + 1), ((2 : ℝ) ^ (1 - s)) ^ j = (L : ℝ) + 1 := by
      rw [hs_eq, sub_self, Real.rpow_zero]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hL_le : (L : ℝ) ≤ Real.log T / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hT) (le_of_lt hlog2_pos))
    calc
      ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-s)
          ≤ 2 * C_id * ((L : ℝ) + 1) := by rw [← hsum1]; exact hshell_bound T S hT hS
      _ ≤ 2 * C_id * (Real.log T / Real.log 2 + 1) := by nlinarith
      _ ≤ 2 * C_id * (1 / Real.log 2 + 1) * (1 + Real.log T) := by
        have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
        have h1 : Real.log T / Real.log 2 + 1 ≤ (1 / Real.log 2 + 1) * (1 + Real.log T) := by
          have : Real.log T / Real.log 2 = (1 / Real.log 2) * Real.log T := by ring
          rw [this]; nlinarith [show 0 < 1 / Real.log 2 by positivity]
        nlinarith
  · -- Case `s > 1`: geometric series `∑ r^j ≤ 1 / (1 - r)`
    have hs_gt1 : 1 < s := lt_of_le_of_ne (not_lt.mp hs_lt) (Ne.symm hs_eq)
    let r : ℝ := (2 : ℝ) ^ (1 - s)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
    have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    refine ⟨2 * C_id / (1 - r), by positivity, fun T S hT hS => ?_⟩
    let L : ℕ := Nat.floor (Real.log T / Real.log 2)
    have hgeom : ∑ j ∈ Finset.range (L + 1), r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq (ne_of_lt hr_lt1)]
      have heq : (r ^ (L + 1) - 1) / (r - 1) = (1 - r ^ (L + 1)) / (1 - r) := by
        have hne1 : r - 1 ≠ 0 := by linarith
        have hne2 : 1 - r ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hr_pos) (L + 1)]) (by linarith)
    calc
      ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-s)
          ≤ 2 * C_id * ∑ j ∈ Finset.range (L + 1), r ^ j := hshell_bound T S hT hS
      _ ≤ 2 * C_id * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * C_id / (1 - r) := by ring

end Faye261207466
