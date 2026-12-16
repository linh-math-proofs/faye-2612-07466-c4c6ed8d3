module

public import Defs
public import RingHelpers
public import SmallSolutions
public import CubicAlgebra
public import ProjLineHeight
public import Alpoge.SharpMordellConjecture

/-! # UniversalHeight: Blaschke–Landau Inequality (Lemma 1.1) and Universal Height / Cubic-Hessian Caps (Theorem 1.3)

Implements Section 1 (Blaschke–Landau height inequality and universal height / cubic-Hessian caps)
using a single external theorem:
`Alpoge.SharpMordellConjecture.statement` (`LineHeightWith`), accessed through `ProjLineHeight.line_diffHeight_bound`.

## Main Results
- `landau_inequality`: Algebraic Blaschke–Landau height inequality (Lemma 1.1).
- `high_degree_height_bound`: Universal height cap for Thue solutions in degree `n ≥ 4` (Theorem 1.3(1)).
- `cubic_hessian_cap`: Uniform cubic-Hessian cap `|4 H_F(x₀, y₀)| ≤ C₃ |disc(F)|^{12/5}` (Theorem 1.3(2)),
  completely eliminating any separate `abc`-inequality assumption for degree `n = 3`.
- `thue_conj_degree_ge_four`: Proof of Conjecture 1.1 (`N_h(X) / #ℱ_n(X) → 0`) for all degrees `n ≥ 4`,
  combining `high_degree_height_bound` with the zero-ideal Proposition 3.1 (`SmallSolutions.small_solutions_bound`). -/

@[expose] public section

open NumberField Filter Topology Polynomial
open scoped NumberField Polynomial

namespace Faye261207466

noncomputable section

/-! ### Section 1: Landau's Inequality (`|a| ∏ max 1 |α_i| ≤ ‖P‖₂`) -/

private lemma blaschke_term_identity (a b z : ℂ) :
    ‖a - z * b‖ ^ 2 - ‖b - starRingEnd ℂ z * a‖ ^ 2 =
      (‖z‖ ^ 2 - 1) * (‖b‖ ^ 2 - ‖a‖ ^ 2) := by
  have h1 : ‖a - z * b‖ ^ 2 = Complex.normSq (a - z * b) := (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖b - starRingEnd ℂ z * a‖ ^ 2 = Complex.normSq (b - starRingEnd ℂ z * a) :=
    (Complex.normSq_eq_norm_sq _).symm
  have h3 : ‖a‖ ^ 2 = Complex.normSq a := (Complex.normSq_eq_norm_sq _).symm
  have h4 : ‖b‖ ^ 2 = Complex.normSq b := (Complex.normSq_eq_norm_sq _).symm
  have h5 : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, h3, h4, h5]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma l2_norm_blaschke (g : ℂ[X]) (z : ℂ) (N : ℕ) (hg : g.natDegree < N) :
    ∑ k ∈ Finset.range (N + 1), ‖((Polynomial.X - Polynomial.C z) * g).coeff k‖ ^ 2 =
      ∑ k ∈ Finset.range (N + 1), ‖((1 - Polynomial.C (starRingEnd ℂ z) * Polynomial.X) * g).coeff k‖ ^ 2 := by
  have hdiff : ∑ k ∈ Finset.range (N + 1),
      (‖((Polynomial.X - Polynomial.C z) * g).coeff k‖ ^ 2 -
       ‖((1 - Polynomial.C (starRingEnd ℂ z) * Polynomial.X) * g).coeff k‖ ^ 2) = 0 := by
    let a : ℕ → ℂ := fun k => if k = 0 then 0 else g.coeff (k - 1)
    have hcoeff1 : ∀ k, ((Polynomial.X - Polynomial.C z) * g).coeff k = a k - z * g.coeff k := by
      intro k
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp [a, Polynomial.coeff_X_mul_zero]
      | succ k => simp [a, Polynomial.coeff_X_mul]
    have hcoeff2 : ∀ k, ((1 - Polynomial.C (starRingEnd ℂ z) * Polynomial.X) * g).coeff k =
        g.coeff k - starRingEnd ℂ z * a k := by
      intro k
      rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp [a, Polynomial.coeff_X_mul_zero]
      | succ k => simp [a, Polynomial.coeff_X_mul]
    have hterm : ∀ k,
        ‖((Polynomial.X - Polynomial.C z) * g).coeff k‖ ^ 2 -
        ‖((1 - Polynomial.C (starRingEnd ℂ z) * Polynomial.X) * g).coeff k‖ ^ 2 =
          (‖z‖ ^ 2 - 1) * (‖g.coeff k‖ ^ 2 - ‖a k‖ ^ 2) := by
      intro k; rw [hcoeff1, hcoeff2]; exact blaschke_term_identity (a k) (g.coeff k) z
    simp_rw [hterm, ← Finset.mul_sum]
    have htel : ∀ M : ℕ, ∑ k ∈ Finset.range (M + 1), (‖g.coeff k‖ ^ 2 - ‖a k‖ ^ 2) = ‖g.coeff M‖ ^ 2 := by
      intro M
      induction M with
      | zero => simp [a]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have ha_succ : a (m + 1) = g.coeff m := by
          dsimp only [a]; rw [if_neg (Nat.add_one_ne_zero m), Nat.add_sub_cancel]
        rw [ha_succ]
        ring
    rw [htel N, Polynomial.coeff_eq_zero_of_natDegree_lt hg, norm_zero, zero_pow two_ne_zero, mul_zero]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
  exact hdiff

/-- Landau's inequality: for `P = C a * ∏ i : Fin n, (X - C (α i)) ∈ ℂ[X]`,
`‖a‖ * ∏ i, max 1 ‖α i‖ ≤ √(∑_{k=0}^n ‖P.coeff k‖²)`. -/
lemma landau_inequality {n : ℕ} (a : ℂ) (α : Fin n → ℂ) :
    let P : ℂ[X] := Polynomial.C a * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))
    ‖a‖ * ∏ i : Fin n, max 1 ‖α i‖ ≤
      Real.sqrt (∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2) := by
  intro P
  let q : Fin n → ℂ[X] := fun i =>
    if ‖α i‖ ≤ 1 then Polynomial.X - Polynomial.C (α i)
    else 1 - Polynomial.C (starRingEnd ℂ (α i)) * Polynomial.X
  -- Show by induction on `s : Finset (Fin n)` that replacing factors in `s` preserves L²-norm!
  have hL2_eq : ∀ s : Finset (Fin n),
      let Ps : ℂ[X] := Polynomial.C a *
        (∏ i ∈ s, q i) * (∏ i ∈ Finset.univ \ s, (Polynomial.X - Polynomial.C (α i)))
      ∑ k ∈ Finset.range (n + 1), ‖Ps.coeff k‖ ^ 2 =
        ∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      dsimp only [P]
      simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty]
    | @insert i₀ s hi₀ ih =>
      dsimp only
      let g : ℂ[X] := Polynomial.C a * (∏ i ∈ s, q i) *
        (∏ i ∈ (Finset.univ \ s).erase i₀, (Polynomial.X - Polynomial.C (α i)))
      have hdeg_q : ∀ i : Fin n, (q i).natDegree ≤ 1 := by
        intro i; dsimp only [q]
        split_ifs
        · exact Polynomial.natDegree_X_sub_C_le _
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hdeg_g : g.natDegree < n := by
        have h1 : g.natDegree ≤ (Polynomial.C a).natDegree + (∏ i ∈ s, q i).natDegree +
            (∏ i ∈ (Finset.univ \ s).erase i₀, (Polynomial.X - Polynomial.C (α i))).natDegree :=
          (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
        have h2 : (∏ i ∈ s, q i).natDegree ≤ s.card := by
          calc
            (∏ i ∈ s, q i).natDegree ≤ ∑ i ∈ s, (q i).natDegree := Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ => hdeg_q i
            _ = s.card := by simp
        have h3 : (∏ i ∈ (Finset.univ \ s).erase i₀, (Polynomial.X - Polynomial.C (α i))).natDegree ≤
            ((Finset.univ \ s).erase i₀).card := by
          calc
            _ ≤ ∑ i ∈ (Finset.univ \ s).erase i₀, (Polynomial.X - Polynomial.C (α i)).natDegree :=
              Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _i ∈ (Finset.univ \ s).erase i₀, 1 :=
              Finset.sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (α i)).natDegree)
                fun i _ => Polynomial.natDegree_X_sub_C_le (α i)
            _ = ((Finset.univ \ s).erase i₀).card := by simp
        have hmem_sdiff : i₀ ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀⟩
        have hcard_eq : s.card + ((Finset.univ \ s).erase i₀).card + 1 = n := by
          have h1' := Finset.card_erase_add_one hmem_sdiff
          have h2' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
          rw [Finset.card_univ, Fintype.card_fin] at h2'
          omega
        simp only [Polynomial.natDegree_C, zero_add] at h1
        omega
      have hsdiff_eq : Finset.univ \ insert i₀ s = (Finset.univ \ s).erase i₀ := by
        ext j; simp [and_comm]
      have hP_ins : Polynomial.C a * (∏ i ∈ insert i₀ s, q i) *
          (∏ i ∈ Finset.univ \ insert i₀ s, (Polynomial.X - Polynomial.C (α i))) = q i₀ * g := by
        rw [Finset.prod_insert hi₀, hsdiff_eq]; dsimp only [g]; ring
      have hP_old : Polynomial.C a * (∏ i ∈ s, q i) *
          (∏ i ∈ Finset.univ \ s, (Polynomial.X - Polynomial.C (α i))) =
          (Polynomial.X - Polynomial.C (α i₀)) * g := by
        have hmem_sdiff : i₀ ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀⟩
        rw [← Finset.mul_prod_erase _ _ hmem_sdiff]; dsimp only [g]; ring
      rw [hP_ins, ← ih, hP_old]
      dsimp only [q]
      split_ifs
      · rfl
      · exact (l2_norm_blaschke g (α i₀) n hdeg_g).symm
  let Q : ℂ[X] := Polynomial.C a * ∏ i : Fin n, q i
  have hQ_L2 : ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ ^ 2 =
      ∑ k ∈ Finset.range (n + 1), ‖P.coeff k‖ ^ 2 := by
    have h := hL2_eq Finset.univ
    simpa [Q] using h
  -- Compute `‖Q.coeff n‖ = ‖a‖ * ∏ i, max 1 ‖α i‖`!
  have hcoeff_prod : ∀ (s : Finset (Fin n)),
      (∏ i ∈ s, q i).natDegree ≤ s.card ∧
      (∏ i ∈ s, q i).coeff s.card = ∏ i ∈ s, (if ‖α i‖ ≤ 1 then (1 : ℂ) else -starRingEnd ℂ (α i)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert i₀ s hi₀ ih =>
      rw [Finset.prod_insert hi₀, Finset.card_insert_of_notMem hi₀, Finset.prod_insert hi₀]
      have hq1 : (q i₀).natDegree ≤ 1 := by
        dsimp only [q]; split_ifs
        · exact Polynomial.natDegree_X_sub_C_le _
        · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      have hq_c1 : (q i₀).coeff 1 = if ‖α i₀‖ ≤ 1 then (1 : ℂ) else -starRingEnd ℂ (α i₀) := by
        dsimp only [q]; split_ifs
        · simp
        · simp [Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      refine ⟨(Polynomial.natDegree_mul_le).trans (by omega), ?_⟩
      rw [add_comm s.card 1, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i k => (q i₀).coeff i * (∏ x ∈ s, q x).coeff k)]
      rw [Finset.sum_eq_single 1]
      · simp [hq_c1, ih.2]
      · intro k hk hne
        have hk_le : k ≤ 1 + s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk1 : 1 < k
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq1 hk1), zero_mul]
        · have hk0 : k = 0 := by omega
          subst hk0
          rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 (by omega)), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hQ_cn : ‖Q.coeff n‖ = ‖a‖ * ∏ i : Fin n, max 1 ‖α i‖ := by
    have hcp := (hcoeff_prod Finset.univ).2
    rw [Finset.card_univ, Fintype.card_fin] at hcp
    dsimp only [Q]
    rw [Polynomial.coeff_C_mul, hcp, norm_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hle
    · simp [max_eq_left hle]
    · push Not at hle
      simp [max_eq_right (le_of_lt hle)]
  rw [← hQ_cn, ← hQ_L2]
  have hle : ‖Q.coeff n‖ ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖Q.coeff k‖) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [← Real.sqrt_sq (norm_nonneg (Q.coeff n))]
  exact Real.sqrt_le_sqrt hle

/-! ### Section 2: Cramer–Mahler Lower Bound on `M_v` (Equation 1.5) -/

/-- For any complex roots `α : Fin n → ℂ` (`n ≥ 3`), nonzero `a, x₀, y₀` with
`h_val = a * ∏ i, (x₀ - α i * y₀) ≠ 0`, let `c = ‖a‖ * ∏ i, √(1 + ‖α i‖²)`,
`disc_abs = ‖a‖^(2n-2) * ∏ i, ∏ j ∈ univ.erase i, ‖α i - α j‖`,
and `M = max_{i ≠ j} ‖α i - α j‖ / (‖x₀ - α i * y₀‖ * ‖x₀ - α j * y₀‖)`.
Then `M ≥ disc_abs^(1/2) / (c^(n-2) * ‖h_val‖) * (max ‖x₀‖ ‖y₀‖ / 2)^(n-2)`. -/
lemma cramer_mahler_lower_bound {n : ℕ} (hn : 3 ≤ n) (a : ℂ) (ha : a ≠ 0)
    (α : Fin n → ℂ) (hα_inj : Function.Injective α)
    (x₀ y₀ : ℂ) (hL_ne : ∀ i : Fin n, x₀ - α i * y₀ ≠ 0)
    (M : ℝ) (hM_ge : ∀ i j : Fin n, i ≠ j →
      ‖α i - α j‖ / (‖x₀ - α i * y₀‖ * ‖x₀ - α j * y₀‖) ≤ M) :
    let c : ℝ := ‖a‖ * ∏ i : Fin n, Real.sqrt (1 + ‖α i‖ ^ 2)
    let h_abs : ℝ := ‖a‖ * ∏ i : Fin n, ‖x₀ - α i * y₀‖
    let disc_abs : ℝ := ‖a‖ ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖
    let Y : ℝ := max ‖x₀‖ ‖y₀‖
    disc_abs ^ ((1 : ℝ) / 2) / (c ^ (n - 2) * h_abs) * (Y / 2) ^ (n - 2) ≤ M := by
  intro c h_abs disc_abs Y
  have hn_pos : 0 < n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let s : Fin n → ℝ := fun i => Real.sqrt (1 + ‖α i‖ ^ 2)
  have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (by positivity)
  have hs_ge1 : ∀ i, 1 ≤ s i := fun i => by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖α i‖])
  have hs_ge_norm : ∀ i, ‖α i‖ ≤ s i := fun i => by
    rw [← Real.sqrt_sq (norm_nonneg (α i))]
    exact Real.sqrt_le_sqrt (by linarith)
  let r : Fin n → ℝ := fun i => ‖x₀ - α i * y₀‖ / s i
  have hr_pos : ∀ i, 0 < r i := fun i => div_pos (norm_pos_iff.mpr (hL_ne i)) (hs_pos i)
  let d_ij : Fin n → Fin n → ℝ := fun i j => ‖α i - α j‖ / (s i * s j)
  have hd_nn : ∀ i j, 0 ≤ d_ij i j := fun i j => by positivity
  have hd_symm : ∀ i j, d_ij i j = d_ij j i := fun i j => by
    dsimp only [d_ij]; rw [norm_sub_rev, mul_comm (s i)]
  have hd_le1 : ∀ i j, d_ij i j ≤ 1 := fun i j => by
    dsimp only [d_ij]
    rw [div_le_one (mul_pos (hs_pos i) (hs_pos j))]
    have hsq : ‖α i - α j‖ ^ 2 ≤ (s i * s j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have htri : ‖α i - α j‖ ≤ ‖α i‖ + ‖α j‖ := norm_sub_le _ _
      have h1 : ‖α i - α j‖ ^ 2 ≤ (‖α i‖ + ‖α j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖α i‖ + ‖α j‖) ^ 2 ≤ (1 + ‖α i‖ ^ 2) * (1 + ‖α j‖ ^ 2) := by
        nlinarith [sq_nonneg (‖α i‖ * ‖α j‖ - 1)]
      exact h1.trans h2
    exact le_of_sq_le_sq hsq (by positivity)
  have hc_pos : 0 < c := mul_pos (norm_pos_iff.mpr ha) (Finset.prod_pos fun i _ => hs_pos i)
  have hh_pos : 0 < h_abs := mul_pos (norm_pos_iff.mpr ha) (Finset.prod_pos fun i _ => norm_pos_iff.mpr (hL_ne i))
  have hc_prod_r : c * ∏ i : Fin n, r i = h_abs := by
    dsimp only [c, r, h_abs]
    rw [Finset.prod_div_distrib, mul_assoc, mul_div_cancel₀ _ (ne_of_gt (Finset.prod_pos fun i _ => hs_pos i))]
  -- Pick `i₀` minimizing `r i`!
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  -- Cramer's rule: for all `j ≠ i₀`, `d_ij i₀ j * Y ≤ 2 * r j`!
  have hcramer : ∀ j ∈ Finset.univ.erase i₀, d_ij i₀ j * (Y / 2) ≤ r j := by
    intro j _
    have hle_r : r i₀ ≤ r j := hi₀_min j (Finset.mem_univ j)
    have h_x : d_ij i₀ j * ‖x₀‖ ≤ r i₀ + r j := by
      have hid : (α j - α i₀) * x₀ = α j * (x₀ - α i₀ * y₀) - α i₀ * (x₀ - α j * y₀) := by ring
      have h1 : ‖α i₀ - α j‖ * ‖x₀‖ ≤ ‖α j‖ * ‖x₀ - α i₀ * y₀‖ + ‖α i₀‖ * ‖x₀ - α j * y₀‖ := by
        rw [norm_sub_rev, ← norm_mul, hid]
        exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
      have h2 : ‖α j‖ * ‖x₀ - α i₀ * y₀‖ + ‖α i₀‖ * ‖x₀ - α j * y₀‖ ≤
          s j * ‖x₀ - α i₀ * y₀‖ + s i₀ * ‖x₀ - α j * y₀‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hs_ge_norm j) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hs_ge_norm i₀) (norm_nonneg _))
      have hdiv := div_le_div_of_nonneg_right (h1.trans h2) (le_of_lt (mul_pos (hs_pos i₀) (hs_pos j)))
      have hL : ‖α i₀ - α j‖ * ‖x₀‖ / (s i₀ * s j) = d_ij i₀ j * ‖x₀‖ := by dsimp only [d_ij]; ring
      have hR : (s j * ‖x₀ - α i₀ * y₀‖ + s i₀ * ‖x₀ - α j * y₀‖) / (s i₀ * s j) = r i₀ + r j := by
        dsimp only [r]; field_simp [ne_of_gt (hs_pos i₀), ne_of_gt (hs_pos j)]
      rwa [hL, hR] at hdiv
    have h_y : d_ij i₀ j * ‖y₀‖ ≤ r i₀ + r j := by
      have hid : (α j - α i₀) * y₀ = (x₀ - α i₀ * y₀) - (x₀ - α j * y₀) := by ring
      have h1 : ‖α i₀ - α j‖ * ‖y₀‖ ≤ ‖x₀ - α i₀ * y₀‖ + ‖x₀ - α j * y₀‖ := by
        rw [norm_sub_rev, ← norm_mul, hid]; exact norm_sub_le _ _
      have h2 : ‖x₀ - α i₀ * y₀‖ + ‖x₀ - α j * y₀‖ ≤ s j * ‖x₀ - α i₀ * y₀‖ + s i₀ * ‖x₀ - α j * y₀‖ :=
        add_le_add (le_mul_of_one_le_left (norm_nonneg _) (hs_ge1 j))
          (le_mul_of_one_le_left (norm_nonneg _) (hs_ge1 i₀))
      have hdiv := div_le_div_of_nonneg_right (h1.trans h2) (le_of_lt (mul_pos (hs_pos i₀) (hs_pos j)))
      have hL : ‖α i₀ - α j‖ * ‖y₀‖ / (s i₀ * s j) = d_ij i₀ j * ‖y₀‖ := by dsimp only [d_ij]; ring
      have hR : (s j * ‖x₀ - α i₀ * y₀‖ + s i₀ * ‖x₀ - α j * y₀‖) / (s i₀ * s j) = r i₀ + r j := by
        dsimp only [r]; field_simp [ne_of_gt (hs_pos i₀), ne_of_gt (hs_pos j)]
      rwa [hL, hR] at hdiv
    have hY : d_ij i₀ j * Y ≤ 2 * r j := by
      dsimp only [Y]
      rcases le_total ‖x₀‖ ‖y₀‖ with hxy | hyx
      · rw [max_eq_right hxy]; linarith
      · rw [max_eq_left hyx]; linarith
    linarith
  -- For every `j ∈ univ.erase i₀`, `d_ij i₀ j / (r i₀ * r j) ≤ M`!
  have hM_step : ∀ j ∈ Finset.univ.erase i₀, d_ij i₀ j / (r i₀ * r j) ≤ M := by
    intro j hj
    have hne : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h1 := hM_ge i₀ j hne
    have heq : d_ij i₀ j / (r i₀ * r j) = ‖α i₀ - α j‖ / (‖x₀ - α i₀ * y₀‖ * ‖x₀ - α j * y₀‖) := by
      dsimp only [d_ij, r]; field_simp [ne_of_gt (hs_pos i₀), ne_of_gt (hs_pos j)]
    rwa [heq]
  have hM_nn : 0 ≤ M := by
    obtain ⟨j₀, hj₀⟩ : (Finset.univ.erase i₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := congrArg Finset.card hemp
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hcard
      omega
    exact (div_nonneg (hd_nn i₀ j₀) (mul_nonneg (le_of_lt (hr_pos i₀)) (le_of_lt (hr_pos j₀)))).trans (hM_step j₀ hj₀)
  -- Product over `j ∈ univ.erase i₀`!
  set P_d : ℝ := ∏ j ∈ Finset.univ.erase i₀, d_ij i₀ j
  set P_r : ℝ := ∏ j ∈ Finset.univ.erase i₀, r j
  have hcard_er : (Finset.univ.erase i₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hPr_pos : 0 < P_r := Finset.prod_pos fun j _ => hr_pos j
  have hri0_eq : r i₀ = h_abs / (c * P_r) := by
    have h1 : c * (r i₀ * P_r) = h_abs := by
      dsimp only [P_r]; rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]; exact hc_prod_r
    rw [eq_div_iff (ne_of_gt (mul_pos hc_pos hPr_pos))]; linarith
  have hPr_ge : P_d * (Y / 2) ^ (n - 1) ≤ P_r := by
    have h1 := Finset.prod_le_prod₀ (fun j _ => by positivity : ∀ j ∈ Finset.univ.erase i₀, 0 ≤ d_ij i₀ j * (Y / 2)) hcramer
    rwa [Finset.prod_mul_distrib, Finset.prod_const, hcard_er] at h1
  have hM_pow : (c * P_d / h_abs) ^ (n - 1) * (Y / 2) ^ ((n - 1) * (n - 2)) ≤ M ^ (n - 1) := by
    have h1 := Finset.prod_le_prod₀
      (fun j _ => by positivity : ∀ j ∈ Finset.univ.erase i₀, 0 ≤ d_ij i₀ j / (r i₀ * r j)) hM_step
    rw [Finset.prod_const, hcard_er, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, hcard_er] at h1
    have hlhs : P_d / (r i₀ ^ (n - 1) * P_r) = (c * P_d / h_abs) * (c * P_r / h_abs) ^ (n - 2) := by
      have habs : ∀ (pd h_v c_v pr : ℝ), h_v ≠ 0 → c_v ≠ 0 → pr ≠ 0 →
          pd / ((h_v / (c_v * pr)) ^ (n - 1) * pr) = (c_v * pd / h_v) * (c_v * pr / h_v) ^ (n - 2) := by
        intro pd h_v c_v pr hh0 hc0 hp0
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, div_pow, mul_pow, div_pow, mul_pow]
        have hh1 : h_v ^ (n - 2) ≠ 0 := pow_ne_zero _ hh0
        have hc1 : c_v ^ (n - 2) ≠ 0 := pow_ne_zero _ hc0
        have hp1 : pr ^ (n - 2) ≠ 0 := pow_ne_zero _ hp0
        field_simp [hh0, hc0, hp0, hh1, hc1, hp1]
      rw [hri0_eq]
      exact habs P_d h_abs c P_r (ne_of_gt hh_pos) (ne_of_gt hc_pos) (ne_of_gt hPr_pos)
    rw [hlhs] at h1
    have hstep : (c * P_d / h_abs) ^ (n - 2) * (Y / 2) ^ ((n - 1) * (n - 2)) ≤ (c * P_r / h_abs) ^ (n - 2) := by
      have h2 : (c * P_d / h_abs) * (Y / 2) ^ (n - 1) ≤ c * P_r / h_abs := by
        have h3 := mul_le_mul_of_nonneg_left hPr_ge (le_of_lt hc_pos)
        have h4 := div_le_div_of_nonneg_right h3 (le_of_lt hh_pos)
        linarith [show c * (P_d * (Y / 2) ^ (n - 1)) / h_abs = (c * P_d / h_abs) * (Y / 2) ^ (n - 1) by ring]
      have h3 := pow_le_pow_left₀ (by positivity) h2 (n - 2)
      rwa [mul_pow, ← pow_mul] at h3
    calc
      (c * P_d / h_abs) ^ (n - 1) * (Y / 2) ^ ((n - 1) * (n - 2))
          = (c * P_d / h_abs) * ((c * P_d / h_abs) ^ (n - 2) * (Y / 2) ^ ((n - 1) * (n - 2))) := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
      _ ≤ (c * P_d / h_abs) * (c * P_r / h_abs) ^ (n - 2) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ M ^ (n - 1) := h1
  -- Take `(n - 1)`-th root: `(c * P_d / h_abs) * (Y / 2)^(n - 2) ≤ M`!
  have hM_ge_Pd : (c * P_d / h_abs) * (Y / 2) ^ (n - 2) ≤ M := by
    have hpow : ((c * P_d / h_abs) * (Y / 2) ^ (n - 2)) ^ (n - 1) ≤ M ^ (n - 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (n - 2) (n - 1)]; exact hM_pow
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt hM_nn (by omega : n - 1 ≠ 0)
    linarith
  -- Finally relate `P_d` to `disc_abs^(1/2) / c^(n - 1)` via `P_d^2 ≥ ∏ i, ∏ j ≠ i, d_ij i j = disc_abs / c^(2n - 2)`!
  have hPd_sq : disc_abs / c ^ (2 * n - 2) ≤ P_d ^ 2 := by
    have htot_eq : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, d_ij i j = disc_abs / c ^ (2 * n - 2) := by
      dsimp only [d_ij, disc_abs, c]
      have hprod_s : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (s i * s j) =
          (∏ i : Fin n, s i) ^ (2 * n - 2) := by
        have hinner : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i, (s i * s j) =
            s i ^ (n - 2) * ∏ j : Fin n, s j := by
          intro i
          rw [Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i),
            show n - 1 = (n - 2) + 1 by omega, pow_succ]
          ring
        simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← pow_add]
        congr 1; omega
      simp_rw [Finset.prod_div_distrib]
      rw [hprod_s, mul_pow]
      have ha_ne : ‖a‖ ^ (2 * n - 2) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
      have hs_ne : (∏ i : Fin n, s i) ^ (2 * n - 2) ≠ 0 :=
        pow_ne_zero _ (ne_of_gt (Finset.prod_pos fun i _ => hs_pos i))
      field_simp [ha_ne, hs_ne]
      ring
    rw [← htot_eq]
    have hsplit : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, d_ij i j =
        (∏ j ∈ Finset.univ.erase i₀, d_ij i₀ j) *
        (∏ i ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i, d_ij i j) :=
      (Finset.mul_prod_erase Finset.univ (fun i => ∏ j ∈ Finset.univ.erase i, d_ij i j) (Finset.mem_univ i₀)).symm
    have hrest_le : ∏ i ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i, d_ij i j ≤ P_d := by
      have hterm : ∀ i ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i, d_ij i j ≤ d_ij i₀ i := by
        intro i hi
        have hi0_mem : i₀ ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ i₀⟩
        rw [← Finset.mul_prod_erase _ _ hi0_mem, hd_symm i i₀]
        refine mul_le_of_le_one_right (hd_nn i₀ i) ?_
        have h1 : ∏ j ∈ (Finset.univ.erase i).erase i₀, d_ij i j ≤ ∏ _j ∈ (Finset.univ.erase i).erase i₀, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => hd_nn i j) (fun j _ => hd_le1 i j)
        simpa using h1
      exact Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => hd_nn i j) hterm
    rw [hsplit, sq]
    exact mul_le_mul_of_nonneg_left hrest_le (Finset.prod_nonneg fun j _ => hd_nn i₀ j)
  have hPd_ge : disc_abs ^ ((1 : ℝ) / 2) / c ^ (n - 1) ≤ P_d := by
    have hsq : (disc_abs ^ ((1 : ℝ) / 2) / c ^ (n - 1)) ^ 2 ≤ P_d ^ 2 := by
      have hdisc_nn : 0 ≤ disc_abs := by
        dsimp only [disc_abs]
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => norm_nonneg _)
      rw [div_pow, ← Real.rpow_natCast (disc_abs ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hdisc_nn,
        show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, Real.rpow_one, ← pow_mul,
        show (n - 1) * 2 = 2 * n - 2 by omega]
      exact hPd_sq
    exact le_of_sq_le_sq hsq (Finset.prod_nonneg fun j _ => hd_nn i₀ j)
  refine le_trans ?_ hM_ge_Pd
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : c * (disc_abs ^ ((1 : ℝ) / 2) / c ^ (n - 1)) / h_abs ≤ c * P_d / h_abs :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPd_ge (le_of_lt hc_pos)) (le_of_lt hh_pos)
  refine le_trans (le_of_eq ?_) h1
  rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  field_simp [ne_of_gt hc_pos, ne_of_gt hh_pos]

/-! ### Section 3: Discriminant Identities, Splitting Field & Good Reduction -/

/-- The integral univariate polynomial `∑_{i=0}^n F_i X^{n - i} ∈ (𝓞 K)[X]`. -/
def formToPolyO {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Fin (n + 1) → 𝓞 K) : (𝓞 K)[X] :=
  ∑ i : Fin (n + 1), Polynomial.C (F i) * Polynomial.X ^ (n - i.1)

/-- The discriminant `disc(F) ∈ 𝓞 K` of a degree-`n` binary form `F`. -/
def formDisc {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Fin (n + 1) → 𝓞 K) : 𝓞 K :=
  (formToPolyO F).discr

lemma formToPolyO_coeff {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Fin (n + 1) → 𝓞 K) (k : ℕ) :
    (formToPolyO F).coeff k = if hk : k ≤ n then F ⟨n - k, by omega⟩ else 0 := by
  dsimp only [formToPolyO]
  change Polynomial.lcoeff (𝓞 K) k (∑ i : Fin (n + 1), Polynomial.C (F i) * Polynomial.X ^ (n - i.1)) = _
  rw [map_sum]
  have hterm : ∀ i : Fin (n + 1),
      Polynomial.lcoeff (𝓞 K) k (Polynomial.C (F i) * Polynomial.X ^ (n - i.1)) =
        if k = n - i.1 then F i else 0 := fun i => by
    change (Polynomial.C (F i) * Polynomial.X ^ (n - i.1)).coeff k = _
    rw [Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨n - k, by omega⟩]
    · simp [Nat.sub_sub_self hk]
    · intro i _ hne
      rw [if_neg]; intro heq; apply hne; apply Fin.ext
      have hi : i.1 < n + 1 := i.2
      change i.1 = n - k
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; omega

lemma formToPolyO_natDegree {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Fin (n + 1) → 𝓞 K} (hF0 : F 0 ≠ 0) :
    (formToPolyO F).natDegree = n := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [formToPolyO_coeff, dif_neg (by omega)]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [formToPolyO_coeff, dif_pos le_rfl]
    simpa [Nat.sub_self] using hF0

lemma formToPolyO_leadingCoeff {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Fin (n + 1) → 𝓞 K} (hF0 : F 0 ≠ 0) :
    (formToPolyO F).leadingCoeff = F 0 := by
  rw [Polynomial.leadingCoeff, formToPolyO_natDegree hF0, formToPolyO_coeff, dif_pos le_rfl]
  simp

lemma formToPolyO_map_eq {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Fin (n + 1) → 𝓞 K) :
    (formToPolyO F).map (algebraMap (𝓞 K) K) = formToPoly F := by
  dsimp only [formToPolyO, formToPoly]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow]

lemma formToPoly_coeff {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Fin (n + 1) → 𝓞 K) (k : ℕ) (hk : k ≤ n) :
    (formToPoly F).coeff k = (F ⟨n - k, by omega⟩ : K) := by
  rw [← formToPolyO_map_eq, Polynomial.coeff_map, formToPolyO_coeff, dif_pos hk]

lemma formToPoly_natDegree {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Fin (n + 1) → 𝓞 K} (hF0 : F 0 ≠ 0) :
    (formToPoly F).natDegree = n := by
  rw [← formToPolyO_map_eq,
    Polynomial.natDegree_map_eq_of_injective NumberField.RingOfIntegers.coe_injective,
    formToPolyO_natDegree hF0]

lemma formToPoly_leadingCoeff {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Fin (n + 1) → 𝓞 K} (hF0 : F 0 ≠ 0) :
    (formToPoly F).leadingCoeff = (F 0 : K) := by
  rw [← formToPolyO_map_eq,
    Polynomial.leadingCoeff_map_of_injective NumberField.RingOfIntegers.coe_injective,
    formToPolyO_leadingCoeff hF0]

lemma discr_map_of_injective {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (φ : R →+* S) (hφ : Function.Injective φ) {p : R[X]} (hp : 1 ≤ p.natDegree) :
    φ p.discr = (p.map φ).discr := by
  have hdeg_map : (p.map φ).natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective hφ p
  have hdeg_pos : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hp; omega)]
    exact_mod_cast hp
  have hdeg_map_pos : 0 < (p.map φ).degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_map; omega), hdeg_map]
    exact_mod_cast hp
  have h1 := congrArg φ (Polynomial.resultant_deriv hdeg_pos)
  have h2 := Polynomial.resultant_deriv hdeg_map_pos
  have hres_map : (p.map φ).resultant (p.map φ).derivative (p.map φ).natDegree ((p.map φ).natDegree - 1) =
      φ (p.resultant p.derivative p.natDegree (p.natDegree - 1)) := by
    rw [hdeg_map, Polynomial.derivative_map]
    exact Polynomial.resultant_map_map p p.derivative p.natDegree (p.natDegree - 1) φ
  have heq : φ ((-1) ^ (p.natDegree * (p.natDegree - 1) / 2) * p.leadingCoeff * p.discr) =
      (-1) ^ ((p.map φ).natDegree * ((p.map φ).natDegree - 1) / 2) * (p.map φ).leadingCoeff * (p.map φ).discr :=
    h1.symm.trans (hres_map.symm.trans h2)
  simp only [map_mul, map_pow, map_neg, map_one, hdeg_map,
    Polynomial.leadingCoeff_map_of_injective hφ] at heq
  have hfac_ne : (-1 : S) ^ (p.natDegree * (p.natDegree - 1) / 2) * φ p.leadingCoeff ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    intro h0
    have hlc0 : p.leadingCoeff = 0 := hφ (h0.trans (map_zero φ).symm)
    have hp0 : p = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc0
    rw [hp0, Polynomial.natDegree_zero] at hp; omega
  exact mul_left_cancel₀ hfac_ne heq

lemma formDisc_coe_eq {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (n + 1) → 𝓞 K} (hF0 : F 0 ≠ 0) :
    (formDisc F : K) = (formToPoly F).discr := by
  rw [formDisc, ← formToPolyO_map_eq]
  exact discr_map_of_injective (algebraMap (𝓞 K) K) NumberField.RingOfIntegers.coe_injective
    (by rw [formToPolyO_natDegree hF0]; exact hn)

/-- For any polynomial `P = C a * ∏ i : Fin n, (X - C (α i))` over a field `E` with `n ≥ 1`, `a ≠ 0`,
`(-1)^(n(n-1)/2) * P.discr = a^(2n - 2) * ∏ i : Fin n, ∏ j ∈ univ.erase i, (α i - α j)`. -/
lemma discr_eq_prod_sub {E : Type*} [Field E] {n : ℕ} (hn : 1 ≤ n)
    (a : E) (ha : a ≠ 0) (α : Fin n → E) :
    let P : E[X] := Polynomial.C a * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))
    (-1 : E) ^ (n * (n - 1) / 2) * P.discr =
      a ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  intro P
  have hmon : (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (α i)
  have hdeg_prod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (α i)]
    simp [Polynomial.natDegree_X_sub_C]
  have hdegP : P.natDegree = n := by
    dsimp only [P]; rw [Polynomial.natDegree_C_mul ha, hdeg_prod]
  have hlcP : P.leadingCoeff = a := by
    dsimp only [P]; rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
  have hdeg_pos : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlcP; exact ha hlcP.symm), hdegP]
    exact_mod_cast hn
  have hres1 := Polynomial.resultant_deriv hdeg_pos
  rw [hdegP, hlcP] at hres1
  have hsplits : P.Splits := by
    dsimp only [P]
    exact (Polynomial.Splits.C a).mul (Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (α i))
  have hdeg_dP : P.derivative.natDegree ≤ n - 1 := by
    rw [← hdegP]; exact Polynomial.natDegree_derivative_le P
  have hres2 := Polynomial.resultant_eq_prod_eval P P.derivative (n - 1) hdeg_dP hsplits
  rw [hdegP, hlcP] at hres2
  have hroots : P.roots = Finset.univ.val.map α := by
    dsimp only [P]
    rw [Polynomial.roots_C_mul _ ha, Polynomial.roots_prod _ _ (hmon.ne_zero)]
    simp [Polynomial.roots_X_sub_C]
  rw [hroots, Multiset.map_map] at hres2
  have hprod_eval : (Multiset.map (P.derivative.eval ∘ α) Finset.univ.val).prod =
      ∏ i : Fin n, P.derivative.eval (α i) := rfl
  rw [hprod_eval] at hres2
  have hderiv_eval : ∀ i : Fin n,
      P.derivative.eval (α i) = a * ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    intro i
    dsimp only [P]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_prod_finset]
    change a * Polynomial.evalRingHom (α i) (∑ j : Fin n,
        (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α k))) *
          Polynomial.derivative (Polynomial.X - Polynomial.C (α j))) = _
    rw [map_sum, Finset.sum_eq_single i]
    · change a * ((∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α k))) *
          Polynomial.derivative (Polynomial.X - Polynomial.C (α i))).eval (α i) = _
      simp [Polynomial.eval_prod]
    · intro j _ hji
      change ((∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α k))) *
          Polynomial.derivative (Polynomial.X - Polynomial.C (α j))).eval (α i) = 0
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have h0 : ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α k)).eval (α i) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hderiv_eval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hres2
  have hcomb : (-1 : E) ^ (n * (n - 1) / 2) * a * P.discr =
      a ^ (n - 1) * (a ^ n * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j)) :=
    hres1.symm.trans hres2
  have hpow : a ^ (n - 1) * a ^ n = a * a ^ (2 * n - 2) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hcomb2 : a * ((-1 : E) ^ (n * (n - 1) / 2) * P.discr) =
      a * (a ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j)) := by
    rw [← mul_assoc, hpow] at hcomb; linear_combination hcomb
  exact mul_left_cancel₀ ha hcomb2

/-! ### Section 4: Homogenization, Local Good Reduction & Effective Height Bound (Theorem 1.5) -/

/-- Degree-`d` homogenization of a univariate polynomial `p` evaluated at `(u, v)`. -/
def homogEval {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) (u v : R) : R :=
  ∑ j ∈ Finset.range (d + 1), p.coeff j * u ^ j * v ^ (d - j)

lemma homogEval_C {R : Type*} [CommRing R] (a u v : R) :
    homogEval 0 (Polynomial.C a) u v = a := by
  simp [homogEval]

lemma homogEval_X_sub_C {R : Type*} [CommRing R] (α u v : R) :
    homogEval 1 (Polynomial.X - Polynomial.C α) u v = u - α * v := by
  simp [homogEval, Finset.sum_range_succ]
  ring

lemma homogEval_mul {R : Type*} [CommRing R] {d₁ d₂ : ℕ} {p₁ p₂ : R[X]}
    (hp₁ : p₁.natDegree ≤ d₁) (hp₂ : p₂.natDegree ≤ d₂) (u v : R) :
    homogEval (d₁ + d₂) (p₁ * p₂) u v = homogEval d₁ p₁ u v * homogEval d₂ p₂ u v := by
  unfold homogEval
  rw [Finset.sum_mul_sum]
  have h1 : ∀ j ∈ Finset.range (d₁ + d₂ + 1),
      (p₁ * p₂).coeff j * u ^ j * v ^ (d₁ + d₂ - j) =
        ∑ i ∈ Finset.range (j + 1),
          (p₁.coeff i * u ^ i * v ^ (d₁ - i)) *
            (p₂.coeff (j - i) * u ^ (j - i) * v ^ (d₂ - (j - i))) := by
    intro j _
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i k => p₁.coeff i * p₂.coeff k),
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hx1 : i ≤ d₁
    · by_cases hx2 : j - i ≤ d₂
      · have hpow_u : u ^ j = u ^ i * u ^ (j - i) := by
          rw [← pow_add]; congr 1; omega
        have hpow_v : v ^ (d₁ + d₂ - j) = v ^ (d₁ - i) * v ^ (d₂ - (j - i)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_u, hpow_v]; ring
      · have h0 : p₂.coeff (j - i) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h0]
    · have h0 : p₁.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  rw [Finset.sum_congr rfl h1]
  let f : ℕ × ℕ → R := fun x =>
    (p₁.coeff x.1 * u ^ x.1 * v ^ (d₁ - x.1)) * (p₂.coeff x.2 * u ^ x.2 * v ^ (d₂ - x.2))
  change ∑ j ∈ Finset.range (d₁ + d₂ + 1), ∑ i ∈ Finset.range (j + 1), f (i, j - i) =
    ∑ i ∈ Finset.range (d₁ + 1), ∑ k ∈ Finset.range (d₂ + 1), f (i, k)
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun a _ _ => (a.2, a.1 - a.2)) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ ha hne
    simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_product, Finset.mem_range]
    have hi : i ≤ d₁ := by
      by_contra hlt
      apply hne
      have h0 : p₁.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [f, h0]
    have hk : j - i ≤ d₂ := by
      by_contra hlt
      apply hne
      have h0 : p₂.coeff (j - i) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [f, h0]
    omega
  · rintro ⟨j₁, i₁⟩ ha₁ _ ⟨j₂, i₂⟩ ha₂ _ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at ha₁ ha₂
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hsub⟩
    have hj : j₁ = j₂ := by omega
    subst hj; rfl
  · rintro ⟨i, k⟩ hik hne
    simp only [Finset.mem_product, Finset.mem_range] at hik
    refine ⟨⟨i + k, i⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simpa [Nat.add_sub_cancel_left] using hne
    · exact Prod.ext rfl (Nat.add_sub_cancel_left i k)
  · intro _ _ _; rfl

lemma homogEval_prod_X_sub_C {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → R) (u v : R) :
    homogEval s.card (∏ i ∈ s, (Polynomial.X - Polynomial.C (α i))) u v =
      ∏ i ∈ s, (u - α i * v) := by
  induction s using Finset.induction with
  | empty => simp [homogEval]
  | @insert i₀ s hi₀ ih =>
    rw [Finset.card_insert_of_notMem hi₀, Finset.prod_insert hi₀, Finset.prod_insert hi₀, add_comm]
    have hdeg1 : (Polynomial.X - Polynomial.C (α i₀)).natDegree ≤ 1 :=
      Polynomial.natDegree_X_sub_C_le _
    have hdeg2 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (α i))).natDegree ≤ s.card := by
      calc (∏ i ∈ s, (Polynomial.X - Polynomial.C (α i))).natDegree
          ≤ ∑ i ∈ s, (Polynomial.X - Polynomial.C (α i)).natDegree :=
            Polynomial.natDegree_prod_le s (fun i => Polynomial.X - Polynomial.C (α i))
        _ ≤ ∑ _i ∈ s, 1 :=
            Finset.sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (α i)).natDegree)
              fun i _ => Polynomial.natDegree_X_sub_C_le (α i)
        _ = s.card := by simp
    rw [homogEval_mul hdeg1 hdeg2, homogEval_X_sub_C, ih]

lemma homogEval_C_mul_prod {R : Type*} [CommRing R] {n : ℕ} (a : R) (α : Fin n → R) (u v : R) :
    homogEval n (Polynomial.C a * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) u v =
      a * ∏ i : Fin n, (u - α i * v) := by
  have h0 : (Polynomial.C a).natDegree ≤ 0 := by simp
  have h1 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).natDegree ≤ n := by
    calc (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).natDegree
        ≤ ∑ i : Fin n, (Polynomial.X - Polynomial.C (α i)).natDegree :=
          Polynomial.natDegree_prod_le Finset.univ (fun i => Polynomial.X - Polynomial.C (α i))
      _ ≤ ∑ _i : Fin n, 1 :=
          Finset.sum_le_sum (f := fun i => (Polynomial.X - Polynomial.C (α i)).natDegree)
            fun i _ => Polynomial.natDegree_X_sub_C_le (α i)
      _ = n := by simp
  have heq := homogEval_mul h0 h1 u v
  rw [zero_add, homogEval_C] at heq
  rw [heq]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  simpa [hcard] using congrArg (a * ·) (homogEval_prod_X_sub_C Finset.univ α u v)

lemma homogEval_formToPoly_map {K : Type} {R : Type*} [Field K] [NumberField K] [CommRing R]
    {n : ℕ} (F : Fin (n + 1) → 𝓞 K) (φ : K →+* R) (u v : R) :
    homogEval n ((formToPoly F).map φ) u v =
      ∑ k : Fin (n + 1), φ (F k : K) * u ^ (n - k.1) * v ^ k.1 := by
  unfold homogEval
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv (Fin.revPerm) _ _ fun j => ?_).symm
  simp only [Fin.revPerm_apply, Fin.val_rev, Polynomial.coeff_map]
  have hj : j.1 < n + 1 := j.2
  have hrev : n + 1 - (j.1 + 1) = n - j.1 := by omega
  rw [hrev, formToPoly_coeff F (n - j.1) (by omega)]
  have hidx : (⟨n - (n - j.1), by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
  rw [hidx, show n - (n - j.1) = j.1 by omega]

/-- Splitting-field root tuple of `formToPoly F` for a separable form with `F 0 ≠ 0`. -/
lemma formToPoly_splitting_roots {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Fin (n + 1) → 𝓞 K} (hF0 : F 0 ≠ 0) (hsep : (formToPoly F).Separable) :
    let E := (formToPoly F).SplittingField
    ∃ α : Fin n → E,
      Function.Injective α ∧
      (formToPoly F).map (algebraMap K E) =
        Polynomial.C (algebraMap K E (F 0 : K)) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) := by
  intro E
  let P : E[X] := (formToPoly F).map (algebraMap K E)
  have hsplits : P.Splits := Polynomial.SplittingField.splits (formToPoly F)
  have hdegP : P.natDegree = n := by
    dsimp only [P]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective, formToPoly_natDegree hF0]
  have hlcP : P.leadingCoeff = algebraMap K E (F 0 : K) := by
    dsimp only [P]
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K E).injective, formToPoly_leadingCoeff hF0]
  have hcard : P.roots.card = n :=
    (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm.trans hdegP
  have hnodup : P.roots.Nodup :=
    Polynomial.nodup_roots (hsep.map (f := algebraMap K E))
  let L : List E := P.roots.toList
  have hL_len : L.length = n := by rw [Multiset.length_toList, hcard]
  have hL_nodup : L.Nodup := Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hnodup)
  let α : Fin n → E := fun i => L[i.1]'(by omega)
  refine ⟨α, ?_, ?_⟩
  · intro i j hij
    have h1 := (List.nodup_iff_injective_get.mp hL_nodup)
      (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  · have hprod_roots : P = Polynomial.C (algebraMap K E (F 0 : K)) *
        (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
      have h := Polynomial.Splits.eq_prod_roots hsplits
      rwa [hlcP] at h
    change P = _
    rw [hprod_roots]
    congr 1
    have hmult : (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) := by
      have h1 : P.roots = (L : Multiset E) := (Multiset.coe_toList P.roots).symm
      rw [h1, Multiset.map_coe, Multiset.prod_coe]
      have h2 : (L.map fun a => Polynomial.X - Polynomial.C a).prod =
          ∏ i : Fin L.length, (Polynomial.X - Polynomial.C L[i.1]) := by
        conv_lhs => rw [← List.ofFn_getElem (xs := L)]
        rw [List.map_ofFn, List.prod_ofFn]
        rfl
      rw [h2]
      refine Fintype.prod_equiv (finCongr hL_len) _ _ fun i => ?_
      simp [α]
    exact hmult

/-- Discriminant of a separable form with `F 0 ≠ 0` is nonzero and bounded by Landau's inequality. -/
lemma formDisc_ne_zero_and_norm_le {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {n : ℕ} (hn : 1 ≤ n) {X : ℝ} (hX : 0 ≤ X)
    {F : Fin (n + 1) → 𝓞 K} (hF : F ∈ formsSet ι n X) (hF0 : F 0 ≠ 0)
    (hsep : (formToPoly F).Separable) :
    formDisc F ≠ 0 ∧
      ‖ι (formDisc F : K)‖ ≤
        (2 : ℝ) ^ (n * (n - 1)) * (Real.sqrt ((n : ℝ) + 1) * X) ^ (2 * n - 2) := by
  let E := (formToPoly F).SplittingField
  haveI : FiniteDimensional K E := inferInstance
  haveI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  haveI : NumberField E := {}
  let toE : 𝓞 K →+* E := (algebraMap K E).comp (algebraMap (𝓞 K) K)
  obtain ⟨α, hα_inj, hsplit⟩ := formToPoly_splitting_roots hF0 hsep
  have hF0_E : toE (F 0) ≠ 0 := by
    intro h0
    apply hF0
    exact NumberField.RingOfIntegers.coe_injective
      ((algebraMap K E).injective (h0.trans (map_zero _).symm))
  have hdisc_E : (-1 : E) ^ (n * (n - 1) / 2) * toE (formDisc F) =
      toE (F 0) ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    have h1 := discr_eq_prod_sub hn (toE (F 0)) hF0_E α
    change (-1 : E) ^ (n * (n - 1) / 2) *
      (Polynomial.C (algebraMap K E (F 0 : K)) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).discr = _ at h1
    rw [← hsplit] at h1
    have h2 : ((formToPoly F).map (algebraMap K E)).discr = algebraMap K E (formToPoly F).discr :=
      (discr_map_of_injective (algebraMap K E) (algebraMap K E).injective (by
        rw [← formToPolyO_map_eq,
          Polynomial.natDegree_map_eq_of_injective NumberField.RingOfIntegers.coe_injective,
          formToPolyO_natDegree hF0]; exact hn)).symm
    rw [h2, ← formDisc_coe_eq hn hF0] at h1
    exact h1
  have hdisc_ne : formDisc F ≠ 0 := by
    intro h0
    have hzero : (-1 : E) ^ (n * (n - 1) / 2) * toE (formDisc F) = 0 := by
      simp [h0]
    rw [hdisc_E] at hzero
    have hprod_ne : toE (F 0) ^ (2 * n - 2) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ hF0_E) ?_
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      exact sub_ne_zero.mpr (fun heq => (Finset.ne_of_mem_erase hj).symm (hα_inj heq))
    exact hprod_ne hzero
  refine ⟨hdisc_ne, ?_⟩
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace E))
  let φ : E →+* ℂ := v₀.embedding
  have hφ_K : ∀ a : K, ‖φ (algebraMap K E a)‖ = ‖ι a‖ := fun a =>
    norm_embedding_eq hK ι (φ.comp (algebraMap K E)) a
  have hnorm_disc : ‖ι (formDisc F : K)‖ =
      ‖ι (F 0 : K)‖ ^ (2 * n - 2) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖φ (α i) - φ (α j)‖ := by
    have h1 := congrArg (fun z : E => ‖φ z‖) hdisc_E
    simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_sub, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_prod] at h1
    have hL : ‖φ (toE (formDisc F))‖ = ‖ι (formDisc F : K)‖ := hφ_K (formDisc F : K)
    have hR : ‖φ (toE (F 0))‖ = ‖ι (F 0 : K)‖ := hφ_K (F 0 : K)
    simpa [hL, hR] using h1
  let M : Fin n → ℝ := fun i => max 1 ‖φ (α i)‖
  have hM_ge1 : ∀ i, 1 ≤ M i := fun i => le_max_left _ _
  have hpair_le : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i, ‖φ (α i) - φ (α j)‖ ≤ 2 * M i * M j := by
    intro i j _
    have htri : ‖φ (α i) - φ (α j)‖ ≤ ‖φ (α i)‖ + ‖φ (α j)‖ := norm_sub_le _ _
    have hi : ‖φ (α i)‖ ≤ M i := le_max_right _ _
    have hj : ‖φ (α j)‖ ≤ M j := le_max_right _ _
    have h1 : M i + M j ≤ 2 * M i * M j := by nlinarith [hM_ge1 i, hM_ge1 j]
    linarith
  have hprod_le : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖φ (α i) - φ (α j)‖ ≤
      (2 : ℝ) ^ (n * (n - 1)) * (∏ i : Fin n, M i) ^ (2 * n - 2) := by
    calc ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖φ (α i) - φ (α j)‖
        ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (2 * M i * M j) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
            fun i _ => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (hpair_le i)
      _ = (2 : ℝ) ^ (n * (n - 1)) * (∏ i : Fin n, M i) ^ (2 * n - 2) := by
          have hinner : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i, (2 * M i * M j) =
              (2 : ℝ) ^ (n - 1) * (M i) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, M j := by
            intro i
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
              Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
          simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← pow_mul, Finset.prod_pow]
          have hdouble : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, M j = (∏ i : Fin n, M i) ^ (n - 1) := by
            have hne : ∏ i : Fin n, M i ≠ 0 :=
              ne_of_gt (Finset.prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (hM_ge1 i))
            have hmul : (∏ i : Fin n, M i) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, M j =
                (∏ i : Fin n, M i) ^ n := by
              rw [← Finset.prod_mul_distrib]
              have hstep : ∀ i : Fin n, M i * ∏ j ∈ Finset.univ.erase i, M j = ∏ j : Fin n, M j :=
                fun i => Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i)
              simp_rw [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hpow : (∏ i : Fin n, M i) ^ n = (∏ i : Fin n, M i) * (∏ i : Fin n, M i) ^ (n - 1) := by
              rw [← pow_succ']; congr 1; omega
            rw [hpow] at hmul
            exact mul_left_cancel₀ hne hmul
          rw [hdouble, mul_assoc, ← pow_add, mul_comm (n - 1) n]
          congr 2; omega
  -- Apply Landau's inequality to `P_ℂ = (formToPoly F).map (φ.comp (algebraMap K E))`!
  let P_C : ℂ[X] := Polynomial.C (φ (toE (F 0))) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (φ (α i)))
  have hP_C_eq : P_C = (formToPoly F).map (φ.comp (algebraMap K E)) := by
    rw [← Polynomial.map_map, hsplit]
    simp only [P_C, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X]
    rfl
  have hlandau : ‖ι (F 0 : K)‖ * ∏ i : Fin n, M i ≤ Real.sqrt ((n : ℝ) + 1) * X := by
    have h1 := landau_inequality (φ (toE (F 0))) (fun i => φ (α i))
    have hF0_norm : ‖φ (toE (F 0))‖ = ‖ι (F 0 : K)‖ := hφ_K (F 0 : K)
    rw [hF0_norm] at h1
    refine h1.trans ?_
    have hsum_le : ∑ k ∈ Finset.range (n + 1), ‖P_C.coeff k‖ ^ 2 ≤ ((n : ℝ) + 1) * X ^ 2 := by
      calc ∑ k ∈ Finset.range (n + 1), ‖P_C.coeff k‖ ^ 2
          ≤ ∑ _k ∈ Finset.range (n + 1), X ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt : k < n + 1 := Finset.mem_range.mp hk
            have hck : ‖P_C.coeff k‖ ≤ X := by
              have hcoef : (formToPoly F).coeff k = (F ⟨n - k, by omega⟩ : K) := by
                rw [← formToPolyO_map_eq, Polynomial.coeff_map, formToPolyO_coeff, dif_pos (by omega)]
              rw [hP_C_eq, Polynomial.coeff_map, hcoef]
              change ‖φ (algebraMap K E (F ⟨n - k, by omega⟩ : K))‖ ≤ X
              rw [hφ_K]
              exact (Finset.le_sup' (f := fun j : Fin (n + 1) => ‖ι (F j : K)‖)
                (Finset.mem_univ ⟨n - k, by omega⟩)).trans hF
            exact pow_le_pow_left₀ (norm_nonneg _) hck 2
        _ = ((n : ℝ) + 1) * X ^ 2 := by simp [Finset.sum_const]
    calc Real.sqrt (∑ k ∈ Finset.range (n + 1), ‖P_C.coeff k‖ ^ 2)
        ≤ Real.sqrt (((n : ℝ) + 1) * X ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt ((n : ℝ) + 1) * X := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hX]
  rw [hnorm_disc]
  calc ‖ι (F 0 : K)‖ ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖φ (α i) - φ (α j)‖
      ≤ ‖ι (F 0 : K)‖ ^ (2 * n - 2) * ((2 : ℝ) ^ (n * (n - 1)) * (∏ i : Fin n, M i) ^ (2 * n - 2)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (2 : ℝ) ^ (n * (n - 1)) * (‖ι (F 0 : K)‖ * ∏ i : Fin n, M i) ^ (2 * n - 2) := by
        rw [mul_pow]; ring
    _ ≤ (2 : ℝ) ^ (n * (n - 1)) * (Real.sqrt ((n : ℝ) + 1) * X) ^ (2 * n - 2) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => by linarith [hM_ge1 i]))
            hlandau _) (by positivity)

/-- Finite set `S` of primes dividing a nonzero algebraic integer `z : 𝓞 K`,
with `∑ l ∈ S, log (absNorm l) ≤ log (absNorm (span {z}))`. -/
lemma exists_bad_primes_finset {K : Type} [Field K] [NumberField K]
    {z : 𝓞 K} (hz : z ≠ 0) :
    ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      (∀ l ∉ S, ¬ l.asIdeal ∣ Ideal.span ({z} : Set (𝓞 K))) ∧
      ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) ≤
        Real.log (Ideal.absNorm (Ideal.span ({z} : Set (𝓞 K))) : ℝ) := by
  classical
  let I : Ideal (𝓞 K) := Ideal.span ({z} : Set (𝓞 K))
  have hI_ne : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hz
  have hI_ne0 : I ≠ 0 := hI_ne
  let Fset : Finset (Ideal (𝓞 K)) := (UniqueFactorizationMonoid.normalizedFactors I).toFinset
  have hF_prop : ∀ p ∈ Fset, p.IsPrime ∧ p ≠ ⊥ := by
    intro p hp
    have hirr : Irreducible p :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    exact ⟨Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr), hirr.ne_zero⟩
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
    Fset.attach.image fun p => ⟨p.1, (hF_prop p.1 p.2).1, (hF_prop p.1 p.2).2⟩
  refine ⟨S, ?_, ?_⟩
  · intro l hl_not hdvd
    apply hl_not
    have hl_irr : Irreducible l.asIdeal := l.irreducible
    obtain ⟨p, hp_mem, hp_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI_ne0 hl_irr hdvd
    have hp_eq : p = l.asIdeal := by
      obtain ⟨u, hu⟩ := hp_assoc
      have hu_top : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
      rw [← hu, hu_top, Ideal.mul_top]
    rw [Finset.mem_image]
    refine ⟨⟨p, Multiset.mem_toFinset.mpr hp_mem⟩, Finset.mem_attach _ _, ?_⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext hp_eq
  · have hprod_eq_Fset : ∏ l ∈ S, l.asIdeal = ∏ p ∈ Fset, p := by
      dsimp only [S]
      rw [Finset.prod_image (fun a _ b _ hab => Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hab))]
      exact Finset.prod_attach Fset id
    have hprod_dvd : ∏ l ∈ S, l.asIdeal ∣ I := by
      rw [hprod_eq_Fset]
      have hle : (UniqueFactorizationMonoid.normalizedFactors I).dedup ≤
          UniqueFactorizationMonoid.normalizedFactors I := Multiset.dedup_le _
      have hdvd1 : (UniqueFactorizationMonoid.normalizedFactors I).dedup.prod ∣
          (UniqueFactorizationMonoid.normalizedFactors I).prod := Multiset.prod_dvd_prod_of_le hle
      have hprod_assoc := UniqueFactorizationMonoid.prod_normalizedFactors hI_ne0
      have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors I).prod = I := by
        obtain ⟨u, hu⟩ := hprod_assoc
        have hu_top : (u : Ideal (𝓞 K)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
        calc (UniqueFactorizationMonoid.normalizedFactors I).prod
            = (UniqueFactorizationMonoid.normalizedFactors I).prod * ⊤ := (Ideal.mul_top _).symm
          _ = (UniqueFactorizationMonoid.normalizedFactors I).prod * (u : Ideal (𝓞 K)) := by rw [hu_top]
          _ = I := hu
      have hFset_prod : ∏ p ∈ Fset, p = (UniqueFactorizationMonoid.normalizedFactors I).dedup.prod := by
        dsimp only [Fset, Finset.prod]
        simp [Multiset.toFinset]
      rw [hFset_prod]
      exact hdvd1.trans (dvd_of_eq hprod_eq)
    have hnorm_pos : ∀ l ∈ S, (0 : ℝ) < (Ideal.absNorm l.asIdeal : ℝ) := fun l _ => by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp l.ne_bot)
    have hI_norm_pos : 0 < Ideal.absNorm I :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI_ne)
    have hnorm_le : ∏ l ∈ S, (Ideal.absNorm l.asIdeal : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
      have hndvd : Ideal.absNorm (∏ l ∈ S, l.asIdeal) ∣ Ideal.absNorm I := by
        rcases hprod_dvd with ⟨J, hJ⟩
        rw [hJ, map_mul]
        exact dvd_mul_right _ _
      have hnat : Ideal.absNorm (∏ l ∈ S, l.asIdeal) ≤ Ideal.absNorm I :=
        Nat.le_of_dvd hI_norm_pos hndvd
      rw [map_prod] at hnat
      exact_mod_cast hnat
    rw [← Real.log_prod (fun l hl => ne_of_gt (hnorm_pos l hl))]
    exact Real.log_le_log (Finset.prod_pos hnorm_pos) hnorm_le

private lemma high_degree_exp_le {n : ℕ} (hn : 4 ≤ n) :
    ((n : ℝ) - 2) +
      ((1 + 1 / (((4 * n : ℕ) : ℝ) + 1)) - 1 / 2 + 1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        (2 * (n : ℝ) - 2) ≤ 3 * ((n : ℝ) - 2) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos' : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs1_pos' : (0 : ℝ) < ((4 * n : ℕ) : ℝ) + 1 := by positivity
  have h1 : (2 * (n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) = 2 / (n : ℝ) := by
    field_simp [ne_of_gt hn_pos', ne_of_gt hn1_pos']
  have h2 : 2 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos' (by norm_num)]; linarith
  have h3 : (2 * (n : ℝ) - 2) / (((4 * n : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hs1_pos' (by norm_num)]
    have h4n : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
    linarith
  have h4 : (1 + 1 / (((4 * n : ℕ) : ℝ) + 1) - 1 / 2 + 1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        (2 * (n : ℝ) - 2) =
      ((n : ℝ) - 1) + (2 * (n : ℝ) - 2) / (((4 * n : ℕ) : ℝ) + 1) +
        (2 * (n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by ring
  rw [h4, h1]
  linarith

private lemma high_degree_log_combine
    (a_v n_v N_v lD lH lCc lCd lX lY2 bd kv : ℝ)
    (h1 : (1 / 2 * lD - (n_v - 2) * (lCc + lX) - lH + (n_v - 2) * lY2) -
        (1 / N_v * lD - 2 / n_v * lH) ≤ a_v * (lH + lD) + bd)
    (h2 : lD ≤ lCd + (2 * n_v - 2) * lX)
    (h3 : 0 ≤ a_v - 1 / 2 + 1 / N_v)
    (h4 : (n_v - 2) + (a_v - 1 / 2 + 1 / N_v) * (2 * n_v - 2) ≤ 3 * (n_v - 2))
    (h5 : 0 ≤ lX)
    (h6 : (a_v + 1 - 2 / n_v) * lH + (a_v - 1 / 2 + 1 / N_v) * lCd +
        (n_v - 2) * lCc + bd ≤ kv) :
    (n_v - 2) * lY2 ≤ 3 * (n_v - 2) * lX + kv := by
  have hs1 : (n_v - 2) * lY2 ≤
      (n_v - 2) * (lCc + lX) + (a_v - 1 / 2 + 1 / N_v) * lD + (a_v + 1 - 2 / n_v) * lH + bd := by
    linarith
  have hs2 : (a_v - 1 / 2 + 1 / N_v) * lD ≤ (a_v - 1 / 2 + 1 / N_v) * (lCd + (2 * n_v - 2) * lX) :=
    mul_le_mul_of_nonneg_left h2 h3
  have hs3 : ((n_v - 2) + (a_v - 1 / 2 + 1 / N_v) * (2 * n_v - 2)) * lX ≤ 3 * (n_v - 2) * lX :=
    mul_le_mul_of_nonneg_right h4 h5
  linarith

/-- Good étale reduction witness at every prime `l ∉ S` for the transformed polynomial `f`. -/
private lemma high_degree_good_reduction {K : Type} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (F : Fin (n + 1) → 𝓞 K) (h x₀ y₀ A_int B_int : 𝓞 K)
    (u₀ v₀ : K) (hu₀ : u₀ = (B_int : K) / (h : K)) (hv₀ : v₀ = -((A_int : K) / (h : K)))
    (f : K[X])
    (hf_eq : f = Polynomial.C ((h : K)⁻¹) *
      ∑ k : Fin (n + 1), Polynomial.C (F k : K) *
        (Polynomial.C u₀ + Polynomial.C (x₀ : K) * Polynomial.X) ^ (n - k.1) *
        (Polynomial.C v₀ + Polynomial.C (y₀ : K) * Polynomial.X) ^ k.1)
    (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    (hf_discr : f.discr = (formDisc F : K) * (h : K)⁻¹ ^ (2 * n - 2))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hS_not_dvd : ∀ l ∉ S, ¬ l.asIdeal ∣ Ideal.span ({h * formDisc F} : Set (𝓞 K))) :
    ∀ l ∉ S, ∃ (t : K) (g : (l.valuation K).valuationSubring[X]),
      g.Monic ∧ IsCoprime g g.derivative ∧
      g.map (l.valuation K).valuationSubring.subtype = f.comp (Polynomial.X - Polynomial.C t) := by
  intro l hl
  let O := (l.valuation K).valuationSubring
  have hnot_dvd : ¬ l.asIdeal ∣ Ideal.span ({h * formDisc F} : Set (𝓞 K)) := hS_not_dvd l hl
  have hnot_h : ¬ l.asIdeal ∣ Ideal.span ({h} : Set (𝓞 K)) := fun hd =>
    hnot_dvd (hd.trans (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right h _))))
  have hnot_d : ¬ l.asIdeal ∣ Ideal.span ({formDisc F} : Set (𝓞 K)) := fun hd =>
    hnot_dvd (hd.trans (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ h))))
  have hval_le1 : ∀ a : 𝓞 K, l.valuation K (a : K) ≤ 1 := fun a => l.valuation_le_one a
  have hval_h : l.valuation K (h : K) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have hnot_lt : ¬ l.intValuation h < 1 := mt (l.intValuation_lt_one_iff_dvd h).mp hnot_h
    exact le_antisymm (l.intValuation_le_one h) (not_lt.mp hnot_lt)
  have hval_d : l.valuation K (formDisc F : K) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have hnot_lt : ¬ l.intValuation (formDisc F) < 1 := mt (l.intValuation_lt_one_iff_dvd (formDisc F)).mp hnot_d
    exact le_antisymm (l.intValuation_le_one (formDisc F)) (not_lt.mp hnot_lt)
  have hmem_O : ∀ a : 𝓞 K, (a : K) ∈ O := fun a => hval_le1 a
  have hh_inv_O : (h : K)⁻¹ ∈ O := by
    change l.valuation K (h : K)⁻¹ ≤ 1
    rw [map_inv₀, hval_h, inv_one]
  have hu0_O : u₀ ∈ O := by
    rw [hu₀, div_eq_mul_inv]; exact mul_mem (hmem_O B_int) hh_inv_O
  have hv0_O : v₀ ∈ O := by
    rw [hv₀, div_eq_mul_inv]; exact neg_mem (mul_mem (hmem_O A_int) hh_inv_O)
  let hInvO : O := ⟨(h : K)⁻¹, hh_inv_O⟩
  let u0O : O := ⟨u₀, hu0_O⟩
  let v0O : O := ⟨v₀, hv0_O⟩
  let x0O : O := ⟨(x₀ : K), hmem_O x₀⟩
  let y0O : O := ⟨(y₀ : K), hmem_O y₀⟩
  let g : O[X] := Polynomial.C hInvO *
    ∑ k : Fin (n + 1), Polynomial.C (⟨(F k : K), hmem_O (F k)⟩ : O) *
      (Polynomial.C u0O + Polynomial.C x0O * Polynomial.X) ^ (n - k.1) *
      (Polynomial.C v0O + Polynomial.C y0O * Polynomial.X) ^ k.1
  have hg_map : g.map O.subtype = f := by
    rw [hf_eq]
    dsimp only [g, hInvO, u0O, v0O, x0O, y0O]
    simp [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_add]
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic]
    apply Subtype.val_injective
    change O.subtype g.leadingCoeff = O.subtype 1
    rw [← Polynomial.leadingCoeff_map_of_injective Subtype.val_injective, hg_map, hf_monic.leadingCoeff, map_one]
  have hg_deg : g.natDegree = n := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := O.subtype) Subtype.val_injective g, hg_map, hf_deg]
  have hg_discr_unit : IsUnit g.discr := by
    have hsub_discr : (g.discr : K) = f.discr := by
      change O.subtype g.discr = f.discr
      rw [← hg_map]
      exact discr_map_of_injective O.subtype Subtype.val_injective (by rw [hg_deg]; omega)
    have hval_discr : l.valuation K (g.discr : K) = 1 := by
      rw [hsub_discr, hf_discr, map_mul, map_pow, map_inv₀, hval_d, hval_h, inv_one, one_pow, mul_one]
    have hinv_mem : (g.discr : K)⁻¹ ∈ O := by
      change l.valuation K (g.discr : K)⁻¹ ≤ 1
      rw [map_inv₀, hval_discr, inv_one]
    have hne0 : (g.discr : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hval_discr; exact zero_ne_one hval_discr
    exact IsUnit.of_mul_eq_one ⟨(g.discr : K)⁻¹, hinv_mem⟩ (Subtype.ext (mul_inv_cancel₀ hne0))
  have hg_cop : IsCoprime g g.derivative := by
    rw [← Polynomial.isUnit_resultant_iff_isCoprime hg_monic]
    have hdeg_pos : 0 < g.degree := by
      rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]; exact_mod_cast (by omega : 0 < n)
    have hdeg_dg : g.derivative.natDegree = g.natDegree - 1 := by
      apply le_antisymm (Polynomial.natDegree_derivative_le g)
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ g.natDegree)]
      have hlc : g.coeff g.natDegree = 1 := hg_monic.leadingCoeff
      rw [hlc, one_mul]
      intro h0
      have h0K : (((g.natDegree - 1 : ℕ) : K) + 1) = 0 := by
        have := congrArg O.subtype h0
        simpa using this
      have h0N : (g.natDegree - 1) + 1 = 0 := by exact_mod_cast h0K
      omega
    have hres := Polynomial.resultant_deriv hdeg_pos
    rw [← hdeg_dg] at hres
    rw [hres, hg_monic.leadingCoeff, mul_one]
    exact (isUnit_neg_one.pow _).mul hg_discr_unit
  exact ⟨0, g, hg_monic, hg_cop, by simp; exact hg_map⟩

/-- Effective height bound for solutions to `F(x₀, y₀) = h` when `n ≥ 4` (Theorem 1.5).
Uses `s = 4 * n`, giving the clean polynomial bound `max ‖ι x₀‖ ‖ι y₀‖ ≤ C_eff * X^3`. -/
theorem high_degree_height_bound {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {n : ℕ} (hn : 4 ≤ n) {h : 𝓞 K} (hh : h ≠ 0) :
    ∃ C_eff : ℝ, 1 ≤ C_eff ∧ ∀ (X : ℝ), 1 ≤ X →
      ∀ F ∈ formsSet ι n X, F 0 ≠ 0 → (formToPoly F).Separable →
        ∀ x₀ y₀ : 𝓞 K, evalForm F x₀ y₀ = h →
          max ‖ι (x₀ : K)‖ ‖ι (y₀ : K)‖ ≤ C_eff * X ^ (3 : ℕ) := by
  classical
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := finrank_pos_of_isQOrIQ hK
  have hd_le2 : d ≤ 2 := by rcases finrank_eq_one_or_two hK with h1 | h2 <;> omega
  let s : ℕ := 4 * n
  have hns : n ≤ s := by omega
  have hKs : d ≤ s := by omega
  have hh_ge1 : 1 ≤ ‖ι (h : K)‖ := one_le_norm_of_ne_zero hK ι hh
  have hh_pos : 0 < ‖ι (h : K)‖ := lt_of_lt_of_le zero_lt_one hh_ge1
  have hh_K_ne : (h : K) ≠ 0 := by
    intro h0; exact hh (NumberField.RingOfIntegers.coe_injective (h0.trans (map_zero _).symm))
  -- Explicit constant `C_eff` independent of `X`, `F`, `x₀`, `y₀`:
  let a_s : ℝ := 1 + 1 / ((s : ℝ) + 1)
  let B_K : ℝ := a_s * Real.log |(NumberField.discr K : ℝ)| + (ack 16 (s + 5) : ℝ)
  let C_disc : ℝ := (2 : ℝ) ^ (n * (n - 1)) * (Real.sqrt ((n : ℝ) + 1)) ^ (2 * n - 2)
  have hCdisc_pos : 0 < C_disc := by positivity
  let C_c : ℝ := (Real.sqrt 2) ^ n * Real.sqrt ((n : ℝ) + 1)
  have hCc_pos : 0 < C_c := by positivity
  let K_const : ℝ :=
    (a_s + 1 - 2 / (n : ℝ)) * Real.log ‖ι (h : K)‖ +
    (a_s - 1 / 2 + 1 / ((n : ℝ) * ((n : ℝ) - 1))) * Real.log C_disc +
    ((n : ℝ) - 2) * Real.log C_c + |B_K| / (d : ℝ)
  let C_eff : ℝ := max 1 (2 * Real.exp (|K_const| / ((n : ℝ) - 2)))
  refine ⟨C_eff, le_max_left _ _, ?_⟩
  intro X hX F hF hF0 hsep x₀ y₀ heval
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  -- Step 1: Discriminant nonzero + Landau upper bound on `D = ‖ι (formDisc F : K)‖`.
  obtain ⟨hdisc_ne, hdisc_le⟩ := formDisc_ne_zero_and_norm_le hK ι (by omega) (le_of_lt hX_pos) hF hF0 hsep
  let D : ℝ := ‖ι (formDisc F : K)‖
  have hD_ge1 : 1 ≤ D := one_le_norm_of_ne_zero hK ι hdisc_ne
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hD_upper : D ≤ C_disc * X ^ (2 * n - 2) := by
    have h1 : (Real.sqrt ((n : ℝ) + 1) * X) ^ (2 * n - 2) =
        (Real.sqrt ((n : ℝ) + 1)) ^ (2 * n - 2) * X ^ (2 * n - 2) := mul_pow _ _ _
    dsimp only [D, C_disc]
    rw [h1, ← mul_assoc] at hdisc_le
    exact hdisc_le
  -- Step 2: Construct `u₀, v₀ ∈ K` with `u₀ * y₀ - v₀ * x₀ = 1` and denominators only `h`.
  let A_int : 𝓞 K := F 0 * x₀ ^ (n - 1)
  let B_int : 𝓞 K := ∑ k : Fin n, F k.succ * x₀ ^ (n - 1 - k.1) * y₀ ^ k.1
  have hAB_eq : x₀ * A_int + y₀ * B_int = h := by
    rw [← heval, evalForm, Fin.sum_univ_succ]
    congr 1
    · dsimp only [A_int]; simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
      rw [show x₀ ^ n = x₀ * x₀ ^ (n - 1) by rw [← pow_succ']; congr 1; omega]
      ring
    · dsimp only [B_int]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.val_succ, pow_succ]
      have hsub : n - (k.1 + 1) = n - 1 - k.1 := by omega
      rw [hsub]; ring
  let u₀ : K := (B_int : K) / (h : K)
  let v₀ : K := -((A_int : K) / (h : K))
  have hdet : u₀ * (y₀ : K) - v₀ * (x₀ : K) = 1 := by
    dsimp only [u₀, v₀]
    have hAB_K : (x₀ : K) * (A_int : K) + (y₀ : K) * (B_int : K) = (h : K) := by
      exact_mod_cast hAB_eq
    field_simp [hh_K_ne]
    linear_combination hAB_K
  -- Step 3: Splitting field `E`, roots `α` of `formToPoly F`, transformed monic `f : K[X]` and roots `β`.
  let E := (formToPoly F).SplittingField
  haveI : FiniteDimensional K E := inferInstance
  haveI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  haveI : NumberField E := {}
  let toE : 𝓞 K →+* E := (algebraMap K E).comp (algebraMap (𝓞 K) K)
  obtain ⟨α, hα_inj, hsplit⟩ := formToPoly_splitting_roots hF0 hsep
  have hF0_E : toE (F 0) ≠ 0 := by
    intro h0
    exact hF0 (NumberField.RingOfIntegers.coe_injective
      ((algebraMap K E).injective (h0.trans (map_zero _).symm)))
  have hh_E : toE h ≠ 0 := by
    intro h0; exact hh_K_ne ((algebraMap K E).injective (h0.trans (map_zero _).symm))
  -- Identity `toE (F 0) * ∏ i, (toE x₀ - α i * toE y₀) = toE h` from `homogEval`!
  have hprod_L : toE (F 0) * ∏ i : Fin n, (toE x₀ - α i * toE y₀) = toE h := by
    have h1 := homogEval_C_mul_prod (toE (F 0)) α (toE x₀) (toE y₀)
    change homogEval n (Polynomial.C (algebraMap K E (F 0 : K)) *
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) (toE x₀) (toE y₀) = _ at h1
    rw [← hsplit, homogEval_formToPoly_map] at h1
    rw [← h1]
    have h2 : toE (evalForm F x₀ y₀) = toE h := congrArg toE heval
    rw [← h2, evalForm]
    simp only [map_sum, map_mul, map_pow]
    rfl
  have hL_ne : ∀ i : Fin n, toE x₀ - α i * toE y₀ ≠ 0 := by
    intro i h0
    apply hh_E
    rw [← hprod_L, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
  let f : K[X] := Polynomial.C ((h : K)⁻¹) *
    ∑ k : Fin (n + 1), Polynomial.C (F k : K) *
      (Polynomial.C u₀ + Polynomial.C (x₀ : K) * Polynomial.X) ^ (n - k.1) *
      (Polynomial.C v₀ + Polynomial.C (y₀ : K) * Polynomial.X) ^ k.1
  let β : Fin n → E := fun i =>
    -((algebraMap K E u₀ - α i * algebraMap K E v₀) / (toE x₀ - α i * toE y₀))
  have hβ_sub : ∀ i j : Fin n,
      β i - β j = -(α i - α j) / ((toE x₀ - α i * toE y₀) * (toE x₀ - α j * toE y₀)) := by
    intro i j
    have hdet_E : algebraMap K E u₀ * toE y₀ - algebraMap K E v₀ * toE x₀ = 1 := by
      have := congrArg (algebraMap K E) hdet
      simpa [toE] using this
    dsimp only [β]
    rw [neg_sub_neg, div_sub_div _ _ (hL_ne j) (hL_ne i)]
    congr 1
    · linear_combination -(α i - α j) * hdet_E
    · ring
  have hβ_inj : Function.Injective β := by
    intro i j hij
    have h0 : β i - β j = 0 := sub_eq_zero.mpr hij
    rw [hβ_sub, div_eq_zero_iff] at h0
    rcases h0 with h1 | h2
    · exact hα_inj (sub_eq_zero.mp (neg_eq_zero.mp h1))
    · exact False.elim (mul_ne_zero (hL_ne i) (hL_ne j) h2)
  -- Prove `f.map (algebraMap K E) = ∏ i, (X - C (β i))`!
  have hf_split : f.map (algebraMap K E) = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) := by
    let U : E[X] := Polynomial.C (algebraMap K E u₀) + Polynomial.C (toE x₀) * Polynomial.X
    let V : E[X] := Polynomial.C (algebraMap K E v₀) + Polynomial.C (toE y₀) * Polynomial.X
    have h1 := homogEval_C_mul_prod (Polynomial.C (toE (F 0))) (fun i => Polynomial.C (α i)) U V
    have hmap_C : (formToPoly F).map (Polynomial.C.comp (algebraMap K E)) =
        Polynomial.C (Polynomial.C (toE (F 0))) *
          ∏ i : Fin n, (Polynomial.X - Polynomial.C (Polynomial.C (α i))) := by
      rw [← Polynomial.map_map, hsplit]
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
        Polynomial.map_X]
      rfl
    rw [← hmap_C, homogEval_formToPoly_map] at h1
    have hsum_eq : (∑ k : Fin (n + 1), Polynomial.C (toE (F k)) * U ^ (n - k.1) * V ^ k.1) =
        Polynomial.C (toE (F 0)) * ∏ i : Fin n, (U - Polynomial.C (α i) * V) := by
      simpa [toE] using h1
    have hf_map : f.map (algebraMap K E) =
        Polynomial.C ((toE h)⁻¹) * (Polynomial.C (toE (F 0)) * ∏ i : Fin n, (U - Polynomial.C (α i) * V)) := by
      rw [← hsum_eq]
      dsimp only [f, U, V, toE]
      simp [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_add]
    have hfac : ∀ i : Fin n,
        U - Polynomial.C (α i) * V =
          Polynomial.C (toE x₀ - α i * toE y₀) * (Polynomial.X - Polynomial.C (β i)) := by
      intro i
      dsimp only [U, V, β]
      have hlin : toE x₀ - α i * toE y₀ ≠ 0 := hL_ne i
      have hmul_c : (toE x₀ - α i * toE y₀) *
          ((algebraMap K E u₀ - α i * algebraMap K E v₀) / (toE x₀ - α i * toE y₀)) =
          algebraMap K E u₀ - α i * algebraMap K E v₀ :=
        mul_div_cancel₀ _ hlin
      have hmul_neg : (toE x₀ - α i * toE y₀) *
          (-((algebraMap K E u₀ - α i * algebraMap K E v₀) / (toE x₀ - α i * toE y₀))) =
          -(algebraMap K E u₀ - α i * algebraMap K E v₀) := by rw [mul_neg, hmul_c]
      rw [mul_sub, ← map_mul, hmul_neg, Polynomial.C_neg, sub_neg_eq_add]
      simp only [map_sub, map_mul]
      ring
    rw [hf_map]
    simp_rw [hfac, Finset.prod_mul_distrib, ← map_prod]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc (toE h)⁻¹, hprod_L,
      inv_mul_cancel₀ hh_E, map_one, one_mul]
  have hf_monic : f.Monic := by
    have hmonE : (f.map (algebraMap K E)).Monic := by
      rw [hf_split]
      exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (β i)
    rwa [Polynomial.Monic, Polynomial.leadingCoeff_map_of_injective (algebraMap K E).injective,
      ← map_one (algebraMap K E), (algebraMap K E).injective.eq_iff] at hmonE
  have hf_deg : f.natDegree = n := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective, hf_split,
      Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (β i)]
    simp
  have hf_sep : f.Separable := by
    have hsepE : (f.map (algebraMap K E)).Separable := by
      rw [hf_split, Polynomial.separable_prod_X_sub_C_iff']
      exact hβ_inj.injOn
    exact (Polynomial.separable_map (algebraMap K E)).mp hsepE
  -- Step 4: Discriminant identity `f.discr = (formDisc F : K) * (h : K)⁻¹ ^ (2 * n - 2)`.
  let Δ : E := ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (β i - β j)
  have hΔ_ne : Δ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (fun heq => (Finset.ne_of_mem_erase hj).symm (hβ_inj heq))
  have hf_discr_E : (-1 : E) ^ (n * (n - 1) / 2) * algebraMap K E f.discr = Δ := by
    have h1 := discr_eq_prod_sub (by omega : 1 ≤ n) (1 : E) one_ne_zero β
    dsimp only at h1
    rw [Polynomial.C_1, one_mul, one_pow, one_mul] at h1
    rw [← hf_split, ← discr_map_of_injective (algebraMap K E) (algebraMap K E).injective (by rw [hf_deg]; omega)] at h1
    exact h1
  have hΔ_eq : Δ = (-1 : E) ^ (n * (n - 1) / 2) * algebraMap K E ((formDisc F : K) * (h : K)⁻¹ ^ (2 * n - 2)) := by
    have hL_prod_pow : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        ((toE x₀ - α i * toE y₀) * (toE x₀ - α j * toE y₀)) =
        (∏ i : Fin n, (toE x₀ - α i * toE y₀)) ^ (2 * n - 2) := by
      let Lf : Fin n → E := fun i => toE x₀ - α i * toE y₀
      change ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (Lf i * Lf j) = (∏ i : Fin n, Lf i) ^ (2 * n - 2)
      have h1 : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i, (Lf i * Lf j) =
          Lf i ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, Lf j := by
        intro i
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow]
      have hdouble : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, Lf j = (∏ i : Fin n, Lf i) ^ (n - 1) := by
        have hne : ∏ i : Fin n, Lf i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hL_ne i
        have hmul : (∏ i : Fin n, Lf i) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, Lf j =
            (∏ i : Fin n, Lf i) ^ n := by
          rw [← Finset.prod_mul_distrib]
          have hstep : ∀ i : Fin n, Lf i * ∏ j ∈ Finset.univ.erase i, Lf j = ∏ j : Fin n, Lf j :=
            fun i => Finset.mul_prod_erase Finset.univ Lf (Finset.mem_univ i)
          simp_rw [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hpow : (∏ i : Fin n, Lf i) ^ n = (∏ i : Fin n, Lf i) * (∏ i : Fin n, Lf i) ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow] at hmul
        exact mul_left_cancel₀ hne hmul
      rw [hdouble, ← pow_add]; congr 1; omega
    have hneg_prod : ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, -(α i - α j) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
      have h1 : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i, -(α i - α j) =
          (-1 : E) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
        intro i
        rw [Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul]
      have heven : Even ((n - 1) * n) := by
        rw [mul_comm (n - 1) n]
        exact Nat.even_mul_pred_self n
      rw [heven.neg_one_pow, one_mul]
    have hdisc_F_E : (-1 : E) ^ (n * (n - 1) / 2) * algebraMap K E (formDisc F : K) =
        toE (F 0) ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
      have h1 := discr_eq_prod_sub (by omega : 1 ≤ n) (toE (F 0)) hF0_E α
      change (-1 : E) ^ (n * (n - 1) / 2) *
        (Polynomial.C (algebraMap K E (F 0 : K)) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).discr = _ at h1
      rw [← hsplit, ← discr_map_of_injective (algebraMap K E) (algebraMap K E).injective (by
        rw [formToPoly_natDegree hF0]; omega), ← formDisc_coe_eq (by omega) hF0] at h1
      exact h1
    dsimp only [Δ]
    simp_rw [hβ_sub, Finset.prod_div_distrib, hL_prod_pow, hneg_prod]
    have hP_ne : (∏ i : Fin n, (toE x₀ - α i * toE y₀)) ^ (2 * n - 2) ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hL_ne i)
    rw [div_eq_iff hP_ne, map_mul, map_pow, map_inv₀]
    have hF0_pow_ne : toE (F 0) ^ (2 * n - 2) ≠ 0 := pow_ne_zero _ hF0_E
    apply mul_left_cancel₀ hF0_pow_ne
    calc toE (F 0) ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j)
        = (-1 : E) ^ (n * (n - 1) / 2) * algebraMap K E (formDisc F : K) := hdisc_F_E.symm
      _ = toE (F 0) ^ (2 * n - 2) *
            ((-1 : E) ^ (n * (n - 1) / 2) * (algebraMap K E (formDisc F : K) * (toE h)⁻¹ ^ (2 * n - 2)) *
              (∏ i : Fin n, (toE x₀ - α i * toE y₀)) ^ (2 * n - 2)) := by
          have hmul : toE (F 0) ^ (2 * n - 2) * (∏ i : Fin n, (toE x₀ - α i * toE y₀)) ^ (2 * n - 2) =
              toE h ^ (2 * n - 2) := by
            rw [← mul_pow, hprod_L]
          calc (-1 : E) ^ (n * (n - 1) / 2) * algebraMap K E (formDisc F : K)
              = (-1 : E) ^ (n * (n - 1) / 2) * algebraMap K E (formDisc F : K) *
                  ((toE h)⁻¹ ^ (2 * n - 2) * toE h ^ (2 * n - 2)) := by
                  rw [← mul_pow, inv_mul_cancel₀ hh_E, one_pow, mul_one]
            _ = _ := by rw [← hmul]; ring
  have hf_discr : f.discr = (formDisc F : K) * (h : K)⁻¹ ^ (2 * n - 2) := by
    have h1 := hf_discr_E.trans hΔ_eq
    have hsign_ne : (-1 : E) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (algebraMap K E).injective (mul_left_cancel₀ hsign_ne h1)
  -- Step 5: Good reduction outside `S = primes dividing h * formDisc F` and `line_diffHeight_bound`.
  have hhz_ne : h * formDisc F ≠ 0 := mul_ne_zero hh hdisc_ne
  obtain ⟨S, hS_not_dvd, hS_log_le⟩ := exists_bad_primes_finset hhz_ne
  have hgood := high_degree_good_reduction (by omega : 1 ≤ n) F h x₀ y₀ A_int B_int u₀ v₀ rfl rfl
    f rfl hf_monic hf_deg hf_discr S hS_not_dvd
  have hheight_upper := line_diffHeight_bound hns hKs f hf_monic hf_sep β hf_split S hgood
  -- Step 6: Product-formula + Cramer–Mahler lower bound on `diffHeight β / [E : K]` (Equation 1.4).
  let Y : ℝ := max ‖ι (x₀ : K)‖ ‖ι (y₀ : K)‖
  by_cases hY_le : Y ≤ 2
  · have hn2_nn : (0 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc Y ≤ 2 := hY_le
      _ ≤ 2 * Real.exp (|K_const| / ((n : ℝ) - 2)) := by
          have hexp : 1 ≤ Real.exp (|K_const| / ((n : ℝ) - 2)) :=
            Real.one_le_exp (div_nonneg (abs_nonneg _) hn2_nn)
          linarith
      _ ≤ C_eff := le_max_right _ _
      _ = C_eff * 1 ^ (3 : ℕ) := by ring
      _ ≤ C_eff * X ^ (3 : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hX 3) (by positivity)
  push Not at hY_le
  have hY2_pos : 0 < Y / 2 := by linarith
  haveI : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let tuple : Fin n × Fin n → E := fun p => β p.1 - β p.2
  have htuple_ne : tuple ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (⟨0, by omega⟩, ⟨1, by omega⟩)
    dsimp only [tuple] at h1
    have heq := congrArg Fin.val (hβ_inj (sub_eq_zero.mp h1))
    simp at heq
  have hmulH := NumberField.mulHeight_eq htuple_ne
  let N : ℕ := n * (n - 1)
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hcard_pairs : ∑ _i : Fin n, (Finset.univ.erase _i).card = N := by
    simp [Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, N]
  -- Finite places inequality: `∏ᶠ w, w Δ ≤ (∏ᶠ w, ⨆ p, w (tuple p)) ^ N`.
  have hfin_supp_Δ : (fun w : NumberField.FinitePlace E => w Δ).HasFiniteMulSupport :=
    NumberField.FinitePlace.hasFiniteMulSupport hΔ_ne
  have hfin_supp_sup : (fun w : NumberField.FinitePlace E => ⨆ p, w (tuple p)).HasFiniteMulSupport := by
    let S₀ : Set (NumberField.FinitePlace E) :=
      ⋃ p : {p : Fin n × Fin n // tuple p ≠ 0}, Function.mulSupport (fun w : NumberField.FinitePlace E => w (tuple p.1))
    have hS0_fin : S₀.Finite := Set.finite_iUnion fun p => NumberField.FinitePlace.hasFiniteMulSupport p.2
    refine hS0_fin.subset ?_
    intro w hw
    by_contra hnot
    apply hw
    have hall : ∀ p : Fin n × Fin n, w (tuple p) ≤ 1 := by
      intro p
      by_cases hp : tuple p = 0
      · simp [hp]
      · have h1 : w (tuple p) = 1 := by
          by_contra hne
          apply hnot
          exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hne⟩
        linarith
    have hex : ∃ p : Fin n × Fin n, w (tuple p) = 1 := by
      obtain ⟨p, hp⟩ := Function.ne_iff.mp htuple_ne
      refine ⟨p, ?_⟩
      by_contra hne
      apply hnot
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hne⟩
    obtain ⟨p₀, hp₀⟩ := hex
    change (⨆ p, w (tuple p)) = 1
    exact le_antisymm (ciSup_le hall) (hp₀ ▸ le_ciSup (f := fun p => w (tuple p)) (Set.finite_range _).bddAbove p₀)
  have hfin_le : ∏ᶠ w : NumberField.FinitePlace E, w Δ ≤
      (∏ᶠ w : NumberField.FinitePlace E, ⨆ p, w (tuple p)) ^ N := by
    let Sfin : Finset (NumberField.FinitePlace E) :=
      hfin_supp_Δ.toFinset ∪ hfin_supp_sup.toFinset
    have h1 : ∏ᶠ w : NumberField.FinitePlace E, w Δ = ∏ w ∈ Sfin, w Δ :=
      finprod_eq_prod_of_mulSupport_subset _ (fun w hw => Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin_supp_Δ.mem_toFinset.mpr hw)))
    have h2 : ∏ᶠ w : NumberField.FinitePlace E, ⨆ p, w (tuple p) = ∏ w ∈ Sfin, ⨆ p, w (tuple p) :=
      finprod_eq_prod_of_mulSupport_subset _ (fun w hw => Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_supp_sup.mem_toFinset.mpr hw)))
    rw [h1, h2, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun w _ => AbsoluteValue.nonneg w.1 Δ) fun w _ => ?_
    dsimp only [Δ]
    rw [map_prod]
    calc ∏ i : Fin n, w (∏ j ∈ Finset.univ.erase i, (β i - β j))
        = ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, w (β i - β j) := by
          refine Finset.prod_congr rfl fun i _ => map_prod w _ _
      _ ≤ ∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, (⨆ p, w (tuple p)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => AbsoluteValue.nonneg w.1 _) fun i _ =>
            Finset.prod_le_prod₀ (fun _ _ => AbsoluteValue.nonneg w.1 _) fun j _ =>
              le_ciSup (f := fun p => w (tuple p)) (Set.finite_range _).bddAbove (i, j)
      _ = (⨆ p, w (tuple p)) ^ N := by
          simp [Finset.prod_const, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, N, mul_comm]
  -- Combine with product formula `∏_v (v Δ)^v.mult * ∏ᶠ_w w Δ = 1`!
  have hprod_formula := NumberField.prod_abs_eq_one hΔ_ne
  have hinf_Δ_pos : 0 < ∏ v : NumberField.InfinitePlace E, (v Δ) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (by
      rw [← NumberField.InfinitePlace.norm_embedding_eq v Δ]
      exact norm_pos_iff.mpr ((map_ne_zero v.embedding).mpr hΔ_ne)) _
  have hfin_Δ_eq : ∏ᶠ w : NumberField.FinitePlace E, w Δ =
      (∏ v : NumberField.InfinitePlace E, (v Δ) ^ v.mult)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod_formula
  -- Archimedean bound at each `v : InfinitePlace E` using `cramer_mahler_lower_bound` + `landau_inequality`!
  let L_arch : ℝ := D ^ ((1 : ℝ) / 2) / ((C_c * X) ^ (n - 2) * ‖ι (h : K)‖) * (Y / 2) ^ (n - 2)
  have hLarch_pos : 0 < L_arch := by positivity
  let R_arch : ℝ := D / ‖ι (h : K)‖ ^ (2 * n - 2)
  have hRarch_pos : 0 < R_arch := by positivity
  have hv_bounds : ∀ v : NumberField.InfinitePlace E,
      L_arch ≤ (⨆ p, v (tuple p)) ∧ v Δ = R_arch := by
    intro v
    let φ : E →+* ℂ := v.embedding
    have hφ_K : ∀ a : K, ‖φ (algebraMap K E a)‖ = ‖ι a‖ := fun a =>
      norm_embedding_eq hK ι (φ.comp (algebraMap K E)) a
    have hv_eq : ∀ z : E, v z = ‖φ z‖ := fun z =>
      (NumberField.InfinitePlace.norm_embedding_eq v z).symm
    have hv_Δ : v Δ = R_arch := by
      rw [hv_eq, hΔ_eq]
      simp only [map_mul, map_pow, map_neg, map_one, map_inv₀, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, norm_inv]
      change ‖φ (algebraMap K E (formDisc F : K))‖ * (‖φ (algebraMap K E (h : K))‖)⁻¹ ^ (2 * n - 2) = _
      rw [hφ_K, hφ_K, inv_pow, ← div_eq_mul_inv]
    refine ⟨?_, hv_Δ⟩
    have hφ_inj : Function.Injective (fun i => φ (α i)) := φ.injective.comp hα_inj
    have hφ_L_ne : ∀ i : Fin n, φ (toE x₀) - φ (α i) * φ (toE y₀) ≠ 0 := fun i => by
      rw [← map_mul, ← map_sub]
      exact (map_ne_zero φ).mpr (hL_ne i)
    have hM_ge : ∀ i j : Fin n, i ≠ j →
        ‖φ (α i) - φ (α j)‖ / (‖φ (toE x₀) - φ (α i) * φ (toE y₀)‖ * ‖φ (toE x₀) - φ (α j) * φ (toE y₀)‖) ≤
          ⨆ p, v (tuple p) := by
      intro i j _
      have heq : ‖φ (α i) - φ (α j)‖ /
          (‖φ (toE x₀) - φ (α i) * φ (toE y₀)‖ * ‖φ (toE x₀) - φ (α j) * φ (toE y₀)‖) = v (tuple (i, j)) := by
        rw [hv_eq]
        dsimp only [tuple]
        rw [hβ_sub, map_div₀, map_neg, map_sub, map_mul, map_sub, map_mul, map_sub, map_mul,
          norm_div, norm_neg, norm_mul]
      rw [heq]
      exact le_ciSup (f := fun p => v (tuple p)) (Set.finite_range _).bddAbove (i, j)
    have hcram := cramer_mahler_lower_bound (by omega : 3 ≤ n) (φ (toE (F 0)))
      ((map_ne_zero φ).mpr hF0_E) (fun i => φ (α i)) hφ_inj (φ (toE x₀)) (φ (toE y₀)) hφ_L_ne
      (⨆ p, v (tuple p)) hM_ge
    -- Identify `h_abs = ‖ι h‖`, `disc_abs = D`, `Y_v = Y`, and bound `c ≤ C_c * X`!
    have hh_abs_eq : ‖φ (toE (F 0))‖ * ∏ i : Fin n, ‖φ (toE x₀) - φ (α i) * φ (toE y₀)‖ = ‖ι (h : K)‖ := by
      have h1 := congrArg (fun z : E => ‖φ z‖) hprod_L
      simp only [map_mul, map_prod, map_sub, norm_mul, norm_prod] at h1
      have hR : ‖φ (toE h)‖ = ‖ι (h : K)‖ := hφ_K (h : K)
      simpa [hR] using h1
    have hdisc_abs_eq : ‖φ (toE (F 0))‖ ^ (2 * n - 2) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖φ (α i) - φ (α j)‖ = D := by
      have hdisc_F_E : (-1 : E) ^ (n * (n - 1) / 2) * algebraMap K E (formDisc F : K) =
          toE (F 0) ^ (2 * n - 2) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
        have h1 := discr_eq_prod_sub (by omega : 1 ≤ n) (toE (F 0)) hF0_E α
        change (-1 : E) ^ (n * (n - 1) / 2) *
          (Polynomial.C (algebraMap K E (F 0 : K)) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).discr = _ at h1
        rw [← hsplit, ← discr_map_of_injective (algebraMap K E) (algebraMap K E).injective (by
          rw [formToPoly_natDegree hF0]; omega), ← formDisc_coe_eq (by omega) hF0] at h1
        exact h1
      have h1 := congrArg (fun z : E => ‖φ z‖) hdisc_F_E
      simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_sub, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, norm_prod] at h1
      have hL : ‖φ (algebraMap K E (formDisc F : K))‖ = D := hφ_K (formDisc F : K)
      simpa [hL] using h1.symm
    have hY_eq : max ‖φ (toE x₀)‖ ‖φ (toE y₀)‖ = Y := by
      change max ‖φ (algebraMap K E (x₀ : K))‖ ‖φ (algebraMap K E (y₀ : K))‖ = Y
      rw [hφ_K, hφ_K]
    have hc_le : ‖φ (toE (F 0))‖ * ∏ i : Fin n, Real.sqrt (1 + ‖φ (α i)‖ ^ 2) ≤ C_c * X := by
      have hsqrt_le : ∀ i : Fin n, Real.sqrt (1 + ‖φ (α i)‖ ^ 2) ≤ Real.sqrt 2 * max 1 ‖φ (α i)‖ := by
        intro i
        rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 ‖φ (α i)‖)), ← Real.sqrt_mul (by norm_num)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : (1 : ℝ) ≤ max 1 ‖φ (α i)‖ := le_max_left _ _
        have h2 : ‖φ (α i)‖ ≤ max 1 ‖φ (α i)‖ := le_max_right _ _
        have hsq1 : (1 : ℝ) ≤ (max 1 ‖φ (α i)‖) ^ 2 := by nlinarith
        have hsq2 : ‖φ (α i)‖ ^ 2 ≤ (max 1 ‖φ (α i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
      have hprod_sqrt : ∏ i : Fin n, Real.sqrt (1 + ‖φ (α i)‖ ^ 2) ≤
          (Real.sqrt 2) ^ n * ∏ i : Fin n, max 1 ‖φ (α i)‖ := by
        calc ∏ i : Fin n, Real.sqrt (1 + ‖φ (α i)‖ ^ 2)
            ≤ ∏ i : Fin n, (Real.sqrt 2 * max 1 ‖φ (α i)‖) :=
              Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ => hsqrt_le i
          _ = (Real.sqrt 2) ^ n * ∏ i : Fin n, max 1 ‖φ (α i)‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      -- Landau bound on `‖φ (toE (F 0))‖ * ∏ max 1 ‖φ (α i)‖ ≤ √(n+1) * X`!
      let P_C : ℂ[X] := Polynomial.C (φ (toE (F 0))) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (φ (α i)))
      have hP_C_eq : P_C = (formToPoly F).map (φ.comp (algebraMap K E)) := by
        rw [← Polynomial.map_map, hsplit]
        simp only [P_C, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
          Polynomial.map_X]
        rfl
      have hland : ‖φ (toE (F 0))‖ * ∏ i : Fin n, max 1 ‖φ (α i)‖ ≤ Real.sqrt ((n : ℝ) + 1) * X := by
        refine (landau_inequality (φ (toE (F 0))) (fun i => φ (α i))).trans ?_
        have hsum_le : ∑ k ∈ Finset.range (n + 1), ‖P_C.coeff k‖ ^ 2 ≤ ((n : ℝ) + 1) * X ^ 2 := by
          calc ∑ k ∈ Finset.range (n + 1), ‖P_C.coeff k‖ ^ 2
              ≤ ∑ _k ∈ Finset.range (n + 1), X ^ 2 := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk_lt : k < n + 1 := Finset.mem_range.mp hk
                have hck : ‖P_C.coeff k‖ ≤ X := by
                  rw [hP_C_eq, Polynomial.coeff_map, formToPoly_coeff F k (by omega)]
                  change ‖φ (algebraMap K E (F ⟨n - k, by omega⟩ : K))‖ ≤ X
                  rw [hφ_K]
                  exact (Finset.le_sup' (f := fun j : Fin (n + 1) => ‖ι (F j : K)‖)
                    (Finset.mem_univ ⟨n - k, by omega⟩)).trans hF
                exact pow_le_pow_left₀ (norm_nonneg _) hck 2
            _ = ((n : ℝ) + 1) * X ^ 2 := by simp [Finset.sum_const]
        calc Real.sqrt (∑ k ∈ Finset.range (n + 1), ‖P_C.coeff k‖ ^ 2)
            ≤ Real.sqrt (((n : ℝ) + 1) * X ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ = Real.sqrt ((n : ℝ) + 1) * X := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hX_pos)]
      calc ‖φ (toE (F 0))‖ * ∏ i : Fin n, Real.sqrt (1 + ‖φ (α i)‖ ^ 2)
          ≤ ‖φ (toE (F 0))‖ * ((Real.sqrt 2) ^ n * ∏ i : Fin n, max 1 ‖φ (α i)‖) :=
            mul_le_mul_of_nonneg_left hprod_sqrt (norm_nonneg _)
        _ = (Real.sqrt 2) ^ n * (‖φ (toE (F 0))‖ * ∏ i : Fin n, max 1 ‖φ (α i)‖) := by ring
        _ ≤ (Real.sqrt 2) ^ n * (Real.sqrt ((n : ℝ) + 1) * X) :=
            mul_le_mul_of_nonneg_left hland (by positivity)
        _ = C_c * X := by dsimp only [C_c]; ring
    have hc_pos : 0 < ‖φ (toE (F 0))‖ * ∏ i : Fin n, Real.sqrt (1 + ‖φ (α i)‖ ^ 2) :=
      mul_pos (norm_pos_iff.mpr ((map_ne_zero φ).mpr hF0_E))
        (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (by positivity))
    dsimp only [L_arch]
    refine le_trans ?_ hcram
    rw [hh_abs_eq, hdisc_abs_eq, hY_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hc_pos _) hh_pos)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hc_pos) hc_le _) (le_of_lt hh_pos))
  -- Combine into `(Height.mulHeight tuple)^N ≥ (L_arch^N / R_arch) ^ [E : ℚ]`!
  have hsum_mult : ∑ v : NumberField.InfinitePlace E, v.mult = Module.finrank ℚ E :=
    NumberField.InfinitePlace.sum_mult_eq
  have hfinrank_E : Module.finrank ℚ E = d * Module.finrank K E :=
    (Module.finrank_mul_finrank ℚ K E).symm
  have hmulH_pow : (L_arch ^ N / R_arch) ^ Module.finrank ℚ E ≤ (Height.mulHeight tuple) ^ N := by
    rw [hmulH, mul_pow (∏ v : NumberField.InfinitePlace E, (⨆ i, v (tuple i)) ^ v.mult)]
    have hinf_le : (L_arch ^ N) ^ Module.finrank ℚ E ≤
        (∏ v : NumberField.InfinitePlace E, (⨆ p, v (tuple p)) ^ v.mult) ^ N := by
      rw [← hsum_mult, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => ?_
      rw [← pow_mul, ← pow_mul, mul_comm v.mult N]
      exact pow_le_pow_left₀ (le_of_lt hLarch_pos) (hv_bounds v).1 _
    have hinf_Δ_eq : ∏ v : NumberField.InfinitePlace E, (v Δ) ^ v.mult = R_arch ^ Module.finrank ℚ E := by
      rw [← hsum_mult, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun v _ => by rw [(hv_bounds v).2]
    have hfin_ge : (R_arch ^ Module.finrank ℚ E)⁻¹ ≤
        (∏ᶠ w : NumberField.FinitePlace E, ⨆ p, w (tuple p)) ^ N := by
      rw [← hinf_Δ_eq, ← hfin_Δ_eq]; exact hfin_le
    rw [div_pow, div_eq_mul_inv]
    exact mul_le_mul hinf_le hfin_ge (by positivity)
      (pow_nonneg (Finset.prod_nonneg fun v _ => pow_nonneg
        (le_trans (le_of_lt hLarch_pos) (hv_bounds v).1) _) _)
  -- Take `Real.log` and divide by `N * [E : K]`:
  have hlog_step : (Module.finrank ℚ E : ℝ) * ((N : ℝ) * Real.log L_arch - Real.log R_arch) ≤
      (N : ℝ) * Alpoge.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight β := by
    have h1 := Real.log_le_log (by positivity) hmulH_pow
    rw [Real.log_pow, Real.log_div (by positivity) (ne_of_gt hRarch_pos), Real.log_pow,
      Real.log_pow] at h1
    exact h1
  have hfinrank_KE_pos : (0 : ℝ) < (Module.finrank K E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := K) (M := E)
  have hN_real : (N : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    dsimp only [N]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hdiffH_lower : (d : ℝ) * (Real.log L_arch - Real.log R_arch / (N : ℝ)) ≤
      Alpoge.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight β / (Module.finrank K E : ℝ) := by
    rw [hfinrank_E, Nat.cast_mul] at hlog_step
    rw [le_div_iff₀ hfinrank_KE_pos]
    have hdiv := div_le_div_of_nonneg_right hlog_step (le_of_lt hN_real_pos)
    have hL : (d : ℝ) * (Module.finrank K E : ℝ) * ((N : ℝ) * Real.log L_arch - Real.log R_arch) / (N : ℝ) =
        (d : ℝ) * (Real.log L_arch - Real.log R_arch / (N : ℝ)) * (Module.finrank K E : ℝ) := by
      field_simp [ne_of_gt hN_real_pos]
    have hR : (N : ℝ) * Alpoge.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight β / (N : ℝ) =
        Alpoge.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight β :=
      mul_div_cancel_left₀ _ (ne_of_gt hN_real_pos)
    linarith
  -- Step 7: Upper bound on `SmoothCurve.bound S a_s a_s (ack 16 (s + 5))`!
  have hS_norm_log : Real.log (Ideal.absNorm (Ideal.span ({h * formDisc F} : Set (𝓞 K))) : ℝ) =
      (d : ℝ) * (Real.log ‖ι (h : K)‖ + Real.log D) := by
    rw [← norm_pow_finrank_eq_absNorm_span hK ι (h * formDisc F)]
    have hmul_coe : ((h * formDisc F : 𝓞 K) : K) = (h : K) * (formDisc F : K) :=
      map_mul (algebraMap (𝓞 K) K) h (formDisc F)
    rw [hmul_coe, map_mul, norm_mul, Real.log_pow, Real.log_mul (ne_of_gt hh_pos) (ne_of_gt hD_pos)]
  have hbound_upper :
      Alpoge.SharpMordellConjecture.Arithmetic.SmoothCurve.bound S a_s a_s (ack 16 (s + 5)) ≤
        (d : ℝ) * (a_s * (Real.log ‖ι (h : K)‖ + Real.log D) + |B_K| / (d : ℝ)) := by
    dsimp only [Alpoge.SharpMordellConjecture.Arithmetic.SmoothCurve.bound]
    have h1 : a_s * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) ≤
        a_s * ((d : ℝ) * (Real.log ‖ι (h : K)‖ + Real.log D)) := by
      rw [← hS_norm_log]
      exact mul_le_mul_of_nonneg_left hS_log_le (by dsimp only [a_s]; positivity)
    have h2 : a_s * Real.log |(NumberField.discr K : ℝ)| + (ack 16 (s + 5) : ℝ) ≤ |B_K| :=
      le_abs_self B_K
    have h3 : (d : ℝ) * (|B_K| / (d : ℝ)) = |B_K| := mul_div_cancel₀ _ (by positivity)
    have h4 : (d : ℝ) * (a_s * (Real.log ‖ι (h : K)‖ + Real.log D) + |B_K| / (d : ℝ)) =
        a_s * ((d : ℝ) * (Real.log ‖ι (h : K)‖ + Real.log D)) + |B_K| := by
      rw [mul_add, h3]; ring
    rw [h4]
    have hsum := add_le_add h1 h2
    linarith
  -- Step 8: Chain `hdiffH_lower ≤ hheight_upper ≤ hbound_upper`, cancel `d > 0`, and solve for `Y`!
  have hchain : Real.log L_arch - Real.log R_arch / (N : ℝ) ≤
      a_s * (Real.log ‖ι (h : K)‖ + Real.log D) + |B_K| / (d : ℝ) := by
    have hfull : (d : ℝ) * (Real.log L_arch - Real.log R_arch / (N : ℝ)) ≤
        (d : ℝ) * (a_s * (Real.log ‖ι (h : K)‖ + Real.log D) + |B_K| / (d : ℝ)) :=
      hdiffH_lower.trans (hheight_upper.trans hbound_upper)
    exact le_of_mul_le_mul_left hfull (by exact_mod_cast hd_pos)
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Expand `Real.log L_arch` and `Real.log R_arch`:
  have hlog_L : Real.log L_arch =
      (1 / 2 : ℝ) * Real.log D - ((n : ℝ) - 2) * (Real.log C_c + Real.log X) -
        Real.log ‖ι (h : K)‖ + ((n : ℝ) - 2) * Real.log (Y / 2) := by
    dsimp only [L_arch]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_rpow hD_pos,
      Real.log_mul (by positivity) (ne_of_gt hh_pos),
      Real.log_pow, Real.log_pow,
      Real.log_mul (ne_of_gt hCc_pos) (ne_of_gt hX_pos),
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    ring
  have hlog_R : Real.log R_arch / (N : ℝ) =
      (1 / (N : ℝ)) * Real.log D - (2 / (n : ℝ)) * Real.log ‖ι (h : K)‖ := by
    dsimp only [R_arch]
    rw [Real.log_div (ne_of_gt hD_pos) (by positivity), Real.log_pow]
    have h2n2 : ((2 * n - 2 : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_mul]; norm_num; ring
    rw [h2n2, hN_real]
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hn_ne, hn1_ne]
  have hlog_D_le : Real.log D ≤ Real.log C_disc + (2 * (n : ℝ) - 2) * Real.log X := by
    have h1 := Real.log_le_log hD_pos hD_upper
    rw [Real.log_mul (ne_of_gt hCdisc_pos) (by positivity), Real.log_pow] at h1
    have h2n2 : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_mul]; norm_num
    rwa [h2n2] at h1
  have hcoeff_D_nn : 0 ≤ a_s - 1 / 2 + 1 / (N : ℝ) := by
    have ha_ge1 : (1 : ℝ) ≤ a_s := by dsimp only [a_s]; linarith only [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1)]
    have hN_inv_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith only [ha_ge1, hN_inv_nn]
  have hexp_le : ((n : ℝ) - 2) + (a_s - 1 / 2 + 1 / (N : ℝ)) * (2 * (n : ℝ) - 2) ≤
      3 * ((n : ℝ) - 2) := by
    rw [hN_real]
    exact high_degree_exp_le hn
  have hlogY_bound : ((n : ℝ) - 2) * Real.log (Y / 2) ≤
      3 * ((n : ℝ) - 2) * Real.log X + |K_const| := by
    rw [hlog_L, hlog_R] at hchain
    have hK_le : (a_s + 1 - 2 / (n : ℝ)) * Real.log ‖ι (h : K)‖ +
        (a_s - 1 / 2 + 1 / (N : ℝ)) * Real.log C_disc +
        ((n : ℝ) - 2) * Real.log C_c + |B_K| / (d : ℝ) ≤ |K_const| := by
      rw [hN_real]; exact le_abs_self K_const
    exact high_degree_log_combine a_s (n : ℝ) (N : ℝ) (Real.log D) (Real.log ‖ι (h : K)‖) (Real.log C_c)
      (Real.log C_disc) (Real.log X) (Real.log (Y / 2)) (|B_K| / (d : ℝ)) |K_const|
      hchain hlog_D_le hcoeff_D_nn hexp_le hlogX_nn hK_le
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn_real]
  have hlogY_div : Real.log (Y / 2) ≤ Real.log (Real.exp (|K_const| / ((n : ℝ) - 2)) * X ^ (3 : ℕ)) := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp, Real.log_pow]
    have h1 := div_le_div_of_nonneg_right hlogY_bound (le_of_lt hn2_pos)
    have hL : ((n : ℝ) - 2) * Real.log (Y / 2) / ((n : ℝ) - 2) = Real.log (Y / 2) :=
      mul_div_cancel_left₀ _ (ne_of_gt hn2_pos)
    have hR : (3 * ((n : ℝ) - 2) * Real.log X + |K_const|) / ((n : ℝ) - 2) =
        |K_const| / ((n : ℝ) - 2) + ((3 : ℕ) : ℝ) * Real.log X := by
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3]; field_simp [ne_of_gt hn2_pos]; ring
    linarith only [h1, hL, hR]
  have hY2_le : Y / 2 ≤ Real.exp (|K_const| / ((n : ℝ) - 2)) * X ^ (3 : ℕ) :=
    (Real.log_le_log_iff hY2_pos (by positivity)).mp hlogY_div
  have hY_le_final : Y ≤ 2 * Real.exp (|K_const| / ((n : ℝ) - 2)) * X ^ (3 : ℕ) := by linarith only [hY2_le]
  exact hY_le_final.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### Section 5: Cubic-Hessian Cap via `LineHeightWith` (Theorem 1.3(2)) -/

/-- Good étale reduction outside `S` for a monic cubic `f = X^3 + c₁ X^2 + c₂ X + c₃`
whose coefficients have denominators dividing powers of `h` and whose discriminant equals
`cubicDisc F / h^4`. -/
private lemma cubic_good_reduction {K : Type} [Field K] [NumberField K]
    (h discF : 𝓞 K) (b₁ b₂ b₃ : 𝓞 K)
    (f : K[X])
    (hf_eq : f = Polynomial.X ^ 3 +
      Polynomial.C ((b₁ : K) / (h : K) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C ((b₂ : K) / (h : K) ^ 3) * Polynomial.X +
      Polynomial.C ((b₃ : K) / (h : K) ^ 4))
    (hf_monic : f.Monic) (hf_deg : f.natDegree = 3)
    (hf_discr : f.discr = (discF : K) * (h : K)⁻¹ ^ (4 : ℕ))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hS_not_dvd : ∀ l ∉ S, ¬ l.asIdeal ∣ Ideal.span ({h * discF} : Set (𝓞 K))) :
    ∀ l ∉ S, ∃ (t : K) (g : (l.valuation K).valuationSubring[X]),
      g.Monic ∧ IsCoprime g g.derivative ∧
      g.map (l.valuation K).valuationSubring.subtype = f.comp (Polynomial.X - Polynomial.C t) := by
  intro l hl
  let O := (l.valuation K).valuationSubring
  have hnot_dvd : ¬ l.asIdeal ∣ Ideal.span ({h * discF} : Set (𝓞 K)) := hS_not_dvd l hl
  have hnot_h : ¬ l.asIdeal ∣ Ideal.span ({h} : Set (𝓞 K)) := fun hd =>
    hnot_dvd (hd.trans (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right h _))))
  have hnot_d : ¬ l.asIdeal ∣ Ideal.span ({discF} : Set (𝓞 K)) := fun hd =>
    hnot_dvd (hd.trans (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ h))))
  have hval_h : l.valuation K (h : K) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have hnot_lt : ¬ l.intValuation h < 1 := mt (l.intValuation_lt_one_iff_dvd h).mp hnot_h
    exact le_antisymm (l.intValuation_le_one h) (not_lt.mp hnot_lt)
  have hval_d : l.valuation K (discF : K) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have hnot_lt : ¬ l.intValuation discF < 1 := mt (l.intValuation_lt_one_iff_dvd discF).mp hnot_d
    exact le_antisymm (l.intValuation_le_one discF) (not_lt.mp hnot_lt)
  have hmem_O : ∀ a : 𝓞 K, (a : K) ∈ O := fun a => l.valuation_le_one a
  have hh_inv_O : (h : K)⁻¹ ∈ O := by
    change l.valuation K (h : K)⁻¹ ≤ 1
    rw [map_inv₀, hval_h, inv_one]
  have hc1_O : (b₁ : K) / (h : K) ^ 2 ∈ O := by
    rw [div_eq_mul_inv, ← inv_pow]; exact mul_mem (hmem_O b₁) (pow_mem hh_inv_O 2)
  have hc2_O : (b₂ : K) / (h : K) ^ 3 ∈ O := by
    rw [div_eq_mul_inv, ← inv_pow]; exact mul_mem (hmem_O b₂) (pow_mem hh_inv_O 3)
  have hc3_O : (b₃ : K) / (h : K) ^ 4 ∈ O := by
    rw [div_eq_mul_inv, ← inv_pow]; exact mul_mem (hmem_O b₃) (pow_mem hh_inv_O 4)
  let g : O[X] := Polynomial.X ^ 3 +
    Polynomial.C ⟨(b₁ : K) / (h : K) ^ 2, hc1_O⟩ * Polynomial.X ^ 2 +
    Polynomial.C ⟨(b₂ : K) / (h : K) ^ 3, hc2_O⟩ * Polynomial.X +
    Polynomial.C ⟨(b₃ : K) / (h : K) ^ 4, hc3_O⟩
  have hg_map : g.map O.subtype = f := by
    rw [hf_eq]
    dsimp only [g]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic]
    apply Subtype.val_injective
    change O.subtype g.leadingCoeff = O.subtype 1
    rw [← Polynomial.leadingCoeff_map_of_injective Subtype.val_injective, hg_map, hf_monic.leadingCoeff, map_one]
  have hg_deg : g.natDegree = 3 := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := O.subtype) Subtype.val_injective g, hg_map, hf_deg]
  have hg_discr_unit : IsUnit g.discr := by
    have hsub_discr : (g.discr : K) = f.discr := by
      change O.subtype g.discr = f.discr
      rw [← hg_map]
      exact discr_map_of_injective O.subtype Subtype.val_injective (by rw [hg_deg]; omega)
    have hval_discr : l.valuation K (g.discr : K) = 1 := by
      rw [hsub_discr, hf_discr, map_mul, map_pow, map_inv₀, hval_d, hval_h, inv_one, one_pow, mul_one]
    have hinv_mem : (g.discr : K)⁻¹ ∈ O := by
      change l.valuation K (g.discr : K)⁻¹ ≤ 1
      rw [map_inv₀, hval_discr, inv_one]
    have hne0 : (g.discr : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hval_discr; exact zero_ne_one hval_discr
    exact IsUnit.of_mul_eq_one ⟨(g.discr : K)⁻¹, hinv_mem⟩ (Subtype.ext (mul_inv_cancel₀ hne0))
  have hg_cop : IsCoprime g g.derivative := by
    rw [← Polynomial.isUnit_resultant_iff_isCoprime hg_monic]
    have hdeg_pos : 0 < g.degree := by
      rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]; exact_mod_cast (by omega : 0 < 3)
    have hdeg_dg : g.derivative.natDegree = g.natDegree - 1 := by
      apply le_antisymm (Polynomial.natDegree_derivative_le g)
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ g.natDegree)]
      have hlc : g.coeff g.natDegree = 1 := hg_monic.leadingCoeff
      rw [hlc, one_mul]
      intro h0
      have h0K : (((g.natDegree - 1 : ℕ) : K) + 1) = 0 := by
        have := congrArg O.subtype h0
        simpa using this
      have h0N : (g.natDegree - 1) + 1 = 0 := by exact_mod_cast h0K
      omega
    have hres := Polynomial.resultant_deriv hdeg_pos
    rw [← hdeg_dg] at hres
    rw [hres, hg_monic.leadingCoeff, mul_one]
    exact (isUnit_neg_one.pow _).mul hg_discr_unit
  exact ⟨0, g, hg_monic, hg_cop, by simp; exact hg_map⟩

/-- Core height-combination step for `cubic_hessian_cap` over an abstract splitting field `E/K`. -/
private lemma cubic_hessian_cap_of_split
    {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {h discF hessF : 𝓞 K} (hh : h ≠ 0) (hdisc_ne : discF ≠ 0)
    (β : Fin 3 → E) (hβ_inj : Function.Injective β)
    (hhess_id : (β 0 - β 1) ^ 2 + (β 1 - β 2) ^ 2 + (β 2 - β 0) ^ 2 =
      algebraMap K E (2 * (hessF : K) / (h : K) ^ 2))
    (hΔ_eq : (∏ i : Fin 3, ∏ j ∈ Finset.univ.erase i, (β i - β j)) =
      -algebraMap K E ((discF : K) * (h : K)⁻¹ ^ (4 : ℕ)))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hS_log_le : ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) ≤
      Real.log (Ideal.absNorm (Ideal.span ({h * discF} : Set (𝓞 K))) : ℝ))
    (hheight_upper :
      Alpoge.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight β / Module.finrank K E ≤
        Alpoge.SharpMordellConjecture.Arithmetic.SmoothCurve.bound S
          (1 + 1 / ((60 : ℝ) + 1)) (1 + 1 / ((60 : ℝ) + 1)) (ack 16 (60 + 5))) :
    let d : ℕ := Module.finrank ℚ K
    let a_s : ℝ := 1 + 1 / ((60 : ℝ) + 1)
    let B_K : ℝ := a_s * Real.log |(NumberField.discr K : ℝ)| + (ack 16 (60 + 5) : ℝ)
    let K_cub : ℝ :=
      (2 * a_s - 4 / 3) * Real.log ‖ι (h : K)‖ + Real.log (6 * ‖ι (h : K)‖ ^ 2) + 2 * |B_K| / (d : ℝ)
    ‖ι ((4 * hessF : 𝓞 K) : K)‖ ≤ max 1 (Real.exp |K_cub|) * ‖ι (discF : K)‖ ^ ((12 : ℝ) / 5) := by
  classical
  intro d a_s B_K K_cub
  have hd_pos : 0 < d := finrank_pos_of_isQOrIQ hK
  have hh_ge1 : 1 ≤ ‖ι (h : K)‖ := one_le_norm_of_ne_zero hK ι hh
  have hh_pos : 0 < ‖ι (h : K)‖ := lt_of_lt_of_le zero_lt_one hh_ge1
  let D : ℝ := ‖ι (discF : K)‖
  have hD_ge1 : 1 ≤ D := one_le_norm_of_ne_zero hK ι hdisc_ne
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  let H_abs : ℝ := ‖ι ((4 * hessF : 𝓞 K) : K)‖
  change H_abs ≤ max 1 (Real.exp |K_cub|) * D ^ ((12 : ℝ) / 5)
  by_cases hH0 : H_abs = 0
  · rw [hH0]; positivity
  have hH_pos : 0 < H_abs := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hH0)
  let Δ : E := ∏ i : Fin 3, ∏ j ∈ Finset.univ.erase i, (β i - β j)
  have hΔ_ne : Δ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (fun heq => (Finset.ne_of_mem_erase hj).symm (hβ_inj heq))
  let tuple : Fin 3 × Fin 3 → E := fun p => β p.1 - β p.2
  have htuple_ne : tuple ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (0, 1)
    dsimp only [tuple] at h1
    have heq := congrArg Fin.val (hβ_inj (sub_eq_zero.mp h1))
    simp at heq
  have hmulH := NumberField.mulHeight_eq htuple_ne
  have hfin_supp_Δ : (fun w : NumberField.FinitePlace E => w Δ).HasFiniteMulSupport :=
    NumberField.FinitePlace.hasFiniteMulSupport hΔ_ne
  have hfin_supp_sup : (fun w : NumberField.FinitePlace E => ⨆ p, w (tuple p)).HasFiniteMulSupport := by
    let S₀ : Set (NumberField.FinitePlace E) :=
      ⋃ p : {p : Fin 3 × Fin 3 // tuple p ≠ 0}, Function.mulSupport (fun w : NumberField.FinitePlace E => w (tuple p.1))
    have hS0_fin : S₀.Finite := Set.finite_iUnion fun p => NumberField.FinitePlace.hasFiniteMulSupport p.2
    refine hS0_fin.subset ?_
    intro w hw
    by_contra hnot
    apply hw
    have hall : ∀ p : Fin 3 × Fin 3, w (tuple p) ≤ 1 := by
      intro p
      by_cases hp : tuple p = 0
      · simp [hp]
      · have h1 : w (tuple p) = 1 := by
          by_contra hne; exact hnot (Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hne⟩)
        linarith
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp htuple_ne
    have hp0_eq : w (tuple p₀) = 1 := by
      by_contra hne; exact hnot (Set.mem_iUnion.mpr ⟨⟨p₀, hp₀⟩, hne⟩)
    change (⨆ p, w (tuple p)) = 1
    exact le_antisymm (ciSup_le hall) (hp0_eq ▸ le_ciSup (f := fun p => w (tuple p)) (Set.finite_range _).bddAbove p₀)
  have hfin_le : ∏ᶠ w : NumberField.FinitePlace E, w Δ ≤
      (∏ᶠ w : NumberField.FinitePlace E, ⨆ p, w (tuple p)) ^ (6 : ℕ) := by
    let Sfin : Finset (NumberField.FinitePlace E) :=
      hfin_supp_Δ.toFinset ∪ hfin_supp_sup.toFinset
    have h1 : ∏ᶠ w : NumberField.FinitePlace E, w Δ = ∏ w ∈ Sfin, w Δ :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw =>
        Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin_supp_Δ.mem_toFinset.mpr hw))
    have h2 : ∏ᶠ w : NumberField.FinitePlace E, ⨆ p, w (tuple p) = ∏ w ∈ Sfin, ⨆ p, w (tuple p) :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw =>
        Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_supp_sup.mem_toFinset.mpr hw))
    rw [h1, h2, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun w _ => AbsoluteValue.nonneg w.1 Δ) fun w _ => ?_
    dsimp only [Δ]
    rw [map_prod]
    calc ∏ i : Fin 3, w (∏ j ∈ Finset.univ.erase i, (β i - β j))
        = ∏ i : Fin 3, ∏ j ∈ Finset.univ.erase i, w (β i - β j) :=
          Finset.prod_congr rfl fun i _ => map_prod w _ _
      _ ≤ ∏ i : Fin 3, ∏ _j ∈ Finset.univ.erase i, (⨆ p, w (tuple p)) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => AbsoluteValue.nonneg w.1 _) fun i _ =>
            Finset.prod_le_prod₀ (fun _ _ => AbsoluteValue.nonneg w.1 _) fun j _ =>
              le_ciSup (f := fun p => w (tuple p)) (Set.finite_range _).bddAbove (i, j)
      _ = (⨆ p, w (tuple p)) ^ (6 : ℕ) := by
          simp [Finset.prod_const, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hprod_formula := NumberField.prod_abs_eq_one hΔ_ne
  have hfin_Δ_eq : ∏ᶠ w : NumberField.FinitePlace E, w Δ =
      (∏ v : NumberField.InfinitePlace E, (v Δ) ^ v.mult)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod_formula
  let L_arch : ℝ := Real.sqrt (H_abs / (6 * ‖ι (h : K)‖ ^ 2))
  have hLarch_pos : 0 < L_arch := Real.sqrt_pos.mpr (by positivity)
  let R_arch : ℝ := D / ‖ι (h : K)‖ ^ (4 : ℕ)
  have hRarch_pos : 0 < R_arch := by positivity
  have hv_bounds : ∀ v : NumberField.InfinitePlace E,
      L_arch ≤ (⨆ p, v (tuple p)) ∧ v Δ = R_arch := by
    intro v
    let φ : E →+* ℂ := v.embedding
    have hφ_K : ∀ a : K, ‖φ (algebraMap K E a)‖ = ‖ι a‖ := fun a =>
      norm_embedding_eq hK ι (φ.comp (algebraMap K E)) a
    have hv_eq : ∀ z : E, v z = ‖φ z‖ := fun z =>
      (NumberField.InfinitePlace.norm_embedding_eq v z).symm
    have hv_Δ : v Δ = R_arch := by
      rw [hv_eq]
      dsimp only [Δ]
      rw [hΔ_eq]
      simp only [map_neg, map_mul, map_pow, map_inv₀, norm_neg, norm_mul, norm_pow, norm_inv]
      rw [hφ_K, hφ_K, inv_pow, ← div_eq_mul_inv]
    refine ⟨?_, hv_Δ⟩
    let Mv : ℝ := ⨆ p, v (tuple p)
    have hMv_ge : ∀ i j : Fin 3, v (β i - β j) ≤ Mv := fun i j =>
      le_ciSup (f := fun p => v (tuple p)) (Set.finite_range _).bddAbove (i, j)
    have hMv_nn : 0 ≤ Mv := (AbsoluteValue.nonneg v.1 _).trans (hMv_ge 0 1)
    have htri : H_abs / (2 * ‖ι (h : K)‖ ^ 2) ≤ 3 * Mv ^ 2 := by
      have hLHS_eq : ‖φ (algebraMap K E (2 * (hessF : K) / (h : K) ^ 2))‖ =
          H_abs / (2 * ‖ι (h : K)‖ ^ 2) := by
        rw [hφ_K, map_div₀, map_mul, map_ofNat, map_pow, norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
        have hH_eq : H_abs = 4 * ‖ι (hessF : K)‖ := by
          dsimp only [H_abs]
          have h4 : ((4 * hessF : 𝓞 K) : K) = (4 : K) * (hessF : K) := by
            simpa only [map_mul, map_ofNat] using (rfl : ((4 * hessF : 𝓞 K) : K) = _)
          rw [h4, map_mul, map_ofNat, norm_mul, Complex.norm_ofNat]
        rw [hH_eq]; field_simp [ne_of_gt hh_pos]; ring
      rw [← hLHS_eq, ← hhess_id, map_add, map_add, map_pow, map_pow, map_pow]
      have h1 := norm_add_le (φ (β 0 - β 1) ^ 2 + φ (β 1 - β 2) ^ 2) (φ (β 2 - β 0) ^ 2)
      have h2 := norm_add_le (φ (β 0 - β 1) ^ 2) (φ (β 1 - β 2) ^ 2)
      simp only [norm_pow, ← hv_eq] at h1 h2
      have hb01 : v (β 0 - β 1) ^ 2 ≤ Mv ^ 2 := pow_le_pow_left₀ (AbsoluteValue.nonneg v.1 _) (hMv_ge 0 1) 2
      have hb12 : v (β 1 - β 2) ^ 2 ≤ Mv ^ 2 := pow_le_pow_left₀ (AbsoluteValue.nonneg v.1 _) (hMv_ge 1 2) 2
      have hb20 : v (β 2 - β 0) ^ 2 ≤ Mv ^ 2 := pow_le_pow_left₀ (AbsoluteValue.nonneg v.1 _) (hMv_ge 2 0) 2
      linarith
    have hsq_le : H_abs / (6 * ‖ι (h : K)‖ ^ 2) ≤ Mv ^ 2 := by
      have : H_abs / (6 * ‖ι (h : K)‖ ^ 2) = (H_abs / (2 * ‖ι (h : K)‖ ^ 2)) / 3 := by ring
      rw [this]; linarith
    calc L_arch = Real.sqrt (H_abs / (6 * ‖ι (h : K)‖ ^ 2)) := rfl
      _ ≤ Real.sqrt (Mv ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Mv := Real.sqrt_sq hMv_nn
  have hsum_mult : ∑ v : NumberField.InfinitePlace E, v.mult = Module.finrank ℚ E :=
    NumberField.InfinitePlace.sum_mult_eq
  have hfinrank_E : Module.finrank ℚ E = d * Module.finrank K E :=
    (Module.finrank_mul_finrank ℚ K E).symm
  have hmulH_pow : (L_arch ^ (6 : ℕ) / R_arch) ^ Module.finrank ℚ E ≤ (Height.mulHeight tuple) ^ (6 : ℕ) := by
    rw [hmulH, mul_pow (∏ v : NumberField.InfinitePlace E, (⨆ i, v (tuple i)) ^ v.mult)]
    have hinf_le : (L_arch ^ (6 : ℕ)) ^ Module.finrank ℚ E ≤
        (∏ v : NumberField.InfinitePlace E, (⨆ p, v (tuple p)) ^ v.mult) ^ (6 : ℕ) := by
      rw [← hsum_mult, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => ?_
      rw [← pow_mul, ← pow_mul, mul_comm v.mult 6]
      exact pow_le_pow_left₀ (le_of_lt hLarch_pos) (hv_bounds v).1 _
    have hinf_Δ_eq : ∏ v : NumberField.InfinitePlace E, (v Δ) ^ v.mult = R_arch ^ Module.finrank ℚ E := by
      rw [← hsum_mult, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun v _ => by rw [(hv_bounds v).2]
    have hfin_ge : (R_arch ^ Module.finrank ℚ E)⁻¹ ≤
        (∏ᶠ w : NumberField.FinitePlace E, ⨆ p, w (tuple p)) ^ (6 : ℕ) := by
      rw [← hinf_Δ_eq, ← hfin_Δ_eq]; exact hfin_le
    rw [div_pow, div_eq_mul_inv]
    exact mul_le_mul hinf_le hfin_ge (by positivity)
      (pow_nonneg (Finset.prod_nonneg fun v _ => pow_nonneg
        (le_trans (le_of_lt hLarch_pos) (hv_bounds v).1) _) _)
  have hlog_step : (Module.finrank ℚ E : ℝ) * ((6 : ℝ) * Real.log L_arch - Real.log R_arch) ≤
      (6 : ℝ) * Alpoge.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight β := by
    have h1 := Real.log_le_log (by positivity) hmulH_pow
    rw [Real.log_pow, Real.log_div (by positivity) (ne_of_gt hRarch_pos), Real.log_pow,
      Real.log_pow] at h1
    push_cast at h1 ⊢
    exact h1
  have hfinrank_KE_pos : (0 : ℝ) < (Module.finrank K E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := K) (M := E)
  have hdiffH_lower : (d : ℝ) * (Real.log L_arch - Real.log R_arch / 6) ≤
      Alpoge.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight β / (Module.finrank K E : ℝ) := by
    rw [hfinrank_E, Nat.cast_mul] at hlog_step
    rw [le_div_iff₀ hfinrank_KE_pos]
    linarith
  have hS_norm_log : Real.log (Ideal.absNorm (Ideal.span ({h * discF} : Set (𝓞 K))) : ℝ) =
      (d : ℝ) * (Real.log ‖ι (h : K)‖ + Real.log D) := by
    rw [← norm_pow_finrank_eq_absNorm_span hK ι (h * discF)]
    have hmul_coe : ((h * discF : 𝓞 K) : K) = (h : K) * (discF : K) :=
      map_mul (algebraMap (𝓞 K) K) h discF
    rw [hmul_coe, map_mul, norm_mul, Real.log_pow, Real.log_mul (ne_of_gt hh_pos) (ne_of_gt hD_pos)]
  have hbound_upper :
      Alpoge.SharpMordellConjecture.Arithmetic.SmoothCurve.bound S a_s a_s (ack 16 (60 + 5)) ≤
        (d : ℝ) * (a_s * (Real.log ‖ι (h : K)‖ + Real.log D) + |B_K| / (d : ℝ)) := by
    dsimp only [Alpoge.SharpMordellConjecture.Arithmetic.SmoothCurve.bound]
    have h1 : a_s * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) ≤
        a_s * ((d : ℝ) * (Real.log ‖ι (h : K)‖ + Real.log D)) := by
      rw [← hS_norm_log]
      exact mul_le_mul_of_nonneg_left hS_log_le (by dsimp only [a_s]; positivity)
    have h2 : a_s * Real.log |(NumberField.discr K : ℝ)| + (ack 16 (60 + 5) : ℝ) ≤ |B_K| :=
      le_abs_self B_K
    have h3 : (d : ℝ) * (|B_K| / (d : ℝ)) = |B_K| := mul_div_cancel₀ _ (by positivity)
    have h4 : (d : ℝ) * (a_s * (Real.log ‖ι (h : K)‖ + Real.log D) + |B_K| / (d : ℝ)) =
        a_s * ((d : ℝ) * (Real.log ‖ι (h : K)‖ + Real.log D)) + |B_K| := by
      rw [mul_add, h3]; ring
    rw [h4]; linarith
  have hchain : Real.log L_arch - Real.log R_arch / 6 ≤
      a_s * (Real.log ‖ι (h : K)‖ + Real.log D) + |B_K| / (d : ℝ) := by
    have hfull := hdiffH_lower.trans (hheight_upper.trans hbound_upper)
    exact le_of_mul_le_mul_left hfull (by exact_mod_cast hd_pos)
  have hlog_L : Real.log L_arch = (1 / 2 : ℝ) * (Real.log H_abs - Real.log (6 * ‖ι (h : K)‖ ^ 2)) := by
    dsimp only [L_arch]
    rw [Real.log_sqrt (by positivity), Real.log_div (ne_of_gt hH_pos) (by positivity)]
    ring
  have hlog_R : Real.log R_arch = Real.log D - 4 * Real.log ‖ι (h : K)‖ := by
    dsimp only [R_arch]
    rw [Real.log_div (ne_of_gt hD_pos) (by positivity), Real.log_pow]; push_cast; ring
  rw [hlog_L, hlog_R] at hchain
  have hexp_le : 2 * (a_s + 1 / 6) ≤ (12 : ℝ) / 5 := by
    dsimp only [a_s]; norm_num
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  have hlogH_le : Real.log H_abs ≤ Real.log (Real.exp |K_cub| * D ^ ((12 : ℝ) / 5)) := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp, Real.log_rpow hD_pos]
    have h1 : Real.log H_abs ≤ 2 * (a_s + 1 / 6) * Real.log D + K_cub := by
      dsimp only [K_cub, a_s] at hchain ⊢
      have hBK_eq : 2 * (|B_K| / (d : ℝ)) = 2 * |B_K| / (d : ℝ) := by ring
      linarith
    have h2 : 2 * (a_s + 1 / 6) * Real.log D ≤ ((12 : ℝ) / 5) * Real.log D :=
      mul_le_mul_of_nonneg_right hexp_le hlogD_nn
    have h3 : K_cub ≤ |K_cub| := le_abs_self K_cub
    linarith
  have hH_le : H_abs ≤ Real.exp |K_cub| * D ^ ((12 : ℝ) / 5) :=
    (Real.log_le_log_iff hH_pos (by positivity)).mp hlogH_le
  exact hH_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Section 1, Theorem 1.3(2) (cubic-Hessian cap via `LineHeightWith` alone):
for every `K = ℚ` or imaginary quadratic field and every nonzero `h ∈ 𝓞 K`, there exists
`C₃ ≥ 1` such that for every binary cubic `F : Fin 4 → 𝓞 K` with `cubicDisc F ≠ 0` and every
`(x₀, y₀) ∈ (𝓞 K)²` with `F(x₀, y₀) = h`,
`‖ι (4 * cubicHess F x₀ y₀)‖ ≤ C₃ * ‖ι (cubicDisc F)‖ ^ (12 / 5)`.
Uses only `Alpoge.SharpMordellConjecture.statement` (no separate `abc` axiom). -/
theorem cubic_hessian_cap {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {h : 𝓞 K} (hh : h ≠ 0) :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ (F : Fin 4 → 𝓞 K), cubicDisc F ≠ 0 →
      ∀ x₀ y₀ : 𝓞 K, evalForm F x₀ y₀ = h →
        ‖ι ((4 * cubicHess F x₀ y₀ : 𝓞 K) : K)‖ ≤
          C₃ * ‖ι ((cubicDisc F : 𝓞 K) : K)‖ ^ ((12 : ℝ) / 5) := by
  classical
  let d : ℕ := Module.finrank ℚ K
  have hd_le2 : d ≤ 2 := by rcases finrank_eq_one_or_two hK with h1 | h2 <;> omega
  have hns : (3 : ℕ) ≤ 60 := by omega
  have hKs : d ≤ 60 := by omega
  have hh_K_ne : (h : K) ≠ 0 := by
    intro h0; exact hh (NumberField.RingOfIntegers.coe_injective (h0.trans (map_zero _).symm))
  let a_s : ℝ := 1 + 1 / ((60 : ℝ) + 1)
  let B_K : ℝ := a_s * Real.log |(NumberField.discr K : ℝ)| + (ack 16 (60 + 5) : ℝ)
  let K_cub : ℝ :=
    (2 * a_s - 4 / 3) * Real.log ‖ι (h : K)‖ + Real.log (6 * ‖ι (h : K)‖ ^ 2) + 2 * |B_K| / (d : ℝ)
  refine ⟨max 1 (Real.exp |K_cub|), le_max_left _ _, ?_⟩
  intro F hdisc_ne x₀ y₀ heval
  let discF : 𝓞 K := cubicDisc F
  let hessF : 𝓞 K := cubicHess F x₀ y₀
  -- Step 1: Branch-free transformation `γ₀ = [[x₀, -r₀], [y₀, -s₀]]` with `det γ₀ = -h`.
  let s₀ : 𝓞 K := F 0 * x₀ ^ 2 + F 1 * x₀ * y₀ + F 2 * y₀ ^ 2
  let r₀ : 𝓞 K := -(F 3 * y₀ ^ 2)
  have hdet_int : x₀ * (-s₀) - (-r₀) * y₀ = -h := by
    rw [← heval, evalForm_three]
    dsimp only [s₀, r₀]; ring
  let b : Fin 4 → 𝓞 K := cubicAction F x₀ (-r₀) y₀ (-s₀)
  let discB : 𝓞 K := cubicDisc b
  have hb0 : b 0 = h := by
    rw [← heval, evalForm_three]
    dsimp only [b, cubicAction, mkFin4_0]
  have hb_disc : discB = h ^ 6 * discF := by
    have hcov : cubicDisc (cubicAction F x₀ (-r₀) y₀ (-s₀)) =
        (x₀ * (-s₀) - (-r₀) * y₀) ^ 6 * cubicDisc F := by
      unfold cubicDisc cubicAction mkFin4
      simp only
      ring
    dsimp only [discB, discF]
    rw [show b = cubicAction F x₀ (-r₀) y₀ (-s₀) from rfl, hcov, hdet_int]
    ring
  have hb_hess : b 1 ^ 2 - 3 * h * b 2 = h ^ 2 * hessF := by
    have h1 := cubicHess_cubicAction_one_zero F x₀ (-r₀) y₀ (-s₀)
    rw [cubicHess_one_zero] at h1
    change b 1 ^ 2 - 3 * b 0 * b 2 = (x₀ * (-s₀) - (-r₀) * y₀) ^ 2 * hessF at h1
    rw [hb0, hdet_int] at h1
    linear_combination h1
  -- Step 2: Monic cubic `f(T) = T^3 + (b₁/h²) T² + (b₂/h³) T + (b₃/h⁴)` with `f.discr = disc(F)/h⁴`.
  let c₁ : K := (b 1 : K) / (h : K) ^ 2
  let c₂ : K := (b 2 : K) / (h : K) ^ 3
  let c₃ : K := (b 3 : K) / (h : K) ^ 4
  let f : K[X] := Polynomial.X ^ 3 + Polynomial.C c₁ * Polynomial.X ^ 2 +
    Polynomial.C c₂ * Polynomial.X + Polynomial.C c₃
  have hf_c3 : f.coeff 3 = 1 := by
    dsimp only [f]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hf_c2 : f.coeff 2 = c₁ := by
    dsimp only [f]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hf_c1 : f.coeff 1 = c₂ := by
    dsimp only [f]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hf_c0 : f.coeff 0 = c₃ := by
    dsimp only [f]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hf_deg : f.natDegree = 3 := by
    apply le_antisymm
    · dsimp only [f]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hf_c3]; exact one_ne_zero)
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg, hf_c3]
  have hf_deg3 : f.degree = 3 := by
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]; rfl
  have hf_discr_formula : f.discr =
      c₁ ^ 2 * c₂ ^ 2 - 4 * c₂ ^ 3 - 4 * c₁ ^ 3 * c₃ - 27 * c₃ ^ 2 + 18 * c₁ * c₂ * c₃ := by
    rw [Polynomial.discr_of_degree_eq_three hf_deg3, hf_c3, hf_c2, hf_c1, hf_c0]
    ring
  have hf_discr : f.discr = (discF : K) * (h : K)⁻¹ ^ (4 : ℕ) := by
    rw [hf_discr_formula]
    have hb_disc_K : (discB : K) = (h : K) ^ 6 * (discF : K) := by
      simpa only [map_mul, map_pow] using congrArg (algebraMap (𝓞 K) K) hb_disc
    have hb_disc_exp : (discB : K) =
        (b 1 : K) ^ 2 * (b 2 : K) ^ 2 - 4 * (h : K) * (b 2 : K) ^ 3 -
          4 * (b 1 : K) ^ 3 * (b 3 : K) - 27 * (h : K) ^ 2 * (b 3 : K) ^ 2 +
          18 * (h : K) * (b 1 : K) * (b 2 : K) * (b 3 : K) := by
      have h1 : discB = b 1 ^ 2 * b 2 ^ 2 - 4 * h * b 2 ^ 3 - 4 * b 1 ^ 3 * b 3 -
          27 * h ^ 2 * b 3 ^ 2 + 18 * h * b 1 * b 2 * b 3 := by
        dsimp only [discB]; unfold cubicDisc; rw [hb0]
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) h1
    dsimp only [c₁, c₂, c₃]
    field_simp [hh_K_ne]
    linear_combination hb_disc_K - hb_disc_exp
  have hf_discr_ne : f.discr ≠ 0 := by
    rw [hf_discr]
    have hd_K_ne : (discF : K) ≠ 0 := by
      intro h0; exact hdisc_ne (NumberField.RingOfIntegers.coe_injective (h0.trans (map_zero _).symm))
    exact mul_ne_zero hd_K_ne (pow_ne_zero 4 (inv_ne_zero hh_K_ne))
  have hf_sep : f.Separable := by
    change IsCoprime f f.derivative
    rw [← Polynomial.isUnit_resultant_iff_isCoprime hf_monic]
    have hdeg_pos : 0 < f.degree := by rw [hf_deg3]; exact_mod_cast (by omega : 0 < 3)
    have hdeg_df : f.derivative.natDegree = f.natDegree - 1 := by
      apply le_antisymm (Polynomial.natDegree_derivative_le f)
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hf_deg, Polynomial.coeff_derivative, show (3 : ℕ) - 1 + 1 = 3 by rfl, hf_c3]
      norm_num
    have hres := Polynomial.resultant_deriv hdeg_pos
    rw [← hdeg_df] at hres
    rw [hres, hf_monic.leadingCoeff, mul_one]
    exact (isUnit_neg_one.pow _).mul (isUnit_iff_ne_zero.mpr hf_discr_ne)
  -- Step 3: Splitting field `E := f.SplittingField` and roots `β : Fin 3 → E`.
  let E := f.SplittingField
  haveI : FiniteDimensional K E := inferInstance
  haveI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  haveI : NumberField E := {}
  let fE : E[X] := f.map (algebraMap K E)
  have hfE_splits : fE.Splits := Polynomial.SplittingField.splits f
  have hfE_deg : fE.natDegree = 3 := by
    dsimp only [fE]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective, hf_deg]
  have hfE_monic : fE.Monic := hf_monic.map (algebraMap K E)
  have hcard : fE.roots.card = 3 :=
    (Polynomial.Splits.natDegree_eq_card_roots hfE_splits).symm.trans hfE_deg
  have hnodup : fE.roots.Nodup := Polynomial.nodup_roots (hf_sep.map (f := algebraMap K E))
  let L : List E := fE.roots.toList
  have hL_len : L.length = 3 := by rw [Multiset.length_toList, hcard]
  have hL_nodup : L.Nodup := Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hnodup)
  let β : Fin 3 → E := fun i => L[i.1]'(by omega)
  have hβ_inj : Function.Injective β := by
    intro i j hij
    have h1 := (List.nodup_iff_injective_get.mp hL_nodup)
      (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hf_split : f.map (algebraMap K E) = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (β i)) := by
    have hprod_roots : fE = (fE.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
      have h := Polynomial.Splits.eq_prod_roots hfE_splits
      rwa [hfE_monic.leadingCoeff, Polynomial.C_1, one_mul] at h
    change fE = _
    rw [hprod_roots]
    have h1 : fE.roots = (L : Multiset E) := (Multiset.coe_toList fE.roots).symm
    rw [h1, Multiset.map_coe, Multiset.prod_coe]
    have h2 : (L.map fun a => Polynomial.X - Polynomial.C a).prod =
        ∏ i : Fin L.length, (Polynomial.X - Polynomial.C L[i.1]) := by
      conv_lhs => rw [← List.ofFn_getElem (xs := L)]
      rw [List.map_ofFn, List.prod_ofFn]; rfl
    rw [h2]
    refine Fintype.prod_equiv (finCongr hL_len) _ _ fun i => ?_
    simp [β]
  -- Vieta identities on `f` over `E` (cubic-Hessian identity `(1.6)` + discriminant product).
  have hprod3 : f.map (algebraMap K E) =
      Polynomial.X ^ 3 + Polynomial.C (-(β 0 + β 1 + β 2)) * Polynomial.X ^ 2 +
      Polynomial.C (β 0 * β 1 + β 1 * β 2 + β 2 * β 0) * Polynomial.X +
      Polynomial.C (-(β 0 * β 1 * β 2)) := by
    rw [hf_split, Fin.prod_univ_three]
    simp only [map_neg, map_add, map_mul]; ring
  have hc2_eq : algebraMap K E c₁ = -(β 0 + β 1 + β 2) := by
    have h1 := congrArg (fun p : E[X] => p.coeff 2) hprod3
    rw [Polynomial.coeff_map, hf_c2] at h1
    simpa only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] using h1
  have hc1_eq : algebraMap K E c₂ = β 0 * β 1 + β 1 * β 2 + β 2 * β 0 := by
    have h1 := congrArg (fun p : E[X] => p.coeff 1) hprod3
    rw [Polynomial.coeff_map, hf_c1] at h1
    simpa only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] using h1
  have hc0_eq : algebraMap K E c₃ = -(β 0 * β 1 * β 2) := by
    have h1 := congrArg (fun p : E[X] => p.coeff 0) hprod3
    rw [Polynomial.coeff_map, hf_c0] at h1
    simpa only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] using h1
  have hhess_id : (β 0 - β 1) ^ 2 + (β 1 - β 2) ^ 2 + (β 2 - β 0) ^ 2 =
      algebraMap K E (2 * (hessF : K) / (h : K) ^ 2) := by
    have hK_eq : 2 * c₁ ^ 2 - 6 * c₂ = 2 * (hessF : K) / (h : K) ^ 2 := by
      have hb_hess_K : (b 1 : K) ^ 2 - 3 * (h : K) * (b 2 : K) =
          (h : K) ^ 2 * (hessF : K) := by
        simpa only [map_sub, map_mul, map_pow, map_ofNat] using congrArg (algebraMap (𝓞 K) K) hb_hess
      dsimp only [c₁, c₂]
      field_simp [hh_K_ne]
      linear_combination 2 * hb_hess_K
    rw [← hK_eq, map_sub, map_mul, map_pow, map_mul, map_ofNat, map_ofNat, hc2_eq, hc1_eq]
    ring
  have hΔ_eq : (∏ i : Fin 3, ∏ j ∈ Finset.univ.erase i, (β i - β j)) =
      -algebraMap K E ((discF : K) * (h : K)⁻¹ ^ (4 : ℕ)) := by
    rw [← hf_discr, hf_discr_formula]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hc2_eq, hc1_eq, hc0_eq]
    have hfin3 : (∏ i : Fin 3, ∏ j ∈ Finset.univ.erase i, (β i - β j)) =
        ((β 0 - β 1) * (β 0 - β 2)) * ((β 1 - β 0) * (β 1 - β 2)) * ((β 2 - β 0) * (β 2 - β 1)) := by
      rw [Fin.prod_univ_three]
      have h0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
      have h1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
      have h2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
      rw [h0, h1, h2]
      simp [Finset.prod_pair]
    rw [hfin3]; ring
  -- Step 4: Invoke `line_diffHeight_bound` outside `S = primes dividing h * discF` and finish!
  have hhz_ne : h * discF ≠ 0 := mul_ne_zero hh hdisc_ne
  obtain ⟨S, hS_not_dvd, hS_log_le⟩ := exists_bad_primes_finset hhz_ne
  have hgood := cubic_good_reduction h discF (b 1) (b 2) (b 3)
    f rfl hf_monic hf_deg hf_discr S hS_not_dvd
  have hheight_upper := line_diffHeight_bound hns hKs f hf_monic hf_sep β hf_split S hgood
  exact cubic_hessian_cap_of_split hK ι hh hdisc_ne β hβ_inj hhess_id hΔ_eq S hS_log_le hheight_upper

/-! ### Section 6: Main Theorem for Degree `n ≥ 4` (`thue_conj_degree_ge_four`) -/

/-- Conjecture 1.1 of Faye (`arXiv:2612.07466v1`) for every degree `n ≥ 4`:
for `K = ℚ` or an imaginary quadratic field and any nonzero `h ∈ 𝓞 K`,
`solubleCount ι n h X / formsCount ι n X → 0` as `X → ∞`.
Combines `high_degree_height_bound` (Theorem 1.3(1)) with the zero-ideal small-solution bound
`SmallSolutions.small_solutions_bound` (Proposition 3.1). -/
theorem thue_conj_degree_ge_four {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {n : ℕ} (hn : 4 ≤ n) {h : 𝓞 K} (hh : h ≠ 0) :
    Tendsto
      (fun X : ℝ => (solubleCount ι n h X : ℝ) / (formsCount ι n X : ℝ))
      atTop (nhds 0) := by
  classical
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := finrank_pos_of_isQOrIQ hK
  let ε : ℝ := (d : ℝ) / (2 * (3 * (n : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨C_eff, hCeff_ge1, hheight⟩ := high_degree_height_bound hK ι hn hh
  obtain ⟨C_sm, hCsm_pos, hsmall⟩ := small_solutions_bound hK ι (by omega : 3 ≤ n) hh hε_pos
  obtain ⟨c_low, hclow_pos, hclow⟩ := exists_formsCount_ge hK ι n
  have hCeff_pos : 0 < C_eff := lt_of_lt_of_le zero_lt_one hCeff_ge1
  let C_Y : ℝ := C_eff ^ ((d : ℝ) + (n : ℝ) * ε)
  let M_const : ℝ := ((n : ℝ) * (3 : ℝ) ^ (d * n) + C_sm * (1 + C_Y)) / c_low
  have hM_nn : 0 ≤ M_const := by positivity
  have hratio_le : ∀ X : ℝ, 1 ≤ X →
      (solubleCount ι n h X : ℝ) / (formsCount ι n X : ℝ) ≤ M_const * X ^ (-((d : ℝ) / 2)) := by
    intro X hX
    have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
    let Y : ℝ := C_eff * X ^ (3 : ℕ)
    have hY_ge1 : 1 ≤ Y := by
      dsimp only [Y]
      calc (1 : ℝ) = 1 * 1 ^ (3 : ℕ) := by ring
        _ ≤ C_eff * X ^ (3 : ℕ) :=
            mul_le_mul hCeff_ge1 (pow_le_pow_left₀ zero_le_one hX 3) (by positivity) (by positivity)
    let Bad : Set (Fin (n + 1) → 𝓞 K) :=
      {F ∈ formsSet ι n X | F 0 = 0 ∨ ¬ (formToPoly F).Separable}
    let Small : Set (Fin (n + 1) → 𝓞 K) :=
      {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ Y}
    have hBad := nonsep_forms_count hK ι (by omega : 2 ≤ n) hX
    have hSmall := hsmall X Y hX hY_ge1
    have hsub : solubleFormsSet ι n h X ⊆ Bad ∪ Small := by
      rintro F ⟨hF, x₁, x₂, heval⟩
      by_cases hbad : F 0 = 0 ∨ ¬ (formToPoly F).Separable
      · exact Or.inl ⟨hF, hbad⟩
      · push Not at hbad
        exact Or.inr ⟨hF, x₁, x₂, heval, hheight X hX F hF hbad.1 hbad.2 x₁ x₂ heval⟩
    have hsol_le : (solubleCount ι n h X : ℝ) ≤ (Bad.ncard : ℝ) + (Small.ncard : ℝ) := by
      have h1 : (solubleFormsSet ι n h X).ncard ≤ (Bad ∪ Small).ncard :=
        Set.ncard_le_ncard hsub (hBad.1.union hSmall.1)
      have h2 : (Bad ∪ Small).ncard ≤ Bad.ncard + Small.ncard := Set.ncard_union_le Bad Small
      exact_mod_cast h1.trans h2
    have hBad_le : (Bad.ncard : ℝ) ≤ (n : ℝ) * (3 : ℝ) ^ (d * n) * X ^ (d * n) := by
      refine hBad.2.trans ?_
      have hb := ballCount_le_three_pow hK ι hX
      calc (n : ℝ) * ((ballSet ι X).ncard : ℝ) ^ n
          ≤ (n : ℝ) * ((3 * X) ^ d) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n) (by positivity)
        _ = (n : ℝ) * (3 : ℝ) ^ (d * n) * X ^ (d * n) := by
            rw [← pow_mul, mul_pow]; ring
    have hY_term : X ^ d * Y ^ d * (X * Y ^ n) ^ ε = C_Y * X ^ ((9 : ℝ) / 2 * (d : ℝ)) := by
      dsimp only [Y, C_Y]
      have hYn : (C_eff * X ^ (3 : ℕ)) ^ n = C_eff ^ n * X ^ (3 * n) := by
        rw [mul_pow, ← pow_mul]
      rw [hYn, mul_pow, ← pow_mul,
        show X * (C_eff ^ n * X ^ (3 * n)) = C_eff ^ n * X ^ (3 * n + 1) by rw [pow_succ']; ring,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast C_eff d, ← Real.rpow_natCast C_eff n, ← Real.rpow_mul (le_of_lt hCeff_pos),
        ← Real.rpow_natCast X d, ← Real.rpow_natCast X (3 * d),
        ← Real.rpow_natCast X (3 * n + 1), ← Real.rpow_mul (le_of_lt hX_pos)]
      calc X ^ (d : ℝ) * (C_eff ^ (d : ℝ) * X ^ ((3 * d : ℕ) : ℝ)) *
            (C_eff ^ ((n : ℝ) * ε) * X ^ (((3 * n + 1 : ℕ) : ℝ) * ε))
          = (C_eff ^ (d : ℝ) * C_eff ^ ((n : ℝ) * ε)) *
              (X ^ (d : ℝ) * X ^ ((3 * d : ℕ) : ℝ) * X ^ (((3 * n + 1 : ℕ) : ℝ) * ε)) := by ring
        _ = C_eff ^ ((d : ℝ) + (n : ℝ) * ε) *
              X ^ ((d : ℝ) + ((3 * d : ℕ) : ℝ) + ((3 * n + 1 : ℕ) : ℝ) * ε) := by
            rw [← Real.rpow_add hCeff_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        _ = C_eff ^ ((d : ℝ) + (n : ℝ) * ε) * X ^ ((9 : ℝ) / 2 * (d : ℝ)) := by
            congr 2
            dsimp only [ε]
            have hne : (3 * (n : ℝ) + 1) ≠ 0 := by positivity
            push_cast
            field_simp [hne]; ring
    have hpow_le1 : X ^ (d * n) ≤ X ^ ((d : ℝ) * ((n : ℝ) + 1 / 2)) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hX ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
    have hpow_le2 : X ^ ((9 : ℝ) / 2 * (d : ℝ)) ≤ X ^ ((d : ℝ) * ((n : ℝ) + 1 / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le hX ?_
      have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [mul_comm ((9 : ℝ) / 2) (d : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
    have hnum_le : (solubleCount ι n h X : ℝ) ≤
        ((n : ℝ) * (3 : ℝ) ^ (d * n) + C_sm * (1 + C_Y)) * X ^ ((d : ℝ) * ((n : ℝ) + 1 / 2)) := by
      have hB : (Bad.ncard : ℝ) ≤ (n : ℝ) * (3 : ℝ) ^ (d * n) * X ^ ((d : ℝ) * ((n : ℝ) + 1 / 2)) :=
        hBad_le.trans (mul_le_mul_of_nonneg_left hpow_le1 (by positivity))
      have hS : (Small.ncard : ℝ) ≤ C_sm * (1 + C_Y) * X ^ ((d : ℝ) * ((n : ℝ) + 1 / 2)) := by
        refine hSmall.2.trans ?_
        rw [hY_term]
        have hsum : X ^ (d * n) + C_Y * X ^ ((9 : ℝ) / 2 * (d : ℝ)) ≤
            (1 + C_Y) * X ^ ((d : ℝ) * ((n : ℝ) + 1 / 2)) := by
          have hCY_nn : 0 ≤ C_Y := by positivity
          have h2 := mul_le_mul_of_nonneg_left hpow_le2 hCY_nn
          linarith
        have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hCsm_pos)
        linarith
      linarith
    have hden_ge : c_low * X ^ (d * (n + 1)) ≤ (formsCount ι n X : ℝ) := hclow X hX
    calc (solubleCount ι n h X : ℝ) / (formsCount ι n X : ℝ)
        ≤ (((n : ℝ) * (3 : ℝ) ^ (d * n) + C_sm * (1 + C_Y)) *
            X ^ ((d : ℝ) * ((n : ℝ) + 1 / 2))) / (c_low * X ^ (d * (n + 1))) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = M_const * (X ^ ((d : ℝ) * ((n : ℝ) + 1 / 2)) / X ^ ((d * (n + 1) : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]; dsimp only [M_const]; ring
      _ = M_const * X ^ (-((d : ℝ) / 2)) := by
          rw [← Real.rpow_sub hX_pos]
          congr 2; push_cast; ring
  have htend_rhs : Tendsto (fun X : ℝ => M_const * X ^ (-((d : ℝ) / 2))) atTop (nhds 0) := by
    have hpow : Tendsto (fun X : ℝ => X ^ (-((d : ℝ) / 2))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (d : ℝ) / 2)
    simpa [mul_zero] using hpow.const_mul M_const
  refine squeeze_zero' ?_ ?_ htend_rhs
  · exact Filter.eventually_atTop.mpr ⟨1, fun X _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  · exact Filter.eventually_atTop.mpr ⟨1, hratio_le⟩

end

end Faye261207466
