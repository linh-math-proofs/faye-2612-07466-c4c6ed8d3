module

public import IdealCongruences
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Separable

/-! # SmallSolutions: Zero-Ideal Small/Medium Solution Bounds (Proposition 3.1) and Non-Separable Forms

Implements Section 3, Proposition 3.1 (zero-ideal small- and
medium-solution bounds for arbitrary class number `h_K ≥ 1`) together with the elementary
non-separable form count `nonsep_forms_count`.

## Main Results
- `zero_ideal_diff_factorization`: For any two forms `F₀, F` with `F₀(x₁, x₂) = F(x₁, x₂) = h`,
  the difference `D = F - F₀` satisfies `h^n D(X, Y) = (x₂ X - x₁ Y) B(X, Y)` over `𝓞 K` with
  `deg B ≤ n - 1` (requiring no class-number or ideal-factorization hypothesis).
- `prop_3_1_small`: Proposition 3.1(1) — at most `O_{n, K, h}(R_*^{-d(n-2)} X^{dn})` forms
  in `ℱ_n(X)` admit a solution with `R_* ≤ |x|_∞ ≤ R₀ := 2 n |h|^n X`.
- `prop_3_1_medium`: Proposition 3.1(2) — at most `O_{n, K, h, ε}(X^d Y^d (X Y^n)^ε)` forms
  in `ℱ_n(X)` admit a solution with `R₀ < |x|_∞ ≤ Y`.
- `small_solutions_bound`: Combined bound for all solutions with `|x|_∞ ≤ Y`.
- `nonsep_forms_count`: Bound `O_{n, K}(X^{dn})` on forms with `F 0 = 0` or `¬ (formToPoly F).Separable`. -/

@[expose] public section

namespace Faye261207466

open scoped NumberField Polynomial
open IsDedekindDomain UniqueFactorizationMonoid

/-! ## Section 1: Algebraic Zero-Ideal Factorization -/

/-- Homogenized evaluation `∑_{j=0}^m p_j a^{m-j} b^j` of a univariate polynomial `p` of degree `≤ m`. -/
private def hEval {R : Type*} [CommRing R] (m : ℕ) (p : R[X]) (a b : R) : R :=
  ∑ j ∈ Finset.range (m + 1), p.coeff j * a ^ (m - j) * b ^ j

private lemma hEval_add {R : Type*} [CommRing R] (m : ℕ) (p q : R[X]) (a b : R) :
    hEval m (p + q) a b = hEval m p a b + hEval m q a b := by
  unfold hEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_add]; ring

private lemma hEval_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (m : ℕ)
    (f : ι → R[X]) (a b : R) :
    hEval m (∑ i ∈ s, f i) a b = ∑ i ∈ s, hEval m (f i) a b := by
  classical
  induction s using Finset.induction with
  | empty => simp [hEval]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hEval_add, ih]

private lemma hEval_C_mul {R : Type*} [CommRing R] (m : ℕ) (r : R) (p : R[X]) (a b : R) :
    hEval m (Polynomial.C r * p) a b = r * hEval m p a b := by
  unfold hEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul]; ring

private lemma hEval_zero_deg {R : Type*} [CommRing R] (p : R[X]) (a b : R) :
    hEval 0 p a b = p.coeff 0 := by
  simp [hEval]

private lemma hEval_one_linear {R : Type*} [CommRing R] (r s a b : R) :
    hEval 1 (Polynomial.C r + Polynomial.C s * Polynomial.X) a b = r * a + s * b := by
  unfold hEval
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_one, pow_zero, mul_one, Nat.sub_self, Polynomial.coeff_add,
    Polynomial.coeff_C_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, add_zero,
    Polynomial.coeff_C_succ, Polynomial.coeff_X_one, zero_add]

private lemma hEval_mul {R : Type*} [CommRing R] {m k : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ k) (a b : R) :
    hEval (m + k) (p * q) a b = hEval m p a b * hEval k q a b := by
  unfold hEval
  rw [Finset.sum_mul_sum]
  -- Expand RHS as sum over `(i, j) ∈ range (m+1) ×ˢ range (k+1)` and group by `r = i + j`.
  have hrhs : ∑ x ∈ Finset.range (m + 1) ×ˢ Finset.range (k + 1),
      (p.coeff x.1 * a ^ (m - x.1) * b ^ x.1) * (q.coeff x.2 * a ^ (k - x.2) * b ^ x.2) =
      ∑ r ∈ Finset.range (m + k + 1),
        ∑ x ∈ (Finset.range (m + 1) ×ˢ Finset.range (k + 1)).filter (fun x => x.1 + x.2 = r),
          (p.coeff x.1 * a ^ (m - x.1) * b ^ x.1) * (q.coeff x.2 * a ^ (k - x.2) * b ^ x.2) := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro x hx
    rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2 ⊢
    omega
  rw [← Finset.sum_product', hrhs]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Polynomial.coeff_mul, Finset.sum_mul, Finset.sum_mul]
  have hsub : (Finset.range (m + 1) ×ˢ Finset.range (k + 1)).filter (fun x => x.1 + x.2 = r) ⊆
      Finset.antidiagonal r := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_antidiagonal.mpr hx.2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    have hpow_a : a ^ (m + k - r) = a ^ (m - x.1) * a ^ (k - x.2) := by
      rw [← pow_add]; congr 1; omega
    have hpow_b : b ^ r = b ^ x.1 * b ^ x.2 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_a, hpow_b]; ring
  · intro x hx hnot
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : x.1 ≤ m
    · have h2 : k < x.2 := by
        by_contra h2le; push Not at h2le
        apply hnot
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hx⟩
      have hq0 : q.coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2)
      simp [hq0]
    · push Not at h1
      have hp0 : p.coeff x.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1)
      simp [hp0]

private lemma hEval_pow_linear {R : Type*} [CommRing R] (r s a b : R) (t : ℕ) :
    hEval t ((Polynomial.C r + Polynomial.C s * Polynomial.X) ^ t) a b = (r * a + s * b) ^ t := by
  induction t with
  | zero => simp [hEval]
  | succ t ih =>
    have hdeg1 : (Polynomial.C r + Polynomial.C s * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have hdegt : ((Polynomial.C r + Polynomial.C s * Polynomial.X) ^ t).natDegree ≤ t :=
      (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left t hdeg1)
    rw [pow_succ, pow_succ, hEval_mul hdegt hdeg1, ih, hEval_one_linear]

/-- Algebraic zero-ideal factorization (Section 3, Proposition 3.1):
if `F₀(x₁, x₂) = F(x₁, x₂) = h` over any commutative ring `R`, then `h^n (F - F₀)` is divisible
by `x₂ X - x₁ Y` in `R[X, Y]`, yielding coefficients `B : Fin n → R` with
`x₂ B₀ = h^n c₀`, `x₂ B_i - x₁ B_{i-1} = h^n c_i`, and `-x₁ B_{n-1} = h^n c_n`. -/
lemma zero_ideal_diff_factorization {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (x₁ x₂ h : R) (F₀ F : Fin (n + 1) → R)
    (hF₀ : evalForm F₀ x₁ x₂ = h) (hF : evalForm F x₁ x₂ = h) :
    let c : Fin (n + 1) → R := fun i => F i - F₀ i
    ∃ B : Fin n → R,
      x₂ * B ⟨0, by omega⟩ = h ^ n * c 0 ∧
      (∀ i : ℕ, (hi : 1 ≤ i) → (hin : i < n) →
        x₂ * B ⟨i, hin⟩ - x₁ * B ⟨i - 1, by omega⟩ = h ^ n * c ⟨i, by omega⟩) ∧
      -x₁ * B ⟨n - 1, by omega⟩ = h ^ n * c ⟨n, Nat.lt_succ_self n⟩ := by
  intro c
  let u₀ : R := F₀ 0 * x₁ ^ (n - 1)
  let v₀ : R := ∑ j : Fin n, F₀ j.succ * x₁ ^ (n - 1 - j.1) * x₂ ^ j.1
  have huv : x₁ * u₀ + x₂ * v₀ = h := by
    rw [← hF₀, evalForm, Fin.sum_univ_succ]
    congr 1
    · dsimp only [u₀]; simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
      rw [show x₁ ^ n = x₁ * x₁ ^ (n - 1) by rw [← pow_succ']; congr 1; omega]
      ring
    · dsimp only [v₀]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ]
      rw [show n - (j.1 + 1) = n - 1 - j.1 by omega]
      ring
  -- Univariate polynomial `P(T) = ∑ c_i (x₁ - v₀ T)^{n-i} (x₂ + u₀ T)^i` in `R[X]`.
  let L₁ : R[X] := Polynomial.C x₁ + Polynomial.C (-v₀) * Polynomial.X
  let L₂ : R[X] := Polynomial.C x₂ + Polynomial.C u₀ * Polynomial.X
  let P : R[X] := ∑ i : Fin (n + 1), Polynomial.C (c i) * L₁ ^ (n - i.1) * L₂ ^ i.1
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hL10 : L₁.eval 0 = x₁ := by simp [L₁]
    have hL20 : L₂.eval 0 = x₂ := by simp [L₂]
    have hPeval : P.eval 0 = ∑ i : Fin (n + 1), c i * x₁ ^ (n - i.1) * x₂ ^ i.1 := by
      dsimp only [P]
      change Polynomial.evalRingHom 0 (∑ i : Fin (n + 1), Polynomial.C (c i) * L₁ ^ (n - i.1) * L₂ ^ i.1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (Polynomial.C (c i) * L₁ ^ (n - i.1) * L₂ ^ i.1).eval 0 = _
      simp [hL10, hL20]
    rw [hPeval]
    have hsub : ∑ i : Fin (n + 1), c i * x₁ ^ (n - i.1) * x₂ ^ i.1 =
        evalForm F x₁ x₂ - evalForm F₀ x₁ x₂ := by
      unfold evalForm; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c]; ring
    rw [hsub, hF, hF₀, sub_self]
  -- Evaluate `hEval n (P.map C) w₁ w₂` in `R[X]` where `w₁ = u₀ X + v₀`, `w₂ = x₁ - x₂ X`.
  let w₁ : R[X] := Polynomial.C u₀ * Polynomial.X + Polynomial.C v₀
  let w₂ : R[X] := Polynomial.C x₁ - Polynomial.C x₂ * Polynomial.X
  have hw_lin1 : Polynomial.C x₁ * w₁ + Polynomial.C (-v₀) * w₂ = Polynomial.C h * Polynomial.X := by
    dsimp only [w₁, w₂]
    rw [← huv]; simp only [map_add, map_mul, map_neg]; ring
  have hw_lin2 : Polynomial.C x₂ * w₁ + Polynomial.C u₀ * w₂ = Polynomial.C h := by
    dsimp only [w₁, w₂]
    rw [← huv]; simp only [map_add, map_mul]; ring
  have hL1_deg : (L₁.map Polynomial.C).natDegree ≤ 1 := by
    dsimp only [L₁]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hL2_deg : (L₂.map Polynomial.C).natDegree ≤ 1 := by
    dsimp only [L₂]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hL1_map : L₁.map Polynomial.C =
      Polynomial.C (Polynomial.C x₁) + Polynomial.C (Polynomial.C (-v₀)) * Polynomial.X := by
    dsimp only [L₁]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  have hL2_map : L₂.map Polynomial.C =
      Polynomial.C (Polynomial.C x₂) + Polynomial.C (Polynomial.C u₀) * Polynomial.X := by
    dsimp only [L₂]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  have hLHS : hEval n (P.map Polynomial.C) w₁ w₂ =
      Polynomial.C (h ^ n) * ∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (n - i.1) := by
    dsimp only [P]
    rw [Polynomial.map_sum, hEval_sum]
    have hterm : ∀ i : Fin (n + 1),
        hEval n ((Polynomial.C (c i) * L₁ ^ (n - i.1) * L₂ ^ i.1).map Polynomial.C) w₁ w₂ =
          Polynomial.C (h ^ n) * (Polynomial.C (c i) * Polynomial.X ^ (n - i.1)) := by
      intro i
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_pow, mul_assoc, hEval_C_mul]
      have hdeg_a : ((L₁.map Polynomial.C) ^ (n - i.1)).natDegree ≤ n - i.1 :=
        (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (n - i.1) hL1_deg)
      have hdeg_b : ((L₂.map Polynomial.C) ^ i.1).natDegree ≤ i.1 :=
        (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left i.1 hL2_deg)
      have hnk : n - i.1 + i.1 = n := Nat.sub_add_cancel (Nat.le_of_lt_succ i.2)
      have hmul_ev := hEval_mul hdeg_a hdeg_b w₁ w₂
      rw [hnk] at hmul_ev
      rw [hmul_ev, hL1_map, hL2_map, hEval_pow_linear, hEval_pow_linear,
        hw_lin1, hw_lin2, mul_pow]
      have hCpow : Polynomial.C h ^ (n - i.1) * Polynomial.C h ^ i.1 = Polynomial.C (h ^ n) := by
        rw [← pow_add, hnk, map_pow]
      calc Polynomial.C (c i) * (Polynomial.C h ^ (n - i.1) * Polynomial.X ^ (n - i.1) * Polynomial.C h ^ i.1)
          = (Polynomial.C h ^ (n - i.1) * Polynomial.C h ^ i.1) * (Polynomial.C (c i) * Polynomial.X ^ (n - i.1)) := by ring
        _ = Polynomial.C (h ^ n) * (Polynomial.C (c i) * Polynomial.X ^ (n - i.1)) := by rw [hCpow]
    simp_rw [hterm, ← Finset.mul_sum]
  -- Rewrite `hEval n (P.map C) w₁ w₂` using `P.coeff 0 = 0` to factor out `C x₂ * X - C x₁ = -w₂`.
  let Bpoly : R[X] :=
    -∑ j ∈ Finset.range n, Polynomial.C (P.coeff (j + 1)) * w₁ ^ (n - 1 - j) * w₂ ^ j
  have hRHS : hEval n (P.map Polynomial.C) w₁ w₂ =
      (Polynomial.C x₂ * Polynomial.X - Polynomial.C x₁) * Bpoly := by
    unfold hEval
    rw [Finset.sum_range_succ']
    simp only [Polynomial.coeff_map, hP0, map_zero, zero_mul, add_zero]
    have hnegw2 : Polynomial.C x₂ * Polynomial.X - Polynomial.C x₁ = -w₂ := by dsimp only [w₂]; ring
    rw [hnegw2, show (-w₂) * Bpoly = w₂ * (-Bpoly) by ring]
    dsimp only [Bpoly]
    rw [neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show n - (j + 1) = n - 1 - j by omega, pow_succ]
    ring
  have hBpoly_deg : Bpoly.natDegree ≤ n - 1 := by
    dsimp only [Bpoly]
    rw [Polynomial.natDegree_neg]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj => ?_⟩
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hw1_deg : w₁.natDegree ≤ 1 := by
      dsimp only [w₁]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have hw2_deg : w₂.natDegree ≤ 1 := by
      dsimp only [w₂]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    calc (Polynomial.C (P.coeff (j + 1)) * w₁ ^ (n - 1 - j) * w₂ ^ j).natDegree
        ≤ (Polynomial.C (P.coeff (j + 1)) * w₁ ^ (n - 1 - j)).natDegree + (w₂ ^ j).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (w₁ ^ (n - 1 - j)).natDegree + (w₂ ^ j).natDegree :=
          Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
      _ ≤ (n - 1 - j) * w₁.natDegree + j * w₂.natDegree :=
          Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
      _ ≤ (n - 1 - j) * 1 + j * 1 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hw1_deg) (Nat.mul_le_mul_left _ hw2_deg)
      _ = n - 1 := by omega
  have hpoly_eq : (Polynomial.C x₂ * Polynomial.X - Polynomial.C x₁) * Bpoly =
      Polynomial.C (h ^ n) * ∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (n - i.1) :=
    hRHS.symm.trans hLHS
  -- Helper for extracting coefficient `k` of the RHS sum `∑ i : Fin (n+1), C (c i) * X^(n-i)`.
  have hcoeff_sum : ∀ k : ℕ, (hk : k ≤ n) →
      (∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (n - i.1)).coeff k =
        c ⟨n - k, by omega⟩ := by
    intro k hk
    change Polynomial.lcoeff R k (∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (n - i.1)) = _
    rw [map_sum]
    rw [Finset.sum_eq_single (⟨n - k, by omega⟩ : Fin (n + 1))]
    · change (Polynomial.C (c ⟨n - k, by omega⟩) * Polynomial.X ^ (n - (n - k))).coeff k = _
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show n - (n - k) = k by omega,
        ↓reduceIte, mul_one]
    · intro i _ hi
      change (Polynomial.C (c i) * Polynomial.X ^ (n - i.1)).coeff k = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr, mul_zero]
      intro hEq
      have hi_le : i.1 ≤ n := Nat.le_of_lt_succ i.2
      exact absurd (Fin.ext (show i.1 = n - k by omega)) hi
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcoeff_lhs : ∀ k : ℕ,
      ((Polynomial.C x₂ * Polynomial.X - Polynomial.C x₁) * Bpoly).coeff k =
        (if k = 0 then 0 else x₂ * Bpoly.coeff (k - 1)) - x₁ * Bpoly.coeff k := by
    intro k
    rw [sub_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp [Polynomial.coeff_X_mul_zero]
    | succ k => simp [Polynomial.coeff_X_mul]
  let B : Fin n → R := fun i => Bpoly.coeff (n - 1 - i.1)
  refine ⟨B, ?_, ?_, ?_⟩
  · have h := congrArg (fun p : R[X] => p.coeff n) hpoly_eq
    rw [hcoeff_lhs n, if_neg (by omega), Polynomial.coeff_C_mul, hcoeff_sum n le_rfl] at h
    have hBn : Bpoly.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hBn, mul_zero, sub_zero] at h
    have h0eq : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (Nat.sub_self n)
    rw [h0eq] at h
    simpa only [B, Fin.val_zero, Nat.sub_zero] using h
  · intro i hi hin
    have h := congrArg (fun p : R[X] => p.coeff (n - i)) hpoly_eq
    rw [hcoeff_lhs (n - i), if_neg (by omega), Polynomial.coeff_C_mul,
      hcoeff_sum (n - i) (Nat.sub_le n i)] at h
    have hsub1 : n - i - 1 = n - 1 - i := by omega
    have hsub2 : n - i = n - 1 - (i - 1) := by omega
    have hsub3 : n - (n - i) = i := by omega
    rw [hsub1] at h
    simpa only [B, ← hsub2, hsub3] using h
  · have h := congrArg (fun p : R[X] => p.coeff 0) hpoly_eq
    rw [hcoeff_lhs 0, if_pos rfl, zero_sub, Polynomial.coeff_C_mul,
      hcoeff_sum 0 (Nat.zero_le n)] at h
    have h0 : n - 0 = n := Nat.sub_zero n
    have hB0 : B ⟨n - 1, by omega⟩ = Bpoly.coeff 0 := by
      dsimp only [B]; rw [Nat.sub_self]
    rw [hB0, neg_mul]
    simpa only [h0] using h

/-- Inductive coefficient bound on `B : Fin n → 𝓞 K`:
for `‖ι x₁‖ ≤ ‖ι x₂‖` (`x₂ ≠ 0`) and `‖ι (c i)‖ ≤ 2 X`, every `i : Fin n` obeys
`‖ι (B i)‖ ≤ 2 * (i + 1) * ‖ι h‖^n * X / ‖ι x₂‖`. -/
private lemma zero_ideal_B_norm_le {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) {n : ℕ} (hn : 1 ≤ n) {x₁ x₂ h : 𝓞 K}
    (hx₂ : x₂ ≠ 0) (hle : ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖)
    {X : ℝ} (hX : 0 ≤ X)
    {c : Fin (n + 1) → 𝓞 K} (hc : ∀ i, ‖ι (c i : K)‖ ≤ 2 * X)
    {B : Fin n → 𝓞 K}
    (hB0 : x₂ * B ⟨0, by omega⟩ = h ^ n * c 0)
    (hBi : ∀ i : ℕ, (hi : 1 ≤ i) → (hin : i < n) →
      x₂ * B ⟨i, hin⟩ - x₁ * B ⟨i - 1, by omega⟩ = h ^ n * c ⟨i, by omega⟩) :
    ∀ i : Fin n, ‖ι (B i : K)‖ ≤ 2 * ((i.1 : ℝ) + 1) * ‖ι (h : K)‖ ^ n * X / ‖ι (x₂ : K)‖ := by
  have hx₂_pos : 0 < ‖ι (x₂ : K)‖ := by
    refine norm_pos_iff.mpr ?_
    intro h0
    exact hx₂ (NumberField.RingOfIntegers.coe_injective (ι.injective (h0.trans (map_zero _).symm)))
  have hmain : ∀ k : ℕ, (hk : k < n) →
      ‖ι (B ⟨k, hk⟩ : K)‖ ≤ 2 * ((k : ℝ) + 1) * ‖ι (h : K)‖ ^ n * X / ‖ι (x₂ : K)‖ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [le_div_iff₀ hx₂_pos]
      have h1 := congrArg (fun z : 𝓞 K => ‖ι (z : K)‖) hB0
      simp only [map_mul, map_pow, norm_mul, norm_pow] at h1
      calc ‖ι (B ⟨0, hk⟩ : K)‖ * ‖ι (x₂ : K)‖
          = ‖ι (x₂ : K)‖ * ‖ι (B ⟨0, hk⟩ : K)‖ := mul_comm _ _
        _ = ‖ι (h : K)‖ ^ n * ‖ι (c 0 : K)‖ := h1
        _ ≤ ‖ι (h : K)‖ ^ n * (2 * X) := mul_le_mul_of_nonneg_left (hc 0) (by positivity)
        _ = 2 * ((0 : ℕ) + 1 : ℝ) * ‖ι (h : K)‖ ^ n * X := by push_cast; ring
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hstep := ih hk'
      rw [le_div_iff₀ hx₂_pos] at hstep ⊢
      have heq : x₂ * B ⟨k + 1, hk⟩ = h ^ n * c ⟨k + 1, by omega⟩ + x₁ * B ⟨k, hk'⟩ := by
        have h1 := hBi (k + 1) (by omega) hk
        simp only [Nat.add_sub_cancel] at h1
        linear_combination h1
      have h1 := congrArg (fun z : 𝓞 K => ‖ι (z : K)‖) heq
      have htri : ‖ι (x₂ : K)‖ * ‖ι (B ⟨k + 1, hk⟩ : K)‖ ≤
          ‖ι (h : K)‖ ^ n * ‖ι (c ⟨k + 1, by omega⟩ : K)‖ +
            ‖ι (x₁ : K)‖ * ‖ι (B ⟨k, hk'⟩ : K)‖ := by
        calc ‖ι (x₂ : K)‖ * ‖ι (B ⟨k + 1, hk⟩ : K)‖
            = ‖ι ((x₂ * B ⟨k + 1, hk⟩ : 𝓞 K) : K)‖ := by simp [norm_mul]
          _ = ‖ι ((h ^ n * c ⟨k + 1, by omega⟩ : 𝓞 K) : K) +
                ι ((x₁ * B ⟨k, hk'⟩ : 𝓞 K) : K)‖ := by rw [h1]; simp
          _ ≤ ‖ι ((h ^ n * c ⟨k + 1, by omega⟩ : 𝓞 K) : K)‖ +
                ‖ι ((x₁ * B ⟨k, hk'⟩ : 𝓞 K) : K)‖ := norm_add_le _ _
          _ = ‖ι (h : K)‖ ^ n * ‖ι (c ⟨k + 1, by omega⟩ : K)‖ +
                ‖ι (x₁ : K)‖ * ‖ι (B ⟨k, hk'⟩ : K)‖ := by simp [norm_mul, norm_pow]
      have hx1B : ‖ι (x₁ : K)‖ * ‖ι (B ⟨k, hk'⟩ : K)‖ ≤ ‖ι (B ⟨k, hk'⟩ : K)‖ * ‖ι (x₂ : K)‖ := by
        rw [mul_comm ‖ι (B ⟨k, hk'⟩ : K)‖]
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      have hc_bd : ‖ι (h : K)‖ ^ n * ‖ι (c ⟨k + 1, by omega⟩ : K)‖ ≤ ‖ι (h : K)‖ ^ n * (2 * X) :=
        mul_le_mul_of_nonneg_left (hc _) (by positivity)
      calc ‖ι (B ⟨k + 1, hk⟩ : K)‖ * ‖ι (x₂ : K)‖
          = ‖ι (x₂ : K)‖ * ‖ι (B ⟨k + 1, hk⟩ : K)‖ := mul_comm _ _
        _ ≤ ‖ι (h : K)‖ ^ n * (2 * X) + 2 * ((k : ℝ) + 1) * ‖ι (h : K)‖ ^ n * X := by linarith
        _ = 2 * (((k + 1 : ℕ) : ℝ) + 1) * ‖ι (h : K)‖ ^ n * X := by push_cast; ring
  intro i
  exact hmain i.1 i.2

/-- For fixed `(x₁, x₂, F₀)` with `h ≠ 0`, the quotient tuple `B : Fin n → 𝓞 K` uniquely determines `F`. -/
private lemma zero_ideal_B_injective {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 1 ≤ n)
    {x₁ x₂ h : R} (hh : h ≠ 0) (F₀ F₁ F₂ : Fin (n + 1) → R) {B : Fin n → R}
    (h10 : x₂ * B ⟨0, by omega⟩ = h ^ n * (F₁ 0 - F₀ 0))
    (h1i : ∀ i : ℕ, (hi : 1 ≤ i) → (hin : i < n) →
      x₂ * B ⟨i, hin⟩ - x₁ * B ⟨i - 1, by omega⟩ = h ^ n * (F₁ ⟨i, by omega⟩ - F₀ ⟨i, by omega⟩))
    (h1n : -x₁ * B ⟨n - 1, by omega⟩ = h ^ n * (F₁ ⟨n, Nat.lt_succ_self n⟩ - F₀ ⟨n, Nat.lt_succ_self n⟩))
    (h20 : x₂ * B ⟨0, by omega⟩ = h ^ n * (F₂ 0 - F₀ 0))
    (h2i : ∀ i : ℕ, (hi : 1 ≤ i) → (hin : i < n) →
      x₂ * B ⟨i, hin⟩ - x₁ * B ⟨i - 1, by omega⟩ = h ^ n * (F₂ ⟨i, by omega⟩ - F₀ ⟨i, by omega⟩))
    (h2n : -x₁ * B ⟨n - 1, by omega⟩ = h ^ n * (F₂ ⟨n, Nat.lt_succ_self n⟩ - F₀ ⟨n, Nat.lt_succ_self n⟩)) :
    F₁ = F₂ := by
  have hhn : h ^ n ≠ 0 := pow_ne_zero n hh
  funext j
  by_cases hj0 : j.1 = 0
  · have hj : j = 0 := Fin.ext hj0
    rw [hj]
    have heq : h ^ n * (F₁ 0 - F₀ 0) = h ^ n * (F₂ 0 - F₀ 0) := h10.symm.trans h20
    have hsub := mul_left_cancel₀ hhn heq
    linear_combination hsub
  · by_cases hjn : j.1 < n
    · have hj : j = ⟨j.1, by omega⟩ := rfl
      rw [hj]
      have heq : h ^ n * (F₁ ⟨j.1, by omega⟩ - F₀ ⟨j.1, by omega⟩) =
          h ^ n * (F₂ ⟨j.1, by omega⟩ - F₀ ⟨j.1, by omega⟩) :=
        (h1i j.1 (by omega) hjn).symm.trans (h2i j.1 (by omega) hjn)
      have hsub := mul_left_cancel₀ hhn heq
      linear_combination hsub
    · have hj : j = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        change j.1 = n
        have hjlt : j.1 < n + 1 := j.2
        have hjge : n ≤ j.1 := not_lt.mp hjn
        omega
      rw [hj]
      have heq : h ^ n * (F₁ ⟨n, Nat.lt_succ_self n⟩ - F₀ ⟨n, Nat.lt_succ_self n⟩) =
          h ^ n * (F₂ ⟨n, Nat.lt_succ_self n⟩ - F₀ ⟨n, Nat.lt_succ_self n⟩) :=
        h1n.symm.trans h2n
      have hsub := mul_left_cancel₀ hhn heq
      linear_combination hsub

/-- Swap involution `F(X, Y) ↦ F(Y, X)` on binary forms of degree `n`. -/
private def swapForm {R : Type*} {n : ℕ} (F : Fin (n + 1) → R) : Fin (n + 1) → R :=
  fun i => F ⟨n - i.1, by omega⟩

private lemma swapForm_invol {R : Type*} {n : ℕ} (F : Fin (n + 1) → R) :
    swapForm (swapForm F) = F := by
  funext i
  dsimp only [swapForm]
  congr 1; apply Fin.ext; dsimp; omega

private lemma swapForm_mem_formsSet {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) {n : ℕ} {X : ℝ} {F : Fin (n + 1) → 𝓞 K} (hF : F ∈ formsSet ι n X) :
    swapForm F ∈ formsSet ι n X := by
  simp only [formsSet, formHeight, Set.mem_setOf_eq, Finset.sup'_le_iff, Finset.mem_univ,
    forall_const] at hF ⊢
  intro i; exact hF ⟨n - i.1, by omega⟩

private lemma evalForm_swapForm {R : Type*} [CommRing R] {n : ℕ}
    (F : Fin (n + 1) → R) (x y : R) :
    evalForm (swapForm F) y x = evalForm F x y := by
  unfold evalForm swapForm
  let e : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := fun i => ⟨n - i.1, by omega⟩
      invFun := fun i => ⟨n - i.1, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  refine Fintype.sum_equiv e _ _ fun i => ?_
  dsimp only [e]
  have hsub : n - (n - i.1) = i.1 := by have := i.2; omega
  change F ⟨n - i.1, _⟩ * y ^ (n - i.1) * x ^ i.1 =
    F ⟨n - i.1, _⟩ * x ^ (n - (n - i.1)) * y ^ (n - i.1)
  rw [hsub]
  ring

/-! ## Section 2: Proposition 3.1 (Small and Medium Solution Bounds) -/

/-- Section 3, Proposition 3.1(1): for `n ≥ 3`, `h ≠ 0`, `X ≥ 1`, and
`R₀ := 2 n |h|^n X`, for every `1 ≤ R_* ≤ R₀`, at most `C₁ * R_*^(-d*(n-2)) * X^(d*n)` forms
`F ∈ ℱ_n(X)` admit a solution `(x₁, x₂)` with `R_* ≤ max |x₁| |x₂| ≤ R₀`. -/
theorem prop_3_1_small {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {n : ℕ} (hn : 3 ≤ n) {h : 𝓞 K} (hh : h ≠ 0) :
    let d := Module.finrank ℚ K
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (X Rstar : ℝ), 1 ≤ X → 1 ≤ Rstar →
      let R₀ : ℝ := 2 * (n : ℝ) * ‖ι (h : K)‖ ^ n * X
      Rstar ≤ R₀ →
      let S : Set (Fin (n + 1) → 𝓞 K) :=
        {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
          Rstar ≤ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ∧ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ R₀}
      S.Finite ∧ (S.ncard : ℝ) ≤ C₁ * Rstar ^ (-((d * (n - 2) : ℕ) : ℝ)) * X ^ (d * n) := by
  classical
  intro d
  have hd_pos : 0 < d := finrank_pos_of_isQOrIQ hK
  have hh_ge1 : 1 ≤ ‖ι (h : K)‖ := one_le_norm_of_ne_zero hK ι hh
  let C_R : ℝ := 2 * (n : ℝ) * ‖ι (h : K)‖ ^ n
  have hCR_ge1 : 1 ≤ C_R := by
    dsimp only [C_R]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h2 : (1 : ℝ) ≤ ‖ι (h : K)‖ ^ n := one_le_pow₀ hh_ge1
    nlinarith
  let α : ℕ := d * (n - 2)
  have hα_pos : 1 ≤ α := Nat.mul_pos hd_pos (by omega)
  let C₁ : ℝ := 4 * (3 : ℝ) ^ (d * (n + 2)) * (2 : ℝ) ^ (2 * d + α) * C_R ^ (d * n)
  refine ⟨C₁, by positivity, ?_⟩
  intro X Rstar hX hRstar R₀ hRstar_le S
  have hS_fin : S.Finite := (formsSet_finite hK ι n X).subset fun _ hF => hF.1
  refine ⟨hS_fin, ?_⟩
  -- Restrict to `S_ord` where `‖ι x₁‖ ≤ ‖ι x₂‖` (so `max = ‖ι x₂‖`), paying a factor of `2`.
  let S_ord : Set (Fin (n + 1) → 𝓞 K) :=
    {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
      ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧ Rstar ≤ ‖ι (x₂ : K)‖ ∧ ‖ι (x₂ : K)‖ ≤ R₀}
  have hSord_fin : S_ord.Finite := (formsSet_finite hK ι n X).subset fun _ hF => hF.1
  have hS_sub : S ⊆ S_ord ∪ swapForm '' S_ord := by
    intro F hF
    rcases hF.2 with ⟨x₁, x₂, heval, hge, hle⟩
    by_cases h12 : ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖
    · left
      rw [max_eq_right h12] at hge hle
      exact ⟨hF.1, x₁, x₂, heval, h12, hge, hle⟩
    · right; push Not at h12
      rw [max_eq_left (le_of_lt h12)] at hge hle
      refine ⟨swapForm F, ⟨swapForm_mem_formsSet ι hF.1, x₂, x₁, ?_, le_of_lt h12, hge, hle⟩,
        swapForm_invol F⟩
      rw [evalForm_swapForm]; exact heval
  have hS_le_2 : (S.ncard : ℝ) ≤ 2 * (S_ord.ncard : ℝ) := by
    have h1 : S.ncard ≤ (S_ord ∪ swapForm '' S_ord).ncard :=
      Set.ncard_le_ncard hS_sub (hSord_fin.union (hSord_fin.image swapForm))
    have h2 : (S_ord ∪ swapForm '' S_ord).ncard ≤ S_ord.ncard + (swapForm '' S_ord).ncard :=
      Set.ncard_union_le _ _
    have h3 : (swapForm '' S_ord).ncard ≤ S_ord.ncard := Set.ncard_image_le hSord_fin
    have h4 : S.ncard ≤ 2 * S_ord.ncard := by omega
    exact_mod_cast h4
  -- Partition `S_ord` into dyadic shells `2^k ≤ ‖ι x₂‖ < 2^(k+1)` for `k₀ ≤ k ≤ K`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR₀_ge1 : 1 ≤ R₀ := by
    dsimp only [R₀]
    exact le_trans hRstar hRstar_le
  let k₀ : ℕ := Nat.floor (Real.log Rstar / Real.log 2)
  let Kmax : ℕ := Nat.floor (Real.log R₀ / Real.log 2)
  have hk₀_le_K : k₀ ≤ Kmax :=
    Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) hRstar_le) (le_of_lt hlog2_pos))
  let Shell : ℕ → Set (Fin (n + 1) → 𝓞 K) := fun k =>
    {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
      ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧ (2 : ℝ) ^ k ≤ ‖ι (x₂ : K)‖ ∧ ‖ι (x₂ : K)‖ < (2 : ℝ) ^ (k + 1)}
  have hShell_fin : ∀ k, (Shell k).Finite := fun k =>
    (formsSet_finite hK ι n X).subset fun _ hF => hF.1
  have hSord_sub : S_ord ⊆ ⋃ k ∈ Finset.Icc k₀ Kmax, Shell k := by
    intro F hF
    rcases hF.2 with ⟨x₁, x₂, heval, h12, hge, hle⟩
    have hx2_ge1 : 1 ≤ ‖ι (x₂ : K)‖ := le_trans hRstar hge
    let k : ℕ := Nat.floor (Real.log ‖ι (x₂ : K)‖ / Real.log 2)
    have hk_ge : k₀ ≤ k :=
      Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) hge) (le_of_lt hlog2_pos))
    have hk_le : k ≤ Kmax :=
      Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) hle) (le_of_lt hlog2_pos))
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, hF.1, x₁, x₂, heval, h12, ?_, ?_⟩
    · have hnn : 0 ≤ Real.log ‖ι (x₂ : K)‖ / Real.log 2 :=
        div_nonneg (Real.log_nonneg hx2_ge1) (le_of_lt hlog2_pos)
      have h1 : (k : ℝ) * Real.log 2 ≤ Real.log ‖ι (x₂ : K)‖ :=
        (le_div_iff₀ hlog2_pos).mp (Nat.floor_le hnn)
      rw [← Real.rpow_natCast 2 k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc Real.exp (Real.log 2 * (k : ℝ))
          ≤ Real.exp (Real.log ‖ι (x₂ : K)‖) := Real.exp_le_exp.mpr (by linarith)
        _ = ‖ι (x₂ : K)‖ := Real.exp_log (by linarith)
    · have h1 : Real.log ‖ι (x₂ : K)‖ < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        have := Nat.lt_floor_add_one (Real.log ‖ι (x₂ : K)‖ / Real.log 2)
        push_cast; exact (div_lt_iff₀ hlog2_pos).mp this
      rw [← Real.rpow_natCast 2 (k + 1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc ‖ι (x₂ : K)‖
          = Real.exp (Real.log ‖ι (x₂ : K)‖) := (Real.exp_log (by linarith)).symm
        _ < Real.exp (Real.log 2 * ((k + 1 : ℕ) : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
  -- Bound each shell `k ∈ Icc k₀ Kmax` via `zero_ideal_diff_factorization`.
  have hShell_bd : ∀ k ∈ Finset.Icc k₀ Kmax,
      ((Shell k).ncard : ℝ) ≤
        (3 : ℝ) ^ (d * (n + 2)) * (2 : ℝ) ^ (2 * d) * R₀ ^ (d * n) * ((2 : ℝ) ^ (-(α : ℝ))) ^ k := by
    intro k hk
    have hk_le : k ≤ Kmax := (Finset.mem_Icc.mp hk).2
    have h2k_le_R₀ : (2 : ℝ) ^ k ≤ R₀ := by
      have hnn : 0 ≤ Real.log R₀ / Real.log 2 :=
        div_nonneg (Real.log_nonneg hR₀_ge1) (le_of_lt hlog2_pos)
      have h1 : (k : ℝ) ≤ Real.log R₀ / Real.log 2 :=
        le_trans (Nat.cast_le.mpr hk_le) (Nat.floor_le hnn)
      have h2 : (k : ℝ) * Real.log 2 ≤ Real.log R₀ := (le_div_iff₀ hlog2_pos).mp h1
      rw [← Real.rpow_natCast 2 k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc Real.exp (Real.log 2 * (k : ℝ))
          ≤ Real.exp (Real.log R₀) := Real.exp_le_exp.mpr (by linarith)
        _ = R₀ := Real.exp_log (by linarith)
    let ShFin := (hShell_fin k).toFinset
    -- Map each `F ∈ ShFin` to a witness `(x₁, x₂)` in `Pairs_k`.
    have hex_pair : ∀ F : {F // F ∈ ShFin}, ∃ x₁ x₂ : 𝓞 K, evalForm F.1 x₁ x₂ = h ∧
        ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧ (2 : ℝ) ^ k ≤ ‖ι (x₂ : K)‖ ∧ ‖ι (x₂ : K)‖ < (2 : ℝ) ^ (k + 1) :=
      fun F => ((hShell_fin k).mem_toFinset.mp F.2).2
    choose x1of x2of hx_spec using hex_pair
    let Pairs := ShFin.attach.image (fun F => (x1of F, x2of F))
    have hPairs_sub : (Pairs : Set (𝓞 K × 𝓞 K)) ⊆
        ballSet ι ((2 : ℝ) ^ (k + 1)) ×ˢ ballSet ι ((2 : ℝ) ^ (k + 1)) := by
      intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨F, _, rfl⟩
      have hs := hx_spec F
      exact ⟨le_of_lt (lt_of_le_of_lt hs.2.1 hs.2.2.2), le_of_lt hs.2.2.2⟩
    have hPairs_card : (Pairs.card : ℝ) ≤ (3 * (2 : ℝ) ^ (k + 1)) ^ (2 * d) := by
      have hBfin := ballSet_finite hK ι ((2 : ℝ) ^ (k + 1))
      have hnc : Pairs.card ≤ (ballSet ι ((2 : ℝ) ^ (k + 1))).ncard ^ 2 := by
        rw [← Set.ncard_coe_finset, sq, ← Set.ncard_prod]
        exact Set.ncard_le_ncard hPairs_sub (hBfin.prod hBfin)
      have hB_le := ballCount_le_three_pow hK ι (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k + 1))
      calc (Pairs.card : ℝ)
          ≤ ((ballSet ι ((2 : ℝ) ^ (k + 1))).ncard : ℝ) ^ 2 := by exact_mod_cast hnc
        _ ≤ ((3 * (2 : ℝ) ^ (k + 1)) ^ d) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 2
        _ = (3 * (2 : ℝ) ^ (k + 1)) ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
    -- For each `p ∈ Pairs`, the fiber of `F` maps injectively into `Fin n → ballSet ι (R₀ / 2^k)`.
    have hfib_le : ∀ p ∈ Pairs,
        ((ShFin.attach.filter (fun F => (x1of F, x2of F) = p)).card : ℝ) ≤
          (3 * (R₀ / (2 : ℝ) ^ k)) ^ (d * n) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨F₀, _, rfl⟩
      let x₁ := x1of F₀
      let x₂ := x2of F₀
      have hF₀_mem : F₀.1 ∈ formsSet ι n X := ((hShell_fin k).mem_toFinset.mp F₀.2).1
      have hF₀_spec := hx_spec F₀
      have hx₂_ne : x₂ ≠ 0 := by
        intro h0
        have h1 : (2 : ℝ) ^ k ≤ ‖ι (x₂ : K)‖ := hF₀_spec.2.2.1
        rw [h0] at h1; simp only [map_zero, norm_zero] at h1
        have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        linarith
      let Fib := ShFin.attach.filter (fun F => (x1of F, x2of F) = (x₁, x₂))
      have hexB : ∀ F : {F // F ∈ Fib},
          ∃ B : Fin n → 𝓞 K,
            (∀ i, B i ∈ ballSet ι (R₀ / (2 : ℝ) ^ k)) ∧
            x₂ * B ⟨0, by omega⟩ = h ^ n * (F.1.1 0 - F₀.1 0) ∧
            (∀ i : ℕ, (hi : 1 ≤ i) → (hin : i < n) →
              x₂ * B ⟨i, hin⟩ - x₁ * B ⟨i - 1, by omega⟩ =
                h ^ n * (F.1.1 ⟨i, by omega⟩ - F₀.1 ⟨i, by omega⟩)) ∧
            -x₁ * B ⟨n - 1, by omega⟩ =
              h ^ n * (F.1.1 ⟨n, Nat.lt_succ_self n⟩ - F₀.1 ⟨n, Nat.lt_succ_self n⟩) := by
        intro F
        have hF_mem : F.1.1 ∈ formsSet ι n X := ((hShell_fin k).mem_toFinset.mp F.1.2).1
        have hpair_eq := (Finset.mem_filter.mp F.2).2
        have hF_eval : evalForm F.1.1 x₁ x₂ = h := by
          have h1 := (hx_spec F.1).1
          rw [Prod.mk.injEq] at hpair_eq
          rwa [hpair_eq.1, hpair_eq.2] at h1
        obtain ⟨B, hB0, hBi, hBn⟩ :=
          zero_ideal_diff_factorization (by omega : 1 ≤ n) x₁ x₂ h F₀.1 F.1.1 hF₀_spec.1 hF_eval
        refine ⟨B, ?_, hB0, hBi, hBn⟩
        intro i
        have hc_le : ∀ j : Fin (n + 1), ‖ι ((F.1.1 j - F₀.1 j : 𝓞 K) : K)‖ ≤ 2 * X := by
          intro j
          have hj1 : ‖ι (F.1.1 j : K)‖ ≤ X :=
            (Finset.le_sup' (f := fun m : Fin (n + 1) => ‖ι (F.1.1 m : K)‖) (Finset.mem_univ j)).trans hF_mem
          have hj0 : ‖ι (F₀.1 j : K)‖ ≤ X :=
            (Finset.le_sup' (f := fun m : Fin (n + 1) => ‖ι (F₀.1 m : K)‖) (Finset.mem_univ j)).trans hF₀_mem
          calc ‖ι ((F.1.1 j - F₀.1 j : 𝓞 K) : K)‖
              = ‖ι (F.1.1 j : K) - ι (F₀.1 j : K)‖ := by simp
            _ ≤ ‖ι (F.1.1 j : K)‖ + ‖ι (F₀.1 j : K)‖ := norm_sub_le _ _
            _ ≤ 2 * X := by linarith
        have hBi_bd := zero_ideal_B_norm_le ι (by omega) hx₂_ne hF₀_spec.2.1 (by linarith) hc_le hB0 hBi i
        have hi_le : ((i.1 : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (show i.1 + 1 ≤ n by omega)
        calc ‖ι (B i : K)‖
            ≤ 2 * ((i.1 : ℝ) + 1) * ‖ι (h : K)‖ ^ n * X / ‖ι (x₂ : K)‖ := hBi_bd
          _ ≤ 2 * (n : ℝ) * ‖ι (h : K)‖ ^ n * X / ‖ι (x₂ : K)‖ := by
              refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
              have : 0 ≤ ‖ι (h : K)‖ ^ n * X := by positivity
              nlinarith
          _ = R₀ / ‖ι (x₂ : K)‖ := rfl
          _ ≤ R₀ / (2 : ℝ) ^ k :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) hF₀_spec.2.2.1
      choose Bof hBof using hexB
      have hinj : Function.Injective Bof := by
        intro F₁ F₂ hEq
        have hF12 : F₁.1.1 = F₂.1.1 :=
          zero_ideal_B_injective (by omega : 1 ≤ n) hh F₀.1 F₁.1.1 F₂.1.1
            (hBof F₁).2.1 (hBof F₁).2.2.1 (hBof F₁).2.2.2
            (hEq.symm ▸ (hBof F₂).2.1) (hEq.symm ▸ (hBof F₂).2.2.1) (hEq.symm ▸ (hBof F₂).2.2.2)
        exact Subtype.ext (Subtype.ext hF12)
      let BTarget := Set.univ.pi (fun _ : Fin n => ballSet ι (R₀ / (2 : ℝ) ^ k))
      have hBfin := ballSet_finite hK ι (R₀ / (2 : ℝ) ^ k)
      have hTfin : BTarget.Finite := Set.Finite.pi fun _ => hBfin
      have hTcard : BTarget.ncard = (ballSet ι (R₀ / (2 : ℝ) ^ k)).ncard ^ n := by
        have hset : BTarget = ((Fintype.piFinset (fun _ : Fin n => hBfin.toFinset) :
            Finset (Fin n → 𝓞 K)) : Set (Fin n → 𝓞 K)) := by
          ext g; simp [BTarget]
        rw [hset, Set.ncard_coe_finset, Fintype.card_piFinset_const, ← Set.ncard_coe_finset,
          Set.Finite.coe_toFinset]
      have hsub_T : (Fib.attach.image Bof : Set (Fin n → 𝓞 K)) ⊆ BTarget := by
        intro g hg
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨F, _, rfl⟩
        intro i _; exact (hBof F).1 i
      have hFib_nc : Fib.card ≤ (ballSet ι (R₀ / (2 : ℝ) ^ k)).ncard ^ n := by
        calc Fib.card = Fib.attach.card := (Finset.card_attach).symm
          _ = (Fib.attach.image Bof).card := (Finset.card_image_of_injective _ hinj).symm
          _ = ((Fib.attach.image Bof : Set (Fin n → 𝓞 K))).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ BTarget.ncard := Set.ncard_le_ncard hsub_T hTfin
          _ = (ballSet ι (R₀ / (2 : ℝ) ^ k)).ncard ^ n := hTcard
      have hRdiv_ge1 : 1 ≤ R₀ / (2 : ℝ) ^ k := (one_le_div (by positivity)).mpr h2k_le_R₀
      have hB_le := ballCount_le_three_pow hK ι hRdiv_ge1
      calc (Fib.card : ℝ)
          ≤ ((ballSet ι (R₀ / (2 : ℝ) ^ k)).ncard : ℝ) ^ n := by exact_mod_cast hFib_nc
        _ ≤ ((3 * (R₀ / (2 : ℝ) ^ k)) ^ d) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le n
        _ = (3 * (R₀ / (2 : ℝ) ^ k)) ^ (d * n) := by rw [← pow_mul]
    have hSh_le : ((Shell k).ncard : ℝ) ≤
        (3 * (2 : ℝ) ^ (k + 1)) ^ (2 * d) * (3 * (R₀ / (2 : ℝ) ^ k)) ^ (d * n) := by
      have h1 : (Shell k).ncard = ShFin.attach.card := by
        rw [Finset.card_attach, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have h2 : ShFin.attach.card =
          ∑ p ∈ Pairs, (ShFin.attach.filter (fun F => (x1of F, x2of F) = p)).card :=
        Finset.card_eq_sum_card_fiberwise fun F hF => Finset.mem_image_of_mem _ hF
      have h3 : ((Shell k).ncard : ℝ) =
          ∑ p ∈ Pairs, ((ShFin.attach.filter (fun F => (x1of F, x2of F) = p)).card : ℝ) := by
        rw [h1, h2, Nat.cast_sum]
      calc ((Shell k).ncard : ℝ)
          ≤ ∑ _p ∈ Pairs, (3 * (R₀ / (2 : ℝ) ^ k)) ^ (d * n) := by
            rw [h3]; exact Finset.sum_le_sum hfib_le
        _ = (Pairs.card : ℝ) * (3 * (R₀ / (2 : ℝ) ^ k)) ^ (d * n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (2 : ℝ) ^ (k + 1)) ^ (2 * d) * (3 * (R₀ / (2 : ℝ) ^ k)) ^ (d * n) :=
            mul_le_mul_of_nonneg_right hPairs_card (by positivity)
    -- Simplify powers of `3`, `2`, and `R₀`!
    refine hSh_le.trans (le_of_eq ?_)
    have hpow2 : ((2 : ℝ) ^ (k + 1)) ^ (2 * d) / ((2 : ℝ) ^ k) ^ (d * n) =
        (2 : ℝ) ^ (2 * d) * ((2 : ℝ) ^ (-(α : ℝ))) ^ k := by
      rw [pow_succ', mul_pow, mul_div_assoc]
      congr 1
      have h1 : ((2 : ℝ) ^ k) ^ (2 * d) = (2 : ℝ) ^ (k * (2 * d)) := (pow_mul _ _ _).symm
      have h2 : ((2 : ℝ) ^ k) ^ (d * n) = (2 : ℝ) ^ (k * (d * n)) := (pow_mul _ _ _).symm
      rw [h1, h2, ← Real.rpow_natCast 2 (k * (2 * d)), ← Real.rpow_natCast 2 (k * (d * n)),
        ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast ((2 : ℝ) ^ (-(α : ℝ))) k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      have hα_eq : (α : ℝ) = (d : ℝ) * (n : ℝ) - 2 * (d : ℝ) := by
        dsimp only [α]
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]; ring
      push_cast; rw [hα_eq]; ring
    rw [mul_pow, mul_pow, div_pow]
    calc (3 : ℝ) ^ (2 * d) * ((2 : ℝ) ^ (k + 1)) ^ (2 * d) *
          ((3 : ℝ) ^ (d * n) * (R₀ ^ (d * n) / ((2 : ℝ) ^ k) ^ (d * n)))
        = ((3 : ℝ) ^ (2 * d) * (3 : ℝ) ^ (d * n)) * R₀ ^ (d * n) *
            (((2 : ℝ) ^ (k + 1)) ^ (2 * d) / ((2 : ℝ) ^ k) ^ (d * n)) := by ring
      _ = (3 : ℝ) ^ (d * (n + 2)) * R₀ ^ (d * n) * ((2 : ℝ) ^ (2 * d) * ((2 : ℝ) ^ (-(α : ℝ))) ^ k) := by
          rw [← pow_add, show 2 * d + d * n = d * (n + 2) by ring, hpow2]
      _ = (3 : ℝ) ^ (d * (n + 2)) * (2 : ℝ) ^ (2 * d) * R₀ ^ (d * n) * ((2 : ℝ) ^ (-(α : ℝ))) ^ k := by ring
  -- Sum over `k ∈ Icc k₀ Kmax` using geometric series with ratio `r = 2^(-α) ≤ 1/2`.
  let r : ℝ := (2 : ℝ) ^ (-(α : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_le_half : r ≤ 1 / 2 := by
    dsimp only [r]
    rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα_pos
      linarith)
  have hgeom : ∑ k ∈ Finset.Icc k₀ Kmax, r ^ k ≤ 2 * r ^ k₀ := by
    have h1 : (1 - r) * ∑ k ∈ Finset.Icc k₀ Kmax, r ^ k = r ^ k₀ - r ^ (Kmax + 1) := by
      have hsub : ∀ m : ℕ, (1 - r) * ∑ k ∈ Finset.Icc k₀ (k₀ + m), r ^ k = r ^ k₀ - r ^ (k₀ + m + 1) := by
        intro m
        induction m with
        | zero => simp [pow_succ]; ring
        | succ m ih =>
          rw [show k₀ + (m + 1) = (k₀ + m) + 1 by omega,
            Finset.sum_Icc_succ_top (by omega : k₀ ≤ k₀ + m + 1), mul_add, ih]
          rw [pow_succ]; ring
      have := hsub (Kmax - k₀)
      rwa [Nat.add_sub_of_le hk₀_le_K] at this
    have h2 : (1 - r) * ∑ k ∈ Finset.Icc k₀ Kmax, r ^ k ≤ r ^ k₀ := by
      rw [h1]; linarith [pow_nonneg (le_of_lt hr_pos) (Kmax + 1)]
    have h1r : (1 : ℝ) / 2 ≤ 1 - r := by linarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc k₀ Kmax, r ^ k :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt hr_pos) _
    nlinarith
  have hrk₀_le : r ^ k₀ ≤ (2 : ℝ) ^ α * Rstar ^ (-(α : ℝ)) := by
    have hlt : Rstar < (2 : ℝ) ^ (k₀ + 1) := by
      have h1 : Real.log Rstar < ((k₀ + 1 : ℕ) : ℝ) * Real.log 2 := by
        have := Nat.lt_floor_add_one (Real.log Rstar / Real.log 2)
        push_cast; exact (div_lt_iff₀ hlog2_pos).mp this
      rw [← Real.rpow_natCast 2 (k₀ + 1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc Rstar = Real.exp (Real.log Rstar) := (Real.exp_log (by linarith)).symm
        _ < Real.exp (Real.log 2 * ((k₀ + 1 : ℕ) : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
    have hdiv : Rstar / 2 ≤ (2 : ℝ) ^ k₀ := by
      rw [pow_succ] at hlt; linarith
    have hpow : ((2 : ℝ) ^ k₀) ^ (-(α : ℝ)) ≤ (Rstar / 2) ^ (-(α : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hdiv (neg_nonpos.mpr (Nat.cast_nonneg α))
    have hL : r ^ k₀ = ((2 : ℝ) ^ k₀) ^ (-(α : ℝ)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(α : ℝ))) k₀, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast 2 k₀, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have hR : (Rstar / 2) ^ (-(α : ℝ)) = (2 : ℝ) ^ α * Rstar ^ (-(α : ℝ)) := by
      rw [Real.div_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, Real.rpow_natCast, mul_comm]
    rw [hL, ← hR]; exact hpow
  -- Union bound over `k ∈ Icc k₀ Kmax`:
  have hSord_card : (S_ord.ncard : ℝ) ≤ ∑ k ∈ Finset.Icc k₀ Kmax, ((Shell k).ncard : ℝ) := by
    have h1 : S_ord.ncard ≤ (⋃ k ∈ Finset.Icc k₀ Kmax, Shell k).ncard :=
      Set.ncard_le_ncard hSord_sub ((Finset.Icc k₀ Kmax).finite_toSet.biUnion fun k _ => hShell_fin k)
    have hbi_eq : (⋃ k ∈ Finset.Icc k₀ Kmax, Shell k) =
        (((Finset.Icc k₀ Kmax).biUnion fun k => (hShell_fin k).toFinset) : Set (Fin (n + 1) → 𝓞 K)) := by
      ext F; simp
    have h2 : (⋃ k ∈ Finset.Icc k₀ Kmax, Shell k).ncard ≤ ∑ k ∈ Finset.Icc k₀ Kmax, (Shell k).ncard := by
      rw [hbi_eq, Set.ncard_coe_finset]
      calc ((Finset.Icc k₀ Kmax).biUnion fun k => (hShell_fin k).toFinset).card
          ≤ ∑ k ∈ Finset.Icc k₀ Kmax, (hShell_fin k).toFinset.card := Finset.card_biUnion_le
        _ = ∑ k ∈ Finset.Icc k₀ Kmax, (Shell k).ncard := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact_mod_cast (h1.trans h2)
  have hR₀_pow : R₀ ^ (d * n) = C_R ^ (d * n) * X ^ (d * n) := by
    dsimp only [R₀, C_R]; rw [mul_pow]
  calc (S.ncard : ℝ)
      ≤ 2 * (S_ord.ncard : ℝ) := hS_le_2
    _ ≤ 2 * ∑ k ∈ Finset.Icc k₀ Kmax, ((Shell k).ncard : ℝ) :=
        mul_le_mul_of_nonneg_left hSord_card (by norm_num)
    _ ≤ 2 * ∑ k ∈ Finset.Icc k₀ Kmax,
          ((3 : ℝ) ^ (d * (n + 2)) * (2 : ℝ) ^ (2 * d) * R₀ ^ (d * n) * r ^ k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hShell_bd) (by norm_num)
    _ = 2 * ((3 : ℝ) ^ (d * (n + 2)) * (2 : ℝ) ^ (2 * d) * R₀ ^ (d * n)) *
          ∑ k ∈ Finset.Icc k₀ Kmax, r ^ k := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 2 * ((3 : ℝ) ^ (d * (n + 2)) * (2 : ℝ) ^ (2 * d) * R₀ ^ (d * n)) * (2 * r ^ k₀) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 2 * ((3 : ℝ) ^ (d * (n + 2)) * (2 : ℝ) ^ (2 * d) * R₀ ^ (d * n)) *
          (2 * ((2 : ℝ) ^ α * Rstar ^ (-(α : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrk₀_le (by norm_num)) (by positivity)
    _ = C₁ * Rstar ^ (-((d * (n - 2) : ℕ) : ℝ)) * X ^ (d * n) := by
        rw [hR₀_pow]; dsimp only [C₁, α]; rw [pow_add]; ring

/-- Section 3, Proposition 3.1(2): for `n ≥ 3`, `h ≠ 0`, `ε > 0`, `X ≥ 1`, and
`Y > R₀ := 2 n |h|^n X`, at most `C₂ * X^d * Y^d * (X * Y^n)^ε` forms `F ∈ ℱ_n(X)` admit a
solution `(x₁, x₂)` with `R₀ < max |x₁| |x₂| ≤ Y`. -/
theorem prop_3_1_medium {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {n : ℕ} (hn : 3 ≤ n) {h : 𝓞 K} (hh : h ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    let d := Module.finrank ℚ K
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
      let R₀ : ℝ := 2 * (n : ℝ) * ‖ι (h : K)‖ ^ n * X
      let S : Set (Fin (n + 1) → 𝓞 K) :=
        {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
          R₀ < max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ∧ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ Y}
      S.Finite ∧ (S.ncard : ℝ) ≤ C₂ * X ^ d * Y ^ d * (X * Y ^ n) ^ ε := by
  classical
  intro d
  have hd_pos : 0 < d := finrank_pos_of_isQOrIQ hK
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hh_ge1 : 1 ≤ ‖ι (h : K)‖ := one_le_norm_of_ne_zero hK ι hh
  obtain ⟨C_τ, hCτ_pos, hτ⟩ := tauIdeal_bound hK ι (show 0 < ε / (d : ℝ) by positivity)
  let C_M : ℝ := 1 + ‖ι (h : K)‖
  let C₂ : ℝ := 2 * ((3 * ‖ι (h : K)‖) ^ d * (3 : ℝ) ^ d +
    (3 : ℝ) ^ (3 * d) * C_τ * C_M ^ ε)
  refine ⟨C₂, by positivity, ?_⟩
  intro X Y hX hY R₀ S
  have hS_fin : S.Finite := (formsSet_finite hK ι n X).subset fun _ hF => hF.1
  refine ⟨hS_fin, ?_⟩
  -- Restrict to `S_ord` with `‖ι x₁‖ ≤ ‖ι x₂‖` and `R₀ < ‖ι x₂‖ ≤ Y` (factor of `2`).
  let S_ord : Set (Fin (n + 1) → 𝓞 K) :=
    {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
      ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧ R₀ < ‖ι (x₂ : K)‖ ∧ ‖ι (x₂ : K)‖ ≤ Y}
  have hSord_fin : S_ord.Finite := (formsSet_finite hK ι n X).subset fun _ hF => hF.1
  have hS_sub : S ⊆ S_ord ∪ swapForm '' S_ord := by
    intro F hF
    rcases hF.2 with ⟨x₁, x₂, heval, hgt, hle⟩
    by_cases h12 : ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖
    · left
      rw [max_eq_right h12] at hgt hle
      exact ⟨hF.1, x₁, x₂, heval, h12, hgt, hle⟩
    · right; push Not at h12
      rw [max_eq_left (le_of_lt h12)] at hgt hle
      refine ⟨swapForm F, ⟨swapForm_mem_formsSet ι hF.1, x₂, x₁, ?_, le_of_lt h12, hgt, hle⟩,
        swapForm_invol F⟩
      rw [evalForm_swapForm]; exact heval
  have hS_le_2 : (S.ncard : ℝ) ≤ 2 * (S_ord.ncard : ℝ) := by
    have h1 := Set.ncard_le_ncard hS_sub (hSord_fin.union (hSord_fin.image swapForm))
    have h2 := Set.ncard_union_le S_ord (swapForm '' S_ord)
    have h3 : (swapForm '' S_ord).ncard ≤ S_ord.ncard := Set.ncard_image_le hSord_fin
    have h4 : S.ncard ≤ 2 * S_ord.ncard := by omega
    exact_mod_cast h4
  -- Key uniqueness: for `(x₁, x₂)` with `‖ι x₁‖ ≤ ‖ι x₂‖` and `R₀ < ‖ι x₂‖`, at most ONE `F ∈ ℱ_n(X)` has `F(x₁, x₂) = h`!
  have huniq : ∀ {F₁ F₂ : Fin (n + 1) → 𝓞 K} {x₁ x₂ : 𝓞 K},
      F₁ ∈ formsSet ι n X → F₂ ∈ formsSet ι n X →
      evalForm F₁ x₁ x₂ = h → evalForm F₂ x₁ x₂ = h →
      ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ → R₀ < ‖ι (x₂ : K)‖ → F₁ = F₂ := by
    intro F₁ F₂ x₁ x₂ hF₁ hF₂ hev₁ hev₂ h12 hgt
    have hx₂_ne : x₂ ≠ 0 := by
      intro h0; rw [h0] at hgt; simp only [map_zero, norm_zero] at hgt
      have : (0 : ℝ) < R₀ := by dsimp only [R₀]; positivity
      linarith
    obtain ⟨B, hB0, hBi, hBn⟩ :=
      zero_ideal_diff_factorization (by omega : 1 ≤ n) x₁ x₂ h F₁ F₂ hev₁ hev₂
    have hc_le : ∀ j : Fin (n + 1), ‖ι ((F₂ j - F₁ j : 𝓞 K) : K)‖ ≤ 2 * X := by
      intro j
      have hj2 : ‖ι (F₂ j : K)‖ ≤ X :=
        (Finset.le_sup' (f := fun m : Fin (n + 1) => ‖ι (F₂ m : K)‖) (Finset.mem_univ j)).trans hF₂
      have hj1 : ‖ι (F₁ j : K)‖ ≤ X :=
        (Finset.le_sup' (f := fun m : Fin (n + 1) => ‖ι (F₁ m : K)‖) (Finset.mem_univ j)).trans hF₁
      calc ‖ι ((F₂ j - F₁ j : 𝓞 K) : K)‖
          = ‖ι (F₂ j : K) - ι (F₁ j : K)‖ := by simp
        _ ≤ ‖ι (F₂ j : K)‖ + ‖ι (F₁ j : K)‖ := norm_sub_le _ _
        _ ≤ 2 * X := by linarith
    have hB_zero : ∀ i : Fin n, B i = 0 := by
      intro i
      by_contra hne
      have hge1 : 1 ≤ ‖ι (B i : K)‖ := one_le_norm_of_ne_zero hK ι hne
      have hbd := zero_ideal_B_norm_le ι (by omega) hx₂_ne h12 (by linarith) hc_le hB0 hBi i
      have hi_le : ((i.1 : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (show i.1 + 1 ≤ n by omega)
      have hlt1 : ‖ι (B i : K)‖ < 1 := by
        calc ‖ι (B i : K)‖
            ≤ 2 * ((i.1 : ℝ) + 1) * ‖ι (h : K)‖ ^ n * X / ‖ι (x₂ : K)‖ := hbd
          _ ≤ 2 * (n : ℝ) * ‖ι (h : K)‖ ^ n * X / ‖ι (x₂ : K)‖ := by
              refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
              have : 0 ≤ ‖ι (h : K)‖ ^ n * X := by positivity
              nlinarith
          _ = R₀ / ‖ι (x₂ : K)‖ := rfl
          _ < 1 := by
              have hR₀_pos : (0 : ℝ) < R₀ := by dsimp only [R₀]; positivity
              exact (div_lt_one (by linarith)).mpr hgt
      linarith
    have h0_eq : h ^ n * (F₂ 0 - F₁ 0) = 0 := by rw [← hB0, hB_zero, mul_zero]
    have hi_eq : ∀ i : ℕ, (hi : 1 ≤ i) → (hin : i < n) →
        h ^ n * (F₂ ⟨i, by omega⟩ - F₁ ⟨i, by omega⟩) = 0 := by
      intro i hi hin; rw [← hBi i hi hin, hB_zero, hB_zero, mul_zero, mul_zero, sub_zero]
    have hn_eq : h ^ n * (F₂ ⟨n, Nat.lt_succ_self n⟩ - F₁ ⟨n, Nat.lt_succ_self n⟩) = 0 := by
      rw [← hBn, hB_zero, mul_zero]
    exact (zero_ideal_B_injective (by omega : 1 ≤ n) (x₁ := x₁) (x₂ := x₂) hh F₁ F₂ F₁ (B := 0)
      (by simpa using h0_eq.symm)
      (fun i hi hin => by simpa using (hi_eq i hi hin).symm)
      (by simpa using hn_eq.symm)
      (by simp) (fun _ _ _ => by simp) (by simp)).symm
  -- Split `S_ord` into `S_zero` (`F 0 * x₁^n = h`) and `S_nz` (`F 0 * x₁^n ≠ h`).
  let SFin := hSord_fin.toFinset
  have hex_sol : ∀ F : {F // F ∈ SFin}, ∃ x₁ x₂ : 𝓞 K, evalForm F.1 x₁ x₂ = h ∧
      ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧ R₀ < ‖ι (x₂ : K)‖ ∧ ‖ι (x₂ : K)‖ ≤ Y :=
    fun F => (hSord_fin.mem_toFinset.mp F.2).2
  choose x1of x2of hx_spec using hex_sol
  have hx_dvd : ∀ F : {F // F ∈ SFin}, x2of F ∣ F.1 0 * (x1of F) ^ n - h := by
    intro F
    refine ⟨-(∑ j : Fin n, F.1 j.succ * (x1of F) ^ (n - 1 - j.1) * (x2of F) ^ j.1), ?_⟩
    have hev := (hx_spec F).1
    rw [evalForm, Fin.sum_univ_succ] at hev
    simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one] at hev
    have hsum : x2of F * (∑ j : Fin n, F.1 j.succ * (x1of F) ^ (n - 1 - j.1) * (x2of F) ^ j.1) =
        ∑ j : Fin n, F.1 j.succ * (x1of F) ^ (n - j.succ.1) * (x2of F) ^ j.succ.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ]
      rw [show n - (j.1 + 1) = n - 1 - j.1 by omega]; ring
    rw [mul_neg, hsum]
    linear_combination hev
  let S0 := SFin.attach.filter (fun F => F.1 0 * (x1of F) ^ n - h = 0)
  let S1 := SFin.attach.filter (fun F => F.1 0 * (x1of F) ^ n - h ≠ 0)
  have hSord_split : S_ord.ncard = S0.card + S1.card := by
    have h1 : S_ord.ncard = SFin.attach.card := by
      rw [Finset.card_attach, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [h1, ← Finset.card_filter_add_card_filter_not (fun F : {F // F ∈ SFin} => F.1 0 * (x1of F) ^ n - h = 0)]
  -- Bound `S0`: `(x1of F, x2of F)` is injective on `SFin.attach`, and `x1of F ∣ h` implies `‖ι x₁‖ ≤ ‖ι h‖`!
  have hpair_inj : Function.Injective (fun F : {F // F ∈ SFin} => (x1of F, x2of F)) := by
    intro F₁ F₂ hEq
    rw [Prod.mk.injEq] at hEq
    have h1 := hx_spec F₁
    have h2 := hx_spec F₂
    rw [hEq.1, hEq.2] at h1
    exact Subtype.ext (huniq (hSord_fin.mem_toFinset.mp F₁.2).1 (hSord_fin.mem_toFinset.mp F₂.2).1
      h1.1 h2.1 h2.2.1 h2.2.2.1)
  have hS0_bd : (S0.card : ℝ) ≤ (3 * ‖ι (h : K)‖) ^ d * (3 * Y) ^ d := by
    have hsub : (S0.image (fun F => (x1of F, x2of F)) : Set (𝓞 K × 𝓞 K)) ⊆
        ballSet ι ‖ι (h : K)‖ ×ˢ ballSet ι Y := by
      intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨F, hF, rfl⟩
      have hM0 : F.1 0 * (x1of F) ^ n = h := sub_eq_zero.mp (Finset.mem_filter.mp hF).2
      have hx1_ne : x1of F ≠ 0 := by
        intro h0; rw [h0, zero_pow (by omega), mul_zero] at hM0; exact hh hM0.symm
      have hF0_ne : F.1 0 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hM0; exact hh hM0.symm
      have hF0_ge1 : 1 ≤ ‖ι (F.1 0 : K)‖ := one_le_norm_of_ne_zero hK ι hF0_ne
      have hx1_ge1 : 1 ≤ ‖ι (x1of F : K)‖ := one_le_norm_of_ne_zero hK ι hx1_ne
      have hnorm : ‖ι (F.1 0 : K)‖ * ‖ι (x1of F : K)‖ ^ n = ‖ι (h : K)‖ := by
        have := congrArg (fun z : 𝓞 K => ‖ι (z : K)‖) hM0
        simpa [map_mul, map_pow, norm_mul, norm_pow] using this
      have hx1_le : ‖ι (x1of F : K)‖ ≤ ‖ι (h : K)‖ := by
        have hpow : ‖ι (x1of F : K)‖ ≤ ‖ι (x1of F : K)‖ ^ n :=
          le_self_pow₀ hx1_ge1 (by omega)
        have hmul : ‖ι (x1of F : K)‖ ^ n ≤ ‖ι (F.1 0 : K)‖ * ‖ι (x1of F : K)‖ ^ n :=
          le_mul_of_one_le_left (by positivity) hF0_ge1
        linarith
      exact ⟨hx1_le, (hx_spec F).2.2.2⟩
    have hB1 := ballSet_finite hK ι ‖ι (h : K)‖
    have hB2 := ballSet_finite hK ι Y
    have hnc : S0.card ≤ (ballSet ι ‖ι (h : K)‖).ncard * (ballSet ι Y).ncard := by
      rw [← Finset.card_image_of_injective S0 hpair_inj, ← Set.ncard_coe_finset, ← Set.ncard_prod]
      exact Set.ncard_le_ncard hsub (hB1.prod hB2)
    calc (S0.card : ℝ)
        ≤ ((ballSet ι ‖ι (h : K)‖).ncard : ℝ) * ((ballSet ι Y).ncard : ℝ) := by exact_mod_cast hnc
      _ ≤ (3 * ‖ι (h : K)‖) ^ d * (3 * Y) ^ d :=
          mul_le_mul (ballCount_le_three_pow hK ι hh_ge1) (ballCount_le_three_pow hK ι hY)
            (Nat.cast_nonneg _) (by positivity)
  -- Bound `S1`: fiber over `(F.1 0, x1of F) ∈ ballSet ι X × ballSet ι Y`; each `x2of F ∣ M ≠ 0`!
  have hS1_bd : (S1.card : ℝ) ≤
      (3 * X) ^ d * (3 * Y) ^ d * ((3 : ℝ) ^ d * C_τ * (C_M * (X * Y ^ n)) ^ ε) := by
    let Base := S1.image (fun F => (F.1 0, x1of F))
    have hBase_sub : (Base : Set (𝓞 K × 𝓞 K)) ⊆ ballSet ι X ×ˢ ballSet ι Y := by
      intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨F, _, rfl⟩
      have hF0 : ‖ι (F.1 0 : K)‖ ≤ X :=
        (Finset.le_sup' (f := fun m : Fin (n + 1) => ‖ι (F.1 m : K)‖) (Finset.mem_univ 0)).trans
          (hSord_fin.mem_toFinset.mp F.2).1
      have hx1 : ‖ι (x1of F : K)‖ ≤ Y := (hx_spec F).2.1.trans (hx_spec F).2.2.2
      exact ⟨hF0, hx1⟩
    have hBase_card : (Base.card : ℝ) ≤ (3 * X) ^ d * (3 * Y) ^ d := by
      have hBX := ballSet_finite hK ι X
      have hBY := ballSet_finite hK ι Y
      have hnc : Base.card ≤ (ballSet ι X).ncard * (ballSet ι Y).ncard := by
        rw [← Set.ncard_coe_finset, ← Set.ncard_prod]
        exact Set.ncard_le_ncard hBase_sub (hBX.prod hBY)
      calc (Base.card : ℝ)
          ≤ ((ballSet ι X).ncard : ℝ) * ((ballSet ι Y).ncard : ℝ) := by exact_mod_cast hnc
        _ ≤ (3 * X) ^ d * (3 * Y) ^ d :=
            mul_le_mul (ballCount_le_three_pow hK ι hX) (ballCount_le_three_pow hK ι hY)
              (Nat.cast_nonneg _) (by positivity)
    have hfib_S1 : ∀ p ∈ Base,
        ((S1.filter (fun F => (F.1 0, x1of F) = p)).card : ℝ) ≤
          (3 : ℝ) ^ d * C_τ * (C_M * (X * Y ^ n)) ^ ε := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨F₀, hF₀, rfl⟩
      let a₀ := F₀.1 0
      let x₁ := x1of F₀
      let M : 𝓞 K := a₀ * x₁ ^ n - h
      have hM_ne : M ≠ 0 := (Finset.mem_filter.mp hF₀).2
      have hM_norm : ‖ι (M : K)‖ ≤ C_M * (X * Y ^ n) := by
        have ha₀ : ‖ι (a₀ : K)‖ ≤ X :=
          (Finset.le_sup' (f := fun m : Fin (n + 1) => ‖ι (F₀.1 m : K)‖) (Finset.mem_univ 0)).trans
            (hSord_fin.mem_toFinset.mp F₀.2).1
        have hx₁ : ‖ι (x₁ : K)‖ ≤ Y := (hx_spec F₀).2.1.trans (hx_spec F₀).2.2.2
        have hXY_ge1 : 1 ≤ X * Y ^ n := one_le_mul_of_one_le_of_one_le hX (one_le_pow₀ hY)
        calc ‖ι (M : K)‖
            = ‖ι (a₀ : K) * ι (x₁ : K) ^ n - ι (h : K)‖ := by dsimp only [M]; simp
          _ ≤ ‖ι (a₀ : K) * ι (x₁ : K) ^ n‖ + ‖ι (h : K)‖ := norm_sub_le _ _
          _ = ‖ι (a₀ : K)‖ * ‖ι (x₁ : K)‖ ^ n + ‖ι (h : K)‖ := by rw [norm_mul, norm_pow]
          _ ≤ X * Y ^ n + ‖ι (h : K)‖ := by
              have h1 := mul_le_mul ha₀ (pow_le_pow_left₀ (norm_nonneg _) hx₁ n) (by positivity) (by linarith)
              linarith
          _ ≤ X * Y ^ n + ‖ι (h : K)‖ * (X * Y ^ n) := by
              nlinarith [norm_nonneg (ι (h : K))]
          _ = C_M * (X * Y ^ n) := by dsimp only [C_M]; ring
      let Fib := S1.filter (fun F => (F.1 0, x1of F) = (a₀, x₁))
      -- Map each `F ∈ Fib` to `Ideal.span {x2of F}`, which divides `Ideal.span {M}`!
      let IdImg := Fib.image (fun F => Ideal.span ({x2of F} : Set (𝓞 K)))
      have hId_sub : (IdImg : Set (Ideal (𝓞 K))) ⊆ {J : Ideal (𝓞 K) | J ∣ Ideal.span ({M} : Set (𝓞 K))} := by
        intro J hJ
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hJ) with ⟨F, hF, rfl⟩
        have hpeq := (Finset.mem_filter.mp hF).2
        rw [Prod.mk.injEq] at hpeq
        have hdvd : x2of F ∣ M := by
          have := hx_dvd F
          rwa [hpeq.1, hpeq.2] at this
        exact Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr hdvd)
      have hspanM_ne : Ideal.span ({M} : Set (𝓞 K)) ≠ ⊥ := by
        intro h0; exact hM_ne (Ideal.span_singleton_eq_bot.mp h0)
      obtain ⟨hdiv_fin, hdiv_bd⟩ := hτ (Ideal.span ({M} : Set (𝓞 K))) hspanM_ne
      have hId_card : (IdImg.card : ℝ) ≤ C_τ * (C_M * (X * Y ^ n)) ^ ε := by
        have hnc : IdImg.card ≤ ({J : Ideal (𝓞 K) | J ∣ Ideal.span ({M} : Set (𝓞 K))}).ncard := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hId_sub hdiv_fin
        have hnorm_eq : (Ideal.absNorm (Ideal.span ({M} : Set (𝓞 K))) : ℝ) = ‖ι (M : K)‖ ^ d :=
          (norm_pow_finrank_eq_absNorm_span hK ι M).symm
        have hrpow_eq : (‖ι (M : K)‖ ^ d) ^ (ε / (d : ℝ)) = ‖ι (M : K)‖ ^ ε := by
          rw [← Real.rpow_natCast ‖ι (M : K)‖ d, ← Real.rpow_mul (norm_nonneg _),
            mul_div_cancel₀ _ (ne_of_gt hd_pos_r)]
        calc (IdImg.card : ℝ)
            ≤ (({J : Ideal (𝓞 K) | J ∣ Ideal.span ({M} : Set (𝓞 K))}).ncard : ℝ) := by exact_mod_cast hnc
          _ ≤ C_τ * (Ideal.absNorm (Ideal.span ({M} : Set (𝓞 K))) : ℝ) ^ (ε / (d : ℝ)) := hdiv_bd
          _ = C_τ * ‖ι (M : K)‖ ^ ε := by rw [hnorm_eq, hrpow_eq]
          _ ≤ C_τ * (C_M * (X * Y ^ n)) ^ ε :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hM_norm (le_of_lt hε)) (le_of_lt hCτ_pos)
      -- Each ideal fiber `{F ∈ Fib | span {x2of F} = J}` has size `≤ (ballSet ι 1).ncard ≤ 3^d`!
      have hJ_fib : ∀ J ∈ IdImg,
          ((Fib.filter (fun F => Ideal.span ({x2of F} : Set (𝓞 K)) = J)).card : ℝ) ≤ (3 : ℝ) ^ d := by
        intro J hJ
        rcases Finset.mem_image.mp hJ with ⟨F₁, hF₁, rfl⟩
        let JFib := Fib.filter (fun F => Ideal.span ({x2of F} : Set (𝓞 K)) = Ideal.span ({x2of F₁} : Set (𝓞 K)))
        have hx2_1_ne : x2of F₁ ≠ 0 := by
          intro h0
          have hgt := (hx_spec F₁).2.2.1
          rw [h0] at hgt; simp only [map_zero, norm_zero] at hgt
          have : (0 : ℝ) < R₀ := by dsimp only [R₀]; positivity
          linarith
        -- For every `F ∈ JFib`, `x2of F = u * x2of F₁` for a unit `u ∈ ballSet ι 1`!
        have hex_u : ∀ F : {F // F ∈ JFib}, ∃ u : 𝓞 K, x2of F.1 = u * x2of F₁ ∧ u ∈ ballSet ι 1 := by
          intro F
          have hsp := (Finset.mem_filter.mp F.2).2
          have hd1 : x2of F₁ ∣ x2of F.1 :=
            Ideal.span_singleton_le_span_singleton.mp (le_of_eq hsp)
          have hd2 : x2of F.1 ∣ x2of F₁ :=
            Ideal.span_singleton_le_span_singleton.mp (le_of_eq hsp.symm)
          rcases hd1 with ⟨u, hu⟩
          rcases hd2 with ⟨v, hv⟩
          have huv : u * v = 1 := by
            have h1 : x2of F₁ * (u * v) = x2of F₁ * 1 := by rw [← mul_assoc, ← hu, ← hv, mul_one]
            exact mul_left_cancel₀ hx2_1_ne h1
          have hu_norm : ‖ι (u : K)‖ = 1 := by
            have hu_ne : u ≠ 0 := fun h0 => by rw [h0, zero_mul] at huv; exact zero_ne_one huv
            have hv_ne : v ≠ 0 := fun h0 => by rw [h0, mul_zero] at huv; exact zero_ne_one huv
            have h1 : 1 ≤ ‖ι (u : K)‖ := one_le_norm_of_ne_zero hK ι hu_ne
            have h2 : 1 ≤ ‖ι (v : K)‖ := one_le_norm_of_ne_zero hK ι hv_ne
            have hprod : ‖ι (u : K)‖ * ‖ι (v : K)‖ = 1 := by
              have := congrArg (fun z : 𝓞 K => ‖ι (z : K)‖) huv
              simpa [map_mul, norm_mul] using this
            nlinarith
          exact ⟨u, by rw [hu, mul_comm], by change ‖ι (u : K)‖ ≤ 1; linarith⟩
        choose uof huof using hex_u
        have hu_inj : Function.Injective uof := by
          intro F₂ F₃ hEq
          have hx2_eq : x2of F₂.1 = x2of F₃.1 := by
            rw [(huof F₂).1, (huof F₃).1, hEq]
          have hx1_eq : x1of F₂.1 = x1of F₃.1 := by
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp F₂.2).1).2
            have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp F₃.2).1).2
            rw [Prod.mk.injEq] at h2 h3
            exact h2.2.trans h3.2.symm
          exact Subtype.ext (hpair_inj (Prod.ext hx1_eq hx2_eq))
        have hsub_B1 : (JFib.attach.image uof : Set (𝓞 K)) ⊆ ballSet ι 1 := by
          intro u hu
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨F, _, rfl⟩
          exact (huof F).2
        have hnc : JFib.card ≤ (ballSet ι 1).ncard := by
          rw [← Finset.card_attach, ← Finset.card_image_of_injective _ hu_inj, ← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub_B1 (ballSet_finite hK ι 1)
        calc (JFib.card : ℝ)
            ≤ ((ballSet ι 1).ncard : ℝ) := by exact_mod_cast hnc
          _ ≤ (3 * 1) ^ d := ballCount_le_three_pow hK ι le_rfl
          _ = (3 : ℝ) ^ d := by ring
      have hFib_sum : (Fib.card : ℝ) =
          ∑ J ∈ IdImg, ((Fib.filter (fun F => Ideal.span ({x2of F} : Set (𝓞 K)) = J)).card : ℝ) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun F => Ideal.span ({x2of F} : Set (𝓞 K)))
          (t := IdImg) (fun F hF => Finset.mem_image_of_mem _ hF), Nat.cast_sum]
      calc (Fib.card : ℝ)
          ≤ ∑ _J ∈ IdImg, (3 : ℝ) ^ d := by rw [hFib_sum]; exact Finset.sum_le_sum hJ_fib
        _ = (IdImg.card : ℝ) * (3 : ℝ) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_τ * (C_M * (X * Y ^ n)) ^ ε) * (3 : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right hId_card (by positivity)
        _ = (3 : ℝ) ^ d * C_τ * (C_M * (X * Y ^ n)) ^ ε := by ring
    have hS1_sum : (S1.card : ℝ) =
        ∑ p ∈ Base, ((S1.filter (fun F => (F.1 0, x1of F) = p)).card : ℝ) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun F => (F.1 0, x1of F))
        (t := Base) (fun F hF => Finset.mem_image_of_mem _ hF), Nat.cast_sum]
    calc (S1.card : ℝ)
        ≤ ∑ _p ∈ Base, ((3 : ℝ) ^ d * C_τ * (C_M * (X * Y ^ n)) ^ ε) := by
          rw [hS1_sum]; exact Finset.sum_le_sum hfib_S1
      _ = (Base.card : ℝ) * ((3 : ℝ) ^ d * C_τ * (C_M * (X * Y ^ n)) ^ ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 * X) ^ d * (3 * Y) ^ d) * ((3 : ℝ) ^ d * C_τ * (C_M * (X * Y ^ n)) ^ ε) :=
          mul_le_mul_of_nonneg_right hBase_card (by positivity)
  -- Combine `S0` and `S1`!
  have hXY_ge1 : 1 ≤ X * Y ^ n := one_le_mul_of_one_le_of_one_le hX (one_le_pow₀ hY)
  have hXY_eps_ge1 : 1 ≤ (X * Y ^ n) ^ ε := Real.one_le_rpow hXY_ge1 (le_of_lt hε)
  have hX_d_ge1 : 1 ≤ X ^ d := one_le_pow₀ hX
  have hS0_le : (S0.card : ℝ) ≤
      (3 * ‖ι (h : K)‖) ^ d * (3 : ℝ) ^ d * X ^ d * Y ^ d * (X * Y ^ n) ^ ε := by
    calc (S0.card : ℝ)
        ≤ (3 * ‖ι (h : K)‖) ^ d * (3 * Y) ^ d := hS0_bd
      _ = (3 * ‖ι (h : K)‖) ^ d * (3 : ℝ) ^ d * 1 * Y ^ d * 1 := by rw [mul_pow]; ring
      _ ≤ (3 * ‖ι (h : K)‖) ^ d * (3 : ℝ) ^ d * X ^ d * Y ^ d * (X * Y ^ n) ^ ε := by
          have h1 : (3 * ‖ι (h : K)‖) ^ d * (3 : ℝ) ^ d * 1 * Y ^ d ≤
              (3 * ‖ι (h : K)‖) ^ d * (3 : ℝ) ^ d * X ^ d * Y ^ d := by
            have : 0 ≤ (3 * ‖ι (h : K)‖) ^ d * (3 : ℝ) ^ d * Y ^ d := by positivity
            nlinarith
          have h2 : 0 ≤ (3 * ‖ι (h : K)‖) ^ d * (3 : ℝ) ^ d * X ^ d * Y ^ d := by positivity
          nlinarith
  have hS1_le : (S1.card : ℝ) ≤
      (3 : ℝ) ^ (3 * d) * C_τ * C_M ^ ε * X ^ d * Y ^ d * (X * Y ^ n) ^ ε := by
    refine hS1_bd.trans (le_of_eq ?_)
    rw [Real.mul_rpow (by dsimp only [C_M]; positivity) (by positivity), mul_pow, mul_pow]
    have h3 : (3 : ℝ) ^ d * (3 : ℝ) ^ d * (3 : ℝ) ^ d = (3 : ℝ) ^ (3 * d) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    calc (3 : ℝ) ^ d * X ^ d * ((3 : ℝ) ^ d * Y ^ d) * ((3 : ℝ) ^ d * C_τ * (C_M ^ ε * (X * Y ^ n) ^ ε))
        = ((3 : ℝ) ^ d * (3 : ℝ) ^ d * (3 : ℝ) ^ d) * C_τ * C_M ^ ε * X ^ d * Y ^ d * (X * Y ^ n) ^ ε := by ring
      _ = _ := by rw [h3]
  have hSord_real : (S_ord.ncard : ℝ) = (S0.card : ℝ) + (S1.card : ℝ) := by
    exact_mod_cast hSord_split
  calc (S.ncard : ℝ)
      ≤ 2 * (S_ord.ncard : ℝ) := hS_le_2
    _ = 2 * ((S0.card : ℝ) + (S1.card : ℝ)) := by rw [hSord_real]
    _ ≤ 2 * ((3 * ‖ι (h : K)‖) ^ d * (3 : ℝ) ^ d * X ^ d * Y ^ d * (X * Y ^ n) ^ ε +
          (3 : ℝ) ^ (3 * d) * C_τ * C_M ^ ε * X ^ d * Y ^ d * (X * Y ^ n) ^ ε) :=
        mul_le_mul_of_nonneg_left (add_le_add hS0_le hS1_le) (by norm_num)
    _ = C₂ * X ^ d * Y ^ d * (X * Y ^ n) ^ ε := by dsimp only [C₂]; ring

/-- Combined small-and-medium solution bound from Proposition 3.1:
for `n ≥ 3`, `h ≠ 0`, `ε > 0`, and all `X, Y ≥ 1`, the number of forms `F ∈ ℱ_n(X)` admitting a
solution `(x₁, x₂)` with `max |x₁| |x₂| ≤ Y` is `≤ C * (X^(dn) + X^d * Y^d * (X * Y^n)^ε)`. -/
theorem small_solutions_bound {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {n : ℕ} (hn : 3 ≤ n) {h : 𝓞 K} (hh : h ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    let d := Module.finrank ℚ K
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
      let S : Set (Fin (n + 1) → 𝓞 K) :=
        {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
          max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ Y}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * (X ^ (d * n) + X ^ d * Y ^ d * (X * Y ^ n) ^ ε) := by
  classical
  intro d
  obtain ⟨C₁, hC1_pos, hsmall⟩ := prop_3_1_small hK ι hn hh
  obtain ⟨C₂, hC2_pos, hmed⟩ := prop_3_1_medium hK ι hn hh hε
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC1_pos (le_max_left _ _), ?_⟩
  intro X Y hX hY S
  have hS_fin : S.Finite := (formsSet_finite hK ι n X).subset fun _ hF => hF.1
  refine ⟨hS_fin, ?_⟩
  let R₀ : ℝ := 2 * (n : ℝ) * ‖ι (h : K)‖ ^ n * X
  have hh_ge1 : 1 ≤ ‖ι (h : K)‖ := one_le_norm_of_ne_zero hK ι hh
  have hR₀_ge1 : 1 ≤ R₀ := by
    dsimp only [R₀]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h2 : (1 : ℝ) ≤ ‖ι (h : K)‖ ^ n := one_le_pow₀ hh_ge1
    have h3 : (1 : ℝ) ≤ 2 * (n : ℝ) * ‖ι (h : K)‖ ^ n := by nlinarith
    nlinarith
  let S_sm : Set (Fin (n + 1) → 𝓞 K) :=
    {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
      1 ≤ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ∧ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ R₀}
  let S_md : Set (Fin (n + 1) → 𝓞 K) :=
    {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
      R₀ < max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ∧ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ Y}
  have hsub : S ⊆ S_sm ∪ S_md := by
    intro F hF
    rcases hF.2 with ⟨x₁, x₂, heval, hleY⟩
    have hx_ge1 : 1 ≤ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ := by
      by_contra hlt; push Not at hlt
      have hx10 : x₁ = 0 := by
        by_contra hne
        linarith [one_le_norm_of_ne_zero hK ι hne, le_max_left ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖]
      have hx20 : x₂ = 0 := by
        by_contra hne
        linarith [one_le_norm_of_ne_zero hK ι hne, le_max_right ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖]
      rw [hx10, hx20] at heval
      have h0 : evalForm F (0 : 𝓞 K) 0 = 0 := by
        unfold evalForm
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i.1 = 0
        · simp [hi, zero_pow (by omega : n ≠ 0)]
        · simp [zero_pow hi]
      exact hh (h0.symm.trans heval).symm
    by_cases hleR : max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ R₀
    · left; exact ⟨hF.1, x₁, x₂, heval, hx_ge1, hleR⟩
    · right; exact ⟨hF.1, x₁, x₂, heval, not_le.mp hleR, hleY⟩
  obtain ⟨hsm_fin, hsm_bd⟩ := hsmall X 1 hX le_rfl hR₀_ge1
  obtain ⟨hmd_fin, hmd_bd⟩ := hmed X Y hX hY
  rw [Real.one_rpow, mul_one] at hsm_bd
  have hcard_le : (S.ncard : ℝ) ≤ (S_sm.ncard : ℝ) + (S_md.ncard : ℝ) := by
    have h1 := Set.ncard_le_ncard hsub (hsm_fin.union hmd_fin)
    have h2 := Set.ncard_union_le S_sm S_md
    exact_mod_cast (h1.trans h2)
  calc (S.ncard : ℝ)
      ≤ C₁ * X ^ (d * n) + C₂ * X ^ d * Y ^ d * (X * Y ^ n) ^ ε :=
        hcard_le.trans (add_le_add hsm_bd hmd_bd)
    _ ≤ max C₁ C₂ * X ^ (d * n) + max C₁ C₂ * (X ^ d * Y ^ d * (X * Y ^ n) ^ ε) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_
        rw [mul_assoc C₂, mul_assoc C₂]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = max C₁ C₂ * (X ^ (d * n) + X ^ d * Y ^ d * (X * Y ^ n) ^ ε) := by ring

/-! ## Section 3: Non-Separable Forms Bound -/

/-- Univariate polynomial `P_F(T) = ∑_{i=0}^n (F i : K) T^(n - i)` associated to a binary form `F`. -/
noncomputable def formToPoly {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Fin (n + 1) → 𝓞 K) : Polynomial K :=
  ∑ i : Fin (n + 1), Polynomial.C (F i : K) * Polynomial.X ^ (n - i.1)

/-- Elementary bound `O_{n, K}(X^{dn})` on forms with `F 0 = 0` or `¬ (formToPoly F).Separable`. -/
lemma nonsep_forms_count {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) {n : ℕ} (hn : 2 ≤ n) {X : ℝ} (hX : 1 ≤ X) :
    let Bad := {F ∈ formsSet ι n X | F 0 = 0 ∨ ¬ (formToPoly F).Separable}
    Bad.Finite ∧ (Bad.ncard : ℝ) ≤ (n : ℝ) * ((ballSet ι X).ncard : ℝ) ^ n := by
  classical
  intro Bad
  have : NeZero n := ⟨by omega⟩
  have hfin_ball := ballSet_finite hK ι X
  have hBad_fin : Bad.Finite := (formsSet_finite hK ι n X).subset (fun _ h => h.1)
  refine ⟨hBad_fin, ?_⟩
  let proj : (Fin (n + 1) → 𝓞 K) → (Fin n → 𝓞 K) := fun F i => F i.castSucc
  let Base : Finset (Fin n → 𝓞 K) := Fintype.piFinset (fun _ : Fin n => hfin_ball.toFinset)
  have hmaps : ∀ F ∈ hBad_fin.toFinset, proj F ∈ Base := by
    intro F hF
    rw [Fintype.mem_piFinset]
    intro i
    rw [hfin_ball.mem_toFinset]
    exact (Finset.le_sup' (f := fun j : Fin (n + 1) => ‖ι (F j : K)‖) (Finset.mem_univ i.castSucc)).trans
      (hBad_fin.mem_toFinset.mp hF).1
  let Base0 := Base.filter (fun g : Fin n → 𝓞 K => g 0 = 0)
  let Base1 := Base.filter (fun g : Fin n → 𝓞 K => g 0 ≠ 0)
  have hfib0 : ∀ g ∈ Base0, (hBad_fin.toFinset.filter (fun F => proj F = g)).card ≤ (ballSet ι X).ncard := by
    intro g _
    have hinj : Set.InjOn (fun F : Fin (n + 1) → 𝓞 K => F (Fin.last n))
        ((hBad_fin.toFinset.filter (fun F => proj F = g)) : Set _) := by
      intro F₁ hF₁ F₂ hF₂ hlast
      have hp1 := (Finset.mem_filter.mp hF₁).2
      have hp2 := (Finset.mem_filter.mp hF₂).2
      funext j
      refine Fin.lastCases hlast (fun i => ?_) j
      exact congrFun (hp1.trans hp2.symm) i
    have hsub : ((hBad_fin.toFinset.filter (fun F => proj F = g)).image (fun F => F (Fin.last n)) : Set (𝓞 K)) ⊆
        ballSet ι X := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_image] at ha
      rcases ha with ⟨F, hF, rfl⟩
      exact (Finset.le_sup' (f := fun j : Fin (n + 1) => ‖ι (F j : K)‖) (Finset.mem_univ (Fin.last n))).trans
        (hBad_fin.mem_toFinset.mp (Finset.mem_filter.mp hF).1).1
    calc
      (hBad_fin.toFinset.filter (fun F => proj F = g)).card
          = ((hBad_fin.toFinset.filter (fun F => proj F = g)).image (fun F => F (Fin.last n))).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ = (((hBad_fin.toFinset.filter (fun F => proj F = g)).image (fun F => F (Fin.last n)) : Set (𝓞 K))).ncard :=
        (Set.ncard_coe_finset _).symm
      _ ≤ (ballSet ι X).ncard := Set.ncard_le_ncard hsub hfin_ball
  have hfib1 : ∀ g ∈ Base1, (hBad_fin.toFinset.filter (fun F => proj F = g)).card ≤ n - 1 := by
    intro g hg
    have hg0 : g 0 ≠ 0 := (Finset.mem_filter.mp hg).2
    let G_poly : Polynomial ℂ :=
      ∑ i : Fin n, Polynomial.C (ι (g i : K)) * Polynomial.X ^ (n - i.1)
    have hG_deg : G_poly.natDegree = n := by
      have hcoeff_n : G_poly.coeff n = ι (g 0 : K) := by
        dsimp only [G_poly]
        change Polynomial.lcoeff ℂ n (∑ i : Fin n, Polynomial.C (ι (g i : K)) * Polynomial.X ^ (n - i.1)) = _
        rw [map_sum, Finset.sum_eq_single (0 : Fin n)]
        · change (Polynomial.C (ι (g 0 : K)) * Polynomial.X ^ (n - 0)).coeff n = _
          simp
        · intro i _ hi0
          have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          change (Polynomial.C (ι (g i : K)) * Polynomial.X ^ (n - i.1)).coeff n = 0
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by have := i.2; omega), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcoeff_ne : G_poly.coeff n ≠ 0 := by
        rw [hcoeff_n]; exact map_ne_zero_of_mem_nonZeroDivisors ι ι.injective
          (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hg0))
      have hle_n : G_poly.natDegree ≤ n := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le n, fun i _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le n i.1)⟩
      exact le_antisymm hle_n (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
    have hGd_ne : Polynomial.derivative G_poly ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (n - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, show n - 1 + 1 = n by omega] at hc
      have hcn : G_poly.coeff n ≠ 0 := by
        rw [← hG_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr (by
          intro hG0; rw [hG0, Polynomial.natDegree_zero] at hG_deg; omega)
      have hn0 : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc' : G_poly.coeff n * ((n : ℕ) : ℂ) = 0 := by
        have hcast : ((n - 1 : ℕ) : ℂ) + 1 = ((n : ℕ) : ℂ) := by
          have : (n - 1) + 1 = n := by omega
          exact_mod_cast this
        rwa [hcast] at hc
      exact mul_ne_zero hcn hn0 hc'
    have hGd_deg : (Polynomial.derivative G_poly).natDegree ≤ n - 1 := by
      rw [← hG_deg]; exact Polynomial.natDegree_derivative_le G_poly
    let ValSet : Finset ℂ := (Polynomial.derivative G_poly).roots.toFinset.image (fun r => -G_poly.eval r)
    have hsub_val : ((hBad_fin.toFinset.filter (fun F => proj F = g)).image (fun F => ι (F (Fin.last n) : K))) ⊆ ValSet := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨F, hF, rfl⟩
      have hF_mem := hBad_fin.mem_toFinset.mp (Finset.mem_filter.mp hF).1
      have hF_proj : proj F = g := (Finset.mem_filter.mp hF).2
      have hF0_ne : F 0 ≠ 0 := by
        have : F 0 = g 0 := congrFun hF_proj 0
        rw [this]; exact hg0
      have hnot_sep : ¬ (formToPoly F).Separable := hF_mem.2.resolve_left hF0_ne
      have hmap_eq : (formToPoly F).map ι = G_poly + Polynomial.C (ι (F (Fin.last n) : K)) := by
        unfold formToPoly
        rw [Polynomial.map_sum, Fin.sum_univ_castSucc]
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Fin.val_last, Nat.sub_self, pow_zero, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have : F i.castSucc = g i := congrFun hF_proj i
        rw [this]; rfl
      have hnot_sep_C : ¬ ((formToPoly F).map ι).Separable := by
        intro hsepC; exact hnot_sep ((Polynomial.separable_map ι).mp hsepC)
      have hnot_cop : ¬ IsCoprime ((formToPoly F).map ι) (Polynomial.derivative ((formToPoly F).map ι)) := hnot_sep_C
      have hderiv_eq : Polynomial.derivative ((formToPoly F).map ι) = Polynomial.derivative G_poly := by
        rw [hmap_eq, Polynomial.derivative_add, Polynomial.derivative_C, add_zero]
      rw [hderiv_eq] at hnot_cop
      set d_poly := EuclideanDomain.gcd ((formToPoly F).map ι) (Polynomial.derivative G_poly)
      have hd_not_unit : ¬ IsUnit d_poly := by
        intro hu
        apply hnot_cop
        rcases hu with ⟨u, hu⟩
        refine ⟨u⁻¹.1 * EuclideanDomain.gcdA ((formToPoly F).map ι) (Polynomial.derivative G_poly),
                u⁻¹.1 * EuclideanDomain.gcdB ((formToPoly F).map ι) (Polynomial.derivative G_poly), ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab ((formToPoly F).map ι) (Polynomial.derivative G_poly)
        calc
          u⁻¹.1 * EuclideanDomain.gcdA _ _ * (formToPoly F).map ι +
              u⁻¹.1 * EuclideanDomain.gcdB _ _ * Polynomial.derivative G_poly
              = u⁻¹.1 * ((formToPoly F).map ι * EuclideanDomain.gcdA _ _ +
                Polynomial.derivative G_poly * EuclideanDomain.gcdB _ _) := by ring
          _ = u⁻¹.1 * d_poly := by rw [← hbez]
          _ = u⁻¹.1 * u.1 := by rw [hu]
          _ = 1 := u.inv_val
      have hd_ne0 : d_poly ≠ 0 := by
        intro h0
        have hdvd := EuclideanDomain.gcd_dvd_right ((formToPoly F).map ι) (Polynomial.derivative G_poly)
        have h0' : EuclideanDomain.gcd ((formToPoly F).map ι) (Polynomial.derivative G_poly) = 0 := h0
        rw [h0', zero_dvd_iff] at hdvd
        exact hGd_ne hdvd
      have hd_deg_pos : 0 < d_poly.natDegree := by
        by_contra h0; push Not at h0
        have hdeg0 : d_poly.natDegree = 0 := Nat.eq_zero_of_le_zero h0
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        rw [hC] at hd_not_unit hd_ne0
        have hc0 : d_poly.coeff 0 ≠ 0 := fun h => hd_ne0 (by simp [h])
        exact hd_not_unit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root d_poly (by
        rw [Polynomial.degree_eq_natDegree hd_ne0]; exact_mod_cast (ne_of_gt hd_deg_pos))
      have hr_Gd : (Polynomial.derivative G_poly).IsRoot r := by
        rcases EuclideanDomain.gcd_dvd_right ((formToPoly F).map ι) (Polynomial.derivative G_poly) with ⟨q, hq⟩
        rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hr_root, zero_mul]
      have hr_F : ((formToPoly F).map ι).IsRoot r := by
        rcases EuclideanDomain.gcd_dvd_left ((formToPoly F).map ι) (Polynomial.derivative G_poly) with ⟨q, hq⟩
        rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hr_root, zero_mul]
      rw [hmap_eq, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_C] at hr_F
      rw [Finset.mem_image]
      refine ⟨r, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hGd_ne).mpr hr_Gd), ?_⟩
      linear_combination -hr_F
    have hinj : Set.InjOn (fun F : Fin (n + 1) → 𝓞 K => ι (F (Fin.last n) : K))
        ((hBad_fin.toFinset.filter (fun F => proj F = g)) : Set _) := by
      intro F₁ hF₁ F₂ hF₂ hlast
      have hlast' : F₁ (Fin.last n) = F₂ (Fin.last n) := Subtype.ext (ι.injective hlast)
      have hp1 := (Finset.mem_filter.mp hF₁).2
      have hp2 := (Finset.mem_filter.mp hF₂).2
      funext j
      refine Fin.lastCases hlast' (fun i => ?_) j
      exact congrFun (hp1.trans hp2.symm) i
    calc
      (hBad_fin.toFinset.filter (fun F => proj F = g)).card
          = ((hBad_fin.toFinset.filter (fun F => proj F = g)).image (fun F => ι (F (Fin.last n) : K))).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ ValSet.card := Finset.card_le_card hsub_val
      _ ≤ (Polynomial.derivative G_poly).roots.toFinset.card := Finset.card_image_le
      _ ≤ (Polynomial.derivative G_poly).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.derivative G_poly).natDegree := Polynomial.card_roots' _
      _ ≤ n - 1 := hGd_deg
  have hBase_card : Base.card = (ballSet ι X).ncard ^ n := by
    dsimp only [Base]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hBase0_card : Base0.card ≤ (ballSet ι X).ncard ^ (n - 1) := by
    have hinj : Set.InjOn (fun g : Fin n → 𝓞 K => fun i : Fin (n - 1) => g ⟨i.1 + 1, by omega⟩) (Base0 : Set _) := by
      intro g₁ hg₁ g₂ hg₂ h
      funext j
      by_cases hj : j.1 = 0
      · have hj0 : j = 0 := Fin.ext hj
        rw [hj0, (Finset.mem_filter.mp hg₁).2, (Finset.mem_filter.mp hg₂).2]
      · have h1 := congrFun h ⟨j.1 - 1, by omega⟩
        simpa only [show j.1 - 1 + 1 = j.1 by omega, Fin.eta] using h1
    let T0 : Finset (Fin (n - 1) → 𝓞 K) := Fintype.piFinset (fun _ : Fin (n - 1) => hfin_ball.toFinset)
    have hsub : Base0.image (fun g : Fin n → 𝓞 K => fun i : Fin (n - 1) => g ⟨i.1 + 1, by omega⟩) ⊆ T0 := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨g, hg, rfl⟩
      rw [Fintype.mem_piFinset]
      intro i; exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg).1) ⟨i.1 + 1, by omega⟩
    calc
      Base0.card = (Base0.image (fun g : Fin n → 𝓞 K => fun i : Fin (n - 1) => g ⟨i.1 + 1, by omega⟩)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ T0.card := Finset.card_le_card hsub
      _ = (ballSet ι X).ncard ^ (n - 1) := by
        dsimp only [T0]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcard_total : Bad.ncard ≤ n * (ballSet ι X).ncard ^ n := by
    have hsplit : Base.sum (fun g => (hBad_fin.toFinset.filter (fun F => proj F = g)).card) =
        Base0.sum (fun g => (hBad_fin.toFinset.filter (fun F => proj F = g)).card) +
        Base1.sum (fun g => (hBad_fin.toFinset.filter (fun F => proj F = g)).card) :=
      (Finset.sum_filter_add_sum_filter_not Base (fun g : Fin n → 𝓞 K => g 0 = 0) _).symm
    have hsum0 : Base0.sum (fun g => (hBad_fin.toFinset.filter (fun F => proj F = g)).card) ≤
        (ballSet ι X).ncard ^ n := by
      calc
        Base0.sum (fun g => (hBad_fin.toFinset.filter (fun F => proj F = g)).card)
            ≤ ∑ _g ∈ Base0, (ballSet ι X).ncard := Finset.sum_le_sum hfib0
        _ = Base0.card * (ballSet ι X).ncard := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (ballSet ι X).ncard ^ (n - 1) * (ballSet ι X).ncard := Nat.mul_le_mul_right _ hBase0_card
        _ = (ballSet ι X).ncard ^ n := by rw [← pow_succ, show n - 1 + 1 = n by omega]
    have hsum1 : Base1.sum (fun g => (hBad_fin.toFinset.filter (fun F => proj F = g)).card) ≤
        (n - 1) * (ballSet ι X).ncard ^ n := by
      calc
        Base1.sum (fun g => (hBad_fin.toFinset.filter (fun F => proj F = g)).card)
            ≤ ∑ _g ∈ Base1, (n - 1) := Finset.sum_le_sum hfib1
        _ = Base1.card * (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Base.card * (n - 1) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = (n - 1) * (ballSet ι X).ncard ^ n := by rw [hBase_card, mul_comm]
    calc
      Bad.ncard = hBad_fin.toFinset.card := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      _ = ∑ g ∈ Base, (hBad_fin.toFinset.filter (fun F => proj F = g)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ = Base0.sum _ + Base1.sum _ := hsplit
      _ ≤ (ballSet ι X).ncard ^ n + (n - 1) * (ballSet ι X).ncard ^ n := Nat.add_le_add hsum0 hsum1
      _ = n * (ballSet ι X).ncard ^ n := by
        have : 1 + (n - 1) = n := by omega
        calc
          (ballSet ι X).ncard ^ n + (n - 1) * (ballSet ι X).ncard ^ n
              = (1 + (n - 1)) * (ballSet ι X).ncard ^ n := by ring
          _ = n * (ballSet ι X).ncard ^ n := by rw [this]
  exact_mod_cast hcard_total

end Faye261207466
