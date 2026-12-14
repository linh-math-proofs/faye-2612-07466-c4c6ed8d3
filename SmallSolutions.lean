module

public import IdealCongruences
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Separable

@[expose] public section

namespace Faye261207466

open scoped NumberField
open IsDedekindDomain UniqueFactorizationMonoid

/-! ### Section 1: Lemma 1.1 (Ideal-Content Factorization) -/

/-- Prime ideal valuation `Multiset.count p (normalizedFactors I)`. -/
private noncomputable def vpSmall {K : Type} [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) (I : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p (normalizedFactors I)

private lemma mem_span_of_vp_le {K : Type} [Field K] [NumberField K]
    {a b : 𝓞 K} (hb : b ≠ 0)
    (hle : ∀ p : Ideal (𝓞 K), p ∈ normalizedFactors (Ideal.span ({b} : Set (𝓞 K))) →
      vpSmall p (Ideal.span ({b} : Set (𝓞 K))) ≤ vpSmall p (Ideal.span ({a} : Set (𝓞 K)))) :
    ∃ c : 𝓞 K, b * c = a := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  have ha_sp : Ideal.span ({a} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  have hb_sp : Ideal.span ({b} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hb
  have hdvd : Ideal.span ({b} : Set (𝓞 K)) ∣ Ideal.span ({a} : Set (𝓞 K)) := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hb_sp ha_sp, Multiset.le_iff_count]
    intro p
    by_cases hp : p ∈ normalizedFactors (Ideal.span ({b} : Set (𝓞 K)))
    · exact hle p hp
    · rw [Multiset.count_eq_zero.mpr hp]; exact Nat.zero_le _
  have hmem : a ∈ Ideal.span ({b} : Set (𝓞 K)) :=
    (Ideal.dvd_iff_le.mp hdvd) (Ideal.subset_span rfl)
  rcases Ideal.mem_span_singleton.mp hmem with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

private lemma le_vp_span_sum {K : Type} [Field K] [NumberField K]
    {p : Ideal (𝓞 K)} (hp : Prime p) {ι : Type*} (s : Finset ι) (f : ι → 𝓞 K) (m : ℕ)
    (h : ∀ i ∈ s, f i ∈ p ^ m) :
    ∑ i ∈ s, f i ∈ p ^ m :=
  Submodule.sum_mem _ h

private lemma mem_pow_iff_le_vpSmall {K : Type} [Field K] [NumberField K]
    {p : Ideal (𝓞 K)} (hp : Prime p) {x : 𝓞 K} (hx : x ≠ 0) (m : ℕ) :
    x ∈ p ^ m ↔ m ≤ vpSmall p (Ideal.span ({x} : Set (𝓞 K))) := by
  have hx_sp : Ideal.span ({x} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  have hpm_ne : p ^ m ≠ ⊥ := pow_ne_zero m hp.ne_zero
  have h1 : x ∈ p ^ m ↔ p ^ m ∣ Ideal.span ({x} : Set (𝓞 K)) := by
    rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]; rfl
  rw [h1, dvd_iff_normalizedFactors_le_normalizedFactors hpm_ne hx_sp,
    normalizedFactors_pow, normalizedFactors_irreducible hp.irreducible,
    associated_iff_eq.mp (normalize_associated p), Multiset.nsmul_singleton,
    Multiset.le_iff_count]
  constructor
  · intro h
    have hp1 := h p
    rw [Multiset.count_replicate_self] at hp1
    exact hp1
  · intro hm q
    by_cases hq : q = p
    · rw [hq, Multiset.count_replicate_self]; exact hm
    · rw [Multiset.count_replicate, if_neg (Ne.symm hq)]; exact Nat.zero_le _

/-- Lemma 1.1: If `B(x₁, x₂) = 0` for a binary form `B` of degree `n ≥ 1` over `𝓞 K` and
`(x₁, x₂) ≠ (0, 0)` with content ideal `d = span {x₁, x₂}`, then `B(X, Y) = (x₂ X - x₁ Y) E(X, Y)`
with `E i * x₁ ∈ 𝓞 K` and `E i * x₂ ∈ 𝓞 K` for all `i : Fin n` (hence `E i ∈ d⁻¹`). -/
lemma ideal_content_factorization {K : Type} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (x₁ x₂ : 𝓞 K) (hx : x₁ ≠ 0 ∨ x₂ ≠ 0)
    (B : Fin (n + 1) → 𝓞 K) (hzero : evalForm B x₁ x₂ = 0) :
    ∃ E : Fin n → K,
      (∀ i : Fin n, (∃ z₁ : 𝓞 K, (z₁ : K) = E i * (x₁ : K)) ∧
                    (∃ z₂ : 𝓞 K, (z₂ : K) = E i * (x₂ : K))) ∧
      (B 0 : K) = (x₂ : K) * E ⟨0, by omega⟩ ∧
      (∀ i : ℕ, (hi : 1 ≤ i) → (hin : i < n) →
        (B ⟨i, by omega⟩ : K) = (x₂ : K) * E ⟨i, hin⟩ - (x₁ : K) * E ⟨i - 1, by omega⟩) ∧
      (B ⟨n, Nat.lt_succ_self n⟩ : K) = -(x₁ : K) * E ⟨n - 1, by omega⟩ := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  by_cases hx2 : x₂ = 0
  · have hx1 : x₁ ≠ 0 := hx.resolve_right (not_not.mpr hx2)
    have hx1K : (x₁ : K) ≠ 0 := by exact_mod_cast hx1
    have hB0 : B 0 = 0 := by
      have h1 : evalForm B x₁ 0 = B 0 * x₁ ^ n := by
        unfold evalForm
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
        have htail : ∑ i : Fin n, B i.succ * x₁ ^ (n - i.succ.1) * (0 : 𝓞 K) ^ i.succ.1 = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Fin.val_succ, zero_pow (Nat.succ_ne_zero i.1), mul_zero]
        rw [htail, add_zero]
      rw [hx2, h1] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero n hx1)
    refine ⟨fun i => -(B ⟨i.1 + 1, by omega⟩ : K) / (x₁ : K), ?_, ?_, ?_, ?_⟩
    · intro i
      refine ⟨⟨-B ⟨i.1 + 1, by omega⟩, ?_⟩, ⟨0, by simp [hx2]⟩⟩
      push_cast; field_simp [hx1K]
    · simp [hx2, hB0]
    · intro i hi hin
      dsimp only
      have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hx2, hidx]; field_simp [hx1K]; simp
    · have hidx : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      simp only [hidx]
      field_simp [hx1K]
  · by_cases hx1 : x₁ = 0
    · have hx2K : (x₂ : K) ≠ 0 := by exact_mod_cast hx2
      have hBn : B ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        have h1 : evalForm B 0 x₂ = B ⟨n, Nat.lt_succ_self n⟩ * x₂ ^ n := by
          unfold evalForm
          rw [Fin.sum_univ_castSucc]
          have hhead : ∑ i : Fin n, B i.castSucc * (0 : 𝓞 K) ^ (n - i.castSucc.1) * x₂ ^ i.castSucc.1 = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hpos : n - i.castSucc.1 ≠ 0 := by have := i.2; simp; omega
            rw [zero_pow hpos, mul_zero, zero_mul]
          rw [hhead, zero_add]
          simp [Fin.last]
        rw [hx1, h1] at hzero
        exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero n hx2)
      refine ⟨fun i => (B ⟨i.1, by omega⟩ : K) / (x₂ : K), ?_, ?_, ?_, ?_⟩
      · intro i
        refine ⟨⟨0, by simp [hx1]⟩, ⟨B ⟨i.1, by omega⟩, ?_⟩⟩
        field_simp [hx2K]
      · dsimp only; field_simp [hx2K]; rfl
      · intro i hi hin
        rw [hx1]; field_simp [hx2K]; simp
      · simp [hx1, hBn]
    · -- Main case: `x₁ ≠ 0` and `x₂ ≠ 0`
      have hx1K : (x₁ : K) ≠ 0 := by exact_mod_cast hx1
      have hx2K : (x₂ : K) ≠ 0 := by exact_mod_cast hx2
      let numUp : Fin n → 𝓞 K := fun i =>
        ∑ k ∈ Finset.range (i.1 + 1),
          if hk : k < n + 1 then B ⟨k, hk⟩ * x₁ ^ (i.1 - k) * x₂ ^ k else 0
      let numDn : Fin n → 𝓞 K := fun i =>
        -(∑ k ∈ Finset.Ico (i.1 + 1) (n + 1),
          if hk : k < n + 1 then B ⟨k, hk⟩ * x₁ ^ (n - k) * x₂ ^ (k - i.1 - 1) else 0)
      let E : Fin n → K := fun i => (numUp i : K) / (x₂ : K) ^ (i.1 + 1)
      -- Upward = Downward identity: `numUp i * x₁^(n - i) = numDn i * x₂^(i + 1)`
      have hup_dn : ∀ i : Fin n, numUp i * x₁ ^ (n - i.1) = numDn i * x₂ ^ (i.1 + 1) := by
        intro i
        have hsum_eq : numUp i * x₁ ^ (n - i.1) + (-numDn i) * x₂ ^ (i.1 + 1) = evalForm B x₁ x₂ := by
          dsimp only [numUp, numDn]
          rw [neg_neg, Finset.sum_mul, Finset.sum_mul]
          have h1 : (∑ k ∈ Finset.range (i.1 + 1),
              (if hk : k < n + 1 then B ⟨k, hk⟩ * x₁ ^ (i.1 - k) * x₂ ^ k else 0) * x₁ ^ (n - i.1)) =
              ∑ k ∈ Finset.range (i.1 + 1),
                if hk : k < n + 1 then B ⟨k, hk⟩ * x₁ ^ (n - k) * x₂ ^ k else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hki : k ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hkn : k < n + 1 := by omega
            simp only [hkn, ↓reduceDIte]
            have hpow : x₁ ^ (i.1 - k) * x₁ ^ (n - i.1) = x₁ ^ (n - k) := by
              rw [← pow_add]; congr 1; omega
            calc
              B ⟨k, hkn⟩ * x₁ ^ (i.1 - k) * x₂ ^ k * x₁ ^ (n - i.1)
                  = B ⟨k, hkn⟩ * (x₁ ^ (i.1 - k) * x₁ ^ (n - i.1)) * x₂ ^ k := by ring
              _ = B ⟨k, hkn⟩ * x₁ ^ (n - k) * x₂ ^ k := by rw [hpow]
          have h2 : (∑ k ∈ Finset.Ico (i.1 + 1) (n + 1),
              (if hk : k < n + 1 then B ⟨k, hk⟩ * x₁ ^ (n - k) * x₂ ^ (k - i.1 - 1) else 0) * x₂ ^ (i.1 + 1)) =
              ∑ k ∈ Finset.Ico (i.1 + 1) (n + 1),
                if hk : k < n + 1 then B ⟨k, hk⟩ * x₁ ^ (n - k) * x₂ ^ k else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hki : i.1 + 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hkn : k < n + 1 := (Finset.mem_Ico.mp hk).2
            simp only [hkn, ↓reduceDIte]
            rw [mul_assoc, ← pow_add, show k - i.1 - 1 + (i.1 + 1) = k by omega]
          rw [h1, h2, ← Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
            have := Finset.mem_range.mp hk1; have := (Finset.mem_Ico.mp hk2).1; omega)]
          have hunion : Finset.range (i.1 + 1) ∪ Finset.Ico (i.1 + 1) (n + 1) = Finset.range (n + 1) := by
            ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hunion, ← Fin.sum_univ_eq_sum_range (fun k : ℕ => if hk : k < n + 1 then B ⟨k, hk⟩ * x₁ ^ (n - k) * x₂ ^ k else 0) (n + 1)]
          unfold evalForm
          refine Finset.sum_congr rfl fun j _ => by simp [j.2]
        rw [hzero] at hsum_eq
        linear_combination hsum_eq
      refine ⟨E, ?_, ?_, ?_, ?_⟩
      · -- Show `E i * x₁ ∈ 𝓞 K` and `E i * x₂ ∈ 𝓞 K` via `mem_span_of_vp_le`!
        intro i
        have hdiv1 : ∃ z₁ : 𝓞 K, x₂ ^ (i.1 + 1) * z₁ = numUp i * x₁ := by
          by_cases hnum0 : numUp i * x₁ = 0
          · exact ⟨0, by simp [hnum0]⟩
          refine mem_span_of_vp_le (pow_ne_zero (i.1 + 1) hx2) fun p hp => ?_
          have hpr : Prime p := prime_of_normalized_factor p hp
          set e1 := vpSmall p (Ideal.span ({x₁} : Set (𝓞 K)))
          set e2 := vpSmall p (Ideal.span ({x₂} : Set (𝓞 K)))
          have hx2_pow_vp : vpSmall p (Ideal.span ({x₂ ^ (i.1 + 1)} : Set (𝓞 K))) = (i.1 + 1) * e2 := by
            unfold vpSmall
            rw [← Ideal.span_singleton_pow, normalizedFactors_pow, Multiset.count_nsmul]; rfl
          rw [hx2_pow_vp]
          by_cases hle12 : e2 ≤ e1
          · -- Upward: every term of `numUp i` lies in `p ^ (i.1 * e2)`, so `numUp i * x₁ ∈ p ^ ((i.1 + 1) * e2)`
            have hnum_mem : numUp i ∈ p ^ (i.1 * e2) := by
              refine le_vp_span_sum hpr _ _ _ fun k hk => ?_
              have hki : k ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hkn : k < n + 1 := by omega
              simp only [hkn, ↓reduceDIte]
              have hx1_m : x₁ ^ (i.1 - k) ∈ p ^ ((i.1 - k) * e2) := by
                have h1 : x₁ ∈ p ^ e2 := (mem_pow_iff_le_vpSmall hpr hx1 e2).mpr hle12
                rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow h1 (i.1 - k)
              have hx2_m : x₂ ^ k ∈ p ^ (k * e2) := by
                have h2 : x₂ ∈ p ^ e2 := (mem_pow_iff_le_vpSmall hpr hx2 e2).mpr le_rfl
                rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow h2 k
              have hprod : x₁ ^ (i.1 - k) * x₂ ^ k ∈ p ^ (i.1 * e2) := by
                have : p ^ ((i.1 - k) * e2) * p ^ (k * e2) = p ^ (i.1 * e2) := by
                  rw [← pow_add, ← add_mul, Nat.sub_add_cancel hki]
                rw [← this]; exact Ideal.mul_mem_mul hx1_m hx2_m
              rw [mul_assoc]
              exact Ideal.mul_mem_left _ _ hprod
            have hmul_mem : numUp i * x₁ ∈ p ^ ((i.1 + 1) * e2) := by
              have hx1_m : x₁ ∈ p ^ e2 := (mem_pow_iff_le_vpSmall hpr hx1 e2).mpr hle12
              have : p ^ (i.1 * e2) * p ^ e2 = p ^ ((i.1 + 1) * e2) := by
                rw [← pow_add]; congr 1; ring
              rw [← this]; exact Ideal.mul_mem_mul hnum_mem hx1_m
            exact (mem_pow_iff_le_vpSmall hpr hnum0 _).mp hmul_mem
          · -- Downward: `e1 < e2`, use `numUp i * x₁^(n - i) = numDn i * x₂^(i + 1)`
            push Not at hle12
            have hdn_mem : numDn i ∈ p ^ ((n - i.1 - 1) * e1) := by
              refine Submodule.neg_mem _ (le_vp_span_sum hpr _ _ _ fun k hk => ?_)
              have hki : i.1 + 1 ≤ k := (Finset.mem_Ico.mp hk).1
              have hkn : k < n + 1 := (Finset.mem_Ico.mp hk).2
              simp only [hkn, ↓reduceDIte]
              have hx1_m : x₁ ^ (n - k) ∈ p ^ ((n - k) * e1) := by
                have h1 : x₁ ∈ p ^ e1 := (mem_pow_iff_le_vpSmall hpr hx1 e1).mpr le_rfl
                rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow h1 (n - k)
              have hx2_m : x₂ ^ (k - i.1 - 1) ∈ p ^ ((k - i.1 - 1) * e1) := by
                have h2 : x₂ ∈ p ^ e1 := (mem_pow_iff_le_vpSmall hpr hx2 e1).mpr (le_of_lt hle12)
                rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow h2 (k - i.1 - 1)
              have hprod : x₁ ^ (n - k) * x₂ ^ (k - i.1 - 1) ∈ p ^ ((n - i.1 - 1) * e1) := by
                have hi2 := i.2
                have : p ^ ((n - k) * e1) * p ^ ((k - i.1 - 1) * e1) = p ^ ((n - i.1 - 1) * e1) := by
                  rw [← pow_add, ← add_mul]; congr 2; omega
                rw [← this]; exact Ideal.mul_mem_mul hx1_m hx2_m
              rw [mul_assoc]; exact Ideal.mul_mem_left _ _ hprod
            have hrel : (numUp i * x₁) * x₁ ^ (n - i.1 - 1) = numDn i * x₂ ^ (i.1 + 1) := by
              have hi2 := i.2
              rw [mul_assoc, ← pow_succ', show n - i.1 - 1 + 1 = n - i.1 by omega]
              exact hup_dn i
            have hdn_ne : numDn i ≠ 0 := by
              intro h0
              rw [h0, zero_mul] at hrel
              exact mul_ne_zero hnum0 (pow_ne_zero _ hx1) hrel
            have hvp_dn : (n - i.1 - 1) * e1 ≤ vpSmall p (Ideal.span ({numDn i} : Set (𝓞 K))) :=
              (mem_pow_iff_le_vpSmall hpr hdn_ne _).mp hdn_mem
            have hvp_eq : vpSmall p (Ideal.span ({(numUp i * x₁) * x₁ ^ (n - i.1 - 1)} : Set (𝓞 K))) =
                vpSmall p (Ideal.span ({numDn i * x₂ ^ (i.1 + 1)} : Set (𝓞 K))) := by
              rw [hrel]
            have hsp_lhs : Ideal.span ({(numUp i * x₁) * x₁ ^ (n - i.1 - 1)} : Set (𝓞 K)) =
                Ideal.span ({numUp i * x₁} : Set (𝓞 K)) * Ideal.span ({x₁ ^ (n - i.1 - 1)} : Set (𝓞 K)) :=
              (Ideal.span_singleton_mul_span_singleton _ _).symm
            have hsp_rhs : Ideal.span ({numDn i * x₂ ^ (i.1 + 1)} : Set (𝓞 K)) =
                Ideal.span ({numDn i} : Set (𝓞 K)) * Ideal.span ({x₂ ^ (i.1 + 1)} : Set (𝓞 K)) :=
              (Ideal.span_singleton_mul_span_singleton _ _).symm
            rw [hsp_lhs, hsp_rhs] at hvp_eq
            have hsp_num : Ideal.span ({numUp i * x₁} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hnum0
            have hsp_x1p : Ideal.span ({x₁ ^ (n - i.1 - 1)} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero _ hx1)
            have hsp_dn : Ideal.span ({numDn i} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hdn_ne
            have hsp_x2p : Ideal.span ({x₂ ^ (i.1 + 1)} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero _ hx2)
            unfold vpSmall at hvp_eq ⊢
            rw [normalizedFactors_mul hsp_num hsp_x1p,
                normalizedFactors_mul hsp_dn hsp_x2p,
                Multiset.count_add, Multiset.count_add,
                ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow,
                normalizedFactors_pow, normalizedFactors_pow,
                Multiset.count_nsmul, Multiset.count_nsmul] at hvp_eq
            change Multiset.count p (normalizedFactors (Ideal.span ({numUp i * x₁} : Set (𝓞 K)))) +
                (n - i.1 - 1) * e1 =
              vpSmall p (Ideal.span ({numDn i} : Set (𝓞 K))) + (i.1 + 1) * e2 at hvp_eq
            omega
        -- Similarly for `E i * x₂ = numUp i / x₂^i`!
        have hdiv2 : ∃ z₂ : 𝓞 K, x₂ ^ i.1 * z₂ = numUp i := by
          by_cases hnum0 : numUp i = 0
          · exact ⟨0, by simp [hnum0]⟩
          refine mem_span_of_vp_le (pow_ne_zero i.1 hx2) fun p hp => ?_
          have hpr : Prime p := prime_of_normalized_factor p hp
          set e1 := vpSmall p (Ideal.span ({x₁} : Set (𝓞 K)))
          set e2 := vpSmall p (Ideal.span ({x₂} : Set (𝓞 K)))
          have hx2_pow_vp : vpSmall p (Ideal.span ({x₂ ^ i.1} : Set (𝓞 K))) = i.1 * e2 := by
            unfold vpSmall
            rw [← Ideal.span_singleton_pow, normalizedFactors_pow, Multiset.count_nsmul]; rfl
          rw [hx2_pow_vp]
          by_cases hle12 : e2 ≤ e1
          · have hnum_mem : numUp i ∈ p ^ (i.1 * e2) := by
              refine le_vp_span_sum hpr _ _ _ fun k hk => ?_
              have hki : k ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hkn : k < n + 1 := by omega
              simp only [hkn, ↓reduceDIte]
              have hx1_m : x₁ ^ (i.1 - k) ∈ p ^ ((i.1 - k) * e2) := by
                have h1 : x₁ ∈ p ^ e2 := (mem_pow_iff_le_vpSmall hpr hx1 e2).mpr hle12
                rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow h1 (i.1 - k)
              have hx2_m : x₂ ^ k ∈ p ^ (k * e2) := by
                have h2 : x₂ ∈ p ^ e2 := (mem_pow_iff_le_vpSmall hpr hx2 e2).mpr le_rfl
                rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow h2 k
              have hprod : x₁ ^ (i.1 - k) * x₂ ^ k ∈ p ^ (i.1 * e2) := by
                have : p ^ ((i.1 - k) * e2) * p ^ (k * e2) = p ^ (i.1 * e2) := by
                  rw [← pow_add, ← add_mul, Nat.sub_add_cancel hki]
                rw [← this]; exact Ideal.mul_mem_mul hx1_m hx2_m
              rw [mul_assoc]; exact Ideal.mul_mem_left _ _ hprod
            exact (mem_pow_iff_le_vpSmall hpr hnum0 _).mp hnum_mem
          · push Not at hle12
            have hdn_mem : numDn i ∈ p ^ ((n - i.1 - 1) * e1) := by
              refine Submodule.neg_mem _ (le_vp_span_sum hpr _ _ _ fun k hk => ?_)
              have hki : i.1 + 1 ≤ k := (Finset.mem_Ico.mp hk).1
              have hkn : k < n + 1 := (Finset.mem_Ico.mp hk).2
              simp only [hkn, ↓reduceDIte]
              have hx1_m : x₁ ^ (n - k) ∈ p ^ ((n - k) * e1) := by
                have h1 : x₁ ∈ p ^ e1 := (mem_pow_iff_le_vpSmall hpr hx1 e1).mpr le_rfl
                rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow h1 (n - k)
              have hx2_m : x₂ ^ (k - i.1 - 1) ∈ p ^ ((k - i.1 - 1) * e1) := by
                have h2 : x₂ ∈ p ^ e1 := (mem_pow_iff_le_vpSmall hpr hx2 e1).mpr (le_of_lt hle12)
                rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow h2 (k - i.1 - 1)
              have hprod : x₁ ^ (n - k) * x₂ ^ (k - i.1 - 1) ∈ p ^ ((n - i.1 - 1) * e1) := by
                have hi2 := i.2
                have : p ^ ((n - k) * e1) * p ^ ((k - i.1 - 1) * e1) = p ^ ((n - i.1 - 1) * e1) := by
                  rw [← pow_add, ← add_mul]; congr 2; omega
                rw [← this]; exact Ideal.mul_mem_mul hx1_m hx2_m
              rw [mul_assoc]; exact Ideal.mul_mem_left _ _ hprod
            have hrel := hup_dn i
            have hdn_ne : numDn i ≠ 0 := by
              intro h0; rw [h0, zero_mul] at hrel
              exact mul_ne_zero hnum0 (pow_ne_zero _ hx1) hrel
            have hvp_dn : (n - i.1 - 1) * e1 ≤ vpSmall p (Ideal.span ({numDn i} : Set (𝓞 K))) :=
              (mem_pow_iff_le_vpSmall hpr hdn_ne _).mp hdn_mem
            have hvp_eq : vpSmall p (Ideal.span ({numUp i * x₁ ^ (n - i.1)} : Set (𝓞 K))) =
                vpSmall p (Ideal.span ({numDn i * x₂ ^ (i.1 + 1)} : Set (𝓞 K))) := by
              rw [hrel]
            have hsp_lhs : Ideal.span ({numUp i * x₁ ^ (n - i.1)} : Set (𝓞 K)) =
                Ideal.span ({numUp i} : Set (𝓞 K)) * Ideal.span ({x₁ ^ (n - i.1)} : Set (𝓞 K)) :=
              (Ideal.span_singleton_mul_span_singleton _ _).symm
            have hsp_rhs : Ideal.span ({numDn i * x₂ ^ (i.1 + 1)} : Set (𝓞 K)) =
                Ideal.span ({numDn i} : Set (𝓞 K)) * Ideal.span ({x₂ ^ (i.1 + 1)} : Set (𝓞 K)) :=
              (Ideal.span_singleton_mul_span_singleton _ _).symm
            rw [hsp_lhs, hsp_rhs] at hvp_eq
            have hsp_num : Ideal.span ({numUp i} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hnum0
            have hsp_x1p : Ideal.span ({x₁ ^ (n - i.1)} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero _ hx1)
            have hsp_dn : Ideal.span ({numDn i} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hdn_ne
            have hsp_x2p : Ideal.span ({x₂ ^ (i.1 + 1)} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (pow_ne_zero _ hx2)
            unfold vpSmall at hvp_eq ⊢
            rw [normalizedFactors_mul hsp_num hsp_x1p,
                normalizedFactors_mul hsp_dn hsp_x2p,
                Multiset.count_add, Multiset.count_add,
                ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow,
                normalizedFactors_pow, normalizedFactors_pow,
                Multiset.count_nsmul, Multiset.count_nsmul] at hvp_eq
            have hi2 := i.2
            have hsplit : (n - i.1) * e1 = (n - i.1 - 1) * e1 + e1 := by
              conv_lhs => rw [show n - i.1 = (n - i.1 - 1) + 1 by omega]
              rw [add_mul, one_mul]
            change Multiset.count p (normalizedFactors (Ideal.span ({numUp i} : Set (𝓞 K)))) +
                (n - i.1) * e1 =
              vpSmall p (Ideal.span ({numDn i} : Set (𝓞 K))) + (i.1 + 1) * e2 at hvp_eq
            rw [add_mul, one_mul] at hvp_eq
            omega
        rcases hdiv1 with ⟨z₁, hz₁⟩
        rcases hdiv2 with ⟨z₂, hz₂⟩
        refine ⟨⟨z₁, ?_⟩, ⟨z₂, ?_⟩⟩
        · dsimp only [E]
          have h1 : (x₂ : K) ^ (i.1 + 1) * (z₁ : K) = (numUp i : K) * (x₁ : K) := by exact_mod_cast hz₁
          field_simp [hx2K]; linear_combination h1
        · dsimp only [E]
          have h2 : (x₂ : K) ^ i.1 * (z₂ : K) = (numUp i : K) := by exact_mod_cast hz₂
          rw [pow_succ]; field_simp [hx2K]; linear_combination h2
      · -- `B 0 = x₂ * E 0`
        dsimp only [E, numUp]
        simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton,
          Nat.sub_zero, pow_zero, mul_one, Nat.zero_lt_succ, ↓reduceDIte]
        field_simp [hx2K]; rfl
      · -- `B i = x₂ * E i - x₁ * E (i - 1)`
        intro i hi hin
        dsimp only [E]
        have hrec : numUp ⟨i, hin⟩ = numUp ⟨i - 1, by omega⟩ * x₁ + B ⟨i, by omega⟩ * x₂ ^ i := by
          dsimp only [numUp]
          have hi1 : i + 1 = (i - 1 + 1) + 1 := by omega
          rw [hi1, Finset.sum_range_succ, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hki : k ≤ i - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hkn : k < n + 1 := by omega
            simp only [hkn, ↓reduceDIte]
            have hpow : x₁ ^ (i - 1 - k) * x₁ = x₁ ^ (i - k) := by
              rw [← pow_succ]; congr 1; omega
            calc
              B ⟨k, hkn⟩ * x₁ ^ (i - k) * x₂ ^ k
                  = B ⟨k, hkn⟩ * (x₁ ^ (i - 1 - k) * x₁) * x₂ ^ k := by rw [hpow]
              _ = B ⟨k, hkn⟩ * x₁ ^ (i - 1 - k) * x₂ ^ k * x₁ := by ring
          · have hi0 : i - 1 + 1 = i := by omega
            simp only [hi0, show i < n + 1 by omega, ↓reduceDIte, Nat.sub_self, pow_zero, mul_one]
        have hrecK : (numUp ⟨i, hin⟩ : K) =
            (numUp ⟨i - 1, by omega⟩ : K) * (x₁ : K) + (B ⟨i, by omega⟩ : K) * (x₂ : K) ^ i := by
          exact_mod_cast hrec
        have hi_eq : i - 1 + 1 = i := by omega
        rw [hi_eq, hrecK]
        field_simp [hx2K]
        rw [pow_succ]; ring
      · -- `B n = -x₁ * E (n - 1)`
        dsimp only [E]
        have hrel := hup_dn ⟨n - 1, by omega⟩
        have hdn_last : numDn ⟨n - 1, by omega⟩ = -B ⟨n, Nat.lt_succ_self n⟩ := by
          dsimp only [numDn]
          have hIco : Finset.Ico (n - 1 + 1) (n + 1) = {n} := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          rw [hIco, Finset.sum_singleton]
          simp only [Nat.lt_succ_self, ↓reduceDIte, Nat.sub_self, pow_zero, mul_one,
            show n - (n - 1) - 1 = 0 by omega]
        rw [hdn_last, show n - (n - 1) = 1 by omega, pow_one, show n - 1 + 1 = n by omega] at hrel
        have hrelK : (numUp ⟨n - 1, by omega⟩ : K) * (x₁ : K) =
            -(B ⟨n, Nat.lt_succ_self n⟩ : K) * (x₂ : K) ^ n := by exact_mod_cast hrel
        rw [show n - 1 + 1 = n by omega]
        field_simp [hx2K]
        linear_combination hrelK

/-! ### Section 2: Lemma 1.2 (Lattice Bound for Fixed Content Ideal) -/

/-- Lemma 1.2: For a nonzero `(x₁, x₂) ∈ (𝓞 K)²` with content ideal `d_id = span {x₁, x₂}` and
size `R = max ‖ι x₁‖ ‖ι x₂‖`, the number of `F ∈ formsSet ι n X` with `F(x₁, x₂) = c` is at most
`(4 * n * N(d_id)^(1/d) * X / R + 1)^(d * n)`, and at most `1` whenever `R > 2 * n * N(d_id)^(1/d) * X`. -/
lemma lattice_bound_content_ideal {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {n : ℕ} (hn : 1 ≤ n) (x₁ x₂ : 𝓞 K) (hx : x₁ ≠ 0 ∨ x₂ ≠ 0)
    (c : 𝓞 K) {X : ℝ} (hX : 0 ≤ X) :
    let d_id := Ideal.span ({x₁, x₂} : Set (𝓞 K))
    let R := max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖
    let d := Module.finrank ℚ K
    let lam := (Ideal.absNorm d_id : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))
    let S := {F ∈ formsSet ι n X | evalForm F x₁ x₂ = c}
    S.Finite ∧
    (S.ncard : ℝ) ≤ (4 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * X / R + 1) ^ (d * n) ∧
    (2 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * X < R → S.ncard ≤ 1) := by
  classical
  intro d_id R d lam S
  haveI : NeZero n := ⟨by omega⟩
  have hS_fin : S.Finite := (formsSet_finite hK ι n X).subset (fun _ h => h.1)
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_id_ne : d_id ≠ ⊥ := by
    intro hbot
    rcases hx with h1 | h2
    · exact h1 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_insert _ _)))
    · exact h2 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hNd_pos : 0 < (Ideal.absNorm d_id : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hd_id_ne)
  have hR_pos : 0 < R := by
    rcases hx with h1 | h2
    · exact lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hK ι h1)) (le_max_left _ _)
    · exact lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hK ι h2)) (le_max_right _ _)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hNd_pos _
  -- Separation property for elements `z ∈ K` with `z * x₁ ∈ 𝓞 K` and `z * x₂ ∈ 𝓞 K`:
  -- if `z ≠ 0`, then `‖ι z‖ ≥ N(d_id)^(-1/d) = lam`!
  have hsep_inv : ∀ z : K, z ≠ 0 →
      (∃ z₁ : 𝓞 K, (z₁ : K) = z * (x₁ : K)) →
      (∃ z₂ : 𝓞 K, (z₂ : K) = z * (x₂ : K)) →
      lam ≤ ‖ι z‖ := by
    intro z hz ⟨z₁, hz1⟩ ⟨z₂, hz2⟩
    -- Write `z = a / b` with `a, b ∈ 𝓞 K`, `b ≠ 0`. Then `a * x₁ ∈ span {b}` and `a * x₂ ∈ span {b}`,
    -- so `span {a} * d_id ≤ span {b}`, hence `N(b) ∣ N(a) * N(d_id)`, so `N(a) * N(d_id) ≥ N(b)`,
    -- i.e. `‖ι z‖^d * N(d_id) ≥ 1`, hence `‖ι z‖ ≥ N(d_id)^(-1/d)`!
    obtain ⟨a, b, hb_mem, hfrac⟩ := IsFractionRing.div_surjective (A := 𝓞 K) z
    have hb_ne : (b : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero hb_mem
    have hbK : ((b : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hb_ne
    have ha_ne : a ≠ 0 := by
      intro h0; apply hz; rw [← hfrac, h0]; simp
    have hmul_le : Ideal.span ({a} : Set (𝓞 K)) * d_id ≤ Ideal.span ({(b : 𝓞 K)} : Set (𝓞 K)) := by
      have hsp_mul : Ideal.span ({a} : Set (𝓞 K)) * Ideal.span ({x₁, x₂} : Set (𝓞 K)) =
          Ideal.span ({a * x₁, a * x₂} : Set (𝓞 K)) := by
        rw [Ideal.span_mul_span]; congr 1; ext t; simp [Set.mem_mul]
      rw [show d_id = Ideal.span ({x₁, x₂} : Set (𝓞 K)) from rfl, hsp_mul, Ideal.span_le]
      intro t ht; rcases ht with rfl | rfl
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        refine ⟨z₁, ?_⟩
        apply Subtype.ext
        have h1 : (z₁ : K) = ((a : K) / ((b : 𝓞 K) : K)) * (x₁ : K) := by rw [hfrac]; exact hz1
        have h2 : (a : K) * (x₁ : K) = ((b : 𝓞 K) : K) * (z₁ : K) := by
          field_simp [hbK] at h1; linear_combination -h1
        change ((a * x₁ : 𝓞 K) : K) = (((b : 𝓞 K) * z₁ : 𝓞 K) : K)
        push_cast; exact h2
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        refine ⟨z₂, ?_⟩
        apply Subtype.ext
        have h1 : (z₂ : K) = ((a : K) / ((b : 𝓞 K) : K)) * (x₂ : K) := by rw [hfrac]; exact hz2
        have h2 : (a : K) * (x₂ : K) = ((b : 𝓞 K) : K) * (z₂ : K) := by
          field_simp [hbK] at h1; linear_combination -h1
        change ((a * x₂ : 𝓞 K) : K) = (((b : 𝓞 K) * z₂ : 𝓞 K) : K)
        push_cast; exact h2
    rcases Ideal.dvd_iff_le.mpr hmul_le with ⟨J, hJ⟩
    have ha_sp : Ideal.span ({a} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha_ne
    have hndvd : Ideal.absNorm (Ideal.span ({(b : 𝓞 K)} : Set (𝓞 K))) ∣
        Ideal.absNorm (Ideal.span ({a} : Set (𝓞 K)) * d_id) := ⟨Ideal.absNorm J, by rw [hJ, map_mul]⟩
    have hpos_prod : 0 < Ideal.absNorm (Ideal.span ({a} : Set (𝓞 K)) * d_id) :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mul_ne_zero ha_sp hd_id_ne))
    have hle_n : Ideal.absNorm (Ideal.span ({(b : 𝓞 K)} : Set (𝓞 K))) ≤
        Ideal.absNorm (Ideal.span ({a} : Set (𝓞 K))) * Ideal.absNorm d_id := by
      simpa only [map_mul] using Nat.le_of_dvd hpos_prod hndvd
    have hpow_ge : 1 ≤ ‖ι z‖ ^ d * (Ideal.absNorm d_id : ℝ) := by
      have hz_eq : ι z = ι (a : K) / ι ((b : 𝓞 K) : K) := by rw [← hfrac, map_div₀]
      rw [hz_eq, norm_div, div_pow,
        norm_pow_finrank_eq_absNorm_span hK ι a,
        norm_pow_finrank_eq_absNorm_span hK ι (b : 𝓞 K)]
      have hNb_pos : 0 < (Ideal.absNorm (Ideal.span ({(b : 𝓞 K)} : Set (𝓞 K))) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hb_ne))
      rw [div_mul_eq_mul_div, one_le_div hNb_pos]
      exact_mod_cast hle_n
    have hpow_ge2 : (Ideal.absNorm d_id : ℝ)⁻¹ ≤ ‖ι z‖ ^ d := by
      rw [inv_le_iff_one_le_mul₀' hNd_pos]; linarith
    have hr := Real.rpow_le_rpow (inv_nonneg.mpr (le_of_lt hNd_pos)) hpow_ge2 (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_natCast ‖ι z‖ d, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel (ne_of_gt hd_pos_r), Real.rpow_one,
      Real.inv_rpow (le_of_lt hNd_pos), ← Real.rpow_neg (le_of_lt hNd_pos)] at hr
    exact hr
  refine ⟨hS_fin, ?_, ?_⟩
  · by_cases hne : S.Nonempty
    · rcases hne with ⟨F₀, hF₀⟩
      -- Map each `F ∈ S` to its quotient tuple `E : Fin n → K` from Lemma 1.1 applied to `F - F₀`
      have hfac : ∀ F : ↥S, ∃ E : Fin n → K,
          (∀ i : Fin n, (∃ z₁ : 𝓞 K, (z₁ : K) = E i * (x₁ : K)) ∧
                        (∃ z₂ : 𝓞 K, (z₂ : K) = E i * (x₂ : K))) ∧
          (∀ i : Fin n, ‖ι (E i)‖ ≤ 2 * (n : ℝ) * X / R) ∧
          ((F.1 0 - F₀ 0 : 𝓞 K) : K) = (x₂ : K) * E ⟨0, by omega⟩ ∧
          (∀ i : ℕ, (hi : 1 ≤ i) → (hin : i < n) →
            ((F.1 ⟨i, by omega⟩ - F₀ ⟨i, by omega⟩ : 𝓞 K) : K) =
              (x₂ : K) * E ⟨i, hin⟩ - (x₁ : K) * E ⟨i - 1, by omega⟩) ∧
          ((F.1 ⟨n, Nat.lt_succ_self n⟩ - F₀ ⟨n, Nat.lt_succ_self n⟩ : 𝓞 K) : K) =
            -(x₁ : K) * E ⟨n - 1, by omega⟩ := by
        intro ⟨F, hF⟩
        let B : Fin (n + 1) → 𝓞 K := fun i => F i - F₀ i
        have hB_zero : evalForm B x₁ x₂ = 0 := by
          have hsub : evalForm B x₁ x₂ = evalForm F x₁ x₂ - evalForm F₀ x₁ x₂ := by
            unfold evalForm B
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hsub, hF.2, hF₀.2, sub_self]
        obtain ⟨E, hE_int, hE0, hEi, hEn⟩ := ideal_content_factorization hn x₁ x₂ hx B hB_zero
        have hB_norm : ∀ i : Fin (n + 1), ‖ι (B i : K)‖ ≤ 2 * X := fun i => by
          have h1 : ‖ι (F i : K)‖ ≤ X := (Finset.le_sup' (f := fun j : Fin (n + 1) => ‖ι (F j : K)‖) (Finset.mem_univ i)).trans hF.1
          have h2 : ‖ι (F₀ i : K)‖ ≤ X := (Finset.le_sup' (f := fun j : Fin (n + 1) => ‖ι (F₀ j : K)‖) (Finset.mem_univ i)).trans hF₀.1
          calc
            ‖ι (B i : K)‖ = ‖ι (F i : K) - ι (F₀ i : K)‖ := by simp [B, map_sub]
            _ ≤ ‖ι (F i : K)‖ + ‖ι (F₀ i : K)‖ := norm_sub_le _ _
            _ ≤ 2 * X := by linarith
        have hE_norm : ∀ i : Fin n, ‖ι (E i)‖ ≤ 2 * (n : ℝ) * X / R := by
          by_cases h2ge1 : ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖
          · have hR_eq : R = ‖ι (x₂ : K)‖ := max_eq_right h2ge1
            have hstep : ∀ k : ℕ, (hk : k < n) → ‖ι (E ⟨k, hk⟩)‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) * X / R := by
              intro k
              induction k with
              | zero =>
                intro hk
                have h0 : ‖ι (x₂ : K)‖ * ‖ι (E ⟨0, hk⟩)‖ = ‖ι (B 0 : K)‖ := by
                  rw [← norm_mul, ← map_mul, ← hE0]
                rw [le_div_iff₀ hR_pos, hR_eq, mul_comm]
                calc
                  ‖ι (x₂ : K)‖ * ‖ι (E ⟨0, hk⟩)‖ = ‖ι (B 0 : K)‖ := h0
                  _ ≤ 2 * X := hB_norm 0
                  _ = 2 * ((0 + 1 : ℕ) : ℝ) * X := by norm_num
              | succ m ih =>
                intro hk
                have hrec := hEi (m + 1) (by omega) hk
                have hidx : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hidx] at hrec
                have h1 : (x₂ : K) * E ⟨m + 1, hk⟩ = (B ⟨m + 1, by omega⟩ : K) + (x₁ : K) * E ⟨m, by omega⟩ := by
                  dsimp only [B]; linear_combination -hrec
                have hnorm_eq : R * ‖ι (E ⟨m + 1, hk⟩)‖ ≤ 2 * X + R * ‖ι (E ⟨m, by omega⟩)‖ := by
                  rw [hR_eq, ← norm_mul, ← map_mul, h1, map_add, map_mul]
                  have htri := norm_add_le (ι (B ⟨m + 1, by omega⟩ : K)) (ι (x₁ : K) * ι (E ⟨m, by omega⟩))
                  rw [norm_mul] at htri
                  have hmul := mul_le_mul_of_nonneg_right h2ge1 (norm_nonneg (ι (E ⟨m, by omega⟩)))
                  linarith [hB_norm ⟨m + 1, by omega⟩]
                have hih : R * ‖ι (E ⟨m, by omega⟩)‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) * X := by
                  rw [mul_comm]; exact (le_div_iff₀ hR_pos).mp (ih (by omega))
                rw [le_div_iff₀ hR_pos, mul_comm]
                push_cast at hih ⊢
                linarith
            intro i
            refine (hstep i.1 i.2).trans (div_le_div_of_nonneg_right ?_ (le_of_lt hR_pos))
            have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.2
            nlinarith
          · push Not at h2ge1
            have hR_eq : R = ‖ι (x₁ : K)‖ := max_eq_left (le_of_lt h2ge1)
            have hstep : ∀ k : ℕ, (hk : k < n) → ‖ι (E ⟨n - 1 - k, by omega⟩)‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) * X / R := by
              intro k
              induction k with
              | zero =>
                intro hk
                have hidx0 : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                have h0 : ‖ι (x₁ : K)‖ * ‖ι (E ⟨n - 1 - 0, by omega⟩)‖ = ‖ι (B ⟨n, Nat.lt_succ_self n⟩ : K)‖ := by
                  rw [hidx0, ← norm_mul, ← map_mul,
                    show (x₁ : K) * E ⟨n - 1, by omega⟩ = -(B ⟨n, Nat.lt_succ_self n⟩ : K) by dsimp only [B]; linear_combination hEn,
                    map_neg, norm_neg]
                rw [le_div_iff₀ hR_pos, hR_eq, mul_comm]
                calc
                  ‖ι (x₁ : K)‖ * ‖ι (E ⟨n - 1 - 0, by omega⟩)‖ = ‖ι (B ⟨n, Nat.lt_succ_self n⟩ : K)‖ := h0
                  _ ≤ 2 * X := hB_norm ⟨n, Nat.lt_succ_self n⟩
                  _ = 2 * ((0 + 1 : ℕ) : ℝ) * X := by norm_num
              | succ m ih =>
                intro hk
                have hrec := hEi (n - 1 - m) (by omega) (by omega)
                have hidx1 : (⟨n - 1 - m - 1, by omega⟩ : Fin n) = ⟨n - 1 - (m + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hidx1] at hrec
                have h1 : (x₁ : K) * E ⟨n - 1 - (m + 1), by omega⟩ =
                    (x₂ : K) * E ⟨n - 1 - m, by omega⟩ - (B ⟨n - 1 - m, by omega⟩ : K) := by
                  dsimp only [B]; linear_combination hrec
                have hnorm_eq : R * ‖ι (E ⟨n - 1 - (m + 1), by omega⟩)‖ ≤
                    2 * X + R * ‖ι (E ⟨n - 1 - m, by omega⟩)‖ := by
                  rw [hR_eq, ← norm_mul, ← map_mul, h1, map_sub, map_mul]
                  have htri := norm_sub_le (ι (x₂ : K) * ι (E ⟨n - 1 - m, by omega⟩)) (ι (B ⟨n - 1 - m, by omega⟩ : K))
                  rw [norm_mul] at htri
                  have hmul := mul_le_mul_of_nonneg_right (le_of_lt h2ge1) (norm_nonneg (ι (E ⟨n - 1 - m, by omega⟩)))
                  linarith [hB_norm ⟨n - 1 - m, by omega⟩]
                have hih : R * ‖ι (E ⟨n - 1 - m, by omega⟩)‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) * X := by
                  rw [mul_comm]; exact (le_div_iff₀ hR_pos).mp (ih (by omega))
                rw [le_div_iff₀ hR_pos, mul_comm]
                push_cast at hih ⊢
                linarith
            intro i
            have hi2 := i.2
            have hi_eq : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            have hbd := hstep (n - 1 - i.1) (by omega)
            rw [hi_eq] at hbd
            refine hbd.trans (div_le_div_of_nonneg_right ?_ (le_of_lt hR_pos))
            have hi_le : ((n - 1 - i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 - i.1 + 1 ≤ n by omega)
            nlinarith
        exact ⟨E, hE_int, hE_norm, hE0, hEi, hEn⟩
      choose Eof hE_int hE_norm hE0 hEi hEn using hfac
      have hEof_inj : Function.Injective Eof := by
        intro F₁ F₂ hEq
        apply Subtype.ext; funext j
        apply Subtype.ext
        have hdiff : ((F₁.1 j - F₀ j : 𝓞 K) : K) = ((F₂.1 j - F₀ j : 𝓞 K) : K) := by
          rcases j with ⟨k, hk⟩
          by_cases hk0 : k = 0
          · subst hk0
            change ((F₁.1 0 - F₀ 0 : 𝓞 K) : K) = ((F₂.1 0 - F₀ 0 : 𝓞 K) : K)
            rw [hE0 F₁, hE0 F₂, hEq]
          · by_cases hkn : k < n
            · rw [hEi F₁ k (by omega) hkn, hEi F₂ k (by omega) hkn, hEq]
            · have hk_eq : k = n := by omega
              subst hk_eq; rw [hEn F₁, hEn F₂, hEq]
        push_cast at hdiff
        exact sub_left_inj.mp hdiff
      let SFin : Finset (↥S) := (hS_fin.toFinset.attach).map
        ⟨fun x => ⟨x.1, hS_fin.mem_toFinset.mp x.2⟩, fun x y h => Subtype.ext (Subtype.mk.inj h)⟩
      -- Image of `SFin` in coordinate `i` lies in a `lam`-separated ball of radius `2 n X / R`
      let CoordSet : Fin n → Finset K := fun i => SFin.image (fun F => Eof F i)
      have hcoord_bd : ∀ i : Fin n, (CoordSet i).card ≤
          (4 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * X / R + 1) ^ d := by
        intro i
        have hpack := packing_K hK ι (S := CoordSet i) (c := 0) (R := 2 * (n : ℝ) * X / R) (lam := lam)
          hlam_pos (by positivity)
          (fun z hz => by
            rcases Finset.mem_image.mp hz with ⟨F, _, rfl⟩
            simpa only [sub_zero] using hE_norm F i)
          (fun z₁ hz₁ z₂ hz₂ hne => by
            rcases Finset.mem_image.mp hz₁ with ⟨F₁, _, rfl⟩
            rcases Finset.mem_image.mp hz₂ with ⟨F₂, _, rfl⟩
            obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ := hE_int F₁ i
            obtain ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩ := hE_int F₂ i
            have hdiff := hsep_inv (Eof F₁ i - Eof F₂ i) (sub_ne_zero.mpr hne)
              ⟨a1 - a2, by change (a1 : K) - (a2 : K) = _; rw [ha1, ha2]; ring⟩
              ⟨b1 - b2, by change (b1 : K) - (b2 : K) = _; rw [hb1, hb2]; ring⟩
            simpa only [map_sub] using hdiff)
        refine hpack.trans (le_of_eq ?_)
        congr 1; congr 1
        dsimp only [lam]
        rw [Real.rpow_neg (le_of_lt hNd_pos), div_inv_eq_mul]
        ring
      have hS_le_prod : (S.ncard : ℝ) ≤ ∏ i : Fin n, ((CoordSet i).card : ℝ) := by
        have h1 : S.ncard = SFin.card := by
          have hfin_eq : S.ncard = hS_fin.toFinset.card := by
            rw [← Set.ncard_coe_finset hS_fin.toFinset, Set.Finite.coe_toFinset]
          rw [hfin_eq]
          dsimp only [SFin]; rw [Finset.card_map, Finset.card_attach]
        have h2 : SFin.card ≤ (Fintype.piFinset CoordSet).card := by
          calc
            SFin.card = (SFin.image Eof).card := (Finset.card_image_of_injective _ hEof_inj).symm
            _ ≤ (Fintype.piFinset CoordSet).card := Finset.card_le_card fun f hf => by
              rcases Finset.mem_image.mp hf with ⟨F, hF, rfl⟩
              rw [Fintype.mem_piFinset]
              intro i; exact Finset.mem_image_of_mem _ hF
        rw [← h1, Fintype.card_piFinset] at h2
        exact_mod_cast h2
      calc
        (S.ncard : ℝ) ≤ ∏ i : Fin n, ((CoordSet i).card : ℝ) := hS_le_prod
        _ ≤ ∏ _i : Fin n, (4 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * X / R + 1) ^ d :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hcoord_bd i)
        _ = (4 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * X / R + 1) ^ (d * n) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty, Nat.cast_zero]
      positivity
  · -- Uniqueness when `2 * n * N(d_id)^(1/d) * X < R`
    intro hR_big
    by_contra hgt; push Not at hgt
    have hcard2 : 1 < S.ncard := hgt
    obtain ⟨F₁, hF₁, F₂, hF₂, hne⟩ := (Set.one_lt_ncard hS_fin).mp hcard2
    let B : Fin (n + 1) → 𝓞 K := fun i => F₁ i - F₂ i
    have hB_zero : evalForm B x₁ x₂ = 0 := by
      have hsub : evalForm B x₁ x₂ = evalForm F₁ x₁ x₂ - evalForm F₂ x₁ x₂ := by
        unfold evalForm B; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hF₁.2, hF₂.2, sub_self]
    obtain ⟨E, hE_int, hE0, hEi, hEn⟩ := ideal_content_factorization hn x₁ x₂ hx B hB_zero
    have hB_norm : ∀ i : Fin (n + 1), ‖ι (B i : K)‖ ≤ 2 * X := fun i => by
      have h1 : ‖ι (F₁ i : K)‖ ≤ X := (Finset.le_sup' (f := fun j : Fin (n + 1) => ‖ι (F₁ j : K)‖) (Finset.mem_univ i)).trans hF₁.1
      have h2 : ‖ι (F₂ i : K)‖ ≤ X := (Finset.le_sup' (f := fun j : Fin (n + 1) => ‖ι (F₂ j : K)‖) (Finset.mem_univ i)).trans hF₂.1
      calc
        ‖ι (B i : K)‖ = ‖ι (F₁ i : K) - ι (F₂ i : K)‖ := by simp [B, map_sub]
        _ ≤ ‖ι (F₁ i : K)‖ + ‖ι (F₂ i : K)‖ := norm_sub_le _ _
        _ ≤ 2 * X := by linarith
    have hE_zero : ∀ i : Fin n, E i = 0 := by
      have hE_norm : ∀ i : Fin n, ‖ι (E i)‖ < lam := by
        have hlt_lam : 2 * (n : ℝ) * X / R < lam := by
          dsimp only [lam]
          rw [Real.rpow_neg (le_of_lt hNd_pos), div_lt_iff₀ hR_pos, inv_mul_eq_div,
            lt_div_iff₀ (Real.rpow_pos_of_pos hNd_pos _)]
          linarith
        by_cases h2ge1 : ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖
        · have hR_eq : R = ‖ι (x₂ : K)‖ := max_eq_right h2ge1
          have hstep : ∀ k : ℕ, (hk : k < n) → ‖ι (E ⟨k, hk⟩)‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) * X / R := by
            intro k; induction k with
            | zero =>
              intro hk
              rw [le_div_iff₀ hR_pos, hR_eq, mul_comm, ← norm_mul, ← map_mul, ← hE0]
              simpa using hB_norm 0
            | succ m ih =>
              intro hk
              have hrec := hEi (m + 1) (by omega) hk
              have hidx : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx] at hrec
              have h1 : (x₂ : K) * E ⟨m + 1, hk⟩ = (B ⟨m + 1, by omega⟩ : K) + (x₁ : K) * E ⟨m, by omega⟩ := by
                dsimp only [B]; linear_combination -hrec
              have hnorm_eq : R * ‖ι (E ⟨m + 1, hk⟩)‖ ≤ 2 * X + R * ‖ι (E ⟨m, by omega⟩)‖ := by
                rw [hR_eq, ← norm_mul, ← map_mul, h1, map_add, map_mul]
                have htri := norm_add_le (ι (B ⟨m + 1, by omega⟩ : K)) (ι (x₁ : K) * ι (E ⟨m, by omega⟩))
                rw [norm_mul] at htri
                have := mul_le_mul_of_nonneg_right h2ge1 (norm_nonneg (ι (E ⟨m, by omega⟩)))
                linarith [hB_norm ⟨m + 1, by omega⟩]
              have hih : R * ‖ι (E ⟨m, by omega⟩)‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) * X := by
                rw [mul_comm]; exact (le_div_iff₀ hR_pos).mp (ih (by omega))
              rw [le_div_iff₀ hR_pos, mul_comm]; push_cast at hih ⊢; linarith
          intro i
          refine lt_of_le_of_lt ((hstep i.1 i.2).trans (div_le_div_of_nonneg_right ?_ (le_of_lt hR_pos))) hlt_lam
          have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.2
          nlinarith
        · push Not at h2ge1
          have hR_eq : R = ‖ι (x₁ : K)‖ := max_eq_left (le_of_lt h2ge1)
          have hstep : ∀ k : ℕ, (hk : k < n) → ‖ι (E ⟨n - 1 - k, by omega⟩)‖ ≤ 2 * ((k + 1 : ℕ) : ℝ) * X / R := by
            intro k; induction k with
            | zero =>
              intro hk
              have hidx0 : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx0, le_div_iff₀ hR_pos, hR_eq, mul_comm, ← norm_mul, ← map_mul,
                show (x₁ : K) * E ⟨n - 1, by omega⟩ = -(B ⟨n, Nat.lt_succ_self n⟩ : K) by dsimp only [B]; linear_combination hEn,
                map_neg, norm_neg]
              simpa using hB_norm ⟨n, Nat.lt_succ_self n⟩
            | succ m ih =>
              intro hk
              have hrec := hEi (n - 1 - m) (by omega) (by omega)
              have hidx1 : (⟨n - 1 - m - 1, by omega⟩ : Fin n) = ⟨n - 1 - (m + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx1] at hrec
              have h1 : (x₁ : K) * E ⟨n - 1 - (m + 1), by omega⟩ =
                  (x₂ : K) * E ⟨n - 1 - m, by omega⟩ - (B ⟨n - 1 - m, by omega⟩ : K) := by
                dsimp only [B]; linear_combination hrec
              have hnorm_eq : R * ‖ι (E ⟨n - 1 - (m + 1), by omega⟩)‖ ≤
                  2 * X + R * ‖ι (E ⟨n - 1 - m, by omega⟩)‖ := by
                rw [hR_eq, ← norm_mul, ← map_mul, h1, map_sub, map_mul]
                have htri := norm_sub_le (ι (x₂ : K) * ι (E ⟨n - 1 - m, by omega⟩)) (ι (B ⟨n - 1 - m, by omega⟩ : K))
                rw [norm_mul] at htri
                have := mul_le_mul_of_nonneg_right (le_of_lt h2ge1) (norm_nonneg (ι (E ⟨n - 1 - m, by omega⟩)))
                linarith [hB_norm ⟨n - 1 - m, by omega⟩]
              have hih : R * ‖ι (E ⟨n - 1 - m, by omega⟩)‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) * X := by
                rw [mul_comm]; exact (le_div_iff₀ hR_pos).mp (ih (by omega))
              rw [le_div_iff₀ hR_pos, mul_comm]; push_cast at hih ⊢; linarith
          intro i
          have hi2 := i.2
          have hi_eq : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          have hbd := hstep (n - 1 - i.1) (by omega)
          rw [hi_eq] at hbd
          refine lt_of_le_of_lt (hbd.trans (div_le_div_of_nonneg_right ?_ (le_of_lt hR_pos))) hlt_lam
          have hi_le : ((n - 1 - i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 - i.1 + 1 ≤ n by omega)
          nlinarith
      intro i
      by_contra hEi_ne
      have hge := hsep_inv (E i) hEi_ne (hE_int i).1 (hE_int i).2
      linarith [hE_norm i]
    apply hne; funext j; apply Subtype.ext
    have hBj : (B j : K) = 0 := by
      rcases j with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; change (B 0 : K) = 0; rw [hE0, hE_zero _, mul_zero]
      · by_cases hkn : k < n
        · rw [hEi k (by omega) hkn, hE_zero _, hE_zero _, mul_zero, mul_zero, sub_zero]
        · have hk_eq : k = n := by omega
          subst hk_eq; rw [hEn, hE_zero _, mul_zero]
    dsimp only [B] at hBj
    push_cast at hBj
    exact sub_eq_zero.mp hBj

/-! ### Section 3: Non-Separable Forms Bound (Zero-Resultant Derivative Trick) -/

/-- Univariate polynomial `P_F(T) = ∑_{i=0}^n (F i : K) T^(n - i)` associated to a binary form `F`. -/
noncomputable def formToPoly {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Fin (n + 1) → 𝓞 K) : Polynomial K :=
  ∑ i : Fin (n + 1), Polynomial.C (F i : K) * Polynomial.X ^ (n - i.1)

lemma nonsep_forms_count {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) {n : ℕ} (hn : 2 ≤ n) {X : ℝ} (hX : 1 ≤ X) :
    let Bad := {F ∈ formsSet ι n X | F 0 = 0 ∨ ¬ (formToPoly F).Separable}
    Bad.Finite ∧ (Bad.ncard : ℝ) ≤ (n : ℝ) * ((ballSet ι X).ncard : ℝ) ^ n := by
  classical
  intro Bad
  haveI : NeZero n := ⟨by omega⟩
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
  -- For `g ∈ Base1` (`g 0 ≠ 0`), `formToPoly F = G_poly + C (F (last n))` where `G_poly' ≠ 0` has `≤ n - 1` roots in `ℂ`!
  have hfib1 : ∀ g ∈ Base1, (hBad_fin.toFinset.filter (fun F => proj F = g)).card ≤ n - 1 := by
    intro g hg
    have hg0 : g 0 ≠ 0 := (Finset.mem_filter.mp hg).2
    let G_poly : Polynomial ℂ :=
      ∑ i : Fin n, Polynomial.C (ι (g i : K)) * Polynomial.X ^ (n - i.1)
    have hG_deg : G_poly.natDegree = n := by
      have hcoeff_n : G_poly.coeff n = ι (g 0 : K) := by
        dsimp only [G_poly]
        rw [Polynomial.finset_sum_coeff]
        rw [Finset.sum_eq_single (0 : Fin n)]
        · simp
        · intro i _ hi0
          have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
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
    -- Every `F` in the fiber has `ι (F (last n)) = -G_poly.eval r` for some root `r` of `G_poly'`!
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
      -- Map `formToPoly F` to `ℂ`: it equals `G_poly + C (ι (F (last n)))` and is not separable over `ℂ`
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
        intro hsepC
        exact hnot_sep ((Polynomial.separable_map ι).mp hsepC)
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
  -- Sum over `Base = Base0 ∪ Base1`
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

/-! ### Section 4: Lemma 1.3 (Congruence Lemma) and Proposition 1.4 (Small Solutions Bound) -/

private lemma dvd_iff_le_vpSmall {K : Type} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I ∣ J ↔ ∀ p : Ideal (𝓞 K), Prime p → vpSmall p I ≤ vpSmall p J := by
  classical
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hJ, Multiset.le_iff_count]
  constructor
  · intro h p _; exact h p
  · intro h p
    by_cases hp : p ∈ normalizedFactors I
    · exact h p (prime_of_normalized_factor p hp)
    · rw [Multiset.count_eq_zero.mpr hp]; exact Nat.zero_le _

private lemma vpSmall_prime_pow {K : Type} [Field K] [NumberField K]
    {p q : Ideal (𝓞 K)} (hpr : Prime p) (k : ℕ) :
    vpSmall q (p ^ k) = if q = p then k else 0 := by
  classical
  unfold vpSmall
  have hirr : Irreducible p := hpr.irreducible
  have hnf : normalizedFactors p = {p} := by
    have h1 := normalizedFactors_irreducible hirr
    have hnorm : normalize p = p := by
      have : Associated (normalize p) p := normalize_associated p
      exact associated_iff_eq.mp this
    rwa [hnorm] at h1
  rw [normalizedFactors_pow, hnf, Multiset.count_nsmul, Multiset.count_singleton]
  split_ifs with hqp
  · simp [hqp]
  · simp [hqp]

private lemma le_pow_iff_le_vpSmall {K : Type} [Field K] [NumberField K]
    {p I : Ideal (𝓞 K)} (hpr : Prime p) (hI : I ≠ ⊥) (k : ℕ) :
    I ≤ p ^ k ↔ k ≤ vpSmall p I := by
  classical
  rw [← Ideal.dvd_iff_le, dvd_iff_le_vpSmall (pow_ne_zero k hpr.ne_zero) hI]
  constructor
  · intro h
    have h1 := h p hpr
    rwa [vpSmall_prime_pow hpr, if_pos rfl] at h1
  · intro hk q _
    rw [vpSmall_prime_pow hpr]
    split_ifs with hqp
    · subst hqp; exact hk
    · exact Nat.zero_le _

open Classical in
private lemma quot_factor_fiber_le {K : Type} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hle : I ≤ J) :
    ∀ (S : Finset (𝓞 K ⧸ I)),
      S.card * Ideal.absNorm J ≤ Ideal.absNorm I * (S.image (Ideal.Quotient.factor hle)).card := by
  classical
  have hJ : J ≠ ⊥ := fun h0 => hI (le_bot_iff.mp (h0 ▸ hle))
  have hfinI : Finite (𝓞 K ⧸ I) := by
    apply Nat.finite_of_card_ne_zero
    change Submodule.cardQuot I ≠ 0
    rw [← Ideal.absNorm_apply]; exact mt Ideal.absNorm_eq_zero_iff.mp hI
  have hfinJ : Finite (𝓞 K ⧸ J) := by
    apply Nat.finite_of_card_ne_zero
    change Submodule.cardQuot J ≠ 0
    rw [← Ideal.absNorm_apply]; exact mt Ideal.absNorm_eq_zero_iff.mp hJ
  letI : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  letI : Fintype (𝓞 K ⧸ J) := Fintype.ofFinite _
  let f := Ideal.Quotient.factor hle
  have hcardI : Fintype.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
    rw [← Nat.card_eq_fintype_card]; exact (Ideal.absNorm_apply I).symm
  have hcardJ : Fintype.card (𝓞 K ⧸ J) = Ideal.absNorm J := by
    rw [← Nat.card_eq_fintype_card]; exact (Ideal.absNorm_apply J).symm
  let Ker : Finset (𝓞 K ⧸ I) := Finset.univ.filter (fun x => f x = 0)
  have hker_mul : Ker.card * Fintype.card (𝓞 K ⧸ J) = Fintype.card (𝓞 K ⧸ I) := by
    have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
    have hfib_eq : ∀ y : 𝓞 K ⧸ J, (Finset.univ.filter (fun x => f x = y)).card = Ker.card := by
      intro y
      obtain ⟨x₀, rfl⟩ := hsurj y
      refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_sub, hx.2, sub_self]
      · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
      · intro z hz
        rw [Finset.mem_filter] at hz
        refine ⟨z + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right z x₀⟩
        rw [map_add, hz.2, zero_add]
    have htot := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (𝓞 K ⧸ I)))
      (t := (Finset.univ : Finset (𝓞 K ⧸ J))) (f := f) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at htot
    rw [htot, Finset.sum_congr rfl (fun y _ => hfib_eq y), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hcardI, hcardJ] at hker_mul
  intro S
  have hfib_le : ∀ y ∈ S.image f, (S.filter (fun x => f x = y)).card ≤ Ker.card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩
    have hinj : Set.InjOn (fun x => x - x₀) ((S.filter (fun x => f x = f x₀)) : Set _) :=
      fun _ _ _ _ h => sub_left_inj.mp h
    have hsub : (S.filter (fun x => f x = f x₀)).image (fun x => x - x₀) ⊆ Ker := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_sub, (Finset.mem_filter.mp hx).2, sub_self]⟩
    calc
      (S.filter (fun x => f x = f x₀)).card
          = ((S.filter (fun x => f x = f x₀)).image (fun x => x - x₀)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ Ker.card := Finset.card_le_card hsub
  have hS_le : S.card ≤ (S.image f).card * Ker.card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem f hx)]
    calc
      ∑ y ∈ S.image f, (S.filter (fun x => f x = y)).card
          ≤ ∑ _y ∈ S.image f, Ker.card := Finset.sum_le_sum hfib_le
      _ = (S.image f).card * Ker.card := by rw [Finset.sum_const, smul_eq_mul]
  calc
    S.card * Ideal.absNorm J ≤ (S.image f).card * Ker.card * Ideal.absNorm J := Nat.mul_le_mul_right _ hS_le
    _ = (S.image f).card * (Ker.card * Ideal.absNorm J) := by ring
    _ = Ideal.absNorm I * (S.image f).card := by rw [hker_mul, mul_comm]

/-- Lemma 1.3 (Congruence lemma for fixed content ideal):
For `d_id^n ∣ span {h}`, `a₀ ≠ 0`, `x₂ ∈ d_id \ {0}` with `span {x₂} = d_id * v`,
`#{x₁ ∈ d_id | |x₁| ≤ |x₂|, span {x₁, x₂} = d_id, a₀ x₁^n ≡ h (mod x₂ d_id^(n-1))} ≤ C * N(h) * n^ω(v)`. -/
lemma congruence_lemma_content_ideal {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_cong : ℝ, 0 < C_cong ∧ ∀ {h : 𝓞 K}, h ≠ 0 →
      ∀ {d_id v : Ideal (𝓞 K)}, d_id ≠ ⊥ → v ≠ ⊥ →
        d_id ^ n ∣ Ideal.span ({h} : Set (𝓞 K)) →
        ∀ {a₀ x₂ : 𝓞 K}, a₀ ≠ 0 → x₂ ≠ 0 → Ideal.span ({x₂} : Set (𝓞 K)) = d_id * v →
          let Sol : Set (𝓞 K) :=
            {x₁ : 𝓞 K | x₁ ∈ d_id ∧ ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧
              Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧
              a₀ * x₁ ^ n - h ∈ Ideal.span ({x₂} : Set (𝓞 K)) * d_id ^ (n - 1)}
          Sol.Finite ∧ (Sol.ncard : ℝ) ≤
            C_cong * (Ideal.absNorm (Ideal.span ({h} : Set (𝓞 K))) : ℝ) * (n : ℝ) ^ omegaIdeal v := by
  classical
  let d := Module.finrank ℚ K
  have hn_ne : (n : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let BadN : Finset (Ideal (𝓞 K)) := (normalizedFactors (Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K)))).toFinset
  let C_n : ℝ := ∏ p ∈ BadN, ((Ideal.absNorm p : ℝ) ^
    (2 * ((Associates.mk p).count (Associates.mk (Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K)))).factors) + 1))
  have hCn_ge1 : 1 ≤ C_n := by
    have : (∏ _p ∈ BadN, (1 : ℝ)) ≤ C_n := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
      have hp_ne : p ≠ ⊥ := (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
      have hq1 : (1 : ℝ) ≤ (Ideal.absNorm p : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp_ne)
      exact one_le_pow₀ hq1
    simpa using this
  refine ⟨(3 : ℝ) ^ d * C_n, by positivity, ?_⟩
  intro h hh d_id v hd_ne hv_ne hdn_dvd a₀ x₂ ha₀ hx₂ hx2_eq Sol
  have hSol_fin : Sol.Finite := (ballSet_finite hK ι ‖ι (x₂ : K)‖).subset (fun _ hx => hx.2.1)
  refine ⟨hSol_fin, ?_⟩
  by_cases hne : Sol.Nonempty
  · rcases hne with ⟨x₁₀, hx₁₀⟩
    have hx2_sp : Ideal.span ({x₂} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx₂
    have ha0_sp : Ideal.span ({a₀} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha₀
    have hh_sp : Ideal.span ({h} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hh
    -- Define `g = span {a₀} ⊔ v` and `v'` with `v = g * v'`
    let g : Ideal (𝓞 K) := Ideal.span ({a₀} : Set (𝓞 K)) ⊔ v
    have hg_ne : g ≠ ⊥ := fun h0 => hv_ne (le_bot_iff.mp (h0 ▸ le_sup_right))
    have hg_dvd_v : g ∣ v := Ideal.dvd_iff_le.mpr le_sup_right
    rcases hg_dvd_v with ⟨v', hv_eq⟩
    have hv'_ne : v' ≠ ⊥ := fun h0 => hv_ne (by rw [hv_eq, h0, Ideal.mul_bot])
    -- Bound `N(g) ≤ N(h)`!
    have hNg_le : Ideal.absNorm g ≤ Ideal.absNorm (Ideal.span ({h} : Set (𝓞 K))) := by
      have ha0_g : a₀ ∈ g := (le_sup_left : Ideal.span ({a₀} : Set (𝓞 K)) ≤ g) (Ideal.subset_span rfl)
      have h1 : a₀ * x₁₀ ^ n ∈ g * d_id ^ n :=
        Ideal.mul_mem_mul ha0_g (Ideal.pow_mem_pow hx₁₀.1 n)
      have h2 : a₀ * x₁₀ ^ n - h ∈ g * d_id ^ n := by
        have hmem := hx₁₀.2.2.2
        have heq : Ideal.span ({x₂} : Set (𝓞 K)) * d_id ^ (n - 1) = v * d_id ^ n := by
          rw [hx2_eq, mul_assoc, mul_comm v, ← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega, mul_comm]
        rw [heq] at hmem
        exact (Ideal.mul_mono_left le_sup_right) hmem
      have hh_mem : h ∈ g * d_id ^ n := by
        have := Ideal.sub_mem _ h1 h2
        simpa only [sub_sub_cancel] using this
      have hle_g : Ideal.span ({h} : Set (𝓞 K)) ≤ g :=
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh_mem)).trans Ideal.mul_le_left
      rcases Ideal.dvd_iff_le.mpr hle_g with ⟨Q, hQ⟩
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hh_sp))
        ⟨Ideal.absNorm Q, by rw [hQ, map_mul]⟩
    -- Step A: `Sol.ncard ≤ 3^d * Q₂.card` where `Q₂ = Sol.image (mk (span {x₂}))`
    let SFin := hSol_fin.toFinset
    let q2 := Ideal.Quotient.mk (Ideal.span ({x₂} : Set (𝓞 K)))
    let Q₂ := SFin.image q2
    have hS_le_Q2 : (SFin.card : ℝ) ≤ (3 : ℝ) ^ d * (Q₂.card : ℝ) := by
      have hfib_le : ∀ q ∈ Q₂, ((SFin.filter (fun x => q2 x = q)).card : ℝ) ≤ (3 : ℝ) ^ d := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨r₀, _, rfl⟩
        have hpack := packing_ideal_coset hK ι hx2_sp r₀ 0 (norm_nonneg (ι (x₂ : K)))
        have hsub : ((SFin.filter (fun x => q2 x = q2 r₀)) : Set (𝓞 K)) ⊆
            {z : 𝓞 K | ‖ι (z : K) - 0‖ ≤ ‖ι (x₂ : K)‖ ∧ z - r₀ ∈ Ideal.span ({x₂} : Set (𝓞 K))} := by
          intro x hx
          have hxS := hSol_fin.mem_toFinset.mp (Finset.mem_filter.mp hx).1
          exact ⟨by simpa only [sub_zero] using hxS.2.1, Ideal.Quotient.eq.mp (Finset.mem_filter.mp hx).2⟩
        have hnc : (SFin.filter (fun x => q2 x = q2 r₀)).card ≤
            ({z : 𝓞 K | ‖ι (z : K) - 0‖ ≤ ‖ι (x₂ : K)‖ ∧ z - r₀ ∈ Ideal.span ({x₂} : Set (𝓞 K))}).ncard := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub hpack.1
        have hlam_eq : (Ideal.absNorm (Ideal.span ({x₂} : Set (𝓞 K))) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = ‖ι (x₂ : K)‖ := by
          rw [← norm_pow_finrank_eq_absNorm_span hK ι x₂, ← Real.rpow_natCast _ d,
            ← Real.rpow_mul (norm_nonneg _),
            mul_one_div_cancel (by exact_mod_cast Nat.ne_of_gt (finrank_pos_of_isQOrIQ hK)),
            Real.rpow_one]
        have hx2_pos : 0 < ‖ι (x₂ : K)‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hK ι hx₂)
        calc
          ((SFin.filter (fun x => q2 x = q2 r₀)).card : ℝ)
              ≤ (2 * ‖ι (x₂ : K)‖ / (Ideal.absNorm (Ideal.span ({x₂} : Set (𝓞 K))) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + 1) ^ d :=
            (Nat.cast_le.mpr hnc).trans hpack.2
          _ = (3 : ℝ) ^ d := by
            rw [hlam_eq, mul_div_cancel_right₀ _ (ne_of_gt hx2_pos)]; norm_num
      calc
        (SFin.card : ℝ) = ∑ q ∈ Q₂, ((SFin.filter (fun x => q2 x = q)).card : ℝ) := by
          rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem q2 hx)]
        _ ≤ ∑ _q ∈ Q₂, (3 : ℝ) ^ d := Finset.sum_le_sum hfib_le
        _ = (3 : ℝ) ^ d * (Q₂.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Step B: `Q₂.card ≤ N(g) * Q'.card` where `Q' = SFin.image (mk (d_id * v'))`!
    have hle_dv : Ideal.span ({x₂} : Set (𝓞 K)) ≤ d_id * v' := by
      rw [hx2_eq, hv_eq, mul_comm g v', ← mul_assoc]; exact Ideal.mul_le_left
    let q' := Ideal.Quotient.mk (d_id * v')
    let Q' := SFin.image q'
    have hQ2_le_Q' : Q₂.card ≤ Ideal.absNorm g * Q'.card := by
      have hfac := quot_factor_fiber_le hx2_sp hle_dv Q₂
      have himg_eq : Q₂.image (Ideal.Quotient.factor hle_dv) = Q' := by
        ext y; simp only [Q₂, Q', Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨q2 x, ⟨x, hx, rfl⟩, rfl⟩
      have hNx2 : Ideal.absNorm (Ideal.span ({x₂} : Set (𝓞 K))) = Ideal.absNorm (d_id * v') * Ideal.absNorm g := by
        rw [hx2_eq, hv_eq, mul_comm g v', ← mul_assoc, map_mul]
      rw [himg_eq, hNx2] at hfac
      have hNdv'_pos : 0 < Ideal.absNorm (d_id * v') :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mul_ne_zero hd_ne hv'_ne))
      have h1 : Q₂.card * Ideal.absNorm (d_id * v') ≤ (Ideal.absNorm g * Q'.card) * Ideal.absNorm (d_id * v') := by
        linarith
      exact Nat.le_of_mul_le_mul_right h1 hNdv'_pos
    -- Step C: Inject `Q'` into `Π p : P, 𝓞 K ⧸ p ^ (a p + e p)` where `P = (normalizedFactors v').toFinset`!
    let P : Finset (Ideal (𝓞 K)) := (normalizedFactors v').toFinset
    let aExp : Ideal (𝓞 K) → ℕ := fun p => vpSmall p d_id
    let eExp : Ideal (𝓞 K) → ℕ := fun p => vpSmall p v'
    let toPi : 𝓞 K → ∀ p : P, 𝓞 K ⧸ p.1 ^ (aExp p.1 + eExp p.1) :=
      fun x p => Ideal.Quotient.mk (p.1 ^ (aExp p.1 + eExp p.1)) x
    have hPi_card_le : (Q'.card : ℝ) ≤ (SFin.image toPi).card := by
      -- Every two elements `x, y ∈ SFin` with `toPi x = toPi y` satisfy `q' x = q' y`!
      have hdesc : ∀ x ∈ SFin, ∀ y ∈ SFin, toPi x = toPi y → q' x = q' y := by
        intro x hx y hy hpi
        have hxS := hSol_fin.mem_toFinset.mp hx
        have hyS := hSol_fin.mem_toFinset.mp hy
        apply Ideal.Quotient.eq.mpr
        by_cases hxy : x - y = 0
        · rw [hxy]; exact Submodule.zero_mem _
        -- Check `vpSmall q (d_id * v') ≤ vpSmall q (span {x - y})` for every prime `q`!
        have hdvd_xy : d_id * v' ∣ Ideal.span ({x - y} : Set (𝓞 K)) := by
          have hdv'_ne : d_id * v' ≠ ⊥ := mul_ne_zero hd_ne hv'_ne
          have hsp_ne : Ideal.span ({x - y} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hxy
          rw [dvd_iff_le_vpSmall hdv'_ne hsp_ne]
          intro q hq_pr
          have hvp_mul : vpSmall q (d_id * v') = vpSmall q d_id + vpSmall q v' := by
            unfold vpSmall; rw [normalizedFactors_mul hd_ne hv'_ne, Multiset.count_add]
          rw [hvp_mul]
          by_cases hqP : q ∈ P
          · have hq_mem : x - y ∈ q ^ (aExp q + eExp q) :=
              Ideal.Quotient.eq.mp (congrFun hpi ⟨q, hqP⟩)
            exact (mem_pow_iff_le_vpSmall hq_pr hxy _).mp hq_mem
          · have he0 : vpSmall q v' = 0 :=
              Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hqP)
            rw [he0, add_zero]
            have hxy_d : x - y ∈ d_id := Ideal.sub_mem _ hxS.1 hyS.1
            have hd_le_qa : d_id ≤ q ^ vpSmall q d_id := (le_pow_iff_le_vpSmall hq_pr hd_ne _).mpr le_rfl
            exact (mem_pow_iff_le_vpSmall hq_pr hxy _).mp (hd_le_qa hxy_d)
        exact Ideal.dvd_iff_le.mp hdvd_xy (Ideal.subset_span rfl)
      have hcard_le : Q'.card ≤ (SFin.image toPi).card := by
        let back : (∀ p : P, 𝓞 K ⧸ p.1 ^ (aExp p.1 + eExp p.1)) → 𝓞 K ⧸ (d_id * v') := fun t =>
          if ht : t ∈ SFin.image toPi then q' (Finset.mem_image.mp ht).choose else 0
        have hsurj : Q' ⊆ (SFin.image toPi).image back := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rw [Finset.mem_image]
          refine ⟨toPi x, Finset.mem_image_of_mem toPi hx, ?_⟩
          dsimp only [back]
          rw [dif_pos (Finset.mem_image_of_mem toPi hx)]
          exact hdesc _ (Finset.mem_image.mp (Finset.mem_image_of_mem toPi hx)).choose_spec.1 x hx
            (Finset.mem_image.mp (Finset.mem_image_of_mem toPi hx)).choose_spec.2
        exact (Finset.card_le_card hsurj).trans Finset.card_image_le
      exact_mod_cast hcard_le
    -- Step D: For each `p ∈ P`, bound `(SFin.image (fun x => mk_{p^(a+e)} x)).card` via `card_units_pow_eq_one_prime_pow`!
    let Coord : ∀ p : P, Finset (𝓞 K ⧸ p.1 ^ (aExp p.1 + eExp p.1)) :=
      fun p => SFin.image (fun x => Ideal.Quotient.mk (p.1 ^ (aExp p.1 + eExp p.1)) x)
    have hcoord_bd : ∀ p : P, ((Coord p).card : ℝ) ≤
        (if (n : 𝓞 K) ∈ p.1 then
          ((Ideal.absNorm p.1 : ℝ) ^ (2 * ((Associates.mk p.1).count
            (Associates.mk (Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K)))).factors) + 1))
        else (n : ℝ)) := by
      intro ⟨p, hpP⟩
      have hpr : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hpP)
      have hp_ne : p ≠ ⊥ := hpr.ne_zero
      have hp_isPrime : p.IsPrime := Ideal.isPrime_of_prime hpr
      have hp_max : p.IsMaximal := Ideal.IsPrime.isMaximal hp_isPrime hp_ne
      let pSpec : HeightOneSpectrum (𝓞 K) := ⟨p, hp_isPrime, hp_ne⟩
      have he_pos : 1 ≤ eExp p := Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp hpP))
      -- Show `vpSmall p (span {x₁₀}) = aExp p` (since `span {x₁₀, x₂} = d_id` and `v_p(x₂) ≥ aExp p + eExp p > aExp p`)
      have hx10_ne : x₁₀ ≠ 0 := by
        intro h0
        have hsp_eq : Ideal.span ({x₂} : Set (𝓞 K)) = d_id := by
          rw [← hx₁₀.2.2.1, h0]
          apply le_antisymm
          · exact Ideal.span_mono (by intro z hz; exact Set.mem_insert_of_mem _ hz)
          · rw [Ideal.span_le]; rintro z (rfl | rfl); exact Submodule.zero_mem _; exact Ideal.subset_span rfl
        have hv_top : v = ⊤ := by
          have : d_id * v = d_id * ⊤ := by rw [← hx2_eq, hsp_eq, Ideal.mul_top]
          exact mul_left_cancel₀ hd_ne this
        have hv'_top : v' = ⊤ := by
          have h1 : ⊤ ≤ v' := by rw [← hv_top, hv_eq]; exact Ideal.mul_le_right
          exact top_le_iff.mp h1
        have hp_mem := Multiset.mem_toFinset.mp hpP
        rw [hv'_top, Ideal.one_eq_top.symm, normalizedFactors_one] at hp_mem
        exact Multiset.notMem_zero p hp_mem
      have hx10_vp : vpSmall p (Ideal.span ({x₁₀} : Set (𝓞 K))) = aExp p := by
        have hge : aExp p ≤ vpSmall p (Ideal.span ({x₁₀} : Set (𝓞 K))) := by
          have hd_le_pa : d_id ≤ p ^ aExp p := (le_pow_iff_le_vpSmall hpr hd_ne _).mpr le_rfl
          exact (mem_pow_iff_le_vpSmall hpr hx10_ne _).mp (hd_le_pa hx₁₀.1)
        by_contra hne_vp
        have hgt : aExp p + 1 ≤ vpSmall p (Ideal.span ({x₁₀} : Set (𝓞 K))) := by omega
        have hx10_in : x₁₀ ∈ p ^ (aExp p + 1) := (mem_pow_iff_le_vpSmall hpr hx10_ne _).mpr hgt
        have hx2_vp : aExp p + 1 ≤ vpSmall p (Ideal.span ({x₂} : Set (𝓞 K))) := by
          rw [hx2_eq, hv_eq]
          unfold vpSmall
          rw [normalizedFactors_mul hd_ne (mul_ne_zero hg_ne hv'_ne),
            normalizedFactors_mul hg_ne hv'_ne, Multiset.count_add, Multiset.count_add]
          change aExp p + 1 ≤ aExp p + (vpSmall p g + eExp p)
          omega
        have hx2_in : x₂ ∈ p ^ (aExp p + 1) := (mem_pow_iff_le_vpSmall hpr hx₂ _).mpr hx2_vp
        have hd_in : d_id ≤ p ^ (aExp p + 1) := by
          rw [← hx₁₀.2.2.1, Ideal.span_le]
          rintro z (rfl | rfl); exact hx10_in; exact hx2_in
        have hcnt_ge : aExp p + 1 ≤ vpSmall p d_id := (le_pow_iff_le_vpSmall hpr hd_ne _).mp hd_in
        change aExp p + 1 ≤ aExp p at hcnt_ge
        omega
      -- Key fact: `span {x₁₀} ⊔ p ^ (aExp p + eExp p) = p ^ (aExp p)`!
      have hsup_eq : Ideal.span ({x₁₀} : Set (𝓞 K)) ⊔ p ^ (aExp p + eExp p) = p ^ aExp p := by
        apply le_antisymm
        · exact sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
            ((mem_pow_iff_le_vpSmall hpr hx10_ne _).mpr (le_of_eq hx10_vp.symm))))
            (Ideal.pow_le_pow_right (by omega))
        · set J := Ideal.span ({x₁₀} : Set (𝓞 K)) ⊔ p ^ (aExp p + eExp p)
          have hJ_ne : J ≠ ⊥ := by
            intro h0
            have : p ^ (aExp p + eExp p) ≤ ⊥ := h0 ▸ (le_sup_right : p ^ (aExp p + eExp p) ≤ J)
            exact pow_ne_zero _ hp_ne (le_bot_iff.mp this)
          rw [← Ideal.dvd_iff_le, dvd_iff_le_vpSmall hJ_ne (pow_ne_zero _ hp_ne)]
          intro q hq
          by_cases hqp : q = p
          · subst hqp
            have h1 : vpSmall q J ≤ vpSmall q (Ideal.span ({x₁₀} : Set (𝓞 K))) :=
              (dvd_iff_le_vpSmall hJ_ne (mt Ideal.span_singleton_eq_bot.mp hx10_ne)).mp
                (Ideal.dvd_iff_le.mpr le_sup_left) q hq
            have hpk : vpSmall q (q ^ aExp q) = aExp q := by
              rw [vpSmall_prime_pow hq, if_pos rfl]
            rw [hpk]; exact h1.trans (le_of_eq hx10_vp)
          · have h1 : vpSmall q J ≤ vpSmall q (p ^ (aExp p + eExp p)) :=
              (dvd_iff_le_vpSmall hJ_ne (pow_ne_zero _ hp_ne)).mp
                (Ideal.dvd_iff_le.mpr le_sup_right) q hq
            have h0 : vpSmall q (p ^ (aExp p + eExp p)) = 0 := by
              rw [vpSmall_prime_pow hpr, if_neg hqp]
            omega
      -- Also `vpSmall p (span {a₀}) = vpSmall p g` (since `v = g * v'` with `vpSmall p v' ≥ 1`)!
      have ha0_vp : vpSmall p (Ideal.span ({a₀} : Set (𝓞 K))) = vpSmall p g := by
        have hge : vpSmall p g ≤ vpSmall p (Ideal.span ({a₀} : Set (𝓞 K))) :=
          (dvd_iff_le_vpSmall hg_ne ha0_sp).mp (Ideal.dvd_iff_le.mpr le_sup_left) p hpr
        by_contra hne_vp
        have hgt : vpSmall p g + 1 ≤ vpSmall p (Ideal.span ({a₀} : Set (𝓞 K))) := by omega
        have ha0_in : a₀ ∈ p ^ (vpSmall p g + 1) := (mem_pow_iff_le_vpSmall hpr ha₀ _).mpr hgt
        have hv_in : v ≤ p ^ (vpSmall p g + 1) := by
          rw [le_pow_iff_le_vpSmall hpr hv_ne, hv_eq]
          unfold vpSmall; rw [normalizedFactors_mul hg_ne hv'_ne, Multiset.count_add]
          change vpSmall p g + 1 ≤ vpSmall p g + eExp p; omega
        have hg_in : g ≤ p ^ (vpSmall p g + 1) :=
          sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha0_in)) hv_in
        have h1 := (le_pow_iff_le_vpSmall hpr hg_ne _).mp hg_in
        omega
      -- Every `x ∈ SFin` gives a unit `u ∈ (𝓞 K ⧸ p ^ eExp p)ˣ` with `u ^ n = 1` and `mk (r * x₁₀) = mk x` mod `p^(a+e)`!
      let SolU := {u : (𝓞 K ⧸ pSpec.asIdeal ^ eExp p)ˣ // u ^ n = 1}
      have hex_u : ∀ q ∈ Coord ⟨p, hpP⟩, ∃ u : SolU,
          ∀ r : 𝓞 K, Ideal.Quotient.mk (p ^ eExp p) r = u.1.1 →
            Ideal.Quotient.mk (p ^ (aExp p + eExp p)) (r * x₁₀) = q := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
        have hxS := hSol_fin.mem_toFinset.mp hx
        have hx_in_pa : x ∈ p ^ aExp p := ((le_pow_iff_le_vpSmall hpr hd_ne _).mpr le_rfl) hxS.1
        rw [← hsup_eq] at hx_in_pa
        rcases Submodule.mem_sup.mp hx_in_pa with ⟨y, hy, z, hz, hyz⟩
        rcases Ideal.mem_span_singleton.mp hy with ⟨r, rfl⟩
        have hx_sub_rx : x - r * x₁₀ ∈ p ^ (aExp p + eExp p) := by
          have : x - r * x₁₀ = z := by linear_combination -hyz
          rw [this]; exact hz
        -- Show `r ∉ p` (otherwise `x ∈ p^(a+1)`, contradicting `span {x, x₂} = d_id`)!
        have hr_not_p : r ∉ p := by
          intro hrp
          have hrx : r * x₁₀ ∈ p ^ (aExp p + 1) := by
            rw [pow_succ']
            exact Ideal.mul_mem_mul hrp ((mem_pow_iff_le_vpSmall hpr hx10_ne _).mpr (le_of_eq hx10_vp.symm))
          have hz1 : z ∈ p ^ (aExp p + 1) := Ideal.pow_le_pow_right (by omega) hz
          have hx_in : x ∈ p ^ (aExp p + 1) := by
            rw [← hyz, mul_comm x₁₀ r]; exact Ideal.add_mem _ hrx hz1
          have hx2_in : x₂ ∈ p ^ (aExp p + 1) := by
            have hx2_vp : aExp p + 1 ≤ vpSmall p (Ideal.span ({x₂} : Set (𝓞 K))) := by
              rw [hx2_eq, hv_eq]; unfold vpSmall
              rw [normalizedFactors_mul hd_ne (mul_ne_zero hg_ne hv'_ne),
                normalizedFactors_mul hg_ne hv'_ne, Multiset.count_add, Multiset.count_add]
              change aExp p + 1 ≤ aExp p + (vpSmall p g + eExp p); omega
            exact (mem_pow_iff_le_vpSmall hpr hx₂ _).mpr hx2_vp
          have hd_in : d_id ≤ p ^ (aExp p + 1) := by
            rw [← hxS.2.2.1, Ideal.span_le]; rintro w (rfl | rfl); exact hx_in; exact hx2_in
          have h1 := (le_pow_iff_le_vpSmall hpr hd_ne _).mp hd_in
          change aExp p + 1 ≤ aExp p at h1; omega
        -- Since `r ∉ p` and `p` is maximal, `mk r` is a unit in `𝓞 K ⧸ p ^ eExp p`!
        have hr_cop : IsCoprime (Ideal.span ({r} : Set (𝓞 K))) (p ^ eExp p) := by
          have h1 : Ideal.span ({r} : Set (𝓞 K)) ⊔ p = ⊤ := by
            by_contra hne_top
            have heq := hp_max.eq_of_le hne_top le_sup_right
            have hr_in_sup : r ∈ Ideal.span ({r} : Set (𝓞 K)) ⊔ p :=
              (le_sup_left : Ideal.span ({r} : Set (𝓞 K)) ≤ _) (Ideal.subset_span rfl)
            rw [← heq] at hr_in_sup
            exact hr_not_p hr_in_sup
          exact (Ideal.isCoprime_iff_sup_eq.mpr h1).pow_right
        have hunit : IsUnit (Ideal.Quotient.mk (p ^ eExp p) r) := by
          rcases Ideal.isCoprime_iff_exists.mp hr_cop with ⟨s1, hs1, s2, hs2, h12⟩
          rcases Ideal.mem_span_singleton.mp hs1 with ⟨r_inv, rfl⟩
          refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (p ^ eExp p) r_inv, ?_⟩
          rw [← map_mul, ← map_one (Ideal.Quotient.mk (p ^ eExp p)), Ideal.Quotient.eq]
          have : r * r_inv - 1 = -s2 := by linear_combination h12
          rw [this]; exact Submodule.neg_mem _ hs2
        rcases hunit with ⟨u, hu⟩
        -- Show `u ^ n = 1`!
        have hu_pow : u ^ n = 1 := by
          apply Units.ext
          change (u : 𝓞 K ⧸ p ^ eExp p) ^ n = 1
          rw [hu, ← map_pow, ← map_one (Ideal.Quotient.mk (p ^ eExp p)), Ideal.Quotient.eq]
          by_cases hrn1 : r ^ n - 1 = 0
          · rw [hrn1]; exact Submodule.zero_mem _
          -- Show `a₀ * (r^n - 1) * x₁₀^n ∈ p ^ (vpSmall p g + n * aExp p + eExp p)`!
          have hdiff_mem : a₀ * (x ^ n - x₁₀ ^ n) ∈ p ^ (vpSmall p g + n * aExp p + eExp p) := by
            have h1 := Ideal.sub_mem _ hxS.2.2.2 hx₁₀.2.2.2
            have heq : a₀ * (x ^ n - x₁₀ ^ n) = (a₀ * x ^ n - h) - (a₀ * x₁₀ ^ n - h) := by ring
            rw [heq]
            have hdv_eq : Ideal.span ({x₂} : Set (𝓞 K)) * d_id ^ (n - 1) = g * d_id ^ n * v' := by
              rw [hx2_eq, hv_eq]
              have : d_id * (g * v') * d_id ^ (n - 1) = g * (d_id * d_id ^ (n - 1)) * v' := by ring
              rw [this, ← pow_succ', show n - 1 + 1 = n by omega]
            rw [hdv_eq] at h1
            have hle_p : g * d_id ^ n * v' ≤ p ^ (vpSmall p g + n * aExp p + eExp p) := by
              rw [le_pow_iff_le_vpSmall hpr (mul_ne_zero (mul_ne_zero hg_ne (pow_ne_zero n hd_ne)) hv'_ne)]
              unfold vpSmall
              rw [normalizedFactors_mul (mul_ne_zero hg_ne (pow_ne_zero n hd_ne)) hv'_ne,
                normalizedFactors_mul hg_ne (pow_ne_zero n hd_ne),
                normalizedFactors_pow, Multiset.count_add, Multiset.count_add, Multiset.count_nsmul]
              rfl
            exact hle_p h1
          have hxn_diff : x ^ n - (r * x₁₀) ^ n ∈ p ^ (n * aExp p + eExp p) := by
            have hsum_eq : x ^ n - (r * x₁₀) ^ n =
                (x - r * x₁₀) * ∑ k ∈ Finset.range n, x ^ k * (r * x₁₀) ^ (n - 1 - k) := by
              have := geom_sum₂_mul x (r * x₁₀) n
              linear_combination -this
            rw [hsum_eq]
            have hterm_mem : ∑ k ∈ Finset.range n, x ^ k * (r * x₁₀) ^ (n - 1 - k) ∈ p ^ ((n - 1) * aExp p) := by
              refine Submodule.sum_mem _ fun k hk => ?_
              have hkn : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
              have hx_pa : x ∈ p ^ aExp p := by
                rw [← hyz, mul_comm x₁₀ r]
                exact Ideal.add_mem _ (Ideal.mul_mem_left _ r ((mem_pow_iff_le_vpSmall hpr hx10_ne _).mpr (le_of_eq hx10_vp.symm)))
                  (Ideal.pow_le_pow_right (by omega) hz)
              have hrx_pa : r * x₁₀ ∈ p ^ aExp p :=
                Ideal.mul_mem_left _ r ((mem_pow_iff_le_vpSmall hpr hx10_ne _).mpr (le_of_eq hx10_vp.symm))
              have h1 : x ^ k ∈ p ^ (k * aExp p) := by rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow hx_pa k
              have h2 : (r * x₁₀) ^ (n - 1 - k) ∈ p ^ ((n - 1 - k) * aExp p) := by
                rw [mul_comm, pow_mul]; exact Ideal.pow_mem_pow hrx_pa (n - 1 - k)
              have hpow : p ^ (k * aExp p) * p ^ ((n - 1 - k) * aExp p) = p ^ ((n - 1) * aExp p) := by
                rw [← pow_add, ← add_mul, Nat.add_sub_of_le hkn]
              rw [← hpow]; exact Ideal.mul_mem_mul h1 h2
            have hpow : p ^ (aExp p + eExp p) * p ^ ((n - 1) * aExp p) = p ^ (n * aExp p + eExp p) := by
              rw [← pow_add]; congr 1
              have : (n - 1) * aExp p + aExp p = n * aExp p := by
                conv_rhs => rw [show n = (n - 1) + 1 by omega]
                rw [add_mul, one_mul]
              omega
            rw [← hpow]; exact Ideal.mul_mem_mul hx_sub_rx hterm_mem
          have ha0_xn_diff : a₀ * (x ^ n - (r * x₁₀) ^ n) ∈ p ^ (vpSmall p g + n * aExp p + eExp p) := by
            have ha0_mem : a₀ ∈ p ^ vpSmall p g := (mem_pow_iff_le_vpSmall hpr ha₀ _).mpr (le_of_eq ha0_vp.symm)
            rw [add_assoc, pow_add]
            exact Ideal.mul_mem_mul ha0_mem hxn_diff
          have hprod_mem : a₀ * (r ^ n - 1) * x₁₀ ^ n ∈ p ^ (vpSmall p g + n * aExp p + eExp p) := by
            have heq : a₀ * (r ^ n - 1) * x₁₀ ^ n = a₀ * (x ^ n - x₁₀ ^ n) - a₀ * (x ^ n - (r * x₁₀) ^ n) := by ring
            rw [heq]; exact Ideal.sub_mem _ hdiff_mem ha0_xn_diff
          have hprod_ne : a₀ * (r ^ n - 1) * x₁₀ ^ n ≠ 0 :=
            mul_ne_zero (mul_ne_zero ha₀ hrn1) (pow_ne_zero n hx10_ne)
          have hvp_prod := (mem_pow_iff_le_vpSmall hpr hprod_ne _).mp hprod_mem
          have hvp_split : vpSmall p (Ideal.span ({a₀ * (r ^ n - 1) * x₁₀ ^ n} : Set (𝓞 K))) =
              vpSmall p (Ideal.span ({a₀} : Set (𝓞 K))) +
              vpSmall p (Ideal.span ({r ^ n - 1} : Set (𝓞 K))) +
              n * vpSmall p (Ideal.span ({x₁₀} : Set (𝓞 K))) := by
            have hsp1 : Ideal.span ({a₀ * (r ^ n - 1) * x₁₀ ^ n} : Set (𝓞 K)) =
                Ideal.span ({a₀} : Set (𝓞 K)) * Ideal.span ({r ^ n - 1} : Set (𝓞 K)) *
                Ideal.span ({x₁₀} : Set (𝓞 K)) ^ n := by
              rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
                Ideal.span_singleton_mul_span_singleton]
            rw [hsp1]; unfold vpSmall
            have hrn1_sp : Ideal.span ({r ^ n - 1} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hrn1
            have hx10_sp : Ideal.span ({x₁₀} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx10_ne
            rw [normalizedFactors_mul (mul_ne_zero ha0_sp hrn1_sp) (pow_ne_zero n hx10_sp),
              normalizedFactors_mul ha0_sp hrn1_sp, normalizedFactors_pow,
              Multiset.count_add, Multiset.count_add, Multiset.count_nsmul]
          rw [hvp_split, ha0_vp, hx10_vp] at hvp_prod
          exact (mem_pow_iff_le_vpSmall hpr hrn1 _).mpr (by omega)
        refine ⟨⟨u, hu_pow⟩, ?_⟩
        intro r' hr'
        have hrr' : r' - r ∈ p ^ eExp p := Ideal.Quotient.eq.mp (hr'.trans hu)
        have hdiff_x : r' * x₁₀ - x ∈ p ^ (aExp p + eExp p) := by
          have h1 : (r' - r) * x₁₀ ∈ p ^ (aExp p + eExp p) := by
            rw [add_comm, pow_add]
            exact Ideal.mul_mem_mul hrr' ((mem_pow_iff_le_vpSmall hpr hx10_ne _).mpr (le_of_eq hx10_vp.symm))
          have heq : r' * x₁₀ - x = (r' - r) * x₁₀ - (x - r * x₁₀) := by ring
          rw [heq]; exact Ideal.sub_mem _ h1 hx_sub_rx
        exact Ideal.Quotient.eq.mpr hdiff_x
      -- Map `q ∈ Coord p` injectively into `SolU`!
      choose uof huof using hex_u
      let uof' : {q // q ∈ Coord ⟨p, hpP⟩} → SolU := fun q => uof q.1 q.2
      have huof_inj : Function.Injective uof' := by
        intro q₁ q₂ heq
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (uof' q₁).1.1
        have h1 := huof q₁.1 q₁.2 r hr
        have h2 := huof q₂.1 q₂.2 r (hr.trans (congrArg (fun u : SolU => u.1.1) heq))
        exact Subtype.ext (h1.symm.trans h2)
      have hnc : (Coord ⟨p, hpP⟩).card ≤ Nat.card SolU := by
        rw [← Fintype.card_coe]
        exact (Nat.card_eq_fintype_card (α := {q // q ∈ Coord ⟨p, hpP⟩})).symm.le.trans
          (Nat.card_le_card_of_injective uof' huof_inj)
      have hpr_bd := card_units_pow_eq_one_prime_pow pSpec n (eExp p) hn he_pos
      have hcast : ((Coord ⟨p, hpP⟩).card : ℝ) ≤
          ((if (n : 𝓞 K) ∈ p then
            (Ideal.absNorm p) ^ (2 * ((Associates.mk p).count
              (Associates.mk (Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K)))).factors) + 1)
          else n : ℕ) : ℝ) := by
        exact_mod_cast (hnc.trans hpr_bd)
      refine hcast.trans (le_of_eq ?_)
      split_ifs <;> push_cast <;> rfl
    -- Multiply `hcoord_bd` over `p ∈ P`!
    have hPi_le_prod : ((SFin.image toPi).card : ℝ) ≤ ∏ p : P, ((Coord p).card : ℝ) := by
      have hsub : SFin.image toPi ⊆ Fintype.piFinset Coord := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
        rw [Fintype.mem_piFinset]; intro p; exact Finset.mem_image_of_mem _ hx
      have h1 : (SFin.image toPi).card ≤ ∏ p : P, (Coord p).card :=
        (Finset.card_le_card hsub).trans (by rw [Fintype.card_piFinset])
      exact_mod_cast h1
    have hprod_le : ∏ p : P, ((Coord p).card : ℝ) ≤ C_n * (n : ℝ) ^ P.card := by
      let fBad : Ideal (𝓞 K) → ℝ := fun p =>
        (Ideal.absNorm p : ℝ) ^ (2 * ((Associates.mk p).count
          (Associates.mk (Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K)))).factors) + 1)
      have hfBad_ge1 : ∀ p ∈ BadN, 1 ≤ fBad p := fun p hp => by
        have hp_ne : p ≠ ⊥ := (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
        exact one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp_ne))
      have hpt : ∀ p : P, ((Coord p).card : ℝ) ≤ (if p.1 ∈ BadN then fBad p.1 else 1) * (n : ℝ) := by
        intro p
        have hc := hcoord_bd p
        by_cases hmem : (n : 𝓞 K) ∈ p.1
        · have hpBad : p.1 ∈ BadN := by
            rw [Multiset.mem_toFinset]
            have hpr := prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)
            have hle_p1 : Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K)) ≤ p.1 ^ 1 := by
              rw [pow_one, Ideal.span_le, Set.singleton_subset_iff]; exact hmem
            have h1 := (le_pow_iff_le_vpSmall hpr (mt Ideal.span_singleton_eq_bot.mp hn_ne) 1).mp hle_p1
            unfold vpSmall at h1
            exact Multiset.count_ne_zero.mp (by omega)
          rw [if_pos hmem] at hc; rw [if_pos hpBad]
          exact hc.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn))
        · rw [if_neg hmem] at hc
          split_ifs with hpBad
          · exact hc.trans (le_mul_of_one_le_left (by positivity) (hfBad_ge1 p.1 hpBad))
          · simpa using hc
      calc
        ∏ p : P, ((Coord p).card : ℝ)
            ≤ ∏ p : P, ((if p.1 ∈ BadN then fBad p.1 else 1) * (n : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p _ => hpt p)
        _ = (∏ p ∈ P, if p ∈ BadN then fBad p else 1) * (n : ℝ) ^ P.card := by
          rw [Finset.prod_mul_distrib, Finset.prod_coe_sort P (fun p => if p ∈ BadN then fBad p else 1),
            Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        _ ≤ C_n * (n : ℝ) ^ P.card := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (∏ p ∈ P, if p ∈ BadN then fBad p else 1) = ∏ p ∈ P ∩ BadN, fBad p := by
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter]
          have h2 : (∏ p ∈ P ∩ BadN, fBad p) = ∏ p ∈ BadN, if p ∈ P then fBad p else 1 := by
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
          rw [h1, h2]
          refine Finset.prod_le_prod₀ (fun p hp => by split_ifs; exact le_trans zero_le_one (hfBad_ge1 p hp); exact zero_le_one)
            (fun p hp => by split_ifs; exact le_rfl; exact hfBad_ge1 p hp)
    have hP_le_om : P.card ≤ omegaIdeal v := by
      unfold omegaIdeal
      refine Finset.card_le_card fun p hp => ?_
      rw [Multiset.mem_toFinset] at hp ⊢
      rw [hv_eq, normalizedFactors_mul hg_ne hv'_ne]
      exact Multiset.mem_add.mpr (Or.inr hp)
    have hQ'_le : (Q'.card : ℝ) ≤ C_n * (n : ℝ) ^ omegaIdeal v := by
      have hpow_le : (n : ℝ) ^ P.card ≤ (n : ℝ) ^ omegaIdeal v :=
        pow_le_pow_right₀ (by exact_mod_cast hn) hP_le_om
      exact (hPi_card_le.trans (hPi_le_prod.trans hprod_le)).trans
        (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have hSol_eq : Sol.ncard = SFin.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    rw [hSol_eq]
    calc
      (SFin.card : ℝ) ≤ (3 : ℝ) ^ d * (Q₂.card : ℝ) := hS_le_Q2
      _ ≤ (3 : ℝ) ^ d * ((Ideal.absNorm g : ℝ) * (Q'.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hQ2_le_Q') (by positivity)
      _ ≤ (3 : ℝ) ^ d * ((Ideal.absNorm (Ideal.span ({h} : Set (𝓞 K))) : ℝ) * (C_n * (n : ℝ) ^ omegaIdeal v)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (by exact_mod_cast hNg_le) hQ'_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by positivity)
      _ = (3 : ℝ) ^ d * C_n * (Ideal.absNorm (Ideal.span ({h} : Set (𝓞 K))) : ℝ) * (n : ℝ) ^ omegaIdeal v := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty, Nat.cast_zero]; positivity

/-- Proposition 1.4 (Small-solution bound without class-number restriction `h_K = 1`):
For `n ≥ 3` and `h ≠ 0`, the number of forms `F ∈ formsSet ι n X` having a solution `(x₁, x₂)`
with `max ‖ι x₁‖ ‖ι x₂‖ ≤ Y` is at most `C * (X^(dn) + 1 + X^d * Y^(d + d/100))` for all `X, Y ≥ 1`. -/
theorem small_solutions_bound {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {n : ℕ} (hn : 3 ≤ n) {h : 𝓞 K} (hh : h ≠ 0) :
    let d := Module.finrank ℚ K
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
      let Small : Set (Fin (n + 1) → 𝓞 K) :=
        {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ Y}
      Small.Finite ∧ (Small.ncard : ℝ) ≤
        C * (X ^ (d * n) + 1 + X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100)) := by
  classical
  intro d
  have hd_pos := finrank_pos_of_isQOrIQ hK
  have hh_sp : Ideal.span ({h} : Set (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hh
  have hNh_pos : (0 : ℝ) < (Ideal.absNorm (Ideal.span ({h} : Set (𝓞 K))) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hh_sp)
  have hh_ge1 : 1 ≤ ‖ι (h : K)‖ := one_le_norm_of_ne_zero hK ι hh
  obtain ⟨C_cong, hCcong_pos, hcong⟩ := congruence_lemma_content_ideal hK ι (show 1 ≤ n by omega)
  obtain ⟨C_om, hCom_pos, hom⟩ := omegaIdeal_pow_bound hK ι (C₀ := (n : ℝ)) (ε := (1 : ℝ) / 100)
    (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  -- The set of ideals `d_id` with `d_id^n ∣ span {h}` is finite (subset of ideals with `N(d_id) ≤ N(h)`)!
  obtain ⟨_, _, hid⟩ := ideals_norm_le_finite_and_count hK ι
  have hD_fin : ({d_id : Ideal (𝓞 K) | d_id ≠ ⊥ ∧ d_id ^ n ∣ Ideal.span ({h} : Set (𝓞 K))}).Finite := by
    refine (hid (Ideal.absNorm (Ideal.span ({h} : Set (𝓞 K))) : ℝ)
      (by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hh_sp))).1.subset ?_
    intro d_id ⟨hd_ne, hd_dvd⟩
    refine ⟨hd_ne, ?_⟩
    rcases hd_dvd with ⟨Q, hQ⟩
    have hndvd : Ideal.absNorm d_id ^ n ∣ Ideal.absNorm (Ideal.span ({h} : Set (𝓞 K))) :=
      ⟨Ideal.absNorm Q, by rw [hQ, map_mul, map_pow]⟩
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hh_sp)) hndvd
    have h1 : Ideal.absNorm d_id ≤ Ideal.absNorm d_id ^ n :=
      le_self_pow₀ (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hd_ne)) (by omega)
    exact_mod_cast (h1.trans hle)
  let DSet : Finset (Ideal (𝓞 K)) := hD_fin.toFinset
  let Nh : ℝ := (Ideal.absNorm (Ideal.span ({h} : Set (𝓞 K))) : ℝ)
  let C_r1 : ℝ := 2 * (6 : ℝ) ^ (2 * d) * (6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n)
  let C_r2 : ℝ := (3 * (‖ι (h : K)‖ + 1)) ^ (2 * d)
  let C_r3 : ℝ := 2 * (3 : ℝ) ^ d * (3 : ℝ) ^ d * C_cong * Nh * C_om
  let C_per : ℝ := max (max C_r1 C_r2) C_r3
  let C_tot : ℝ := (DSet.card : ℝ) * C_per + 1
  refine ⟨C_tot, by positivity, ?_⟩
  intro X Y hX hY Small
  have hSmall_fin : Small.Finite := (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
  refine ⟨hSmall_fin, ?_⟩
  -- For each `d_id ∈ DSet`, let `Small_d` be the subset of `Small` with a witness `(x₁, x₂)` of content `d_id`!
  let Small_d : Ideal (𝓞 K) → Set (Fin (n + 1) → 𝓞 K) := fun d_id =>
    {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
      Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ Y}
  have hSmall_sub : Small ⊆ ⋃ d_id ∈ DSet, Small_d d_id := by
    intro F hF
    rcases hF.2 with ⟨x₁, x₂, heval, hmax⟩
    let d_id := Ideal.span ({x₁, x₂} : Set (𝓞 K))
    have hx_ne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra h0; push Not at h0
      have hev0 : evalForm F 0 0 = 0 := by
        unfold evalForm; refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i.1 = 0
        · rw [hi, Nat.sub_zero, zero_pow (by omega), mul_zero, zero_mul]
        · rw [zero_pow hi, mul_zero]
      rw [h0.1, h0.2, hev0] at heval; exact hh heval.symm
    have hd_ne : d_id ≠ ⊥ := by
      intro hbot
      rcases hx_ne with h1 | h2
      · exact h1 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_insert _ _)))
      · exact h2 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hdn_dvd : d_id ^ n ∣ Ideal.span ({h} : Set (𝓞 K)) := by
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff, ← heval]
      unfold evalForm
      refine Submodule.sum_mem _ fun i _ => ?_
      have hx1_m : x₁ ∈ d_id := Ideal.subset_span (Set.mem_insert _ _)
      have hx2_m : x₂ ∈ d_id := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hprod : x₁ ^ (n - i.1) * x₂ ^ i.1 ∈ d_id ^ n := by
        have h1 : d_id ^ (n - i.1) * d_id ^ i.1 = d_id ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2)]
        rw [← h1]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx1_m _) (Ideal.pow_mem_pow hx2_m _)
      rw [mul_assoc]; exact Ideal.mul_mem_left _ _ hprod
    exact Set.mem_iUnion₂.mpr ⟨d_id, hD_fin.mem_toFinset.mpr ⟨hd_ne, hdn_dvd⟩, hF.1, x₁, x₂, heval, rfl, hmax⟩
  -- Bound each `Small_d d_id` by `C_per * (X^(dn) + 1 + X^d * Y^(d + d/100))`!
  have hd_bd : ∀ d_id ∈ DSet, (Small_d d_id).Finite ∧
      ((Small_d d_id).ncard : ℝ) ≤ C_per * (X ^ (d * n) + 1 + X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100)) := by
    intro d_id hd_mem
    have hd_ne : d_id ≠ ⊥ := (hD_fin.mem_toFinset.mp hd_mem).1
    have hdn_dvd : d_id ^ n ∣ Ideal.span ({h} : Set (𝓞 K)) := (hD_fin.mem_toFinset.mp hd_mem).2
    have hNd_le_Nh : (Ideal.absNorm d_id : ℝ) ≤ Nh := by
      rcases hdn_dvd with ⟨Q, hQ⟩
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hh_sp))
        ⟨Ideal.absNorm Q, by rw [hQ, map_mul, map_pow]⟩
      have h1 : Ideal.absNorm d_id ≤ Ideal.absNorm d_id ^ n :=
        le_self_pow₀ (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hd_ne)) (by omega)
      exact Nat.cast_le.mpr (h1.trans hle)
    have hSd_fin : (Small_d d_id).Finite := (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
    refine ⟨hSd_fin, ?_⟩
    let R₀ : ℝ := 2 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * X
    have hR0_ge1 : 1 ≤ R₀ := by
      have h1 : (1 : ℝ) ≤ (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hd_ne)) (by positivity)
      have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h12 : 1 ≤ 2 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by nlinarith
      dsimp only [R₀]; nlinarith
    -- Split `Small_d d_id` into Range 1 (`R ≤ R₀`), Range 2 (`R₀ < R < |h| + 1`), and Range 3 (`R > R₀ ∧ R ≥ |h| + 1`)!
    let S1 : Set (Fin (n + 1) → 𝓞 K) :=
      {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
        Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ R₀}
    let S2 : Set (Fin (n + 1) → 𝓞 K) :=
      {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
        Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧ R₀ < max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ∧
        max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ < ‖ι (h : K)‖ + 1}
    let S3 : Set (Fin (n + 1) → 𝓞 K) :=
      {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
        Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧ R₀ < max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ∧
        ‖ι (h : K)‖ + 1 ≤ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ∧ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ Y}
    have hS1_fin : S1.Finite := (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
    have hS2_fin : S2.Finite := (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
    have hS3_fin : S3.Finite := (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
    have hsplit_sub : Small_d d_id ⊆ S1 ∪ (S2 ∪ S3) := by
      intro F hF
      rcases hF.2 with ⟨x₁, x₂, hev, hsp, hY_le⟩
      by_cases h1 : max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ R₀
      · left; exact ⟨hF.1, x₁, x₂, hev, hsp, h1⟩
      · right; push Not at h1
        by_cases h2 : max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ < ‖ι (h : K)‖ + 1
        · left; exact ⟨hF.1, x₁, x₂, hev, hsp, h1, h2⟩
        · right; push Not at h2; exact ⟨hF.1, x₁, x₂, hev, hsp, h1, h2, hY_le⟩
    -- Range 1: dyadic shells `2^j ≤ R < 2^(j+1)` for `j = 0, ..., L`!
    have hS1_bd : (S1.ncard : ℝ) ≤ C_r1 * X ^ (d * n) := by
      let L : ℕ := Nat.floor (Real.log R₀ / Real.log 2) + 1
      let Shell1 : ℕ → Set (Fin (n + 1) → 𝓞 K) := fun j =>
        {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
          Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧
          (2 : ℝ) ^ j ≤ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ∧ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ < (2 : ℝ) ^ (j + 1) ∧
          max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ≤ R₀}
      have hS1_sub : S1 ⊆ ⋃ j ∈ Finset.range L, Shell1 j := by
        intro F hF
        rcases hF.2 with ⟨x₁, x₂, hev, hsp, hle⟩
        have hx_ne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
          by_contra h0; push Not at h0
          have hev0 : evalForm F 0 0 = 0 := by
            unfold evalForm; refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hi : i.1 = 0
            · rw [hi, Nat.sub_zero, zero_pow (by omega), mul_zero, zero_mul]
            · rw [zero_pow hi, mul_zero]
          rw [h0.1, h0.2, hev0] at hev; exact hh hev.symm
        have hR_ge1 : 1 ≤ max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ := by
          rcases hx_ne with h1 | h2
          · exact (one_le_norm_of_ne_zero hK ι h1).trans (le_max_left _ _)
          · exact (one_le_norm_of_ne_zero hK ι h2).trans (le_max_right _ _)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        set j := Nat.floor (Real.log (max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖) / Real.log 2)
        have harg_nn : 0 ≤ Real.log (max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖) / Real.log 2 :=
          div_nonneg (Real.log_nonneg hR_ge1) (le_of_lt hlog2_pos)
        have hj_lt : j < L := by
          have h1 : Real.log (max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖) / Real.log 2 ≤ Real.log R₀ / Real.log 2 :=
            div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle) (le_of_lt hlog2_pos)
          have h2 : j ≤ Nat.floor (Real.log R₀ / Real.log 2) := Nat.floor_mono h1
          omega
        refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hF.1, x₁, x₂, hev, hsp, ?_, ?_, hle⟩
        · have hj_le := (le_div_iff₀ hlog2_pos).mp (Nat.floor_le harg_nn)
          rw [← Real.rpow_natCast 2 j, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc
            Real.exp (Real.log 2 * (j : ℝ)) ≤ Real.exp (Real.log (max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖)) :=
              Real.exp_le_exp.mpr (by linarith)
            _ = max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ := Real.exp_log (by linarith)
        · have hj_gt := (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one (Real.log (max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖) / Real.log 2))
          rw [← Real.rpow_natCast 2 (j + 1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          push_cast at hj_gt ⊢
          calc
            max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ = Real.exp (Real.log (max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖)) :=
              (Real.exp_log (by linarith)).symm
            _ < Real.exp (Real.log 2 * ((j : ℝ) + 1)) := Real.exp_lt_exp.mpr (by linarith)
      have hSh_bd : ∀ j ∈ Finset.range L,
          ((Shell1 j).ncard : ℝ) ≤ (6 : ℝ) ^ (2 * d) * (6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) *
            X ^ (d * n) * ((1 / 2 : ℝ) ^ j) := by
        intro j _
        let PairsJ : Finset (𝓞 K × 𝓞 K) :=
          ((ballSet_finite hK ι ((2 : ℝ) ^ (j + 1))).toFinset ×ˢ (ballSet_finite hK ι ((2 : ℝ) ^ (j + 1))).toFinset).filter
            (fun xy => (xy.1 ≠ 0 ∨ xy.2 ≠ 0) ∧ Ideal.span ({xy.1, xy.2} : Set (𝓞 K)) = d_id ∧
              (2 : ℝ) ^ j ≤ max ‖ι (xy.1 : K)‖ ‖ι (xy.2 : K)‖ ∧ max ‖ι (xy.1 : K)‖ ‖ι (xy.2 : K)‖ ≤ R₀)
        have hSh_sub : Shell1 j ⊆ ⋃ xy ∈ PairsJ, {F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h} := by
          intro F hF
          rcases hF.2 with ⟨x₁, x₂, hev, hsp, h2j, h2j1, hleR0⟩
          have hx_ne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
            by_contra h0; push Not at h0
            have : (2 : ℝ) ^ j ≤ 0 := by simpa [h0.1, h0.2] using h2j
            linarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
          have hmemP : (x₁, x₂) ∈ PairsJ := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨(ballSet_finite hK ι _).mem_toFinset.mpr ((le_max_left _ _).trans (le_of_lt h2j1)),
             (ballSet_finite hK ι _).mem_toFinset.mpr ((le_max_right _ _).trans (le_of_lt h2j1))⟩,
            hx_ne, hsp, h2j, hleR0⟩
          exact Set.mem_iUnion₂.mpr ⟨(x₁, x₂), hmemP, hF.1, hev⟩
        have hP_card : (PairsJ.card : ℝ) ≤ (6 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (2 * d * j) := by
          have h1 : PairsJ.card ≤ (ballSet_finite hK ι ((2 : ℝ) ^ (j + 1))).toFinset.card *
              (ballSet_finite hK ι ((2 : ℝ) ^ (j + 1))).toFinset.card :=
            (Finset.card_filter_le _ _).trans (by rw [Finset.card_product])
          have h2 : ((ballSet_finite hK ι ((2 : ℝ) ^ (j + 1))).toFinset.card : ℝ) ≤ (3 * (2 : ℝ) ^ (j + 1)) ^ d := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
            exact ballCount_le_three_pow hK ι (one_le_pow₀ (by norm_num))
          calc
            (PairsJ.card : ℝ) ≤ ((ballSet_finite hK ι ((2 : ℝ) ^ (j + 1))).toFinset.card : ℝ) *
                ((ballSet_finite hK ι ((2 : ℝ) ^ (j + 1))).toFinset.card : ℝ) := by exact_mod_cast h1
            _ ≤ ((3 * (2 : ℝ) ^ (j + 1)) ^ d) * ((3 * (2 : ℝ) ^ (j + 1)) ^ d) :=
              mul_le_mul h2 h2 (Nat.cast_nonneg _) (by positivity)
            _ = (6 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (2 * d * j) := by
              have h2dj : 2 * d * j = d * j + d * j := by ring
              rw [pow_succ', show 3 * (2 * (2 : ℝ) ^ j) = 6 * (2 : ℝ) ^ j by ring, mul_pow,
                ← pow_mul, h2dj, pow_add, show 2 * d = d + d by omega, pow_add]; ring
        have hfib_le : ∀ xy ∈ PairsJ,
            (({F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}).ncard : ℝ) ≤
              (6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) * X ^ (d * n) * ((2 : ℝ) ^ (d * n * j))⁻¹ := by
          intro xy hxy
          rcases Finset.mem_filter.mp hxy with ⟨_, hx_ne, hsp, h2j, hleR0⟩
          have hlat := (lattice_bound_content_ideal hK ι (show 1 ≤ n by omega) xy.1 xy.2 hx_ne h (X := X) (by linarith)).2.1
          rw [hsp] at hlat
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
          have h1_le : 1 ≤ R₀ / (2 : ℝ) ^ j := (one_le_div h2j_pos).mpr (h2j.trans hleR0)
          have h4_le : 4 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * X /
              max ‖ι (xy.1 : K)‖ ‖ι (xy.2 : K)‖ + 1 ≤
              6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ)) * X / (2 : ℝ) ^ j := by
            have hA : 4 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * X /
                max ‖ι (xy.1 : K)‖ ‖ι (xy.2 : K)‖ ≤ 2 * R₀ / (2 : ℝ) ^ j := by
              rw [show 2 * R₀ = 4 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * X by dsimp only [R₀]; ring]
              exact div_le_div_of_nonneg_left (by positivity) h2j_pos h2j
            have hR0_le : R₀ ≤ 2 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ)) * X := by
              dsimp only [R₀]
              have hNd_rpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hNd_le_Nh (show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNd_rpow (by positivity)) (by linarith)
            have h3R : 3 * R₀ / (2 : ℝ) ^ j ≤ 6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ)) * X / (2 : ℝ) ^ j :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt h2j_pos)
            have haddR : 2 * R₀ / (2 : ℝ) ^ j + R₀ / (2 : ℝ) ^ j = 3 * R₀ / (2 : ℝ) ^ j := by ring
            linarith
          calc
            (({F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}).ncard : ℝ)
                ≤ (4 * (n : ℝ) * (Ideal.absNorm d_id : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * X /
                    max ‖ι (xy.1 : K)‖ ‖ι (xy.2 : K)‖ + 1) ^ (d * n) := hlat
            _ ≤ (6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ)) * X / (2 : ℝ) ^ j) ^ (d * n) :=
              pow_le_pow_left₀ (by positivity) h4_le (d * n)
            _ = (6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) * X ^ (d * n) * ((2 : ℝ) ^ (d * n * j))⁻¹ := by
              rw [div_pow, mul_pow, div_eq_mul_inv, ← pow_mul, mul_comm j (d * n)]
        have hSh_nc : ((Shell1 j).ncard : ℝ) ≤
            ∑ xy ∈ PairsJ, (({F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}).ncard : ℝ) := by
          have hfin_u : ∀ xy ∈ PairsJ, ({F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}).Finite :=
            fun _ _ => (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
          have h1 : (Shell1 j).ncard ≤ (⋃ xy ∈ PairsJ, {F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}).ncard :=
            Set.ncard_le_ncard hSh_sub (PairsJ.finite_toSet.biUnion hfin_u)
          have hbi : (⋃ xy ∈ PairsJ, {F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}) =
              ((PairsJ.attach.biUnion fun xy => (hfin_u xy.1 xy.2).toFinset) : Set (Fin (n + 1) → 𝓞 K)) := by
            ext F; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and,
              Subtype.exists, Set.Finite.mem_toFinset]
          have h2 : (⋃ xy ∈ PairsJ, {F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}).ncard ≤
              ∑ xy ∈ PairsJ, ({F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}).ncard := by
            rw [hbi, Set.ncard_coe_finset]
            calc
              (PairsJ.attach.biUnion fun xy => (hfin_u xy.1 xy.2).toFinset).card
                  ≤ ∑ xy ∈ PairsJ.attach, (hfin_u xy.1 xy.2).toFinset.card := Finset.card_biUnion_le
              _ = ∑ xy ∈ PairsJ.attach, ({F ∈ formsSet ι n X | evalForm F xy.1.1 xy.1.2 = h}).ncard := by
                refine Finset.sum_congr rfl fun xy _ => ?_
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
              _ = ∑ xy ∈ PairsJ, ({F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}).ncard :=
                Finset.sum_attach PairsJ (fun xy => ({F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}).ncard)
          exact_mod_cast (h1.trans h2)
        have hpow_ratio : (2 : ℝ) ^ (2 * d * j) * ((2 : ℝ) ^ (d * n * j))⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
          have hle_exp : 2 * d * j + j ≤ d * n * j := by
            have : (2 * d + 1) ≤ d * n := by nlinarith
            nlinarith
          have h1 : (2 : ℝ) ^ (2 * d * j + j) ≤ (2 : ℝ) ^ (d * n * j) := pow_le_pow_right₀ (by norm_num) hle_exp
          rw [pow_add] at h1
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (by norm_num) _)]
          calc
            (2 : ℝ) ^ (2 * d * j) = ((2 : ℝ) ^ (2 * d * j) * (2 : ℝ) ^ j) * ((2 : ℝ) ^ j)⁻¹ := by
              field_simp [ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) j)]
            _ ≤ (2 : ℝ) ^ (d * n * j) * ((2 : ℝ) ^ j)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ((2 : ℝ) ^ j)⁻¹ * (2 : ℝ) ^ (d * n * j) := by ring
        calc
          ((Shell1 j).ncard : ℝ)
              ≤ ∑ xy ∈ PairsJ, (({F ∈ formsSet ι n X | evalForm F xy.1 xy.2 = h}).ncard : ℝ) := hSh_nc
          _ ≤ ∑ _xy ∈ PairsJ, ((6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) * X ^ (d * n) * ((2 : ℝ) ^ (d * n * j))⁻¹) :=
            Finset.sum_le_sum hfib_le
          _ = (PairsJ.card : ℝ) * ((6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) * X ^ (d * n) * ((2 : ℝ) ^ (d * n * j))⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((6 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (2 * d * j)) *
                ((6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) * X ^ (d * n) * ((2 : ℝ) ^ (d * n * j))⁻¹) :=
            mul_le_mul_of_nonneg_right hP_card (by positivity)
          _ = (6 : ℝ) ^ (2 * d) * (6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) * X ^ (d * n) *
                ((2 : ℝ) ^ (2 * d * j) * ((2 : ℝ) ^ (d * n * j))⁻¹) := by ring
          _ ≤ (6 : ℝ) ^ (2 * d) * (6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) * X ^ (d * n) * ((1 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left hpow_ratio (by positivity)
      have hgeom : ∑ j ∈ Finset.range L, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have h1 : ((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L := by ring
        have h2 : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
        linarith
      have hS1_nc : (S1.ncard : ℝ) ≤ ∑ j ∈ Finset.range L, ((Shell1 j).ncard : ℝ) := by
        have hfin_s : ∀ j ∈ Finset.range L, (Shell1 j).Finite :=
          fun _ _ => (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
        have h1 : S1.ncard ≤ (⋃ j ∈ Finset.range L, Shell1 j).ncard :=
          Set.ncard_le_ncard hS1_sub ((Finset.range L).finite_toSet.biUnion hfin_s)
        have hbi : (⋃ j ∈ Finset.range L, Shell1 j) =
            (((Finset.range L).attach.biUnion fun j => (hfin_s j.1 j.2).toFinset) : Set (Fin (n + 1) → 𝓞 K)) := by
          ext F; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Subtype.exists, Set.Finite.mem_toFinset]
        have h2 : (⋃ j ∈ Finset.range L, Shell1 j).ncard ≤ ∑ j ∈ Finset.range L, (Shell1 j).ncard := by
          rw [hbi, Set.ncard_coe_finset]
          calc
            ((Finset.range L).attach.biUnion fun j => (hfin_s j.1 j.2).toFinset).card
                ≤ ∑ j ∈ (Finset.range L).attach, (hfin_s j.1 j.2).toFinset.card := Finset.card_biUnion_le
            _ = ∑ j ∈ (Finset.range L).attach, (Shell1 j.1).ncard := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
            _ = ∑ j ∈ Finset.range L, (Shell1 j).ncard := Finset.sum_attach (Finset.range L) (fun j => (Shell1 j).ncard)
        exact_mod_cast (h1.trans h2)
      calc
        (S1.ncard : ℝ) ≤ ∑ j ∈ Finset.range L, ((Shell1 j).ncard : ℝ) := hS1_nc
        _ ≤ ∑ j ∈ Finset.range L, ((6 : ℝ) ^ (2 * d) * (6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) *
              X ^ (d * n) * ((1 / 2 : ℝ) ^ j)) := Finset.sum_le_sum hSh_bd
        _ = (6 : ℝ) ^ (2 * d) * (6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) * X ^ (d * n) *
              ∑ j ∈ Finset.range L, ((1 / 2 : ℝ) ^ j) := by rw [← Finset.mul_sum]
        _ ≤ (6 : ℝ) ^ (2 * d) * (6 * (n : ℝ) * Nh ^ ((1 : ℝ) / (d : ℝ))) ^ (d * n) * X ^ (d * n) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = C_r1 * X ^ (d * n) := by dsimp only [C_r1]; ring
    -- Range 2: `R₀ < R < ‖ι h‖ + 1` → at most 1 form per pair `(x₁, x₂)` → `≤ C_r2`!
    have hS2_bd : (S2.ncard : ℝ) ≤ C_r2 := by
      let S2Fin := hS2_fin.toFinset
      have hwit2 : ∀ F : {F // F ∈ S2Fin}, ∃ x₁ x₂ : 𝓞 K, evalForm F.1 x₁ x₂ = h ∧
          Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧ R₀ < max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ ∧
          max ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ < ‖ι (h : K)‖ + 1 :=
        fun F => (hS2_fin.mem_toFinset.mp F.2).2
      choose x1of x2of hev2 hsp2 hgt2 hlt2 using hwit2
      have hinj2 : Function.Injective (fun F : {F // F ∈ S2Fin} => (x1of F, x2of F)) := by
        intro F₁ F₂ heq
        have hx1_eq : x1of F₁ = x1of F₂ := congrArg Prod.fst heq
        have hx2_eq : x2of F₁ = x2of F₂ := congrArg Prod.snd heq
        have hx_ne : x1of F₁ ≠ 0 ∨ x2of F₁ ≠ 0 := by
          by_contra h0; push Not at h0
          have h1 := hgt2 F₁; simp [h0.1, h0.2] at h1; linarith
        have huniq := (lattice_bound_content_ideal hK ι (show 1 ≤ n by omega) (x1of F₁) (x2of F₁) hx_ne h (X := X) (by linarith)).2.2
        rw [hsp2 F₁] at huniq
        have hle1 := huniq (hgt2 F₁)
        by_contra hne_F
        have hne_val : F₁.1 ≠ F₂.1 := fun h => hne_F (Subtype.ext h)
        have hpair_sub : ({F₁.1, F₂.1} : Set (Fin (n + 1) → 𝓞 K)) ⊆ {F ∈ formsSet ι n X | evalForm F (x1of F₁) (x2of F₁) = h} := by
          rintro F (rfl | rfl)
          · exact ⟨(hS2_fin.mem_toFinset.mp F₁.2).1, hev2 F₁⟩
          · exact ⟨(hS2_fin.mem_toFinset.mp F₂.2).1, by rw [hx1_eq, hx2_eq]; exact hev2 F₂⟩
        have h2le : 2 ≤ ({F ∈ formsSet ι n X | evalForm F (x1of F₁) (x2of F₁) = h}).ncard := by
          have hfin_e : ({F ∈ formsSet ι n X | evalForm F (x1of F₁) (x2of F₁) = h}).Finite :=
            (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
          have hpair_card : ({F₁.1, F₂.1} : Set (Fin (n + 1) → 𝓞 K)).ncard = 2 := Set.ncard_pair hne_val
          rw [← hpair_card]; exact Set.ncard_le_ncard hpair_sub hfin_e
        omega
      let BallH := (ballSet_finite hK ι (‖ι (h : K)‖ + 1)).toFinset
      have hsub2 : S2Fin.attach.image (fun F => (x1of F, x2of F)) ⊆ BallH ×ˢ BallH := by
        intro xy hxy
        rcases Finset.mem_image.mp hxy with ⟨F, _, rfl⟩
        exact Finset.mem_product.mpr
          ⟨(ballSet_finite hK ι _).mem_toFinset.mpr ((le_max_left _ _).trans (le_of_lt (hlt2 F))),
           (ballSet_finite hK ι _).mem_toFinset.mpr ((le_max_right _ _).trans (le_of_lt (hlt2 F)))⟩
      have hS2_le : S2.ncard ≤ BallH.card * BallH.card := by
        have h1 : S2.ncard = S2Fin.attach.card := by
          rw [Finset.card_attach, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        rw [h1, ← Finset.card_image_of_injective _ hinj2]
        exact (Finset.card_le_card hsub2).trans (by rw [Finset.card_product])
      have hBH : (BallH.card : ℝ) ≤ (3 * (‖ι (h : K)‖ + 1)) ^ d := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact ballCount_le_three_pow hK ι (by linarith)
      calc
        (S2.ncard : ℝ) ≤ (BallH.card : ℝ) * (BallH.card : ℝ) := by exact_mod_cast hS2_le
        _ ≤ (3 * (‖ι (h : K)‖ + 1)) ^ d * (3 * (‖ι (h : K)‖ + 1)) ^ d :=
          mul_le_mul hBH hBH (Nat.cast_nonneg _) (by positivity)
        _ = C_r2 := by dsimp only [C_r2]; rw [show 2 * d = d + d by omega, pow_add]
    -- Range 3: `R > R₀`, `R ≥ |h| + 1`, `R ≤ Y` → split by `|x₁| ≤ |x₂|` vs `|x₂| ≤ |x₁|` and apply Lemma 1.3!
    have hS3_bd : (S3.ncard : ℝ) ≤ C_r3 * X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100) := by
      -- Symmetric helper: count `F ∈ formsSet ι n X` with a witness `(x₁, x₂)` satisfying `|x₁| ≤ |x₂|`, `R₀ < |x₂|`, `|h| + 1 ≤ |x₂| ≤ Y`
      have hhalf_bd : ∀ (T : Set (Fin (n + 1) → 𝓞 K)),
          (∀ F ∈ T, F ∈ formsSet ι n X ∧ ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
            Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧
            ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧ R₀ < ‖ι (x₂ : K)‖ ∧
            ‖ι (h : K)‖ + 1 ≤ ‖ι (x₂ : K)‖ ∧ ‖ι (x₂ : K)‖ ≤ Y) →
          (T.ncard : ℝ) ≤ (3 : ℝ) ^ d * (3 : ℝ) ^ d * C_cong * Nh * C_om * X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100) := by
        intro T hT
        have hT_fin : T.Finite := (formsSet_finite hK ι n X).subset (fun F hF => (hT F hF).1)
        let TFin := hT_fin.toFinset
        choose x1t x2t hevt hspt hle12 hgtR0 hgeH hleY using fun F : {F // F ∈ TFin} => (hT F.1 (hT_fin.mem_toFinset.mp F.2)).2
        -- Injection `F ↦ (F 0, x2t F, x1t F)`! (Because `(x1t F, x2t F)` uniquely determines `F` by Lemma 1.2!)
        have hinj3 : Function.Injective (fun F : {F // F ∈ TFin} => (F.1 0, x2t F, x1t F)) := by
          intro F₁ F₂ heq
          have hx2_eq : x2t F₁ = x2t F₂ := congrArg (fun t => t.2.1) heq
          have hx1_eq : x1t F₁ = x1t F₂ := congrArg (fun t => t.2.2) heq
          have hx2_ne : x2t F₁ ≠ 0 := by
            intro h0; have h1 := hgeH F₁; rw [h0] at h1; simp only [ZeroMemClass.coe_zero, map_zero, norm_zero] at h1; linarith
          have huniq := (lattice_bound_content_ideal hK ι (show 1 ≤ n by omega) (x1t F₁) (x2t F₁) (Or.inr hx2_ne) h (X := X) (by linarith)).2.2
          rw [hspt F₁, max_eq_right (hle12 F₁)] at huniq
          have hle1 := huniq (hgtR0 F₁)
          by_contra hne_F
          have hne_val : F₁.1 ≠ F₂.1 := fun h => hne_F (Subtype.ext h)
          have hpair_sub : ({F₁.1, F₂.1} : Set (Fin (n + 1) → 𝓞 K)) ⊆ {F ∈ formsSet ι n X | evalForm F (x1t F₁) (x2t F₁) = h} := by
            rintro F (rfl | rfl)
            · exact ⟨(hT F₁.1 (hT_fin.mem_toFinset.mp F₁.2)).1, hevt F₁⟩
            · exact ⟨(hT F₂.1 (hT_fin.mem_toFinset.mp F₂.2)).1, by rw [hx1_eq, hx2_eq]; exact hevt F₂⟩
          have h2le : 2 ≤ ({F ∈ formsSet ι n X | evalForm F (x1t F₁) (x2t F₁) = h}).ncard := by
            have hfin_e : ({F ∈ formsSet ι n X | evalForm F (x1t F₁) (x2t F₁) = h}).Finite :=
              (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
            rw [← Set.ncard_pair hne_val]; exact Set.ncard_le_ncard hpair_sub hfin_e
          omega
        -- Partition `TFin.attach` by `(a₀, x₂) = (F.1 0, x2t F)`!
        let BallX := (ballSet_finite hK ι X).toFinset
        let BallY := (ballSet_finite hK ι Y).toFinset
        let A2Img := TFin.attach.image (fun F => (F.1 0, x2t F))
        have hA2_sub : A2Img ⊆ BallX ×ˢ BallY := by
          intro ax hax
          rcases Finset.mem_image.mp hax with ⟨F, _, rfl⟩
          exact Finset.mem_product.mpr
            ⟨(ballSet_finite hK ι X).mem_toFinset.mpr
              ((Finset.le_sup' (f := fun j : Fin (n + 1) => ‖ι (F.1 j : K)‖) (Finset.mem_univ 0)).trans (hT F.1 (hT_fin.mem_toFinset.mp F.2)).1),
             (ballSet_finite hK ι Y).mem_toFinset.mpr (hleY F)⟩
        have hA2_card : (A2Img.card : ℝ) ≤ (3 * X) ^ d * (3 * Y) ^ d := by
          have h1 : A2Img.card ≤ BallX.card * BallY.card :=
            (Finset.card_le_card hA2_sub).trans (by rw [Finset.card_product])
          have hBX : (BallX.card : ℝ) ≤ (3 * X) ^ d := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact ballCount_le_three_pow hK ι hX
          have hBY : (BallY.card : ℝ) ≤ (3 * Y) ^ d := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact ballCount_le_three_pow hK ι hY
          calc
            (A2Img.card : ℝ) ≤ (BallX.card : ℝ) * (BallY.card : ℝ) := by exact_mod_cast h1
            _ ≤ (3 * X) ^ d * (3 * Y) ^ d := mul_le_mul hBX hBY (Nat.cast_nonneg _) (by positivity)
        -- Bound each `(a₀, x₂)`-fiber using Lemma 1.3 (`congruence_lemma_content_ideal`) + `omegaIdeal_pow_bound`!
        have hfib3 : ∀ ax ∈ A2Img,
            ((TFin.attach.filter (fun F => (F.1 0, x2t F) = ax)).card : ℝ) ≤
              C_cong * Nh * C_om * Y ^ ((d : ℝ) / 100) := by
          intro ax hax
          rcases Finset.mem_image.mp hax with ⟨F₀, _, rfl⟩
          set a₀ := F₀.1 0 with ha₀_def
          set x₂ := x2t F₀ with hx₂_def
          have hx2_ne : x₂ ≠ 0 := by
            intro h0; have h1 := hgeH F₀; rw [← hx₂_def, h0] at h1; simp only [ZeroMemClass.coe_zero, map_zero, norm_zero] at h1; linarith
          have hx2_mem_d : x₂ ∈ d_id := (hspt F₀) ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
          have hd_dvd_x2 : d_id ∣ Ideal.span ({x₂} : Set (𝓞 K)) :=
            Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx2_mem_d))
          rcases hd_dvd_x2 with ⟨v, hv_eq⟩
          have hv_ne : v ≠ ⊥ := fun h0 => mt Ideal.span_singleton_eq_bot.mp hx2_ne (by rw [hv_eq, h0, Ideal.mul_bot])
          -- Show `a₀ ≠ 0` (otherwise `x₂ ∣ h`, contradicting `‖ι x₂‖ ≥ ‖ι h‖ + 1`)!
          have ha0_ne : a₀ ≠ 0 := by
            intro ha0
            have hx2_dvd_h : x₂ ∣ h := by
              rw [← hevt F₀]; unfold evalForm
              rw [Fin.sum_univ_succ, ← ha₀_def, ha0, zero_mul, zero_mul, zero_add]
              refine Finset.dvd_sum fun i _ => ?_
              rw [Fin.val_succ, pow_succ, ← hx₂_def]
              exact dvd_mul_of_dvd_right (dvd_mul_left x₂ _) _
            rcases hx2_dvd_h with ⟨q, hq⟩
            have hq_ne : q ≠ 0 := fun h0 => hh (by rw [hq, h0, mul_zero])
            have hq_ge1 : 1 ≤ ‖ι (q : K)‖ := one_le_norm_of_ne_zero hK ι hq_ne
            have hnorm_h : ‖ι (h : K)‖ = ‖ι (x₂ : K)‖ * ‖ι (q : K)‖ := by rw [hq]; push_cast; rw [map_mul, norm_mul]
            have h1 : ‖ι (x₂ : K)‖ ≤ ‖ι (h : K)‖ := by
              rw [hnorm_h]; exact le_mul_of_one_le_right (norm_nonneg _) hq_ge1
            linarith [hgeH F₀]
          -- Map fiber injectively to `x1t F ∈ Sol`!
          let Fib := TFin.attach.filter (fun F => (F.1 0, x2t F) = (a₀, x₂))
          have hinj_x1 : Set.InjOn x1t (Fib : Set _) := by
            intro F₁ hF₁ F₂ hF₂ hx1_eq
            have h1 := (Finset.mem_filter.mp hF₁).2
            have h2 := (Finset.mem_filter.mp hF₂).2
            have h12 : (F₁.1 0, x2t F₁) = (F₂.1 0, x2t F₂) := h1.trans h2.symm
            have hF0 : F₁.1 0 = F₂.1 0 := congrArg Prod.fst h12
            have hx2 : x2t F₁ = x2t F₂ := congrArg Prod.snd h12
            exact hinj3 (show (F₁.1 0, x2t F₁, x1t F₁) = (F₂.1 0, x2t F₂, x1t F₂) by rw [hF0, hx2, hx1_eq])
          have hsub_sol : ((Fib.image x1t) : Set (𝓞 K)) ⊆
              {x₁ : 𝓞 K | x₁ ∈ d_id ∧ ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧
                Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧
                a₀ * x₁ ^ n - h ∈ Ideal.span ({x₂} : Set (𝓞 K)) * d_id ^ (n - 1)} := by
            intro x₁ hx₁
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨F, hF, rfl⟩
            have hFeq := (Finset.mem_filter.mp hF).2
            have hF0 : F.1 0 = a₀ := congrArg Prod.fst hFeq
            have hFx2 : x2t F = x₂ := congrArg Prod.snd hFeq
            refine ⟨(hspt F) ▸ Ideal.subset_span (Set.mem_insert _ _),
                    by rw [← hFx2]; exact hle12 F,
                    by rw [← hFx2]; exact hspt F, ?_⟩
            have hdiff : a₀ * (x1t F) ^ n - h =
                -(∑ i : Fin n, F.1 i.succ * (x1t F) ^ (n - i.succ.1) * x₂ ^ i.succ.1) := by
              have hev := hevt F
              unfold evalForm at hev
              rw [Fin.sum_univ_succ, hF0, hFx2] at hev
              simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one] at hev
              linear_combination hev
            rw [hdiff]
            refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_)
            have hx1_d : x1t F ∈ d_id := (hspt F) ▸ Ideal.subset_span (Set.mem_insert _ _)
            have hx2_d : x₂ ∈ d_id := hx2_mem_d
            have hterm : (x1t F) ^ (n - i.succ.1) * x₂ ^ i.succ.1 ∈ Ideal.span ({x₂} : Set (𝓞 K)) * d_id ^ (n - 1) := by
              rw [Fin.val_succ, pow_succ]
              have hre : (x1t F) ^ (n - (i.1 + 1)) * (x₂ ^ i.1 * x₂) =
                  x₂ * ((x1t F) ^ (n - 1 - i.1) * x₂ ^ i.1) := by
                rw [show n - (i.1 + 1) = n - 1 - i.1 by omega]; ring
              rw [hre]
              have hpow : d_id ^ (n - 1 - i.1) * d_id ^ i.1 = d_id ^ (n - 1) := by
                rw [← pow_add, Nat.sub_add_cancel (by have := i.2; omega)]
              refine Ideal.mul_mem_mul (Ideal.subset_span rfl) ?_
              rw [← hpow]
              exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx1_d _) (Ideal.pow_mem_pow hx2_d _)
            rw [mul_assoc]; exact Ideal.mul_mem_left _ _ hterm
          have hcg := hcong hh hd_ne hv_ne hdn_dvd ha0_ne hx2_ne hv_eq
          have hnc : Fib.card ≤ ({x₁ : 𝓞 K | x₁ ∈ d_id ∧ ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧
              Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧
              a₀ * x₁ ^ n - h ∈ Ideal.span ({x₂} : Set (𝓞 K)) * d_id ^ (n - 1)}).ncard := by
            rw [← Finset.card_image_of_injOn hinj_x1, ← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard hsub_sol hcg.1
          have hNv_le : (Ideal.absNorm v : ℝ) ≤ Y ^ d := by
            have h1 : Ideal.absNorm v ≤ Ideal.absNorm (Ideal.span ({x₂} : Set (𝓞 K))) := by
              rw [hv_eq, map_mul]
              exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hd_ne))
            have h2 : (Ideal.absNorm (Ideal.span ({x₂} : Set (𝓞 K))) : ℝ) ≤ Y ^ d := by
              rw [← norm_pow_finrank_eq_absNorm_span hK ι x₂]
              exact pow_le_pow_left₀ (norm_nonneg _) (hleY F₀) d
            exact (Nat.cast_le.mpr h1).trans h2
          have hom_v := hom v hv_ne
          have hNv_rpow : (Ideal.absNorm v : ℝ) ^ ((1 : ℝ) / 100) ≤ Y ^ ((d : ℝ) / 100) := by
            calc
              (Ideal.absNorm v : ℝ) ^ ((1 : ℝ) / 100) ≤ (Y ^ d) ^ ((1 : ℝ) / 100) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hNv_le (by norm_num)
              _ = Y ^ ((d : ℝ) / 100) := by
                rw [← Real.rpow_natCast Y d, ← Real.rpow_mul (by linarith)]; ring_nf
          calc
            (Fib.card : ℝ) ≤ C_cong * Nh * (n : ℝ) ^ omegaIdeal v := (Nat.cast_le.mpr hnc).trans hcg.2
            _ ≤ C_cong * Nh * (C_om * Y ^ ((d : ℝ) / 100)) :=
              mul_le_mul_of_nonneg_left (hom_v.trans (mul_le_mul_of_nonneg_left hNv_rpow (le_of_lt hCom_pos))) (by positivity)
            _ = C_cong * Nh * C_om * Y ^ ((d : ℝ) / 100) := by ring
        have hT_eq : T.ncard = TFin.attach.card := by
          rw [Finset.card_attach, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        have hYd_add : Y ^ d * Y ^ ((d : ℝ) / 100) = Y ^ ((d : ℝ) + (d : ℝ) / 100) := by
          rw [← Real.rpow_natCast Y d, ← Real.rpow_add (by linarith)]
        rw [hT_eq]
        calc
          (TFin.attach.card : ℝ) = ∑ ax ∈ A2Img, ((TFin.attach.filter (fun F => (F.1 0, x2t F) = ax)).card : ℝ) := by
            rw [← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise
              (f := fun F : {F // F ∈ TFin} => (F.1 0, x2t F)) (fun F hF => Finset.mem_image_of_mem _ hF)]
          _ ≤ ∑ _ax ∈ A2Img, (C_cong * Nh * C_om * Y ^ ((d : ℝ) / 100)) := Finset.sum_le_sum hfib3
          _ = (A2Img.card : ℝ) * (C_cong * Nh * C_om * Y ^ ((d : ℝ) / 100)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((3 * X) ^ d * (3 * Y) ^ d) * (C_cong * Nh * C_om * Y ^ ((d : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_right hA2_card (by positivity)
          _ = (3 : ℝ) ^ d * (3 : ℝ) ^ d * C_cong * Nh * C_om * X ^ d * (Y ^ d * Y ^ ((d : ℝ) / 100)) := by
            rw [mul_pow, mul_pow]; ring
          _ = (3 : ℝ) ^ d * (3 : ℝ) ^ d * C_cong * Nh * C_om * X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100) := by
            rw [hYd_add]
      -- Split `S3` into `S3a` (`|x₁| ≤ |x₂|`) and `S3b` (`|x₂| ≤ |x₁|`, reversed via `F ↦ F ∘ Fin.rev`)!
      let S3a : Set (Fin (n + 1) → 𝓞 K) :=
        {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
          Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧
          ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧ R₀ < ‖ι (x₂ : K)‖ ∧
          ‖ι (h : K)‖ + 1 ≤ ‖ι (x₂ : K)‖ ∧ ‖ι (x₂ : K)‖ ≤ Y}
      let S3b : Set (Fin (n + 1) → 𝓞 K) :=
        {F ∈ formsSet ι n X | ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
          Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧
          ‖ι (x₂ : K)‖ ≤ ‖ι (x₁ : K)‖ ∧ R₀ < ‖ι (x₁ : K)‖ ∧
          ‖ι (h : K)‖ + 1 ≤ ‖ι (x₁ : K)‖ ∧ ‖ι (x₁ : K)‖ ≤ Y}
      let revForm : (Fin (n + 1) → 𝓞 K) → (Fin (n + 1) → 𝓞 K) := fun F i => F i.rev
      have hS3a_fin : S3a.Finite := (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
      have hS3b_fin : S3b.Finite := (formsSet_finite hK ι n X).subset (fun _ hF => hF.1)
      have hS3_sub : S3 ⊆ S3a ∪ S3b := by
        intro F hF
        rcases hF.2 with ⟨x₁, x₂, hev, hsp, hgtR, hgeH, hleY⟩
        rcases le_total ‖ι (x₁ : K)‖ ‖ι (x₂ : K)‖ with h12 | h21
        · rw [max_eq_right h12] at hgtR hgeH hleY
          left; exact ⟨hF.1, x₁, x₂, hev, hsp, h12, hgtR, hgeH, hleY⟩
        · rw [max_eq_left h21] at hgtR hgeH hleY
          right; exact ⟨hF.1, x₁, x₂, hev, hsp, h21, hgtR, hgeH, hleY⟩
      have hrev_inj : Function.Injective revForm := by
        intro F₁ F₂ heq; funext i
        have := congrFun heq i.rev; simpa [revForm] using this
      have hrev_S3b : ∀ F ∈ revForm '' S3b, F ∈ formsSet ι n X ∧ ∃ x₁ x₂ : 𝓞 K, evalForm F x₁ x₂ = h ∧
          Ideal.span ({x₁, x₂} : Set (𝓞 K)) = d_id ∧
          ‖ι (x₁ : K)‖ ≤ ‖ι (x₂ : K)‖ ∧ R₀ < ‖ι (x₂ : K)‖ ∧
          ‖ι (h : K)‖ + 1 ≤ ‖ι (x₂ : K)‖ ∧ ‖ι (x₂ : K)‖ ≤ Y := by
        rintro _ ⟨F, hF, rfl⟩
        rcases hF.2 with ⟨x₁, x₂, hev, hsp, h21, hgtR, hgeH, hleY⟩
        refine ⟨?_, x₂, x₁, ?_, by rw [Set.pair_comm]; exact hsp, h21, hgtR, hgeH, hleY⟩
        · change Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => ‖ι (F i.rev : K)‖) ≤ X
          rw [Finset.sup'_le_iff]
          intro i _
          exact (Finset.le_sup' (f := fun j : Fin (n + 1) => ‖ι (F j : K)‖) (Finset.mem_univ i.rev)).trans hF.1
        · rw [← hev]; unfold evalForm revForm
          refine Fintype.sum_equiv (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩) _ _ fun i => ?_
          have h1 : n - i.1 = i.rev.1 := by simp [Fin.val_rev]
          have h2 : n - i.rev.1 = i.1 := by simp [Fin.val_rev]; omega
          change F i.rev * x₂ ^ (n - i.1) * x₁ ^ i.1 = F i.rev * x₁ ^ (n - i.rev.1) * x₂ ^ i.rev.1
          rw [h1, h2]; ring
      have hS3b_eq : S3b.ncard = (revForm '' S3b).ncard := (Set.ncard_image_of_injective S3b hrev_inj).symm
      have hS3a_le := hhalf_bd S3a fun _ hF => hF
      have hS3b_le : (S3b.ncard : ℝ) ≤ (3 : ℝ) ^ d * (3 : ℝ) ^ d * C_cong * Nh * C_om * X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100) := by
        rw [hS3b_eq]; exact hhalf_bd (revForm '' S3b) hrev_S3b
      have hS3_nc : (S3.ncard : ℝ) ≤ (S3a.ncard : ℝ) + (S3b.ncard : ℝ) := by
        have h1 := (Set.ncard_le_ncard hS3_sub (hS3a_fin.union hS3b_fin)).trans (Set.ncard_union_le S3a S3b)
        exact_mod_cast h1
      calc
        (S3.ncard : ℝ) ≤ (S3a.ncard : ℝ) + (S3b.ncard : ℝ) := hS3_nc
        _ ≤ _ + _ := add_le_add hS3a_le hS3b_le
        _ = C_r3 * X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100) := by dsimp only [C_r3]; ring
    -- Combine Ranges 1, 2, 3!
    have hSd_nc : ((Small_d d_id).ncard : ℝ) ≤ (S1.ncard : ℝ) + (S2.ncard : ℝ) + (S3.ncard : ℝ) := by
      have h1 := (Set.ncard_le_ncard hsplit_sub (hS1_fin.union (hS2_fin.union hS3_fin))).trans
        (Set.ncard_union_le S1 (S2 ∪ S3))
      have h2 := Set.ncard_union_le S2 S3
      have h3 : (Small_d d_id).ncard ≤ S1.ncard + S2.ncard + S3.ncard := by omega
      exact_mod_cast h3
    have h1 : C_r1 ≤ C_per := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : C_r2 ≤ C_per := (le_max_right _ _).trans (le_max_left _ _)
    have h3 : C_r3 ≤ C_per := le_max_right _ _
    calc
      ((Small_d d_id).ncard : ℝ) ≤ (S1.ncard : ℝ) + (S2.ncard : ℝ) + (S3.ncard : ℝ) := hSd_nc
      _ ≤ C_r1 * X ^ (d * n) + C_r2 + C_r3 * X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100) :=
        add_le_add (add_le_add hS1_bd hS2_bd) hS3_bd
      _ ≤ C_per * X ^ (d * n) + C_per + C_per * X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100) := by
        have hA := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ X ^ (d * n))
        have hC := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100))
        linarith
      _ = C_per * (X ^ (d * n) + 1 + X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100)) := by ring
  -- Sum over `d_id ∈ DSet`!
  have hSm_nc : (Small.ncard : ℝ) ≤ ∑ d_id ∈ DSet, ((Small_d d_id).ncard : ℝ) := by
    have hfin_u : ∀ d_id ∈ DSet, (Small_d d_id).Finite := fun d_id hd => (hd_bd d_id hd).1
    have h1 : Small.ncard ≤ (⋃ d_id ∈ DSet, Small_d d_id).ncard :=
      Set.ncard_le_ncard hSmall_sub (DSet.finite_toSet.biUnion hfin_u)
    have hbi : (⋃ d_id ∈ DSet, Small_d d_id) =
        ((DSet.attach.biUnion fun d_id => (hfin_u d_id.1 d_id.2).toFinset) : Set (Fin (n + 1) → 𝓞 K)) := by
      ext F; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, Set.Finite.mem_toFinset]
    have h2 : (⋃ d_id ∈ DSet, Small_d d_id).ncard ≤ ∑ d_id ∈ DSet, (Small_d d_id).ncard := by
      rw [hbi, Set.ncard_coe_finset]
      calc
        (DSet.attach.biUnion fun d_id => (hfin_u d_id.1 d_id.2).toFinset).card
            ≤ ∑ d_id ∈ DSet.attach, (hfin_u d_id.1 d_id.2).toFinset.card := Finset.card_biUnion_le
        _ = ∑ d_id ∈ DSet.attach, (Small_d d_id.1).ncard := by
          refine Finset.sum_congr rfl fun d_id _ => ?_
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        _ = ∑ d_id ∈ DSet, (Small_d d_id).ncard := Finset.sum_attach DSet (fun d_id => (Small_d d_id).ncard)
    exact_mod_cast (h1.trans h2)
  calc
    (Small.ncard : ℝ) ≤ ∑ d_id ∈ DSet, ((Small_d d_id).ncard : ℝ) := hSm_nc
    _ ≤ ∑ _d_id ∈ DSet, (C_per * (X ^ (d * n) + 1 + X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100))) :=
      Finset.sum_le_sum fun d_id hd => (hd_bd d_id hd).2
    _ = (DSet.card : ℝ) * C_per * (X ^ (d * n) + 1 + X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100)) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C_tot * (X ^ (d * n) + 1 + X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100)) := by
      dsimp only [C_tot]
      have hpos : 0 ≤ X ^ (d * n) + 1 + X ^ d * Y ^ ((d : ℝ) + (d : ℝ) / 100) := by positivity
      linarith

end Faye261207466
