module

public import RingHelpers
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace Faye261207466

open scoped NumberField

/-! ### Binary cubic invariants: Discriminant, Hessian, Jacobian, and Cayley's Syzygy -/

def cubicDisc {R : Type*} [CommRing R] (a : Fin 4 → R) : R :=
  a 1 ^ 2 * a 2 ^ 2 - 4 * a 0 * a 2 ^ 3 - 4 * a 1 ^ 3 * a 3 -
    27 * a 0 ^ 2 * a 3 ^ 2 + 18 * a 0 * a 1 * a 2 * a 3

def cubicHess {R : Type*} [CommRing R] (a : Fin 4 → R) (x y : R) : R :=
  (a 1 ^ 2 - 3 * a 0 * a 2) * x ^ 2 + (a 1 * a 2 - 9 * a 0 * a 3) * x * y +
    (a 2 ^ 2 - 3 * a 1 * a 3) * y ^ 2

def cubicJac {R : Type*} [CommRing R] (a : Fin 4 → R) (x y : R) : R :=
  (3 * a 0 * x ^ 2 + 2 * a 1 * x * y + a 2 * y ^ 2) *
      ((a 1 * a 2 - 9 * a 0 * a 3) * x + 2 * (a 2 ^ 2 - 3 * a 1 * a 3) * y) -
    (a 1 * x ^ 2 + 2 * a 2 * x * y + 3 * a 3 * y ^ 2) *
      (2 * (a 1 ^ 2 - 3 * a 0 * a 2) * x + (a 1 * a 2 - 9 * a 0 * a 3) * y)

def mkFin4 {α : Type*} (b₀ b₁ b₂ b₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁
  | ⟨2, _⟩ => b₂
  | ⟨3, _⟩ => b₃

@[simp] lemma mkFin4_0 {α : Type*} (b₀ b₁ b₂ b₃ : α) : mkFin4 b₀ b₁ b₂ b₃ 0 = b₀ := rfl
@[simp] lemma mkFin4_1 {α : Type*} (b₀ b₁ b₂ b₃ : α) : mkFin4 b₀ b₁ b₂ b₃ 1 = b₁ := rfl
@[simp] lemma mkFin4_2 {α : Type*} (b₀ b₁ b₂ b₃ : α) : mkFin4 b₀ b₁ b₂ b₃ 2 = b₂ := rfl
@[simp] lemma mkFin4_3 {α : Type*} (b₀ b₁ b₂ b₃ : α) : mkFin4 b₀ b₁ b₂ b₃ 3 = b₃ := rfl

def mkFin3 {α : Type*} (b₀ b₁ b₂ : α) : Fin 3 → α
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁
  | ⟨2, _⟩ => b₂

@[simp] lemma mkFin3_0 {α : Type*} (b₀ b₁ b₂ : α) : mkFin3 b₀ b₁ b₂ 0 = b₀ := rfl
@[simp] lemma mkFin3_1 {α : Type*} (b₀ b₁ b₂ : α) : mkFin3 b₀ b₁ b₂ 1 = b₁ := rfl
@[simp] lemma mkFin3_2 {α : Type*} (b₀ b₁ b₂ : α) : mkFin3 b₀ b₁ b₂ 2 = b₂ := rfl

def cubicAction {R : Type*} [CommRing R] (a : Fin 4 → R) (p r q s : R) : Fin 4 → R :=
  mkFin4
    (a 0 * p ^ 3 + a 1 * p ^ 2 * q + a 2 * p * q ^ 2 + a 3 * q ^ 3)
    (3 * a 0 * p ^ 2 * r + a 1 * (2 * p * r * q + p ^ 2 * s) +
      a 2 * (r * q ^ 2 + 2 * p * q * s) + 3 * a 3 * q ^ 2 * s)
    (3 * a 0 * p * r ^ 2 + a 1 * (r ^ 2 * q + 2 * p * r * s) +
      a 2 * (2 * r * q * s + p * s ^ 2) + 3 * a 3 * q * s ^ 2)
    (a 0 * r ^ 3 + a 1 * r ^ 2 * s + a 2 * r * s ^ 2 + a 3 * s ^ 3)

lemma evalForm_three {R : Type*} [CommRing R] (a : Fin 4 → R) (x y : R) :
    evalForm a x y = a 0 * x ^ 3 + a 1 * x ^ 2 * y + a 2 * x * y ^ 2 + a 3 * y ^ 3 := by
  unfold evalForm
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl]
  ring

lemma cayley_syzygy {R : Type*} [CommRing R] (a : Fin 4 → R) (x y : R) :
    4 * (cubicHess a x y) ^ 3 - (cubicJac a x y) ^ 2 =
      27 * cubicDisc a * (evalForm a x y) ^ 2 := by
  rw [evalForm_three]
  unfold cubicHess cubicJac cubicDisc
  ring

lemma cubicHess_one_zero {R : Type*} [CommRing R] (a : Fin 4 → R) :
    cubicHess a 1 0 = a 1 ^ 2 - 3 * a 0 * a 2 := by
  unfold cubicHess; ring

lemma cubicJac_one_zero {R : Type*} [CommRing R] (a : Fin 4 → R) :
    cubicJac a 1 0 = -2 * a 1 ^ 3 + 9 * a 0 * a 1 * a 2 - 27 * a 0 ^ 2 * a 3 := by
  unfold cubicJac; ring

lemma evalForm_cubicAction {R : Type*} [CommRing R] (a : Fin 4 → R) (p r q s x y : R) :
    evalForm (cubicAction a p r q s) x y = evalForm a (p * x + r * y) (q * x + s * y) := by
  rw [evalForm_three, evalForm_three]
  simp only [cubicAction, mkFin4_0, mkFin4_1, mkFin4_2, mkFin4_3]
  ring

lemma cubicHess_cubicAction_one_zero {R : Type*} [CommRing R] (a : Fin 4 → R) (p r q s : R) :
    cubicHess (cubicAction a p r q s) 1 0 = (p * s - r * q) ^ 2 * cubicHess a p q := by
  rw [cubicHess_one_zero]
  unfold cubicHess
  simp only [cubicAction, mkFin4_0, mkFin4_1, mkFin4_2, mkFin4_3]
  ring

lemma cubicJac_cubicAction_one_zero {R : Type*} [CommRing R] (a : Fin 4 → R) (p r q s : R) :
    cubicJac (cubicAction a p r q s) 1 0 = (p * s - r * q) ^ 3 * cubicJac a p q := by
  rw [cubicJac_one_zero]
  unfold cubicJac
  simp only [cubicAction, mkFin4_0, mkFin4_1, mkFin4_2, mkFin4_3]
  ring

lemma cubicAction_comp {R : Type*} [CommRing R] (a : Fin 4 → R)
    (p₁ r₁ q₁ s₁ p₂ r₂ q₂ s₂ : R) :
    cubicAction (cubicAction a p₁ r₁ q₁ s₁) p₂ r₂ q₂ s₂ =
      cubicAction a (p₁ * p₂ + r₁ * q₂) (p₁ * r₂ + r₁ * s₂)
        (q₁ * p₂ + s₁ * q₂) (q₁ * r₂ + s₁ * s₂) := by
  funext i
  fin_cases i <;>
    simp only [cubicAction, mkFin4] <;> ring

lemma cubicAction_shift_one {R : Type*} [CommRing R] (a : Fin 4 → R) (p r q s k : R) :
    cubicAction a p (r + k * p) q (s + k * q) 1 =
      cubicAction a p r q s 1 + 3 * evalForm a p q * k := by
  rw [evalForm_three]
  simp only [cubicAction, mkFin4_1]
  ring

lemma cubicDisc_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Fin 4 → R) :
    f (cubicDisc a) = cubicDisc (fun i => f (a i)) := by
  unfold cubicDisc
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

lemma norm_cubicDisc_le {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    {a : Fin 4 → 𝓞 K} {X : ℝ} (hX : 0 ≤ X) (ha : a ∈ formsSet ι 3 X) :
    ‖ι ((cubicDisc a : 𝓞 K) : K)‖ ≤ 54 * X ^ 4 := by
  have hb : ∀ i : Fin 4, ‖ι (a i : K)‖ ≤ X := fun i => by
    have hmem := ha
    rw [formsSet_eq_pi] at hmem
    exact hmem i (Set.mem_univ i)
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have hmap : ι ((cubicDisc a : 𝓞 K) : K) =
      (ι (a 1 : K)) ^ 2 * (ι (a 2 : K)) ^ 2 - 4 * (ι (a 0 : K)) * (ι (a 2 : K)) ^ 3 -
      4 * (ι (a 1 : K)) ^ 3 * (ι (a 3 : K)) - 27 * (ι (a 0 : K)) ^ 2 * (ι (a 3 : K)) ^ 2 +
      18 * (ι (a 0 : K)) * (ι (a 1 : K)) * (ι (a 2 : K)) * (ι (a 3 : K)) := by
    have h1' := cubicDisc_map (ι.comp (algebraMap (𝓞 K) K)) a
    simpa [cubicDisc] using h1'
  rw [hmap]
  have t1 : ‖(ι (a 1 : K)) ^ 2 * (ι (a 2 : K)) ^ 2‖ ≤ X ^ 4 := by
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖ι (a 1 : K)‖ ^ 2 * ‖ι (a 2 : K)‖ ^ 2 ≤ X ^ 2 * X ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2)
            (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity) (by positivity)
      _ = X ^ 4 := by ring
  have t2 : ‖(4 : ℂ) * (ι (a 0 : K)) * (ι (a 2 : K)) ^ 3‖ ≤ 4 * X ^ 4 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have h23 : ‖ι (a 2 : K)‖ ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h2 3
    have h02 : ‖ι (a 0 : K)‖ * ‖ι (a 2 : K)‖ ^ 3 ≤ X * X ^ 3 :=
      mul_le_mul h0 h23 (by positivity) hX
    linarith [show X * X ^ 3 = X ^ 4 by ring]
  have t3 : ‖(4 : ℂ) * (ι (a 1 : K)) ^ 3 * (ι (a 3 : K))‖ ≤ 4 * X ^ 4 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have h13 : ‖ι (a 1 : K)‖ ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1 3
    have h133 : ‖ι (a 1 : K)‖ ^ 3 * ‖ι (a 3 : K)‖ ≤ X ^ 3 * X :=
      mul_le_mul h13 h3 (norm_nonneg _) (by positivity)
    linarith [show X ^ 3 * X = X ^ 4 by ring]
  have t4 : ‖(27 : ℂ) * (ι (a 0 : K)) ^ 2 * (ι (a 3 : K)) ^ 2‖ ≤ 27 * X ^ 4 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
    have h02 : ‖ι (a 0 : K)‖ ^ 2 * ‖ι (a 3 : K)‖ ^ 2 ≤ X ^ 2 * X ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 2)
        (pow_le_pow_left₀ (norm_nonneg _) h3 2) (by positivity) (by positivity)
    linarith [show X ^ 2 * X ^ 2 = X ^ 4 by ring]
  have t5 : ‖(18 : ℂ) * (ι (a 0 : K)) * (ι (a 1 : K)) * (ι (a 2 : K)) * (ι (a 3 : K))‖ ≤ 18 * X ^ 4 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have h01 : ‖ι (a 0 : K)‖ * ‖ι (a 1 : K)‖ ≤ X * X :=
      mul_le_mul h0 h1 (norm_nonneg _) hX
    have h23 : ‖ι (a 2 : K)‖ * ‖ι (a 3 : K)‖ ≤ X * X :=
      mul_le_mul h2 h3 (norm_nonneg _) hX
    have h0123 : (‖ι (a 0 : K)‖ * ‖ι (a 1 : K)‖) * (‖ι (a 2 : K)‖ * ‖ι (a 3 : K)‖) ≤ (X * X) * (X * X) :=
      mul_le_mul h01 h23 (by positivity) (by positivity)
    nlinarith [show (X * X) * (X * X) = X ^ 4 by ring]
  have htri1 := norm_add_le
    ((ι (a 1 : K)) ^ 2 * (ι (a 2 : K)) ^ 2 - 4 * (ι (a 0 : K)) * (ι (a 2 : K)) ^ 3 -
      4 * (ι (a 1 : K)) ^ 3 * (ι (a 3 : K)) - 27 * (ι (a 0 : K)) ^ 2 * (ι (a 3 : K)) ^ 2)
    (18 * (ι (a 0 : K)) * (ι (a 1 : K)) * (ι (a 2 : K)) * (ι (a 3 : K)))
  have htri2 := norm_sub_le
    ((ι (a 1 : K)) ^ 2 * (ι (a 2 : K)) ^ 2 - 4 * (ι (a 0 : K)) * (ι (a 2 : K)) ^ 3 -
      4 * (ι (a 1 : K)) ^ 3 * (ι (a 3 : K)))
    (27 * (ι (a 0 : K)) ^ 2 * (ι (a 3 : K)) ^ 2)
  have htri3 := norm_sub_le
    ((ι (a 1 : K)) ^ 2 * (ι (a 2 : K)) ^ 2 - 4 * (ι (a 0 : K)) * (ι (a 2 : K)) ^ 3)
    (4 * (ι (a 1 : K)) ^ 3 * (ι (a 3 : K)))
  have htri4 := norm_sub_le
    ((ι (a 1 : K)) ^ 2 * (ι (a 2 : K)) ^ 2)
    (4 * (ι (a 0 : K)) * (ι (a 2 : K)) ^ 3)
  linarith

/-! ### Lemma 2.1: Negligibility of Small Cubic Discriminants -/

def goodCubicSet {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (X δ : ℝ) :
    Set (Fin 4 → 𝓞 K) :=
  {a ∈ formsSet ι 3 X | δ * X ^ 4 ≤ ‖ι ((cubicDisc a : 𝓞 K) : K)‖}

lemma complex_exists_sq (w : ℂ) : ∃ s : ℂ, s ^ 2 = w :=
  IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)

lemma small_disc_cubic_count {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ < 1 →
      ∀ (X : ℝ), δ ^ (-(1 : ℝ) / 4) ≤ X →
        (((formsSet ι 3 X \ goodCubicSet ι X δ).ncard : ℝ) / (formsCount ι 3 X : ℝ)) ≤
          C * δ ^ ((Module.finrank ℚ K : ℝ) / 4) := by
  classical
  let d := Module.finrank ℚ K
  obtain ⟨c_low, hc_low_pos, hc_low⟩ := exists_formsCount_ge hK ι 3
  refine ⟨(3 * (3 : ℝ) ^ (4 * d)) / c_low, by positivity, ?_⟩
  intro δ hδ0 hδ1 X hX_ge
  have hδ14_pos : 0 < δ ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hδ0 _
  have hX_ge1 : 1 ≤ X := by
    have hge1 : (1 : ℝ) ≤ δ ^ (-(1 : ℝ) / 4) := by
      rw [← Real.rpow_zero δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 (le_of_lt hδ1) (by norm_num)
    linarith
  have hδX_ge1 : 1 ≤ δ ^ ((1 : ℝ) / 4) * X := by
    have hmul := mul_le_mul_of_nonneg_left hX_ge (le_of_lt hδ14_pos)
    rw [← Real.rpow_add hδ0, show (1 : ℝ) / 4 + -(1 : ℝ) / 4 = 0 by norm_num, Real.rpow_zero] at hmul
    exact hmul
  have hfin_forms := formsSet_finite hK ι 3 X
  have hfin_ball := ballSet_finite hK ι X
  let S₁ : Set (Fin 4 → 𝓞 K) := {a ∈ formsSet ι 3 X | ‖ι (a 0 : K)‖ < δ ^ ((1 : ℝ) / 4) * X}
  let S₂ : Set (Fin 4 → 𝓞 K) :=
    {a ∈ formsSet ι 3 X | δ ^ ((1 : ℝ) / 4) * X ≤ ‖ι (a 0 : K)‖ ∧
      ‖ι ((cubicDisc a : 𝓞 K) : K)‖ < δ * X ^ 4}
  have hsub : formsSet ι 3 X \ goodCubicSet ι X δ ⊆ S₁ ∪ S₂ := by
    intro a ha
    have haF : a ∈ formsSet ι 3 X := ha.1
    have haBad : ‖ι ((cubicDisc a : 𝓞 K) : K)‖ < δ * X ^ 4 := by
      by_contra hge; push Not at hge
      exact ha.2 ⟨haF, hge⟩
    by_cases h0 : ‖ι (a 0 : K)‖ < δ ^ ((1 : ℝ) / 4) * X
    · exact Or.inl ⟨haF, h0⟩
    · push Not at h0
      exact Or.inr ⟨haF, h0, haBad⟩
  have hfin_S1 : S₁.Finite := hfin_forms.subset (fun _ ha => ha.1)
  have hfin_S2 : S₂.Finite := hfin_forms.subset (fun _ ha => ha.1)
  have hS1_bound : (S₁.ncard : ℝ) ≤ (3 * (δ ^ ((1 : ℝ) / 4) * X)) ^ d * ((3 * X) ^ d) ^ 3 := by
    let B₀ := ballSet ι (δ ^ ((1 : ℝ) / 4) * X)
    let B := ballSet ι X
    have hB0_fin := ballSet_finite hK ι (δ ^ ((1 : ℝ) / 4) * X)
    let f : (Fin 4 → 𝓞 K) → 𝓞 K × (Fin 3 → 𝓞 K) := fun a => (a 0, fun i => a i.succ)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h0 : a 0 = b 0 := congrArg Prod.fst hab
      have h1 : (fun i : Fin 3 => a i.succ) = (fun i : Fin 3 => b i.succ) := congrArg Prod.snd hab
      funext i
      exact Fin.cases h0 (fun j => congrFun h1 j) i
    let T : Set (𝓞 K × (Fin 3 → 𝓞 K)) := B₀ ×ˢ Set.univ.pi (fun _ : Fin 3 => B)
    have hT_fin : T.Finite := hB0_fin.prod (Set.Finite.pi (fun _ => hfin_ball))
    have himg : f '' S₁ ⊆ T := by
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨le_of_lt ha.2, fun j _ => ?_⟩
      have hmem := ha.1
      rw [formsSet_eq_pi] at hmem
      exact hmem j.succ (Set.mem_univ _)
    have hcard_le : S₁.ncard ≤ T.ncard := by
      rw [← Set.ncard_image_of_injective S₁ hf_inj]
      exact Set.ncard_le_ncard himg hT_fin
    have hT_card : T.ncard = B₀.ncard * B.ncard ^ 3 := by
      rw [Set.ncard_prod]
      congr 1
      have hset : Set.univ.pi (fun _ : Fin 3 => B) =
          ((Fintype.piFinset (fun _ : Fin 3 => hfin_ball.toFinset) : Finset (Fin 3 → 𝓞 K)) :
            Set (Fin 3 → 𝓞 K)) := by ext x; simp [B]
      rw [hset, Set.ncard_coe_finset, Fintype.card_piFinset_const, ← Set.ncard_coe_finset,
        Set.Finite.coe_toFinset]
    have h1 : (S₁.ncard : ℝ) ≤ (B₀.ncard : ℝ) * (B.ncard : ℝ) ^ 3 := by
      exact_mod_cast (hcard_le.trans_eq hT_card)
    have hb0 := ballCount_le_three_pow hK ι hδX_ge1
    have hb := ballCount_le_three_pow hK ι hX_ge1
    exact h1.trans (mul_le_mul hb0 (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 3) (by positivity) (by positivity))
  have hS2_bound : (S₂.ncard : ℝ) ≤ 2 * (3 * (δ ^ ((1 : ℝ) / 4) * X)) ^ d * ((3 * X) ^ d) ^ 3 := by
    let B := hfin_ball.toFinset
    let triples : Finset (Fin 3 → 𝓞 K) := Fintype.piFinset (fun _ : Fin 3 => B)
    let fiber : (Fin 3 → 𝓞 K) → Finset (𝓞 K) := fun t =>
      B.filter (fun a₃ =>
        let a : Fin 4 → 𝓞 K := mkFin4 (t 0) (t 1) (t 2) a₃
        δ ^ ((1 : ℝ) / 4) * X ≤ ‖ι (a 0 : K)‖ ∧ ‖ι ((cubicDisc a : 𝓞 K) : K)‖ < δ * X ^ 4)
    have hfiber_card : ∀ t ∈ triples,
        ((fiber t).card : ℝ) ≤ 2 * (3 * (δ ^ ((1 : ℝ) / 4) * X)) ^ d := by
      intro t _
      by_cases h0 : δ ^ ((1 : ℝ) / 4) * X ≤ ‖ι (t 0 : K)‖
      · let A₀ : ℂ := ι (t 0 : K)
        let A₁ : ℂ := ι (t 1 : K)
        let A₂ : ℂ := ι (t 2 : K)
        have hA0_ne : A₀ ≠ 0 := by
          intro hzero
          have : ‖A₀‖ = 0 := by rw [hzero, norm_zero]
          linarith
        let B_q : ℂ := 18 * A₀ * A₁ * A₂ - 4 * A₁ ^ 3
        let C_q : ℂ := A₁ ^ 2 * A₂ ^ 2 - 4 * A₀ * A₂ ^ 3
        obtain ⟨sq, hsq⟩ := complex_exists_sq (B_q ^ 2 + 108 * A₀ ^ 2 * C_q)
        let β₁ : ℂ := (B_q + sq) / (54 * A₀ ^ 2)
        let β₂ : ℂ := (B_q - sq) / (54 * A₀ ^ 2)
        have hquad : ∀ a₃ : 𝓞 K,
            ι ((cubicDisc (mkFin4 (t 0) (t 1) (t 2) a₃) : 𝓞 K) : K) =
              -27 * A₀ ^ 2 * (ι (a₃ : K) - β₁) * (ι (a₃ : K) - β₂) := by
          intro a₃
          have hmap : ι ((cubicDisc (mkFin4 (t 0) (t 1) (t 2) a₃) : 𝓞 K) : K) =
              -27 * A₀ ^ 2 * (ι (a₃ : K)) ^ 2 + B_q * (ι (a₃ : K)) + C_q := by
            have h1' := cubicDisc_map (ι.comp (algebraMap (𝓞 K) K)) (mkFin4 (t 0) (t 1) (t 2) a₃)
            simp only [RingHom.comp_apply, NumberField.RingOfIntegers.coe_eq_algebraMap] at h1'
            change ι (algebraMap (𝓞 K) K (cubicDisc (mkFin4 (t 0) (t 1) (t 2) a₃))) = _
            rw [h1']
            unfold cubicDisc
            simp only [mkFin4_0, mkFin4_1, mkFin4_2, mkFin4_3]
            dsimp only [A₀, A₁, A₂, B_q, C_q]; ring
          rw [hmap]
          have hden : (54 : ℂ) * A₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hA0_ne)
          have hprod_b : β₁ * β₂ = -C_q / (27 * A₀ ^ 2) := by
            dsimp only [β₁, β₂]
            have hmul : (B_q + sq) * (B_q - sq) = -108 * A₀ ^ 2 * C_q := by linear_combination -hsq
            rw [div_mul_div_comm, hmul]
            field_simp [hden, hA0_ne]
            ring
          have hsum_b : β₁ + β₂ = B_q / (27 * A₀ ^ 2) := by
            dsimp only [β₁, β₂]
            field_simp [hden, hA0_ne]; ring
          have hexp : -27 * A₀ ^ 2 * (ι (a₃ : K) - β₁) * (ι (a₃ : K) - β₂) =
              -27 * A₀ ^ 2 * (ι (a₃ : K)) ^ 2 + (27 * A₀ ^ 2 * (β₁ + β₂)) * ι (a₃ : K) -
                27 * A₀ ^ 2 * (β₁ * β₂) := by ring
          rw [hexp, hsum_b, hprod_b]
          have h27 : (27 : ℂ) * A₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hA0_ne)
          field_simp [h27]; ring
        let R_ball : ℝ := δ ^ ((1 : ℝ) / 4) * X
        let F₁ : Finset (𝓞 K) := (fiber t).filter (fun a₃ => ‖ι (a₃ : K) - β₁‖ ≤ R_ball)
        let F₂ : Finset (𝓞 K) := (fiber t).filter (fun a₃ => ‖ι (a₃ : K) - β₂‖ ≤ R_ball)
        have hcov : fiber t ⊆ F₁ ∪ F₂ := by
          intro a₃ ha₃
          have hmem := (Finset.mem_filter.mp ha₃).2
          have hdisc_lt : ‖ι ((cubicDisc (mkFin4 (t 0) (t 1) (t 2) a₃) : 𝓞 K) : K)‖ < δ * X ^ 4 := hmem.2
          rw [hquad a₃, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow] at hdisc_lt
          have hprod_lt : ‖ι (a₃ : K) - β₁‖ * ‖ι (a₃ : K) - β₂‖ < R_ball ^ 2 := by
            have hA0_sq : R_ball ^ 2 ≤ ‖A₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) h0 2
            have hR4 : R_ball ^ 4 = δ * X ^ 4 := by
              dsimp only [R_ball]
              rw [mul_pow, ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul (le_of_lt hδ0)]
              norm_num
            have hprod_nn : 0 ≤ ‖ι (a₃ : K) - β₁‖ * ‖ι (a₃ : K) - β₂‖ :=
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
            have hle1 : 27 * R_ball ^ 2 * (‖ι (a₃ : K) - β₁‖ * ‖ι (a₃ : K) - β₂‖) ≤
                27 * ‖A₀‖ ^ 2 * ‖ι (a₃ : K) - β₁‖ * ‖ι (a₃ : K) - β₂‖ := by
              have h1 := mul_le_mul_of_nonneg_right hA0_sq hprod_nn
              linarith
            have hlt1 : 27 * R_ball ^ 2 * (‖ι (a₃ : K) - β₁‖ * ‖ι (a₃ : K) - β₂‖) < 27 * R_ball ^ 4 := by
              have hR4_pos : 0 < R_ball ^ 4 := pow_pos (by positivity) 4
              linarith
            have hR2_pos : 0 < 27 * R_ball ^ 2 := by positivity
            nlinarith [show 27 * R_ball ^ 4 = (27 * R_ball ^ 2) * R_ball ^ 2 by ring]
          by_cases hb1 : ‖ι (a₃ : K) - β₁‖ ≤ R_ball
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha₃, hb1⟩)
          · push Not at hb1
            have hb2 : ‖ι (a₃ : K) - β₂‖ ≤ R_ball := by
              by_contra h2; push Not at h2
              nlinarith [show 0 < R_ball by positivity]
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha₃, hb2⟩)
        have hpack_ball : ∀ (β : ℂ) (F : Finset (𝓞 K)),
            (∀ a₃ ∈ F, ‖ι (a₃ : K) - β‖ ≤ R_ball) →
            (F.card : ℝ) ≤ (3 * R_ball) ^ d := by
          intro β F hF
          let S_K : Finset K := F.image (fun z : 𝓞 K => (z : K))
          have hcard : F.card = S_K.card :=
            (Finset.card_image_of_injective F Subtype.val_injective).symm
          rw [hcard]
          have hp := packing_K hK ι (S := S_K) (c := β) (R := R_ball) (lam := 1)
            zero_lt_one (by positivity)
            (by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
              exact hF z hz)
            (by
              intro x hx y hy hxy
              rcases Finset.mem_image.mp hx with ⟨zx, _, rfl⟩
              rcases Finset.mem_image.mp hy with ⟨zy, _, rfl⟩
              have hne : zx - zy ≠ 0 := sub_ne_zero.mpr (fun h => hxy (congrArg Subtype.val h))
              simpa using one_le_norm_of_ne_zero hK ι hne)
          calc
            (S_K.card : ℝ) ≤ (2 * R_ball / 1 + 1) ^ d := hp
            _ ≤ (3 * R_ball) ^ d := pow_le_pow_left₀ (by positivity) (by linarith [hδX_ge1]) d
        have hF1 := hpack_ball β₁ F₁ (fun _ h => (Finset.mem_filter.mp h).2)
        have hF2 := hpack_ball β₂ F₂ (fun _ h => (Finset.mem_filter.mp h).2)
        have hle_u : (fiber t).card ≤ F₁.card + F₂.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le F₁ F₂)
        have hle_r : ((fiber t).card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := by exact_mod_cast hle_u
        linarith
      · have hemp : fiber t = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a₃ ha₃
          exact h0 (Finset.mem_filter.mp ha₃).2.1
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
    let pairSet : Finset ((Fin 3 → 𝓞 K) × 𝓞 K) := triples.sigma fiber |>.map
      ⟨fun p => (p.1, p.2), fun p q h => by cases p; cases q; simp_all⟩
    let g : (Fin 4 → 𝓞 K) → (Fin 3 → 𝓞 K) × 𝓞 K := fun a => (fun i => a i.castSucc, a 3)
    have hg_inj : Function.Injective g := by
      intro a b hab
      have h0 : (fun i : Fin 3 => a i.castSucc) = (fun i : Fin 3 => b i.castSucc) := congrArg Prod.fst hab
      have h3 : a 3 = b 3 := congrArg Prod.snd hab
      funext i
      fin_cases i
      · exact congrFun h0 0
      · exact congrFun h0 1
      · exact congrFun h0 2
      · exact h3
    have himg : g '' S₂ ⊆ (pairSet : Set _) := by
      rintro _ ⟨a, ha, rfl⟩
      rw [Finset.mem_coe]
      simp only [pairSet, Finset.mem_map, Finset.mem_sigma]
      refine ⟨⟨fun i => a i.castSucc, a 3⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [Fintype.mem_piFinset]
        intro i
        rw [Set.Finite.mem_toFinset]
        have hmem := ha.1; rw [formsSet_eq_pi] at hmem
        exact hmem i.castSucc (Set.mem_univ _)
      · rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Set.Finite.mem_toFinset]
          have hmem := ha.1; rw [formsSet_eq_pi] at hmem
          exact hmem 3 (Set.mem_univ _)
        · have ha_eq : mkFin4 (a 0) (a 1) (a 2) (a 3) = a := by
            funext i; fin_cases i <;> rfl
          simpa [ha_eq] using ha.2
    have hcard_le : S₂.ncard ≤ pairSet.card := by
      rw [← Set.ncard_image_of_injective S₂ hg_inj, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard himg (Finset.finite_toSet pairSet)
    have hpair_card : (pairSet.card : ℝ) ≤ 2 * (3 * (δ ^ ((1 : ℝ) / 4) * X)) ^ d * ((3 * X) ^ d) ^ 3 := by
      have h1 : pairSet.card = ∑ t ∈ triples, (fiber t).card := by
        simp [pairSet]
      rw [h1, Nat.cast_sum]
      calc
        ∑ t ∈ triples, ((fiber t).card : ℝ)
            ≤ ∑ _t ∈ triples, (2 * (3 * (δ ^ ((1 : ℝ) / 4) * X)) ^ d) := Finset.sum_le_sum hfiber_card
        _ = (triples.card : ℝ) * (2 * (3 * (δ ^ ((1 : ℝ) / 4) * X)) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((3 * X) ^ d) ^ 3 * (2 * (3 * (δ ^ ((1 : ℝ) / 4) * X)) ^ d) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have htc : triples.card = ((ballSet ι X).ncard) ^ 3 := by
            simp only [triples, Fintype.card_piFinset_const]
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          rw [htc, Nat.cast_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (ballCount_le_three_pow hK ι hX_ge1) 3
        _ = 2 * (3 * (δ ^ ((1 : ℝ) / 4) * X)) ^ d * ((3 * X) ^ d) ^ 3 := by ring
    exact (by exact_mod_cast hcard_le : (S₂.ncard : ℝ) ≤ (pairSet.card : ℝ)).trans hpair_card
  have htot : ((formsSet ι 3 X \ goodCubicSet ι X δ).ncard : ℝ) ≤
      3 * (3 : ℝ) ^ (4 * d) * δ ^ ((d : ℝ) / 4) * X ^ (4 * d) := by
    have h1 : (formsSet ι 3 X \ goodCubicSet ι X δ).ncard ≤ S₁.ncard + S₂.ncard :=
      (Set.ncard_le_ncard hsub (hfin_S1.union hfin_S2)).trans (Set.ncard_union_le S₁ S₂)
    have h2 : ((formsSet ι 3 X \ goodCubicSet ι X δ).ncard : ℝ) ≤ (S₁.ncard : ℝ) + (S₂.ncard : ℝ) := by
      exact_mod_cast h1
    have hpow : (3 * (δ ^ ((1 : ℝ) / 4) * X)) ^ d * ((3 * X) ^ d) ^ 3 =
        (3 : ℝ) ^ (4 * d) * δ ^ ((d : ℝ) / 4) * X ^ (4 * d) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (δ ^ _),
        ← Real.rpow_mul (le_of_lt hδ0), show ((1 : ℝ) / 4) * (d : ℝ) = (d : ℝ) / 4 by ring]
      rw [← pow_mul, ← pow_mul, show d * 3 = 3 * d by ring]
      have h3 : (3 : ℝ) ^ d * (3 : ℝ) ^ (3 * d) = (3 : ℝ) ^ (4 * d) := by
        rw [← pow_add]; congr 1; omega
      have hX4 : X ^ d * X ^ (3 * d) = X ^ (4 * d) := by
        rw [← pow_add]; congr 1; omega
      calc
        (3 : ℝ) ^ d * (δ ^ ((d : ℝ) / 4) * X ^ d) * ((3 : ℝ) ^ (3 * d) * X ^ (3 * d))
            = ((3 : ℝ) ^ d * (3 : ℝ) ^ (3 * d)) * δ ^ ((d : ℝ) / 4) * (X ^ d * X ^ (3 * d)) := by ring
        _ = (3 : ℝ) ^ (4 * d) * δ ^ ((d : ℝ) / 4) * X ^ (4 * d) := by rw [h3, hX4]
    linarith
  have hden : c_low * X ^ (4 * d) ≤ (formsCount ι 3 X : ℝ) := by
    have := hc_low X hX_ge1
    simpa [d, mul_comm] using this
  have hden_pos : 0 < (formsCount ι 3 X : ℝ) := lt_of_lt_of_le (by positivity) hden
  rw [div_le_iff₀ hden_pos]
  calc
    ((formsSet ι 3 X \ goodCubicSet ι X δ).ncard : ℝ)
        ≤ 3 * (3 : ℝ) ^ (4 * d) * δ ^ ((d : ℝ) / 4) * X ^ (4 * d) := htot
    _ = ((3 * (3 : ℝ) ^ (4 * d)) / c_low) * δ ^ ((d : ℝ) / 4) * (c_low * X ^ (4 * d)) := by
      field_simp [ne_of_gt hc_low_pos]
    _ ≤ ((3 * (3 : ℝ) ^ (4 * d)) / c_low) * δ ^ ((d : ℝ) / 4) * (formsCount ι 3 X : ℝ) :=
      mul_le_mul_of_nonneg_left hden (by positivity)

/-! ### Complex Root Factorization & Uniform Fiber Bound (Lemma 2.2) -/

lemma cubic_mahler_bound {a₀ r₁ r₂ r₃ : ℂ} {X : ℝ} (hX : 0 ≤ X)
    (h0 : ‖a₀‖ ≤ X)
    (h1 : ‖a₀ * (r₁ + r₂ + r₃)‖ ≤ X)
    (h2 : ‖a₀ * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)‖ ≤ X)
    (h3 : ‖a₀ * (r₁ * r₂ * r₃)‖ ≤ X) :
    ‖a₀‖ * max 1 ‖r₁‖ * max 1 ‖r₂‖ * max 1 ‖r₃‖ ≤ 64 * X := by
  have wlog_ord : ∀ (u v w : ℂ),
      ‖u‖ ≥ ‖v‖ → ‖v‖ ≥ ‖w‖ →
      ‖a₀ * (u + v + w)‖ ≤ X →
      ‖a₀ * (u * v + v * w + w * u)‖ ≤ X →
      ‖a₀ * (u * v * w)‖ ≤ X →
      ‖a₀‖ * max 1 ‖u‖ * max 1 ‖v‖ * max 1 ‖w‖ ≤ 64 * X := by
    intro u v w huv hvw hs1 hs2 hs3
    rw [norm_mul] at hs1 hs2 hs3
    have ha0 : 0 ≤ ‖a₀‖ := norm_nonneg _
    by_cases hw : 1 ≤ ‖w‖
    · have hv : 1 ≤ ‖v‖ := le_trans hw hvw
      have hu : 1 ≤ ‖u‖ := le_trans hv huv
      rw [max_eq_right hu, max_eq_right hv, max_eq_right hw]
      rw [norm_mul, norm_mul] at hs3
      linarith
    · push Not at hw
      rw [max_eq_left (le_of_lt hw)]
      by_cases hv : 1 ≤ ‖v‖
      · have hu : 1 ≤ ‖u‖ := le_trans hv huv
        rw [max_eq_right hu, max_eq_right hv]
        by_cases hw4 : (1 / 4 : ℝ) ≤ ‖w‖
        · rw [norm_mul, norm_mul] at hs3
          have hmul : ‖a₀‖ * ‖u‖ * ‖v‖ * (1 / 4) ≤ ‖a₀‖ * (‖u‖ * ‖v‖ * ‖w‖) := by
            have : 0 ≤ ‖a₀‖ * ‖u‖ * ‖v‖ := by positivity
            nlinarith
          linarith
        · push Not at hw4
          have htri : ‖u * v‖ - ‖v * w + w * u‖ ≤ ‖u * v + v * w + w * u‖ := by
            have : u * v = (u * v + v * w + w * u) - (v * w + w * u) := by ring
            have h := norm_sub_le (u * v + v * w + w * u) (v * w + w * u)
            rw [← this] at h; linarith
          have hvw_wu : ‖v * w + w * u‖ ≤ (1 / 2) * (‖u‖ * ‖v‖) := by
            calc
              ‖v * w + w * u‖ ≤ ‖v * w‖ + ‖w * u‖ := norm_add_le _ _
              _ = ‖v‖ * ‖w‖ + ‖w‖ * ‖u‖ := by rw [norm_mul, norm_mul]
              _ ≤ ‖u‖ * (1 / 4) + (1 / 4) * ‖u‖ := by nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg w]
              _ = (1 / 2) * ‖u‖ := by ring
              _ ≤ (1 / 2) * (‖u‖ * ‖v‖) := by nlinarith [norm_nonneg u]
          have hlow : (1 / 2) * (‖u‖ * ‖v‖) ≤ ‖u * v + v * w + w * u‖ := by
            rw [norm_mul] at htri; linarith
          have hmul : ‖a₀‖ * ((1 / 2) * (‖u‖ * ‖v‖)) ≤ ‖a₀‖ * ‖u * v + v * w + w * u‖ :=
            mul_le_mul_of_nonneg_left hlow ha0
          linarith
      · push Not at hv
        rw [max_eq_left (le_of_lt hv)]
        by_cases hu : 1 ≤ ‖u‖
        · rw [max_eq_right hu]
          by_cases hv4 : ‖v‖ ≤ 1 / 4
          · have htri : ‖u‖ - ‖v + w‖ ≤ ‖u + v + w‖ := by
              have : u = (u + v + w) - (v + w) := by ring
              have h := norm_sub_le (u + v + w) (v + w)
              rw [← this] at h; linarith
            have hvw_le : ‖v + w‖ ≤ 1 / 2 := by
              calc ‖v + w‖ ≤ ‖v‖ + ‖w‖ := norm_add_le _ _
                _ ≤ 1 / 4 + 1 / 4 := by linarith
                _ = 1 / 2 := by norm_num
            have hlow : (1 / 2) * ‖u‖ ≤ ‖u + v + w‖ := by linarith
            have hmul : ‖a₀‖ * ((1 / 2) * ‖u‖) ≤ ‖a₀‖ * ‖u + v + w‖ :=
              mul_le_mul_of_nonneg_left hlow ha0
            linarith
          · push Not at hv4
            by_cases hw16 : (1 / 16 : ℝ) ≤ ‖w‖
            · rw [norm_mul, norm_mul] at hs3
              have : ‖a₀‖ * ‖u‖ * (1 / 4) * (1 / 16) ≤ ‖a₀‖ * (‖u‖ * ‖v‖ * ‖w‖) := by
                have h1' : (1 / 4 : ℝ) * (1 / 16) ≤ ‖v‖ * ‖w‖ := by nlinarith
                have h2' : 0 ≤ ‖a₀‖ * ‖u‖ := by positivity
                nlinarith
              linarith
            · push Not at hw16
              have htri : ‖u * v‖ - ‖v * w + w * u‖ ≤ ‖u * v + v * w + w * u‖ := by
                have : u * v = (u * v + v * w + w * u) - (v * w + w * u) := by ring
                have h := norm_sub_le (u * v + v * w + w * u) (v * w + w * u)
                rw [← this] at h; linarith
              have hvw_wu : ‖v * w + w * u‖ ≤ (1 / 2) * (‖u‖ * ‖v‖) := by
                calc
                  ‖v * w + w * u‖ ≤ ‖v * w‖ + ‖w * u‖ := norm_add_le _ _
                  _ = ‖v‖ * ‖w‖ + ‖w‖ * ‖u‖ := by rw [norm_mul, norm_mul]
                  _ ≤ 2 * ‖u‖ * ‖w‖ := by nlinarith [norm_nonneg w]
                  _ ≤ 2 * ‖u‖ * (1 / 16) := by nlinarith [norm_nonneg u]
                  _ = (1 / 8) * ‖u‖ := by ring
                  _ ≤ (1 / 2) * (‖u‖ * ‖v‖) := by nlinarith [norm_nonneg u]
              have hlow : (1 / 2) * (‖u‖ * ‖v‖) ≤ ‖u * v + v * w + w * u‖ := by
                rw [norm_mul] at htri; linarith
              have hmul : ‖a₀‖ * ((1 / 2) * (‖u‖ * ‖v‖)) ≤ ‖a₀‖ * ‖u * v + v * w + w * u‖ :=
                mul_le_mul_of_nonneg_left hlow ha0
              have h18 : (1 / 8) * (‖a₀‖ * ‖u‖) ≤ ‖a₀‖ * ((1 / 2) * (‖u‖ * ‖v‖)) := by
                have : 0 ≤ ‖a₀‖ * ‖u‖ := by positivity
                nlinarith
              linarith
        · push Not at hu
          rw [max_eq_left (le_of_lt hu)]
          linarith
  by_cases h12 : ‖r₁‖ ≥ ‖r₂‖
  · by_cases h23 : ‖r₂‖ ≥ ‖r₃‖
    · exact wlog_ord r₁ r₂ r₃ h12 h23 h1 h2 h3
    · by_cases h13 : ‖r₁‖ ≥ ‖r₃‖
      · have := wlog_ord r₁ r₃ r₂ h13 (le_of_lt (not_le.mp h23))
          (by simpa [add_assoc, add_comm, add_left_comm] using h1)
          (by simpa [add_assoc, add_comm, add_left_comm, mul_comm, mul_left_comm] using h2)
          (by simpa [mul_assoc, mul_comm, mul_left_comm] using h3)
        linarith
      · have := wlog_ord r₃ r₁ r₂ (le_of_lt (not_le.mp h13)) h12
          (by simpa [add_assoc, add_comm, add_left_comm] using h1)
          (by simpa [add_assoc, add_comm, add_left_comm, mul_comm, mul_left_comm] using h2)
          (by simpa [mul_assoc, mul_comm, mul_left_comm] using h3)
        linarith
  · by_cases h13 : ‖r₁‖ ≥ ‖r₃‖
    · have := wlog_ord r₂ r₁ r₃ (le_of_lt (not_le.mp h12)) h13
        (by simpa [add_assoc, add_comm, add_left_comm] using h1)
        (by simpa [add_assoc, add_comm, add_left_comm, mul_comm, mul_left_comm] using h2)
        (by simpa [mul_assoc, mul_comm, mul_left_comm] using h3)
      linarith
    · by_cases h23 : ‖r₂‖ ≥ ‖r₃‖
      · have := wlog_ord r₂ r₃ r₁ h23 (le_of_lt (not_le.mp h13))
          (by simpa [add_assoc, add_comm, add_left_comm] using h1)
          (by simpa [add_assoc, add_comm, add_left_comm, mul_comm, mul_left_comm] using h2)
          (by simpa [mul_assoc, mul_comm, mul_left_comm] using h3)
        linarith
      · have := wlog_ord r₃ r₂ r₁ (le_of_lt (not_le.mp h23)) (le_of_lt (not_le.mp h12))
          (by simpa [add_assoc, add_comm, add_left_comm] using h1)
          (by simpa [add_assoc, add_comm, add_left_comm, mul_comm, mul_left_comm] using h2)
          (by simpa [mul_assoc, mul_comm, mul_left_comm] using h3)
        linarith

lemma cubic_complex_factorization {a : Fin 4 → ℂ} {X : ℝ} (hX : 0 < X)
    (ha : ∀ i, ‖a i‖ ≤ X) (hdisc : cubicDisc a ≠ 0) :
    ∃ (c : ℂ) (v : Fin 3 → ℂ × ℂ),
      (∀ i, ‖(v i).1‖ ^ 2 + ‖(v i).2‖ ^ 2 = 1) ∧
      ‖c‖ ≤ 200 * X ∧
      (∀ x y : ℂ, evalForm a x y =
        c * ((v 0).2 * x - (v 0).1 * y) * ((v 1).2 * x - (v 1).1 * y) *
          ((v 2).2 * x - (v 2).1 * y)) ∧
      cubicDisc a = c ^ 4 *
        (((v 0).2 * (v 1).1 - (v 0).1 * (v 1).2) *
         ((v 0).2 * (v 2).1 - (v 0).1 * (v 2).2) *
         ((v 1).2 * (v 2).1 - (v 1).1 * (v 2).2)) ^ 2 := by
  have hunit_of_root : ∀ r : ℂ,
      let n : ℝ := Real.sqrt (‖r‖ ^ 2 + 1)
      ‖r / (n : ℂ)‖ ^ 2 + ‖(1 : ℂ) / (n : ℂ)‖ ^ 2 = 1 := by
    intro r
    dsimp only
    have hn_pos : 0 < Real.sqrt (‖r‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hn_pos),
      norm_one, div_pow, div_pow, one_pow, ← add_div,
      div_eq_one_iff_eq (ne_of_gt (pow_pos hn_pos 2)), Real.sq_sqrt (by positivity)]
  by_cases ha0 : a 0 = 0
  · have ha1 : a 1 ≠ 0 := by
      intro h1; apply hdisc; unfold cubicDisc; rw [ha0, h1]; ring
    obtain ⟨sq, hsq⟩ := complex_exists_sq (a 2 ^ 2 - 4 * a 1 * a 3)
    let r₁ : ℂ := (-a 2 + sq) / (2 * a 1)
    let r₂ : ℂ := (-a 2 - sq) / (2 * a 1)
    have hr_sum : r₁ + r₂ = -a 2 / a 1 := by dsimp only [r₁, r₂]; field_simp [ha1]; ring
    have hr_prod : r₁ * r₂ = a 3 / a 1 := by dsimp only [r₁, r₂]; field_simp [ha1]; linear_combination -hsq
    let n₁ : ℝ := Real.sqrt (‖r₁‖ ^ 2 + 1)
    let n₂ : ℝ := Real.sqrt (‖r₂‖ ^ 2 + 1)
    have hn1_pos : 0 < n₁ := Real.sqrt_pos.mpr (by positivity)
    have hn2_pos : 0 < n₂ := Real.sqrt_pos.mpr (by positivity)
    let v : Fin 3 → ℂ × ℂ := mkFin3 (-1, 0) (r₁ / (n₁ : ℂ), 1 / (n₁ : ℂ)) (r₂ / (n₂ : ℂ), 1 / (n₂ : ℂ))
    refine ⟨a 1 * (n₁ : ℂ) * (n₂ : ℂ), v, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp [v]
      · exact hunit_of_root r₁
      · exact hunit_of_root r₂
    · have hle_n1 : n₁ ≤ 2 * max 1 ‖r₁‖ := by
        have hsq1 : ‖r₁‖ ^ 2 + 1 ≤ (2 * max 1 ‖r₁‖) ^ 2 := by
          have h1 : (1 : ℝ) ≤ max 1 ‖r₁‖ := le_max_left _ _
          have h2 : ‖r₁‖ ≤ max 1 ‖r₁‖ := le_max_right _ _
          nlinarith [norm_nonneg r₁]
        exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq1⟩
      have hle_n2 : n₂ ≤ 2 * max 1 ‖r₂‖ := by
        have hsq2 : ‖r₂‖ ^ 2 + 1 ≤ (2 * max 1 ‖r₂‖) ^ 2 := by
          have h1 : (1 : ℝ) ≤ max 1 ‖r₂‖ := le_max_left _ _
          have h2 : ‖r₂‖ ≤ max 1 ‖r₂‖ := le_max_right _ _
          nlinarith [norm_nonneg r₂]
        exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq2⟩
      have hnorm_c : ‖a 1 * (n₁ : ℂ) * (n₂ : ℂ)‖ = ‖a 1‖ * n₁ * n₂ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hn1_pos), Real.norm_of_nonneg (le_of_lt hn2_pos)]
      rw [hnorm_c]
      have hq4 : ‖a 1‖ * max 1 ‖r₁‖ * max 1 ‖r₂‖ ≤ 4 * X := by
        have ha1_r : ‖a 1‖ ≤ X := ha 1
        have ha2_r : ‖a 1‖ * ‖r₁ + r₂‖ ≤ X := by
          rw [← norm_mul]
          have : a 1 * (r₁ + r₂) = -a 2 := by rw [hr_sum]; field_simp [ha1]
          rw [this, norm_neg]; exact ha 2
        have ha3_r : ‖a 1‖ * ‖r₁‖ * ‖r₂‖ ≤ X := by
          rw [mul_assoc, ← norm_mul, ← norm_mul]
          have : a 1 * (r₁ * r₂) = a 3 := by rw [hr_prod]; field_simp [ha1]
          rw [this]; exact ha 3
        by_cases h1 : 1 ≤ ‖r₁‖
        · by_cases h2 : 1 ≤ ‖r₂‖
          · rw [max_eq_right h1, max_eq_right h2]; linarith
          · push Not at h2
            rw [max_eq_right h1, max_eq_left (le_of_lt h2), mul_one]
            by_cases h2_half : ‖r₂‖ ≤ 1 / 2
            · have htri : ‖r₁‖ - ‖r₂‖ ≤ ‖r₁ + r₂‖ := by
                have := norm_sub_le (r₁ + r₂) r₂; simpa using this
              have hlow : (1 / 2) * ‖r₁‖ ≤ ‖r₁ + r₂‖ := by linarith
              have : ‖a 1‖ * ((1 / 2) * ‖r₁‖) ≤ ‖a 1‖ * ‖r₁ + r₂‖ :=
                mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
              linarith
            · push Not at h2_half
              nlinarith [norm_nonneg (a 1), norm_nonneg r₁]
        · push Not at h1
          rw [max_eq_left (le_of_lt h1), mul_one]
          by_cases h2 : 1 ≤ ‖r₂‖
          · rw [max_eq_right h2]
            by_cases h1_half : ‖r₁‖ ≤ 1 / 2
            · have htri : ‖r₂‖ - ‖r₁‖ ≤ ‖r₁ + r₂‖ := by
                have := norm_sub_le (r₁ + r₂) r₁; simpa [add_sub_cancel_left] using this
              have hlow : (1 / 2) * ‖r₂‖ ≤ ‖r₁ + r₂‖ := by linarith
              have : ‖a 1‖ * ((1 / 2) * ‖r₂‖) ≤ ‖a 1‖ * ‖r₁ + r₂‖ :=
                mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
              linarith
            · push Not at h1_half
              nlinarith [norm_nonneg (a 1), norm_nonneg r₂]
          · push Not at h2
            rw [max_eq_left (le_of_lt h2), mul_one]; linarith
      have hmul_n : n₁ * n₂ ≤ 4 * (max 1 ‖r₁‖ * max 1 ‖r₂‖) := by
        nlinarith [le_of_lt hn1_pos, le_of_lt hn2_pos, le_max_left (1 : ℝ) ‖r₁‖, le_max_left (1 : ℝ) ‖r₂‖]
      nlinarith [norm_nonneg (a 1)]
    · intro x y
      rw [evalForm_three, ha0]
      simp only [v, mkFin3_0, mkFin3_1, mkFin3_2]
      have hn1c : (n₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn1_pos)
      have hn2c : (n₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn2_pos)
      have ha2 : a 2 = -a 1 * (r₁ + r₂) := by rw [hr_sum]; field_simp [ha1]
      have ha3 : a 3 = a 1 * (r₁ * r₂) := by rw [hr_prod]; field_simp [ha1]
      rw [ha2, ha3]
      field_simp [hn1c, hn2c]
      ring
    · simp only [v, mkFin3_0, mkFin3_1, mkFin3_2]
      have hn1c : (n₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn1_pos)
      have hn2c : (n₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn2_pos)
      have ha2 : a 2 = -a 1 * (r₁ + r₂) := by rw [hr_sum]; field_simp [ha1]
      have ha3 : a 3 = a 1 * (r₁ * r₂) := by rw [hr_prod]; field_simp [ha1]
      unfold cubicDisc
      rw [ha0, ha2, ha3]
      field_simp [hn1c, hn2c]
      ring
  · let P : Polynomial ℂ :=
      Polynomial.C (a 0) * Polynomial.X ^ 3 + Polynomial.C (a 1) * Polynomial.X ^ 2 +
        Polynomial.C (a 2) * Polynomial.X + Polynomial.C (a 3)
    have hdegP : P.natDegree = 3 := by
      have h3 : (Polynomial.C (a 0) * Polynomial.X ^ 3 : Polynomial ℂ).natDegree = 3 :=
        Polynomial.natDegree_C_mul_X_pow 3 (a 0) ha0
      have hlt : (Polynomial.C (a 1) * Polynomial.X ^ 2 + Polynomial.C (a 2) * Polynomial.X +
          Polynomial.C (a 3) : Polynomial ℂ).natDegree < 3 := by
        have d2 : (Polynomial.C (a 1) * Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have d1 : (Polynomial.C (a 2) * Polynomial.X : Polynomial ℂ).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have d12 : (Polynomial.C (a 1) * Polynomial.X ^ 2 + Polynomial.C (a 2) * Polynomial.X : Polynomial ℂ).natDegree ≤ 2 :=
          (Polynomial.natDegree_add_le _ _).trans (by omega)
        have d3 : (Polynomial.C (a 3) : Polynomial ℂ).natDegree = 0 := Polynomial.natDegree_C _
        have dall := Polynomial.natDegree_add_le
          (Polynomial.C (a 1) * Polynomial.X ^ 2 + Polynomial.C (a 2) * Polynomial.X)
          (Polynomial.C (a 3))
        omega
      have hP_eq : P = Polynomial.C (a 0) * Polynomial.X ^ 3 +
          (Polynomial.C (a 1) * Polynomial.X ^ 2 + Polynomial.C (a 2) * Polynomial.X + Polynomial.C (a 3)) := by
        dsimp only [P]; ring
      rw [hP_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h3]
    have hlcP : P.leadingCoeff = a 0 := by
      rw [Polynomial.leadingCoeff, hdegP]
      dsimp only [P]
      simp [Polynomial.coeff_X_pow]
    have hroots_card : P.roots.card = 3 := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hdegP]
    obtain ⟨r₁, r₂, r₃, hroots_eq⟩ := Multiset.card_eq_three.mp hroots_card
    have hP_prod : P = Polynomial.C (a 0) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) * (Polynomial.X - Polynomial.C r₃) := by
      have hsp := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (p := P) IsAlgClosed.card_roots_eq_natDegree
      rw [hlcP, hroots_eq] at hsp
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton] at hsp
      rw [← hsp]; ring
    have hexp : P = Polynomial.C (a 0) * Polynomial.X ^ 3 +
        Polynomial.C (-a 0 * (r₁ + r₂ + r₃)) * Polynomial.X ^ 2 +
        Polynomial.C (a 0 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) * Polynomial.X +
        Polynomial.C (-a 0 * (r₁ * r₂ * r₃)) := by
      rw [hP_prod]
      have h1 : Polynomial.C (-a 0 * (r₁ + r₂ + r₃)) =
          -Polynomial.C (a 0) * (Polynomial.C r₁ + Polynomial.C r₂ + Polynomial.C r₃) := by
        simp only [map_neg, map_mul, map_add]
      have h2 : Polynomial.C (a 0 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) =
          Polynomial.C (a 0) * (Polynomial.C r₁ * Polynomial.C r₂ + Polynomial.C r₂ * Polynomial.C r₃ +
            Polynomial.C r₃ * Polynomial.C r₁) := by
        simp only [map_mul, map_add]
      have h3 : Polynomial.C (-a 0 * (r₁ * r₂ * r₃)) =
          -Polynomial.C (a 0) * (Polynomial.C r₁ * Polynomial.C r₂ * Polynomial.C r₃) := by
        simp only [map_neg, map_mul]
      rw [h1, h2, h3]; ring
    have hc1 : a 1 = -a 0 * (r₁ + r₂ + r₃) := by
      have h2 := congrArg (fun q : Polynomial ℂ => q.coeff 2) hexp
      dsimp only [P] at h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h2
      simpa using h2
    have hc2 : a 2 = a 0 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
      have h2 := congrArg (fun q : Polynomial ℂ => q.coeff 1) hexp
      dsimp only [P] at h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h2
      simpa using h2
    have hc3 : a 3 = -a 0 * (r₁ * r₂ * r₃) := by
      have h2 := congrArg (fun q : Polynomial ℂ => q.coeff 0) hexp
      dsimp only [P] at h2
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h2
      simpa using h2
    let n₁ : ℝ := Real.sqrt (‖r₁‖ ^ 2 + 1)
    let n₂ : ℝ := Real.sqrt (‖r₂‖ ^ 2 + 1)
    let n₃ : ℝ := Real.sqrt (‖r₃‖ ^ 2 + 1)
    have hn1_pos : 0 < n₁ := Real.sqrt_pos.mpr (by positivity)
    have hn2_pos : 0 < n₂ := Real.sqrt_pos.mpr (by positivity)
    have hn3_pos : 0 < n₃ := Real.sqrt_pos.mpr (by positivity)
    let v : Fin 3 → ℂ × ℂ :=
      mkFin3 (r₁ / (n₁ : ℂ), 1 / (n₁ : ℂ)) (r₂ / (n₂ : ℂ), 1 / (n₂ : ℂ)) (r₃ / (n₃ : ℂ), 1 / (n₃ : ℂ))
    refine ⟨a 0 * (n₁ : ℂ) * (n₂ : ℂ) * (n₃ : ℂ), v, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hunit_of_root r₁
      · exact hunit_of_root r₂
      · exact hunit_of_root r₃
    · have hmah := cubic_mahler_bound (a₀ := a 0) (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (le_of_lt hX)
        (ha 0)
        (by have h := ha 1; rw [hc1, neg_mul, norm_neg] at h; exact h)
        (by have h := ha 2; rw [hc2] at h; exact h)
        (by have h := ha 3; rw [hc3, neg_mul, norm_neg] at h; exact h)
      have hsq_le : ∀ r : ℂ, Real.sqrt (‖r‖ ^ 2 + 1) ≤ Real.sqrt 2 * max 1 ‖r‖ := by
        intro r
        rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 ‖r‖)), ← Real.sqrt_mul zero_le_two]
        apply Real.sqrt_le_sqrt
        have h1 : (1 : ℝ) ≤ max 1 ‖r‖ := le_max_left _ _
        have h2 : ‖r‖ ≤ max 1 ‖r‖ := le_max_right _ _
        nlinarith [norm_nonneg r]
      have hnorm_c : ‖a 0 * (n₁ : ℂ) * (n₂ : ℂ) * (n₃ : ℂ)‖ = ‖a 0‖ * n₁ * n₂ * n₃ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hn1_pos), Real.norm_of_nonneg (le_of_lt hn2_pos),
          Real.norm_of_nonneg (le_of_lt hn3_pos)]
      rw [hnorm_c]
      have hprod_le : n₁ * n₂ * n₃ ≤ (Real.sqrt 2) ^ 3 * (max 1 ‖r₁‖ * max 1 ‖r₂‖ * max 1 ‖r₃‖) := by
        have h1 := hsq_le r₁; have h2 := hsq_le r₂; have h3 := hsq_le r₃
        have hm1 : 0 ≤ Real.sqrt 2 * max 1 ‖r₁‖ := by positivity
        have hm2 : 0 ≤ Real.sqrt 2 * max 1 ‖r₂‖ := by positivity
        have h12 : n₁ * n₂ ≤ (Real.sqrt 2 * max 1 ‖r₁‖) * (Real.sqrt 2 * max 1 ‖r₂‖) :=
          mul_le_mul h1 h2 (le_of_lt hn2_pos) hm1
        have h123 := mul_le_mul h12 h3 (le_of_lt hn3_pos) (mul_nonneg hm1 hm2)
        linarith [show (Real.sqrt 2 * max 1 ‖r₁‖) * (Real.sqrt 2 * max 1 ‖r₂‖) *
            (Real.sqrt 2 * max 1 ‖r₃‖) =
            (Real.sqrt 2) ^ 3 * (max 1 ‖r₁‖ * max 1 ‖r₂‖ * max 1 ‖r₃‖) by ring]
      have hsqrt3 : (Real.sqrt 2) ^ 3 ≤ 3 := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
        nlinarith [Real.sqrt_nonneg 2]
      calc
        ‖a 0‖ * n₁ * n₂ * n₃ = ‖a 0‖ * (n₁ * n₂ * n₃) := by ring
        _ ≤ ‖a 0‖ * ((Real.sqrt 2) ^ 3 * (max 1 ‖r₁‖ * max 1 ‖r₂‖ * max 1 ‖r₃‖)) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
        _ = (Real.sqrt 2) ^ 3 * (‖a 0‖ * max 1 ‖r₁‖ * max 1 ‖r₂‖ * max 1 ‖r₃‖) := by ring
        _ ≤ 3 * (64 * X) := mul_le_mul hsqrt3 hmah (by positivity) (by norm_num)
        _ ≤ 200 * X := by linarith
    · intro x y
      rw [evalForm_three, hc1, hc2, hc3]
      simp only [v, mkFin3_0, mkFin3_1, mkFin3_2]
      have hn1c : (n₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn1_pos)
      have hn2c : (n₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn2_pos)
      have hn3c : (n₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn3_pos)
      field_simp [hn1c, hn2c, hn3c]
      ring
    · unfold cubicDisc
      rw [hc1, hc2, hc3]
      simp only [v, mkFin3_0, mkFin3_1, mkFin3_2]
      have hn1c : (n₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn1_pos)
      have hn2c : (n₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn2_pos)
      have hn3c : (n₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn3_pos)
      field_simp [hn1c, hn2c, hn3c]
      ring

private lemma root_sep_of_goodCubic {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) {a : Fin 4 → 𝓞 K} (ha : a ∈ goodCubicSet ι X δ) :
    let η : ℝ := Real.sqrt δ / (200 ^ 2 : ℝ)
    ∃ (c : ℂ) (v : Fin 3 → ℂ × ℂ),
      (∀ i, ‖(v i).1‖ ^ 2 + ‖(v i).2‖ ^ 2 = 1) ∧
      (∀ x y : ℂ, evalForm (fun i => ι (a i : K)) x y =
        c * ((v 0).2 * x - (v 0).1 * y) * ((v 1).2 * x - (v 1).1 * y) *
          ((v 2).2 * x - (v 2).1 * y)) ∧
      c ≠ 0 ∧
      (∀ i j : Fin 3, i ≠ j → η ≤ ‖(v i).2 * (v j).1 - (v i).1 * (v j).2‖) ∧
      (∀ i j : Fin 3, ‖(v i).2 * (v j).1 - (v i).1 * (v j).2‖ ≤ 1) := by
  intro η
  have hη_pos : 0 < η := div_pos (Real.sqrt_pos.mpr hδ) (by norm_num)
  have ha_b : ∀ i, ‖ι (a i : K)‖ ≤ X := fun i => by
    have hm := ha.1; rw [formsSet_eq_pi] at hm; exact hm i (Set.mem_univ _)
  have hdisc_ge : δ * X ^ 4 ≤ ‖cubicDisc (fun i => ι (a i : K))‖ := by
    have h1 := ha.2
    have h2 : ι ((cubicDisc a : 𝓞 K) : K) = cubicDisc (fun i => ι (a i : K)) := by
      simpa using cubicDisc_map (ι.comp (algebraMap (𝓞 K) K)) a
    rwa [h2] at h1
  have hdisc_ne : cubicDisc (fun i => ι (a i : K)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hdisc_ge; linarith [mul_pos hδ (pow_pos (by linarith : 0 < X) 4)]
  obtain ⟨c, v, hv_unit, hc_le, hev, hdisc_eq⟩ :=
    cubic_complex_factorization (by linarith : 0 < X) ha_b hdisc_ne
  have hdet_le1 : ∀ i j : Fin 3, ‖(v i).2 * (v j).1 - (v i).1 * (v j).2‖ ≤ 1 := by
    intro i j
    have hcs : ‖(v i).2 * (v j).1 - (v i).1 * (v j).2‖ ^ 2 ≤
        (‖(v i).1‖ ^ 2 + ‖(v i).2‖ ^ 2) * (‖(v j).1‖ ^ 2 + ‖(v j).2‖ ^ 2) := by
      have htri : ‖(v i).2 * (v j).1 - (v i).1 * (v j).2‖ ≤
          ‖(v i).2‖ * ‖(v j).1‖ + ‖(v i).1‖ * ‖(v j).2‖ := by
        calc ‖(v i).2 * (v j).1 - (v i).1 * (v j).2‖
            ≤ ‖(v i).2 * (v j).1‖ + ‖(v i).1 * (v j).2‖ := norm_sub_le _ _
          _ = ‖(v i).2‖ * ‖(v j).1‖ + ‖(v i).1‖ * ‖(v j).2‖ := by rw [norm_mul, norm_mul]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(v i).2‖ * ‖(v j).2‖ - ‖(v i).1‖ * ‖(v j).1‖)]
    rw [hv_unit i, hv_unit j, mul_one] at hcs
    nlinarith [norm_nonneg ((v i).2 * (v j).1 - (v i).1 * (v j).2)]
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0] at hdisc_eq; simp at hdisc_eq; exact hdisc_ne hdisc_eq
  have hprod_ge : η ≤ ‖(v 0).2 * (v 1).1 - (v 0).1 * (v 1).2‖ *
      ‖(v 0).2 * (v 2).1 - (v 0).1 * (v 2).2‖ *
      ‖(v 1).2 * (v 2).1 - (v 1).1 * (v 2).2‖ := by
    rw [hdisc_eq, norm_mul, norm_pow, norm_pow, norm_mul, norm_mul] at hdisc_ge
    have hc4 : ‖c‖ ^ 4 ≤ (200 * X) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hc_le 4
    have hP_nonneg : 0 ≤ ‖(v 0).2 * (v 1).1 - (v 0).1 * (v 1).2‖ *
        ‖(v 0).2 * (v 2).1 - (v 0).1 * (v 2).2‖ *
        ‖(v 1).2 * (v 2).1 - (v 1).1 * (v 2).2‖ := by positivity
    have hsq_ge : η ^ 2 ≤ (‖(v 0).2 * (v 1).1 - (v 0).1 * (v 1).2‖ *
        ‖(v 0).2 * (v 2).1 - (v 0).1 * (v 2).2‖ *
        ‖(v 1).2 * (v 2).1 - (v 1).1 * (v 2).2‖) ^ 2 := by
      have hη2 : η ^ 2 = δ / (200 ^ 4 : ℝ) := by
        dsimp only [η]; rw [div_pow, Real.sq_sqrt (le_of_lt hδ)]; norm_num
      rw [hη2, div_le_iff₀ (by norm_num : (0 : ℝ) < 200 ^ 4)]
      have hX4 : 0 < X ^ 4 := pow_pos (by linarith) 4
      nlinarith [show (200 * X) ^ 4 = 200 ^ 4 * X ^ 4 by ring]
    nlinarith [hη_pos]
  refine ⟨c, v, hv_unit, hev, hc_ne, ?_, hdet_le1⟩
  intro i j hij
  have hsymm : ∀ a b : Fin 3,
      ‖(v b).2 * (v a).1 - (v b).1 * (v a).2‖ = ‖(v a).2 * (v b).1 - (v a).1 * (v b).2‖ := by
    intro a b; rw [← norm_neg]; congr 1; ring
  have h01 := hdet_le1 0 1; have h02 := hdet_le1 0 2; have h12 := hdet_le1 1 2
  have hn01 : 0 ≤ ‖(v 0).2 * (v 1).1 - (v 0).1 * (v 1).2‖ := norm_nonneg _
  have hn02 : 0 ≤ ‖(v 0).2 * (v 2).1 - (v 0).1 * (v 2).2‖ := norm_nonneg _
  have hn12 : 0 ≤ ‖(v 1).2 * (v 2).1 - (v 1).1 * (v 2).2‖ := norm_nonneg _
  have h01_ge : η ≤ ‖(v 0).2 * (v 1).1 - (v 0).1 * (v 1).2‖ := by
    have hprod2 : ‖(v 0).2 * (v 2).1 - (v 0).1 * (v 2).2‖ *
        ‖(v 1).2 * (v 2).1 - (v 1).1 * (v 2).2‖ ≤ 1 := by nlinarith
    nlinarith
  have h02_ge : η ≤ ‖(v 0).2 * (v 2).1 - (v 0).1 * (v 2).2‖ := by
    have hprod2 : ‖(v 0).2 * (v 1).1 - (v 0).1 * (v 1).2‖ *
        ‖(v 1).2 * (v 2).1 - (v 1).1 * (v 2).2‖ ≤ 1 := by nlinarith
    nlinarith
  have h12_ge : η ≤ ‖(v 1).2 * (v 2).1 - (v 1).1 * (v 2).2‖ := by
    have hprod2 : ‖(v 0).2 * (v 1).1 - (v 0).1 * (v 1).2‖ *
        ‖(v 0).2 * (v 2).1 - (v 0).1 * (v 2).2‖ ≤ 1 := by nlinarith
    nlinarith
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01_ge
  · exact h02_ge
  · simpa [hsymm 0 1] using h01_ge
  · exact absurd rfl hij
  · exact h12_ge
  · simpa [hsymm 0 2] using h02_ge
  · simpa [hsymm 1 2] using h12_ge
  · exact absurd rfl hij

/-- Entry bound on a unimodular matrix `G ∈ SL₂(ℂ)` sending one `η`-separated cubic to another. -/
private lemma sl2_entry_bound_of_cubic_equiv
    {F₁ F₂ : Fin 4 → ℂ} {g₁₁ g₁₂ g₂₁ g₂₂ : ℂ} {η : ℝ} (hη : 0 < η)
    (hdetG : g₁₁ * g₂₂ - g₁₂ * g₂₁ = 1)
    (hF2_eq : ∀ x y : ℂ, evalForm F₂ x y = evalForm F₁ (g₁₁ * x + g₁₂ * y) (g₂₁ * x + g₂₂ * y))
    {c₁ c₂ : ℂ} {v w : Fin 3 → ℂ × ℂ}
    (hv_unit : ∀ i, ‖(v i).1‖ ^ 2 + ‖(v i).2‖ ^ 2 = 1)
    (hw_unit : ∀ i, ‖(w i).1‖ ^ 2 + ‖(w i).2‖ ^ 2 = 1)
    (hev₁ : ∀ x y : ℂ, evalForm F₁ x y =
      c₁ * ((v 0).2 * x - (v 0).1 * y) * ((v 1).2 * x - (v 1).1 * y) *
        ((v 2).2 * x - (v 2).1 * y))
    (hev₂ : ∀ x y : ℂ, evalForm F₂ x y =
      c₂ * ((w 0).2 * x - (w 0).1 * y) * ((w 1).2 * x - (w 1).1 * y) *
        ((w 2).2 * x - (w 2).1 * y))
    (hc₁_ne : c₁ ≠ 0)
    (hv_sep : ∀ i j : Fin 3, i ≠ j → η ≤ ‖(v i).2 * (v j).1 - (v i).1 * (v j).2‖)
    (hv_le1 : ∀ i j : Fin 3, ‖(v i).2 * (v j).1 - (v i).1 * (v j).2‖ ≤ 1)
    (hw_sep : ∀ i j : Fin 3, i ≠ j → η ≤ ‖(w i).2 * (w j).1 - (w i).1 * (w j).2‖)
    (hw_le1 : ∀ i j : Fin 3, ‖(w i).2 * (w j).1 - (w i).1 * (w j).2‖ ≤ 1) :
    ‖g₁₁‖ ≤ 2 * η ^ (-(5 : ℝ) / 2) ∧ ‖g₁₂‖ ≤ 2 * η ^ (-(5 : ℝ) / 2) ∧
    ‖g₂₁‖ ≤ 2 * η ^ (-(5 : ℝ) / 2) ∧ ‖g₂₂‖ ≤ 2 * η ^ (-(5 : ℝ) / 2) := by
  let Gw : Fin 3 → ℂ × ℂ := fun j =>
    (g₁₁ * (w j).1 + g₁₂ * (w j).2, g₂₁ * (w j).1 + g₂₂ * (w j).2)
  have hGw_prop : ∀ j : Fin 3, ∃ (k : Fin 3) (lam : ℂ),
      (Gw j).1 = lam * (v k).1 ∧ (Gw j).2 = lam * (v k).2 := by
    intro j
    have hzero : evalForm F₁ (Gw j).1 (Gw j).2 = 0 := by
      rw [← hF2_eq (w j).1 (w j).2, hev₂]
      fin_cases j
      · change c₂ * ((w 0).2 * (w 0).1 - (w 0).1 * (w 0).2) * _ * _ = 0; ring
      · change c₂ * _ * ((w 1).2 * (w 1).1 - (w 1).1 * (w 1).2) * _ = 0; ring
      · change c₂ * _ * _ * ((w 2).2 * (w 2).1 - (w 2).1 * (w 2).2) = 0; ring
    rw [hev₁] at hzero
    have hfac : ((v 0).2 * (Gw j).1 - (v 0).1 * (Gw j).2) = 0 ∨
        ((v 1).2 * (Gw j).1 - (v 1).1 * (Gw j).2) = 0 ∨
        ((v 2).2 * (Gw j).1 - (v 2).1 * (Gw j).2) = 0 := by
      rcases mul_eq_zero.mp hzero with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · rcases mul_eq_zero.mp h0 with hc | h0'
          · exact absurd hc hc₁_ne
          · exact Or.inl h0'
        · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    have hprop_of_det : ∀ k : Fin 3, (v k).2 * (Gw j).1 - (v k).1 * (Gw j).2 = 0 →
        ∃ lam : ℂ, (Gw j).1 = lam * (v k).1 ∧ (Gw j).2 = lam * (v k).2 := by
      intro k hk
      by_cases hv1 : (v k).1 ≠ 0
      · refine ⟨(Gw j).1 / (v k).1, by field_simp [hv1], ?_⟩
        field_simp [hv1]; linear_combination -hk
      · push Not at hv1
        have hv2 : (v k).2 ≠ 0 := by
          intro h2; have hu := hv_unit k; rw [hv1, h2] at hu; norm_num at hu
        refine ⟨(Gw j).2 / (v k).2, ?_, by field_simp [hv2]⟩
        rw [hv1, mul_zero]
        have : (v k).2 * (Gw j).1 = 0 := by rw [hv1] at hk; linear_combination hk
        exact (mul_eq_zero.mp this).resolve_left hv2
    rcases hfac with h0 | h1 | h2
    · obtain ⟨lam, hl⟩ := hprop_of_det 0 h0; exact ⟨0, lam, hl⟩
    · obtain ⟨lam, hl⟩ := hprop_of_det 1 h1; exact ⟨1, lam, hl⟩
    · obtain ⟨lam, hl⟩ := hprop_of_det 2 h2; exact ⟨2, lam, hl⟩
  choose σ lam hlam using hGw_prop
  have hdet_Gw : ∀ i j : Fin 3,
      (Gw i).2 * (Gw j).1 - (Gw i).1 * (Gw j).2 =
        (w i).2 * (w j).1 - (w i).1 * (w j).2 := by
    intro i j; dsimp only [Gw]
    linear_combination ((w i).2 * (w j).1 - (w i).1 * (w j).2) * hdetG
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have h0 : (Gw i).2 * (Gw j).1 - (Gw i).1 * (Gw j).2 = 0 := by
      rw [(hlam i).1, (hlam i).2, (hlam j).1, (hlam j).2, hij]; ring
    rw [hdet_Gw] at h0
    have hge := hw_sep i j hne
    rw [h0, norm_zero] at hge; linarith
  have hlam_prod : ∀ i j : Fin 3, i ≠ j →
      η ≤ ‖lam i‖ * ‖lam j‖ ∧ ‖lam i‖ * ‖lam j‖ ≤ η⁻¹ := by
    intro i j hij
    have heq : lam i * lam j * ((v (σ i)).2 * (v (σ j)).1 - (v (σ i)).1 * (v (σ j)).2) =
        (w i).2 * (w j).1 - (w i).1 * (w j).2 := by
      rw [← hdet_Gw i j, (hlam i).1, (hlam i).2, (hlam j).1, (hlam j).2]; ring
    have hn := congrArg norm heq
    rw [norm_mul, norm_mul] at hn
    have hσ_ne : σ i ≠ σ j := fun h => hij (hσ_inj h)
    have hv_lo := hv_sep (σ i) (σ j) hσ_ne
    have hv_hi := hv_le1 (σ i) (σ j)
    have hw_lo := hw_sep i j hij
    have hw_hi := hw_le1 i j
    constructor
    · nlinarith [norm_nonneg (lam i), norm_nonneg (lam j)]
    · rw [← one_div, le_div_iff₀ hη]
      nlinarith [norm_nonneg (lam i), norm_nonneg (lam j)]
  have hlam_le : ∀ i : Fin 3, ‖lam i‖ ≤ η ^ (-(3 : ℝ) / 2) := by
    intro i
    have h3 : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    rcases h3 with ⟨j, k, hij, hik, hjk⟩
    have p_ij := (hlam_prod i j hij).2
    have p_ik := (hlam_prod i k hik).2
    have p_jk := (hlam_prod j k hjk).1
    have hsq : ‖lam i‖ ^ 2 ≤ η ^ (-(3 : ℝ)) := by
      have hmul : (‖lam i‖ * ‖lam j‖) * (‖lam i‖ * ‖lam k‖) ≤ η⁻¹ * η⁻¹ :=
        mul_le_mul p_ij p_ik (by positivity) (by positivity)
      have hinv3 : η ^ (-(3 : ℝ)) = η⁻¹ * η⁻¹ * η⁻¹ := by
        rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hη),
          Real.rpow_natCast, pow_three, mul_inv, mul_inv]
        ring
      rw [hinv3]
      have h2 : ‖lam i‖ ^ 2 * η ≤ η⁻¹ * η⁻¹ := by
        calc ‖lam i‖ ^ 2 * η ≤ ‖lam i‖ ^ 2 * (‖lam j‖ * ‖lam k‖) :=
              mul_le_mul_of_nonneg_left p_jk (sq_nonneg _)
          _ = (‖lam i‖ * ‖lam j‖) * (‖lam i‖ * ‖lam k‖) := by ring
          _ ≤ η⁻¹ * η⁻¹ := hmul
      have h3' := mul_le_mul_of_nonneg_right h2 (le_of_lt (inv_pos.mpr hη))
      rwa [mul_assoc, mul_inv_cancel₀ (ne_of_gt hη), mul_one] at h3'
    have hsq_rhs : (η ^ (-(3 : ℝ) / 2)) ^ 2 = η ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast (η ^ _), ← Real.rpow_mul (le_of_lt hη)]; norm_num
    rw [← hsq_rhs] at hsq
    nlinarith [norm_nonneg (lam i), Real.rpow_pos_of_pos hη (-(3 : ℝ) / 2)]
  have hG_vec : ∀ z₁ z₂ : ℂ, ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = 1 →
      ‖g₁₁ * z₁ + g₁₂ * z₂‖ ≤ 2 * η ^ (-(5 : ℝ) / 2) ∧
      ‖g₂₁ * z₁ + g₂₂ * z₂‖ ≤ 2 * η ^ (-(5 : ℝ) / 2) := by
    intro z₁ z₂ hz
    let D : ℂ := (w 0).2 * (w 1).1 - (w 0).1 * (w 1).2
    have hD_ge : η ≤ ‖D‖ := hw_sep 0 1 (by decide)
    have hD_ne : D ≠ 0 := by intro h0; rw [h0, norm_zero] at hD_ge; linarith
    let μ₀ : ℂ := (z₂ * (w 1).1 - z₁ * (w 1).2) / D
    let μ₁ : ℂ := ((w 0).2 * z₁ - (w 0).1 * z₂) / D
    have hz1_eq : z₁ = μ₀ * (w 0).1 + μ₁ * (w 1).1 := by
      dsimp only [μ₀, μ₁]
      field_simp [hD_ne]
      dsimp only [D]; ring
    have hz2_eq : z₂ = μ₀ * (w 0).2 + μ₁ * (w 1).2 := by
      dsimp only [μ₀, μ₁]
      field_simp [hD_ne]
      dsimp only [D]; ring
    have hcs_z : ∀ u₁ u₂ : ℂ, ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 = 1 → ‖u₂ * z₁ - u₁ * z₂‖ ≤ 1 := by
      intro u₁ u₂ hu
      have htri : ‖u₂ * z₁ - u₁ * z₂‖ ≤ ‖u₂‖ * ‖z₁‖ + ‖u₁‖ * ‖z₂‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs : (‖u₂‖ * ‖z₁‖ + ‖u₁‖ * ‖z₂‖) ^ 2 ≤ (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
        nlinarith [sq_nonneg (‖u₂‖ * ‖z₂‖ - ‖u₁‖ * ‖z₁‖)]
      rw [hu, hz, mul_one] at hcs
      nlinarith [norm_nonneg (u₂ * z₁ - u₁ * z₂)]
    have hμ₀_le : ‖μ₀‖ ≤ η⁻¹ := by
      dsimp only [μ₀]; rw [norm_div]
      have hnum : ‖z₂ * (w 1).1 - z₁ * (w 1).2‖ ≤ 1 := by
        rw [← norm_neg]
        have : -(z₂ * (w 1).1 - z₁ * (w 1).2) = (w 1).2 * z₁ - (w 1).1 * z₂ := by ring
        rw [this]; exact hcs_z (w 1).1 (w 1).2 (hw_unit 1)
      calc ‖z₂ * (w 1).1 - z₁ * (w 1).2‖ / ‖D‖ ≤ 1 / η :=
            div_le_div₀ zero_le_one hnum hη hD_ge
        _ = η⁻¹ := one_div η
    have hμ₁_le : ‖μ₁‖ ≤ η⁻¹ := by
      dsimp only [μ₁]; rw [norm_div]
      have hnum : ‖(w 0).2 * z₁ - (w 0).1 * z₂‖ ≤ 1 := hcs_z (w 0).1 (w 0).2 (hw_unit 0)
      calc ‖(w 0).2 * z₁ - (w 0).1 * z₂‖ / ‖D‖ ≤ 1 / η :=
            div_le_div₀ zero_le_one hnum hη hD_ge
        _ = η⁻¹ := one_div η
    have hη52 : η⁻¹ * η ^ (-(3 : ℝ) / 2) = η ^ (-(5 : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hη]; congr 1; norm_num
    have hv_c_le1 : ∀ k : Fin 3, ‖(v k).1‖ ≤ 1 ∧ ‖(v k).2‖ ≤ 1 := fun k => by
      have hu := hv_unit k
      constructor <;> nlinarith [norm_nonneg (v k).1, norm_nonneg (v k).2]
    constructor
    · have hlin : g₁₁ * z₁ + g₁₂ * z₂ = μ₀ * (Gw 0).1 + μ₁ * (Gw 1).1 := by
        rw [hz1_eq, hz2_eq]; dsimp only [Gw]; ring
      rw [hlin, (hlam 0).1, (hlam 1).1]
      calc
        ‖μ₀ * (lam 0 * (v (σ 0)).1) + μ₁ * (lam 1 * (v (σ 1)).1)‖
            ≤ ‖μ₀‖ * (‖lam 0‖ * ‖(v (σ 0)).1‖) + ‖μ₁‖ * (‖lam 1‖ * ‖(v (σ 1)).1‖) := by
          exact (norm_add_le _ _).trans (by simp only [norm_mul]; rfl)
        _ ≤ η⁻¹ * (η ^ (-(3 : ℝ) / 2) * 1) + η⁻¹ * (η ^ (-(3 : ℝ) / 2) * 1) := by
          gcongr
          · exact hlam_le 0
          · exact (hv_c_le1 (σ 0)).1
          · exact hlam_le 1
          · exact (hv_c_le1 (σ 1)).1
        _ = 2 * η ^ (-(5 : ℝ) / 2) := by rw [mul_one, hη52]; ring
    · have hlin : g₂₁ * z₁ + g₂₂ * z₂ = μ₀ * (Gw 0).2 + μ₁ * (Gw 1).2 := by
        rw [hz1_eq, hz2_eq]; dsimp only [Gw]; ring
      rw [hlin, (hlam 0).2, (hlam 1).2]
      calc
        ‖μ₀ * (lam 0 * (v (σ 0)).2) + μ₁ * (lam 1 * (v (σ 1)).2)‖
            ≤ ‖μ₀‖ * (‖lam 0‖ * ‖(v (σ 0)).2‖) + ‖μ₁‖ * (‖lam 1‖ * ‖(v (σ 1)).2‖) := by
          exact (norm_add_le _ _).trans (by simp only [norm_mul]; rfl)
        _ ≤ η⁻¹ * (η ^ (-(3 : ℝ) / 2) * 1) + η⁻¹ * (η ^ (-(3 : ℝ) / 2) * 1) := by
          gcongr
          · exact hlam_le 0
          · exact (hv_c_le1 (σ 0)).2
          · exact hlam_le 1
          · exact (hv_c_le1 (σ 1)).2
        _ = 2 * η ^ (-(5 : ℝ) / 2) := by rw [mul_one, hη52]; ring
  have he1 := hG_vec 1 0 (by simp)
  have he2 := hG_vec 0 1 (by simp)
  simp only [mul_one, mul_zero, add_zero, zero_add] at he1 he2
  exact ⟨he1.1, he2.1, he1.2, he2.2⟩

private lemma cubicAction_scalar {R : Type*} [CommRing R] (f : Fin 4 → R) (m : R) (i : Fin 4) :
    cubicAction f m 0 0 m i = m ^ 3 * f i := by
  fin_cases i
  · change f 0 * m ^ 3 + f 1 * m ^ 2 * 0 + f 2 * m * 0 ^ 2 + f 3 * 0 ^ 3 = m ^ 3 * f 0; ring
  · change 3 * f 0 * m ^ 2 * 0 + f 1 * (2 * m * 0 * 0 + m ^ 2 * m) +
      f 2 * (0 * 0 ^ 2 + 2 * m * 0 * m) + 3 * f 3 * 0 ^ 2 * m = m ^ 3 * f 1; ring
  · change 3 * f 0 * m * 0 ^ 2 + f 1 * (0 ^ 2 * 0 + 2 * m * 0 * m) +
      f 2 * (2 * 0 * 0 * m + m * m ^ 2) + 3 * f 3 * 0 * m ^ 2 = m ^ 3 * f 2; ring
  · change f 0 * 0 ^ 3 + f 1 * 0 ^ 2 * m + f 2 * 0 * m ^ 2 + f 3 * m ^ 3 = m ^ 3 * f 3; ring

private lemma entry_bound_of_same_cubicAction {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) {a₁ a₂ : Fin 4 → 𝓞 K}
    (ha₁ : a₁ ∈ goodCubicSet ι X δ) (ha₂ : a₂ ∈ goodCubicSet ι X δ)
    {m : ℕ} (hm_pos : 0 < m)
    {p₁ r₁ q₁ s₁ p₂ r₂ q₂ s₂ : 𝓞 K}
    (hdet₁ : p₁ * s₁ - r₁ * q₁ = (m : 𝓞 K))
    (hdet₂ : p₂ * s₂ - r₂ * q₂ = (m : 𝓞 K))
    (hsame : cubicAction a₂ p₂ r₂ q₂ s₂ = cubicAction a₁ p₁ r₁ q₁ s₁) :
    let η : ℝ := Real.sqrt δ / (200 ^ 2 : ℝ)
    let R : ℝ := 2 * (m : ℝ) * η ^ (-(5 : ℝ) / 2)
    ‖ι ((p₁ * s₂ - r₁ * q₂ : 𝓞 K) : K)‖ ≤ R ∧
    ‖ι ((-p₁ * r₂ + r₁ * p₂ : 𝓞 K) : K)‖ ≤ R ∧
    ‖ι ((q₁ * s₂ - s₁ * q₂ : 𝓞 K) : K)‖ ≤ R ∧
    ‖ι ((-q₁ * r₂ + s₁ * p₂ : 𝓞 K) : K)‖ ≤ R := by
  intro η R
  have hη_pos : 0 < η := div_pos (Real.sqrt_pos.mpr hδ) (by norm_num)
  have hm_ne_C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
  obtain ⟨c₁, v, hv_unit, hev₁, hc₁_ne, hv_sep, hv_le1⟩ := root_sep_of_goodCubic ι hX hδ ha₁
  obtain ⟨c₂, w, hw_unit, hev₂, _, hw_sep, hw_le1⟩ := root_sep_of_goodCubic ι hX hδ ha₂
  let g₁₁ : ℂ := ι ((p₁ * s₂ - r₁ * q₂ : 𝓞 K) : K) / (m : ℂ)
  let g₁₂ : ℂ := ι ((-p₁ * r₂ + r₁ * p₂ : 𝓞 K) : K) / (m : ℂ)
  let g₂₁ : ℂ := ι ((q₁ * s₂ - s₁ * q₂ : 𝓞 K) : K) / (m : ℂ)
  let g₂₂ : ℂ := ι ((-q₁ * r₂ + s₁ * p₂ : 𝓞 K) : K) / (m : ℂ)
  have hd1 : ι (p₁ : K) * ι (s₁ : K) - ι (r₁ : K) * ι (q₁ : K) = (m : ℂ) := by
    have h1 := congrArg (fun z : 𝓞 K => ι (z : K)) hdet₁
    push_cast at h1
    simpa only [map_sub, map_mul, map_natCast] using h1
  have hd2 : ι (p₂ : K) * ι (s₂ : K) - ι (r₂ : K) * ι (q₂ : K) = (m : ℂ) := by
    have h1 := congrArg (fun z : 𝓞 K => ι (z : K)) hdet₂
    push_cast at h1
    simpa only [map_sub, map_mul, map_natCast] using h1
  have hdetG : g₁₁ * g₂₂ - g₁₂ * g₂₁ = 1 := by
    dsimp only [g₁₁, g₁₂, g₂₁, g₂₂]
    push_cast
    simp only [map_sub, map_add, map_mul, map_neg]
    field_simp [hm_ne_C]
    linear_combination (ι (p₂ : K) * ι (s₂ : K) - ι (r₂ : K) * ι (q₂ : K)) * hd1 + (m : ℂ) * hd2
  have hF2_eq : ∀ x y : ℂ,
      evalForm (fun i => ι (a₂ i : K)) x y =
        evalForm (fun i => ι (a₁ i : K)) (g₁₁ * x + g₁₂ * y) (g₂₁ * x + g₂₂ * y) := by
    intro x y
    let X' : ℂ := (ι (s₂ : K) * x - ι (r₂ : K) * y) / (m : ℂ)
    let Y' : ℂ := (-ι (q₂ : K) * x + ι (p₂ : K) * y) / (m : ℂ)
    have h1 : evalForm (fun i => ι ((cubicAction a₂ p₂ r₂ q₂ s₂ i : 𝓞 K) : K)) X' Y' =
        evalForm (fun i => ι ((cubicAction a₁ p₁ r₁ q₁ s₁ i : 𝓞 K) : K)) X' Y' := by rw [hsame]
    have heval_map : ∀ (f : Fin 4 → 𝓞 K) (p r q s : 𝓞 K),
        evalForm (fun i => ι ((cubicAction f p r q s i : 𝓞 K) : K)) X' Y' =
          evalForm (fun i => ι (f i : K))
            (ι (p : K) * X' + ι (r : K) * Y') (ι (q : K) * X' + ι (s : K) * Y') := by
      intro f p r q s
      rw [evalForm_three, evalForm_three]
      simp only [cubicAction, mkFin4_0, mkFin4_1, mkFin4_2, mkFin4_3]
      push_cast
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [heval_map a₂ p₂ r₂ q₂ s₂, heval_map a₁ p₁ r₁ q₁ s₁] at h1
    have hx_eq : ι (p₂ : K) * X' + ι (r₂ : K) * Y' = x := by
      dsimp only [X', Y']; field_simp [hm_ne_C]; linear_combination x * hd2
    have hy_eq : ι (q₂ : K) * X' + ι (s₂ : K) * Y' = y := by
      dsimp only [X', Y']; field_simp [hm_ne_C]; linear_combination y * hd2
    have hgx : ι (p₁ : K) * X' + ι (r₁ : K) * Y' = g₁₁ * x + g₁₂ * y := by
      dsimp only [X', Y', g₁₁, g₁₂]
      push_cast
      simp only [map_sub, map_add, map_mul, map_neg]
      field_simp [hm_ne_C]; ring
    have hgy : ι (q₁ : K) * X' + ι (s₁ : K) * Y' = g₂₁ * x + g₂₂ * y := by
      dsimp only [X', Y', g₂₁, g₂₂]
      push_cast
      simp only [map_sub, map_add, map_mul, map_neg]
      field_simp [hm_ne_C]; ring
    rwa [hx_eq, hy_eq, hgx, hgy] at h1
  have hgb := sl2_entry_bound_of_cubic_equiv hη_pos hdetG hF2_eq hv_unit hw_unit hev₁ hev₂
    hc₁_ne hv_sep hv_le1 hw_sep hw_le1
  have hscale : ∀ (z : 𝓞 K), ‖ι (z : K) / (m : ℂ)‖ ≤ 2 * η ^ (-(5 : ℝ) / 2) → ‖ι (z : K)‖ ≤ R := by
    intro z hz
    rw [norm_div, Complex.norm_natCast] at hz
    have hmul := (div_le_iff₀ (by exact_mod_cast hm_pos : (0 : ℝ) < (m : ℝ))).mp hz
    calc ‖ι (z : K)‖ ≤ 2 * η ^ (-(5 : ℝ) / 2) * (m : ℝ) := hmul
      _ = R := by dsimp only [R]; ring
  exact ⟨hscale _ hgb.1, hscale _ hgb.2.1, hscale _ hgb.2.2.1, hscale _ hgb.2.2.2⟩

/-- Lemma 2.2: Uniform finite-to-one fiber bound for `(F, x₀, y₀) ↦ (4 H_F(x₀, y₀), 4 G_F(x₀, y₀))`
on `goodCubicSet ι X δ` (for arbitrary class number `h_K ≥ 1`). -/
theorem cubic_fiber_bound {K : Type} [Field K] [NumberField K]
    (hK : IsQOrImaginaryQuadratic K) (ι : K →+* ℂ)
    {h : 𝓞 K} (hh : h ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ (X : ℝ), 1 ≤ X →
      ∀ (c₄ c₆ : 𝓞 K),
        ({a ∈ goodCubicSet ι X δ |
          ∃ x₀ y₀ : 𝓞 K, evalForm a x₀ y₀ = h ∧
            4 * cubicHess a x₀ y₀ = c₄ ∧ 4 * cubicJac a x₀ y₀ = c₆}).ncard ≤ M := by
  classical
  let hNorm : ℕ := Ideal.absNorm (Ideal.span ({h} : Set (𝓞 K)))
  have hhNorm_pos : 0 < hNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hh))
  have h3h_ne : (3 : 𝓞 K) * h ≠ 0 := mul_ne_zero (by norm_num) hh
  have h3h_fin : Finite (𝓞 K ⧸ Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K))) := by
    apply Nat.finite_of_card_ne_zero
    change Submodule.cardQuot (Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K))) ≠ 0
    rw [← Ideal.absNorm_apply]
    exact mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp h3h_ne)
  letI : Fintype (𝓞 K ⧸ Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K))) := Fintype.ofFinite _
  let qCard : ℕ := Fintype.card (𝓞 K ⧸ Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K)))
  let η : ℝ := Real.sqrt δ / (200 ^ 2 : ℝ)
  have hη_pos : 0 < η := div_pos (Real.sqrt_pos.mpr hδ) (by norm_num)
  let R_g : ℝ := 2 * (hNorm : ℝ) * (η ^ (-(5 : ℝ) / 2))
  let gCard : ℕ := (ballSet ι R_g).ncard ^ 4
  refine ⟨(hNorm + 1) * qCard * gCard, ?_⟩
  intro X hX c₄ c₆
  let Fiber : Set (Fin 4 → 𝓞 K) :=
    {a ∈ goodCubicSet ι X δ |
      ∃ x₀ y₀ : 𝓞 K, evalForm a x₀ y₀ = h ∧
        4 * cubicHess a x₀ y₀ = c₄ ∧ 4 * cubicJac a x₀ y₀ = c₆}
  have hFiber_fin : Fiber.Finite := (formsSet_finite hK ι 3 X).subset (fun _ ha => ha.1.1)
  have hex_gamma : ∀ a ∈ Fiber,
      ∃ (m : ℕ) (p r q s : 𝓞 K),
        1 ≤ m ∧ m ≤ hNorm ∧ p * s - r * q = (m : 𝓞 K) ∧
        evalForm a p q = h ∧ 4 * cubicHess a p q = c₄ ∧ 4 * cubicJac a p q = c₆ := by
    intro a ha
    rcases ha.2 with ⟨x₀, y₀, hev, hH, hG⟩
    let I : Ideal (𝓞 K) := Ideal.span ({x₀, y₀} : Set (𝓞 K))
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      have hx0 : x₀ = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_insert _ _))
      have hy0 : y₀ = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      rw [hx0, hy0, evalForm_three] at hev
      simp at hev
      exact hh hev.symm
    have hh_mem : h ∈ I ^ 3 := by
      rw [← hev, evalForm_three]
      have hxI : x₀ ∈ I := Ideal.subset_span (Set.mem_insert _ _)
      have hyI : y₀ ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have h3 : ∀ u v w : 𝓞 K, u ∈ I → v ∈ I → w ∈ I → u * v * w ∈ I ^ 3 := by
        intro u v w hu hv hw
        rw [pow_succ, pow_succ, pow_one]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hu hv) hw
      refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
      · rw [show a 0 * x₀ ^ 3 = a 0 * (x₀ * x₀ * x₀) by ring]
        exact Ideal.mul_mem_left _ _ (h3 x₀ x₀ x₀ hxI hxI hxI)
      · rw [show a 1 * x₀ ^ 2 * y₀ = a 1 * (x₀ * x₀ * y₀) by ring]
        exact Ideal.mul_mem_left _ _ (h3 x₀ x₀ y₀ hxI hxI hyI)
      · rw [show a 2 * x₀ * y₀ ^ 2 = a 2 * (x₀ * y₀ * y₀) by ring]
        exact Ideal.mul_mem_left _ _ (h3 x₀ y₀ y₀ hxI hyI hyI)
      · rw [show a 3 * y₀ ^ 3 = a 3 * (y₀ * y₀ * y₀) by ring]
        exact Ideal.mul_mem_left _ _ (h3 y₀ y₀ y₀ hyI hyI hyI)
    let m : ℕ := Ideal.absNorm I
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI_ne)
    have hm_le : m ≤ hNorm := by
      have hdvd : I ^ 3 ∣ Ideal.span ({h} : Set (𝓞 K)) :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh_mem))
      have hdvd_norm : m ^ 3 ∣ hNorm := by
        rcases hdvd with ⟨J, hJ⟩
        have h1 : Ideal.absNorm (Ideal.span ({h} : Set (𝓞 K))) = Ideal.absNorm (I ^ 3) * Ideal.absNorm J := by
          rw [hJ, map_mul]
        rw [map_pow] at h1
        exact ⟨Ideal.absNorm J, h1⟩
      have hm3_le : m ^ 3 ≤ hNorm := Nat.le_of_dvd hhNorm_pos hdvd_norm
      have hm_le3 : m ≤ m ^ 3 := by
        calc m = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ 3 := Nat.pow_le_pow_right hm_pos (by omega)
      exact hm_le3.trans hm3_le
    have hm_mem : (m : 𝓞 K) ∈ I := Ideal.absNorm_mem I
    have hm_span : ∃ s r : 𝓞 K, s * x₀ + (-r) * y₀ = (m : 𝓞 K) := by
      rw [Ideal.mem_span_pair] at hm_mem
      rcases hm_mem with ⟨s, t, hst⟩
      exact ⟨s, -t, by simpa using hst⟩
    rcases hm_span with ⟨s, r, hsr⟩
    exact ⟨m, x₀, r, y₀, s, hm_pos, hm_le, by linear_combination hsr, hev, hH, hG⟩
  let rep : (𝓞 K ⧸ Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K))) → 𝓞 K := fun c => Quotient.out c
  have hrep_sub : ∀ b : 𝓞 K, ∃ k : 𝓞 K, b + 3 * h * k = rep (Ideal.Quotient.mk _ b) := by
    intro b
    have hq : Ideal.Quotient.mk (Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K)))
        (rep (Ideal.Quotient.mk _ b) - b) = 0 := by
      rw [map_sub, sub_eq_zero]; exact Quotient.out_eq _
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hq
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨k, hk⟩
    exact ⟨k, by linear_combination -hk⟩
  let key : (Fin 4 → 𝓞 K) → Fin (hNorm + 1) × (𝓞 K ⧸ Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K))) :=
    fun a =>
      if ha : a ∈ Fiber then
        let m := (hex_gamma a ha).choose
        let p := (hex_gamma a ha).choose_spec.choose
        let r := (hex_gamma a ha).choose_spec.choose_spec.choose
        let q := (hex_gamma a ha).choose_spec.choose_spec.choose_spec.choose
        let s := (hex_gamma a ha).choose_spec.choose_spec.choose_spec.choose_spec.choose
        let hm_le := (hex_gamma a ha).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
        (⟨m, Nat.lt_succ_of_le hm_le⟩, Ideal.Quotient.mk _ (cubicAction a p r q s 1))
      else (⟨0, Nat.zero_lt_succ _⟩, 0)
  have hkey_fiber : ∀ idx : Fin (hNorm + 1) × (𝓞 K ⧸ Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K))),
      ({a ∈ Fiber | key a = idx}).ncard ≤ gCard := by
    intro idx
    by_cases hemp : ({a ∈ Fiber | key a = idx}).Nonempty
    · rcases hemp with ⟨a₁, ha₁_mem, ha₁_key⟩
      have hshift : ∀ a ∈ Fiber, key a = idx →
          ∃ p r q s : 𝓞 K,
            p * s - r * q = (idx.1.1 : 𝓞 K) ∧
            cubicAction a p r q s 0 = h ∧
            cubicAction a p r q s 1 = rep idx.2 ∧
            4 * cubicHess (cubicAction a p r q s) 1 0 = (idx.1.1 : 𝓞 K) ^ 2 * c₄ ∧
            4 * cubicJac (cubicAction a p r q s) 1 0 = (idx.1.1 : 𝓞 K) ^ 3 * c₆ := by
        intro a ha hka
        have hspec := (hex_gamma a ha).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
        set m := (hex_gamma a ha).choose
        set p := (hex_gamma a ha).choose_spec.choose
        set r := (hex_gamma a ha).choose_spec.choose_spec.choose
        set q := (hex_gamma a ha).choose_spec.choose_spec.choose_spec.choose
        set s := (hex_gamma a ha).choose_spec.choose_spec.choose_spec.choose_spec.choose
        have hm_eq : m = idx.1.1 := by
          have := congrArg (fun x => x.1.1) hka
          simpa [key, ha, m] using this
        have hb1_eq : Ideal.Quotient.mk (Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K)))
            (cubicAction a p r q s 1) = idx.2 := by
          have := congrArg Prod.snd hka
          simpa [key, ha, p, r, q, s] using this
        obtain ⟨k, hk⟩ := hrep_sub (cubicAction a p r q s 1)
        rw [hb1_eq] at hk
        refine ⟨p, r + k * p, q, s + k * q, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hm_eq]; linear_combination hspec.2.2.1
        · simp only [cubicAction, mkFin4_0]
          rw [← evalForm_three]
          exact hspec.2.2.2.1
        · rw [cubicAction_shift_one, hspec.2.2.2.1]; exact hk
        · rw [cubicHess_cubicAction_one_zero]
          have hdet : p * (s + k * q) - (r + k * p) * q = (idx.1.1 : 𝓞 K) := by
            rw [← hm_eq]; linear_combination hspec.2.2.1
          rw [hdet]; linear_combination (idx.1.1 : 𝓞 K) ^ 2 * hspec.2.2.2.2.1
        · rw [cubicJac_cubicAction_one_zero]
          have hdet : p * (s + k * q) - (r + k * p) * q = (idx.1.1 : 𝓞 K) := by
            rw [← hm_eq]; linear_combination hspec.2.2.1
          rw [hdet]; linear_combination (idx.1.1 : 𝓞 K) ^ 3 * hspec.2.2.2.2.2
      obtain ⟨p₁, r₁, q₁, s₁, hdet₁, hb0₁, hb1₁, hH₁, hG₁⟩ := hshift a₁ ha₁_mem ha₁_key
      have hm_pos : 0 < idx.1.1 := by
        have hspec := (hex_gamma a₁ ha₁_mem).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
        have hm_eq : (hex_gamma a₁ ha₁_mem).choose = idx.1.1 := by
          have := congrArg (fun x => x.1.1) ha₁_key
          simpa [key, ha₁_mem] using this
        omega
      have hm_le : idx.1.1 ≤ hNorm := Nat.le_of_lt_succ idx.1.2
      have hsame_red : ∀ a ∈ Fiber, key a = idx →
          ∃ p₂ r₂ q₂ s₂ : 𝓞 K,
            p₂ * s₂ - r₂ * q₂ = (idx.1.1 : 𝓞 K) ∧
            cubicAction a p₂ r₂ q₂ s₂ = cubicAction a₁ p₁ r₁ q₁ s₁ := by
        intro a ha hka
        obtain ⟨p₂, r₂, q₂, s₂, hdet₂, hb0₂, hb1₂, hH₂, hG₂⟩ := hshift a ha hka
        refine ⟨p₂, r₂, q₂, s₂, hdet₂, ?_⟩
        set F₁ := cubicAction a₁ p₁ r₁ q₁ s₁
        set F₂ := cubicAction a p₂ r₂ q₂ s₂
        have heq0 : F₂ 0 = F₁ 0 := hb0₂.trans hb0₁.symm
        have heq1 : F₂ 1 = F₁ 1 := hb1₂.trans hb1₁.symm
        have hH_eq : F₂ 1 ^ 2 - 3 * F₂ 0 * F₂ 2 = F₁ 1 ^ 2 - 3 * F₁ 0 * F₁ 2 := by
          have h4 : 4 * (F₂ 1 ^ 2 - 3 * F₂ 0 * F₂ 2) = 4 * (F₁ 1 ^ 2 - 3 * F₁ 0 * F₁ 2) := by
            rw [← cubicHess_one_zero F₂, ← cubicHess_one_zero F₁, hH₂, hH₁]
          exact mul_left_cancel₀ (by norm_num : (4 : 𝓞 K) ≠ 0) h4
        have heq2 : F₂ 2 = F₁ 2 := by
          rw [heq0, heq1, hb0₁] at hH_eq
          have h3 : (3 * h) * (F₂ 2 - F₁ 2) = 0 := by linear_combination -hH_eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h3h_ne)
        have hG_eq : -2 * F₂ 1 ^ 3 + 9 * F₂ 0 * F₂ 1 * F₂ 2 - 27 * F₂ 0 ^ 2 * F₂ 3 =
            -2 * F₁ 1 ^ 3 + 9 * F₁ 0 * F₁ 1 * F₁ 2 - 27 * F₁ 0 ^ 2 * F₁ 3 := by
          have h4 : 4 * (-2 * F₂ 1 ^ 3 + 9 * F₂ 0 * F₂ 1 * F₂ 2 - 27 * F₂ 0 ^ 2 * F₂ 3) =
              4 * (-2 * F₁ 1 ^ 3 + 9 * F₁ 0 * F₁ 1 * F₁ 2 - 27 * F₁ 0 ^ 2 * F₁ 3) := by
            rw [← cubicJac_one_zero F₂, ← cubicJac_one_zero F₁, hG₂, hG₁]
          exact mul_left_cancel₀ (by norm_num : (4 : 𝓞 K) ≠ 0) h4
        have heq3 : F₂ 3 = F₁ 3 := by
          rw [heq0, heq1, heq2, hb0₁] at hG_eq
          have h27 : (27 * h ^ 2) * (F₂ 3 - F₁ 3) = 0 := by linear_combination -hG_eq
          have h27_ne : (27 : 𝓞 K) * h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
          exact sub_eq_zero.mp ((mul_eq_zero.mp h27).resolve_left h27_ne)
        funext i
        fin_cases i
        · exact heq0
        · exact heq1
        · exact heq2
        · exact heq3
      let m : ℕ := idx.1.1
      let mgMap : (Fin 4 → 𝓞 K) → Fin 4 → 𝓞 K := fun a =>
        if h : a ∈ Fiber ∧ key a = idx then
          let p₂ := (hsame_red a h.1 h.2).choose
          let r₂ := (hsame_red a h.1 h.2).choose_spec.choose
          let q₂ := (hsame_red a h.1 h.2).choose_spec.choose_spec.choose
          let s₂ := (hsame_red a h.1 h.2).choose_spec.choose_spec.choose_spec.choose
          mkFin4 (p₁ * s₂ - r₁ * q₂) (-p₁ * r₂ + r₁ * p₂) (q₁ * s₂ - s₁ * q₂) (-q₁ * r₂ + s₁ * p₂)
        else 0
      have hmg_inj : Set.InjOn mgMap {a ∈ Fiber | key a = idx} := by
        intro a ha b hb hab
        have ha' : a ∈ Fiber ∧ key a = idx := ha
        have hb' : b ∈ Fiber ∧ key b = idx := hb
        dsimp only [mgMap] at hab
        split_ifs at hab
        set p_a := (hsame_red a ha'.1 ha'.2).choose
        set r_a := (hsame_red a ha'.1 ha'.2).choose_spec.choose
        set q_a := (hsame_red a ha'.1 ha'.2).choose_spec.choose_spec.choose
        set s_a := (hsame_red a ha'.1 ha'.2).choose_spec.choose_spec.choose_spec.choose
        have hspec_a := (hsame_red a ha'.1 ha'.2).choose_spec.choose_spec.choose_spec.choose_spec
        set p_b := (hsame_red b hb'.1 hb'.2).choose
        set r_b := (hsame_red b hb'.1 hb'.2).choose_spec.choose
        set q_b := (hsame_red b hb'.1 hb'.2).choose_spec.choose_spec.choose
        set s_b := (hsame_red b hb'.1 hb'.2).choose_spec.choose_spec.choose_spec.choose
        have hspec_b := (hsame_red b hb'.1 hb'.2).choose_spec.choose_spec.choose_spec.choose_spec
        have hact_eq : ∀ (f : Fin 4 → 𝓞 K) (p r q s : 𝓞 K),
            p * s - r * q = (m : 𝓞 K) →
            cubicAction f p r q s = cubicAction a₁ p₁ r₁ q₁ s₁ →
            ∀ i : Fin 4, (m : 𝓞 K) ^ 3 * f i =
              cubicAction a₁ (p₁ * s - r₁ * q) (-p₁ * r + r₁ * p)
                (q₁ * s - s₁ * q) (-q₁ * r + s₁ * p) i := by
          intro f p r q s hdet hact i
          have h1 := congrFun (congrArg (fun F => cubicAction F s (-r) (-q) p) hact) i
          rw [cubicAction_comp, cubicAction_comp] at h1
          have hsimp : p * s + r * (-q) = (m : 𝓞 K) ∧ p * (-r) + r * p = 0 ∧
              q * s + s * (-q) = 0 ∧ q * (-r) + s * p = (m : 𝓞 K) :=
            ⟨by linear_combination hdet, by ring, by ring, by linear_combination hdet⟩
          rw [hsimp.1, hsimp.2.1, hsimp.2.2.1, hsimp.2.2.2, cubicAction_scalar] at h1
          have heq_args : p₁ * s + r₁ * (-q) = p₁ * s - r₁ * q ∧
              p₁ * (-r) + r₁ * p = -p₁ * r + r₁ * p ∧
              q₁ * s + s₁ * (-q) = q₁ * s - s₁ * q ∧
              q₁ * (-r) + s₁ * p = -q₁ * r + s₁ * p := by refine ⟨by ring, by ring, by ring, by ring⟩
          rw [heq_args.1, heq_args.2.1, heq_args.2.2.1, heq_args.2.2.2] at h1
          exact h1
        funext i
        have ha_i := hact_eq a p_a r_a q_a s_a hspec_a.1 hspec_a.2 i
        have hb_i := hact_eq b p_b r_b q_b s_b hspec_b.1 hspec_b.2 i
        have h0 : p₁ * s_a - r₁ * q_a = p₁ * s_b - r₁ * q_b := congrFun hab 0
        have h1 : -p₁ * r_a + r₁ * p_a = -p₁ * r_b + r₁ * p_b := congrFun hab 1
        have h2 : q₁ * s_a - s₁ * q_a = q₁ * s_b - s₁ * q_b := congrFun hab 2
        have h3 : -q₁ * r_a + s₁ * p_a = -q₁ * r_b + s₁ * p_b := congrFun hab 3
        rw [h0, h1, h2, h3] at ha_i
        have hmeq : (m : 𝓞 K) ^ 3 * a i = (m : 𝓞 K) ^ 3 * b i := ha_i.trans hb_i.symm
        have hm3_ne : (m : 𝓞 K) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (ne_of_gt hm_pos))
        exact mul_left_cancel₀ hm3_ne hmeq
      have hmg_mem : ∀ a ∈ ({a ∈ Fiber | key a = idx}),
          mgMap a ∈ Set.univ.pi (fun _ : Fin 4 => ballSet ι R_g) := by
        intro a ha
        have ha' : a ∈ Fiber ∧ key a = idx := ha
        dsimp only [mgMap]
        split_ifs
        have hspec₂ := (hsame_red a ha'.1 ha'.2).choose_spec.choose_spec.choose_spec.choose_spec
        have hbd := entry_bound_of_same_cubicAction ι hX hδ ha₁_mem.1 ha'.1.1 hm_pos
          hdet₁ hspec₂.1 hspec₂.2
        have hm_le_R : (m : ℝ) ≤ (hNorm : ℝ) := by exact_mod_cast hm_le
        have hR_le : 2 * (m : ℝ) * η ^ (-(5 : ℝ) / 2) ≤ R_g := by
          dsimp only [R_g, η]
          gcongr
        intro i _
        fin_cases i
        · exact hbd.1.trans hR_le
        · exact hbd.2.1.trans hR_le
        · exact hbd.2.2.1.trans hR_le
        · exact hbd.2.2.2.trans hR_le
      have hT_fin : (Set.univ.pi (fun _ : Fin 4 => ballSet ι R_g)).Finite :=
        Set.Finite.pi (fun _ => ballSet_finite hK ι R_g)
      have hT_card : (Set.univ.pi (fun _ : Fin 4 => ballSet ι R_g)).ncard = gCard := by
        have hbf := ballSet_finite hK ι R_g
        have hset : Set.univ.pi (fun _ : Fin 4 => ballSet ι R_g) =
            ((Fintype.piFinset (fun _ : Fin 4 => hbf.toFinset) : Finset (Fin 4 → 𝓞 K)) :
              Set (Fin 4 → 𝓞 K)) := by ext x; simp
        rw [hset, Set.ncard_coe_finset, Fintype.card_piFinset_const,
          ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hsub_fin : ({a ∈ Fiber | key a = idx}).Finite := hFiber_fin.subset (fun _ h => h.1)
      calc
        ({a ∈ Fiber | key a = idx}).ncard
            = (mgMap '' {a ∈ Fiber | key a = idx}).ncard := by
          rw [← Set.Finite.coe_toFinset hsub_fin, ← Finset.coe_image, Set.ncard_coe_finset,
            Set.ncard_coe_finset, Finset.card_image_of_injOn]
          intro x hx y hy hxy
          exact hmg_inj (hsub_fin.mem_toFinset.mp hx) (hsub_fin.mem_toFinset.mp hy) hxy
        _ ≤ (Set.univ.pi (fun _ : Fin 4 => ballSet ι R_g)).ncard :=
          Set.ncard_le_ncard (fun _ ⟨a, ha, h⟩ => h ▸ hmg_mem a ha) hT_fin
        _ = gCard := hT_card
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty]
      exact Nat.zero_le _
  have hsum_le : Fiber.ncard ≤ ∑ idx : Fin (hNorm + 1) × (𝓞 K ⧸ Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K))),
      ({a ∈ Fiber | key a = idx}).ncard := by
    have hfin_f : ∀ idx, ({a ∈ Fiber | key a = idx}).Finite := fun idx =>
      hFiber_fin.subset (fun _ ha => ha.1)
    have hcov : Fiber ⊆ (Finset.univ.biUnion (fun idx => (hfin_f idx).toFinset) : Set (Fin 4 → 𝓞 K)) := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨key a, Finset.mem_univ _, (hfin_f (key a)).mem_toFinset.mpr ⟨ha, rfl⟩⟩
    calc
      Fiber.ncard ≤ (Finset.univ.biUnion (fun idx => (hfin_f idx).toFinset)).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hcov (Finset.finite_toSet _)
      _ ≤ ∑ idx, ((hfin_f idx).toFinset).card := Finset.card_biUnion_le
      _ = ∑ idx, ({a ∈ Fiber | key a = idx}).ncard := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  calc
    Fiber.ncard ≤ ∑ idx, ({a ∈ Fiber | key a = idx}).ncard := hsum_le
    _ ≤ ∑ _idx : Fin (hNorm + 1) × (𝓞 K ⧸ Ideal.span ({(3 : 𝓞 K) * h} : Set (𝓞 K))), gCard :=
      Finset.sum_le_sum fun idx _ => hkey_fiber idx
    _ = (hNorm + 1) * qCard * gCard := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

end Faye261207466
