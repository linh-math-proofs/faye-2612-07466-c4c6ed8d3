module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Computability.Ackermann
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-!
# Definitions for Faye's 100% conjecture (`arXiv:2612.07466v1`, Conjecture 1.1) and the
`LineHeightWith` component of Alpöge's sharp Mordell theorem

Source: B. Faye, *Thue equations over `ℚ` and imaginary quadratic fields: small solutions,
failures of the integral Hasse principle and the `100%` conjecture on average*,
`arXiv:2612.07466v1`, Section 1.2, Conjecture 1.1 (`conj:100`).

Notation dictionary (paper ↦ Lean):
* `K` (`ℚ` or imaginary quadratic) ↦ `K` with `IsQOrImaginaryQuadratic K`, embedding `ι : K →+* ℂ`;
* `F = ∑ a_i x^{n-i} y^i` ↦ coefficient vector `a : Fin (n + 1) → 𝓞 K`, `evalForm a x y`;
* `H(F) = max |a_i|` ↦ `formHeight ι a`; `ℱ_n(X)` ↦ `formsSet ι n X`, `#ℱ_n(X)` ↦ `formsCount`;
* `N_h(X)` ↦ `solubleCount ι n h X`.

The namespace `Faye261207466.SharpMordell` reproduces verbatim (same definitional content, with
instances supplied by `haveI`/`letI` instead of global instances) the definitions behind
`Alpoge.SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith` from Alpöge's statement file
(`https://alpo.ge/statements_only.tar.gz`, `SharpMordellConjecture.lean`), used only to state the
explicit hypothesis of `main_target`.
-/

@[expose] public section

namespace Faye261207466

/-- `K` is either `ℚ` (degree `1`) or an imaginary quadratic field (degree `2` with no real
places), matching the setting of Faye (`arXiv:2612.07466v1`, Section 1.2). -/
def IsQOrImaginaryQuadratic (K : Type) [instField : Field K] [instNF : NumberField K] : Prop :=
  Module.finrank ℚ K = 1 ∨
    (Module.finrank ℚ K = 2 ∧ NumberField.InfinitePlace.nrRealPlaces K = 0)

/-- Evaluation of the degree-`n` binary form `F(x, y) = ∑_{i=0}^n a_i x^{n-i} y^i` over a
commutative ring `R` (`arXiv:2612.07466v1`, Section 1.2). -/
def evalForm {R : Type*} [instCR : CommRing R] {n : ℕ} (a : Fin (n + 1) → R) (x y : R) : R :=
  ∑ i : Fin (n + 1), a i * x ^ (n - i.1) * y ^ i.1

/-- Height `H(F) = max_{0 ≤ i ≤ n} |a_i|` of a degree-`n` binary form over `𝓞 K` with respect to
a fixed complex embedding `ι : K →+* ℂ` (`arXiv:2612.07466v1`, Section 1.2). -/
noncomputable def formHeight {K : Type} [instField : Field K] [instNF : NumberField K]
    (ι : K →+* ℂ) {n : ℕ} (a : Fin (n + 1) → NumberField.RingOfIntegers K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => ‖ι (a i : K)‖)

/-- The set `ℱ_n(X)` of binary forms of degree `n` over `𝓞 K` of height at most `X`
(`arXiv:2612.07466v1`, Section 1.2). -/
def formsSet {K : Type} [instField : Field K] [instNF : NumberField K] (ι : K →+* ℂ) (n : ℕ)
    (X : ℝ) : Set (Fin (n + 1) → NumberField.RingOfIntegers K) :=
  {a | formHeight ι a ≤ X}

/-- The set of binary forms `F ∈ ℱ_n(X)` such that the Thue equation `F(x, y) = h` has a solution
`(x, y) ∈ (𝓞 K)^2` (`arXiv:2612.07466v1`, Section 1.2). -/
def solubleFormsSet {K : Type} [instField : Field K] [instNF : NumberField K] (ι : K →+* ℂ)
    (n : ℕ) (h : NumberField.RingOfIntegers K) (X : ℝ) :
    Set (Fin (n + 1) → NumberField.RingOfIntegers K) :=
  {a ∈ formsSet ι n X | ∃ x y : NumberField.RingOfIntegers K, evalForm a x y = h}

/-- Cardinality `#ℱ_n(X)` (`arXiv:2612.07466v1`, Section 1.2). -/
noncomputable def formsCount {K : Type} [instField : Field K] [instNF : NumberField K]
    (ι : K →+* ℂ) (n : ℕ) (X : ℝ) : ℕ :=
  (formsSet ι n X).ncard

/-- Cardinality `N_h(X)` of forms in `ℱ_n(X)` representing `h` over `(𝓞 K)^2`
(`arXiv:2612.07466v1`, Section 1.2). -/
noncomputable def solubleCount {K : Type} [instField : Field K] [instNF : NumberField K]
    (ι : K →+* ℂ) (n : ℕ) (h : NumberField.RingOfIntegers K) (X : ℝ) : ℕ :=
  (solubleFormsSet ι n h X).ncard

/-- Conjecture 1.1 (`conj:100`, the 100% conjecture over `K`) of B. Faye (`arXiv:2612.07466v1`,
Section 1.2): for every `K` equal to `ℚ` or an imaginary quadratic field (with fixed embedding
`ι : K →+* ℂ`), every degree `n ≥ 3`, and every nonzero `h ∈ 𝓞 K`,
`N_h(X) / #ℱ_n(X) → 0` as `X → ∞`. -/
def ThueHundredPercentConjecture : Prop :=
  ∀ (K : Type) [instField : Field K] [instNF : NumberField K] (ι : K →+* ℂ),
    IsQOrImaginaryQuadratic K →
    ∀ (n : ℕ), 3 ≤ n →
    ∀ (h : NumberField.RingOfIntegers K), h ≠ 0 →
      Filter.Tendsto
        (fun X : ℝ => (solubleCount ι n h X : ℝ) / (formsCount ι n X : ℝ))
        Filter.atTop (nhds 0)

namespace SharpMordell

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain Polynomial
  IntermediateField

/-- Alpöge's `MilnorWood.diffHeight`: the logarithmic height of the vector of all pairwise
differences `y_i - y_j`. -/
noncomputable def diffHeight {F : Type} [instF : Field F] [instNF : NumberField F] {d : ℕ}
    (y : Fin d → F) : ℝ :=
  Height.logHeight fun p : Fin d × Fin d => y p.1 - y p.2

/-- Alpöge's `SmoothCurve.constants`: the structure map `R → K(X)` into the function field. -/
noncomputable def constants {R : Type} [instR : CommRing R] {X : Scheme.{0}} [instX : IsIntegral X]
    (t : X ⟶ Spec (.of R)) : R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

/-- Alpöge's `SmoothCurve.localRing`: the image of the stalk at `x` in the function field. -/
noncomputable def localRing {X : Scheme.{0}} [instX : IsIntegral X] (x : X) :
    Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- Alpöge's `SmoothCurve F`: a smooth proper geometrically integral curve over `F`. -/
structure SmoothCurve (F : Type) [instF : Field F] : Type 1 where
  /-- The underlying scheme. -/
  X : Scheme.{0}
  /-- The structure morphism. -/
  hom : X ⟶ Spec (.of F)
  /-- Smooth of relative dimension `1`. -/
  [smooth : SmoothOfRelativeDimension 1 hom]
  /-- Proper. -/
  [proper : IsProper hom]
  /-- Geometrically integral. -/
  [integral : GeometricallyIntegral hom]

/-- A smooth curve over a field is an integral scheme (Alpöge's `IsIntegral C.X` instance). -/
theorem SmoothCurve.isIntegral {F : Type} [instF : Field F] (C : SmoothCurve F) :
    IsIntegral C.X :=
  haveI := C.integral
  GeometricallyIntegral.isIntegral_of_subsingleton C.hom

/-- Alpöge's `SmoothCurve.field`: the function field of the curve. -/
abbrev SmoothCurve.field {F : Type} [instF : Field F] (C : SmoothCurve F) : Type :=
  haveI := C.isIntegral
  C.X.functionField

/-- Alpöge's `SmoothCurve.Point`: an `F`-rational point (section of the structure map). -/
def SmoothCurve.Point {F : Type} [instF : Field F] (C : SmoothCurve F) : Type :=
  {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

/-- Alpöge's `Point.centre`: the scheme point underlying a rational point. -/
noncomputable def SmoothCurve.Point.centre {F : Type} [instF : Field F] {C : SmoothCurve F}
    (x : C.Point) : C.X :=
  x.1 (IsLocalRing.closedPoint F)

/-- Alpöge's `VanishesAt x f`: the rational function `f` vanishes at `x`. -/
def VanishesAt {X : Scheme.{0}} [instX : IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

/-- Alpöge's `HasEtaleReduction C T O`: `C` has a smooth proper model over `O` in which the
closure of `T` is étale over `O`. -/
def HasEtaleReduction {F : Type} [instF : Field F] (C : SmoothCurve F) (T : Set C.X)
    (O : ValuationSubring F) : Prop :=
  ∃ (𝒳 Z : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧
      Etale (z ≫ t) ∧ i ⁻¹' Set.range z = T

/-- Alpöge's `Pair F`: a curve with a rational point `x` and a finite set `Δ` of closed points
not containing `x`. -/
structure Pair (F : Type) [instF : Field F] : Type 1 where
  /-- The curve. -/
  C : SmoothCurve F
  /-- The marked rational point. -/
  x : C.Point
  /-- The finite set of closed points. -/
  Δ : Finset C.X
  /-- Points of `Δ` are closed. -/
  closed : ∀ y ∈ Δ, IsClosed {y}
  /-- `x` is not in `Δ`. -/
  off : x.centre ∉ Δ

/-- Alpöge's `Pair.IsGoodAt O`: étale reduction of `{x} ∪ Δ` at `O`. -/
def Pair.IsGoodAt {F : Type} [instF : Field F] (P : Pair F) (O : ValuationSubring F) : Prop :=
  HasEtaleReduction P.C (insert P.x.centre P.Δ) O

/-- Alpöge's `Pair.IsPolynomial u f`: `u` is a coordinate with pole at `x` and `Δ` is cut out
by the monic polynomial `f` in `u`. -/
def Pair.IsPolynomial {F : Type} [instF : Field F] (P : Pair F) (u : P.C.field) (f : F[X]) :
    Prop :=
  haveI := P.C.isIntegral
  letI : Algebra F P.C.field := (constants P.C.hom).toAlgebra
  F⟮u⟯ = ⊤ ∧ u ∉ localRing P.x.centre ∧ f.Monic ∧
    ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)

/-- Alpöge's `Pair.IsGoodOutside S`: good étale reduction at every prime outside `S`. -/
def Pair.IsGoodOutside {F : Type} [instF : Field F] [instNF : NumberField F] (P : Pair F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, P.IsGoodAt (l.valuation F).valuationSubring

/-- Alpöge's `bound S a b B = a ∑_{l ∈ S} log N(l) + b log |disc F| + B`. -/
noncomputable def bound {F : Type} [instF : Field F] [instNF : NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a b B : ℝ) : ℝ :=
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B

/-- Alpöge's `LineHeightWith n r a b B` (verbatim). -/
def LineHeightWith (n r : ℕ) (a b B : ℝ) : Prop :=
  ∀ (F E : Type) [instF : Field F] [instNF : NumberField F] [instE : Field E]
    [instNE : NumberField E] [instA : Algebra F E] (P : Pair F) u f (α : Fin n → E) S,
    finrank ℚ F ≤ r → P.IsPolynomial u f →
      f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.IsGoodOutside S →
        diffHeight α / finrank F E ≤ bound S a b B

/-- The `LineHeightWith` component of `Alpoge.SharpMordellConjecture.statement` (first conjunct
of `HeightAckermannBounds`, with constants `1 + 1/(s+1)` and `ack 16 (s + 5)`). -/
def SharpMordellLineHeight : Prop :=
  ∀ s : ℕ, ∀ n ≤ s,
    LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))

end SharpMordell

/-- Truth value of Conjecture 1.1 under the explicit `LineHeightWith` hypothesis. -/
def answer : Bool := sorry

/-- Main target: assuming the `LineHeightWith` component of Alpöge's sharp Mordell theorem,
Faye's Conjecture 1.1 (`arXiv:2612.07466v1`) holds if `answer = true` and fails otherwise. -/
theorem main_target (hAlpoge : SharpMordell.SharpMordellLineHeight) :
    if answer then ThueHundredPercentConjecture else ¬ ThueHundredPercentConjecture := by
  sorry

end Faye261207466
