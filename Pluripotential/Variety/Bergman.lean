/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Bergman
public import Pluripotential.Variety.Mass
public import Pluripotential.Variety.Tightness

/-!
# Bergman measures of smooth weights on a variety

The Bergman measures of a smooth plurisubharmonic weight `ψ` on `ℂᵐ`, for the measure
`refMeasure π lam μ (c k)` with `c k` exponentially small, converge to the Monge–Ampère measure of
`ψ` on the good part, divided by the number of sheets. See `blueprint/M18_Varieties.md`, section
6.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

variable {K : Set (Cn m)} {μ lam : Measure (Cn m)}

/-- The auxiliary measures are finite, with a bound that does not depend on `c`. -/
theorem IsCover.exists_refMeasure_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) :
    ∃ C : ℝ, ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      IsFiniteMeasure (refMeasure π lam μ c) ∧ (refMeasure π lam μ c).real univ ≤ C := by
  sorry

/-- Admissibility for a nondegenerate measure on a compact set. -/
theorem IsNondegenerateOn.isAdmissibleOn (hμ : IsNondegenerateOn X K μ)
    {ψ : Cn m → ℝ} (hψ : Continuous ψ) (k : ℕ) : IsAdmissibleOn X μ ψ k := by
  sorry

/-- Admissibility for the auxiliary measure. The weight need not be continuous. -/
theorem IsCover.isAdmissibleOn_refMeasure (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) {ψ : Cn m → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable ψ lam) (hm' : AEStronglyMeasurable ψ μ)
    (hψ : ∀ y ∈ X, logWeight y - C ≤ ψ y) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IsAdmissibleOn X (refMeasure π lam μ c) ψ k := by
  sorry

/-- Uniform tightness of the Bergman measures. -/
theorem IsCover.exists_tightness_refMeasure (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (C₁ : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ A : ℝ, 1 ≤ A → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∀ ψ : Cn m → ℝ, IsSmoothPsh ψ → (∀ y, logWeight y - C₁ ≤ ψ y) →
        (∀ y ∈ goodPart X π D, ψ y ≤ C₁ * logWeight y + C₁) →
        ∀ e, IsONBOn X (refMeasure π lam μ c) ψ k e →
          (polyDim X k : ℝ)⁻¹ * ∫ y in {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}ᶜ,
            bergmanOn ψ k e y ∂refMeasure π lam μ c ≤ C' / √A := by
  sorry

/-- The mass of the Monge–Ampère measures at the ends of the good part is uniformly small. -/
theorem IsCover.exists_le_setIntegral_liftDensity (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (C₁ : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ A : ℝ, 1 ≤ A → ∀ ψ : Cn m → ℝ, IsSmoothPsh ψ →
      (∀ y, logWeight y - C₁ ≤ ψ y) → HasLogGrowth 1 ψ →
      (∀ y ∈ goodPart X π D, ψ y ≤ logWeight y + C₁) →
        d * (1 - C' / √A) ≤
          ∫ y in {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}, liftDensity X π ψ y ∂lam := by
  sorry

/-- **Upper bound for the Bergman measures** (6.3(b)). -/
theorem IsCover.eventually_integral_bergmanOn_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ)
    (hlow : ∃ C : ℝ, ∀ y, logWeight y - C ≤ ψ y) {L : ℝ} (hg : HasLogGrowth L ψ) {ε : ℝ}
    (hε : 0 < ε) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc' : ∀ k, c k ≤ Real.exp (-(ε * k)))
    {f : Cn m → ℝ} {B : ℝ} (hm : AEStronglyMeasurable f lam) (hm' : AEStronglyMeasurable f μ)
    (h0 : ∀ y ∈ goodPart X π D ∪ K, 0 ≤ f y) (hB : ∀ y ∈ goodPart X π D ∪ K, f y ≤ B) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ e, IsONBOn X (refMeasure π lam μ (c k)) ψ k e →
      (polyDim X k : ℝ)⁻¹ * ∫ y, f y * bergmanOn ψ k e y ∂refMeasure π lam μ (c k) ≤
        (d : ℝ)⁻¹ * ∫ y, f y * liftDensity X π ψ y ∂lam + δ := by
  sorry

/-- **Lower bound for the Bergman measures** (6.3(c)). -/
theorem IsCover.eventually_le_integral_bergmanOn (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) {ψ : Cn m → ℝ} (hψ : IsSmoothPsh ψ)
    (hlow : ∃ C : ℝ, ∀ y, logWeight y - C ≤ ψ y) {L : ℝ} (hL : 0 ≤ L) (hg : HasLogGrowth L ψ)
    {ε : ℝ} (hε : 0 < ε) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc' : ∀ k, c k ≤ Real.exp (-(ε * k))) {f : Cn m → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable f lam) (hm' : AEStronglyMeasurable f μ)
    (h0 : ∀ y ∈ goodPart X π D ∪ K, 0 ≤ f y) (hB : ∀ y ∈ goodPart X π D ∪ K, f y ≤ B) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ e, IsONBOn X (refMeasure π lam μ (c k)) ψ k e →
      (d : ℝ)⁻¹ * ∫ y, f y * liftDensity X π ψ y ∂lam - B * (L ^ n - 1) - δ ≤
        (polyDim X k : ℝ)⁻¹ * ∫ y, f y * bergmanOn ψ k e y ∂refMeasure π lam μ (c k) := by
  sorry

end Pluripotential
