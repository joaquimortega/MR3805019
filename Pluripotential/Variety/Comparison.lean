/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Comparison
public import Pluripotential.Variety.Bergman
public import Pluripotential.Variety.Envelope

/-!
# Comparison of Bergman measures on a variety

The Monge–Ampère measures of an increasing sequence do not see, in the limit, the difference with the
envelope (`IsCover.tendsto_integral_envelope_sub`); and the Bergman measures of `(μ, φ)` are compared
with those of the auxiliary measures for smooth weights (`IsCover.eventually_integral_sub_le`). See
`blueprint/M18_Varieties.md`, sections 7 and 9.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

variable {K : Set (Cn m)} {φ : Cn m → ℝ} {μ lam ν : Measure (Cn m)}

/-- **Increasing sequences.** The Monge–Ampère measures of an increasing sequence that converges to
the envelope almost everywhere do not see the difference with the envelope in the limit. -/
theorem IsCover.tendsto_integral_envelope_sub (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ)
    {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ) (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) :
    Tendsto (fun j ↦ ∫ y, (envelope K φ y - v j y) * liftDensity X π (v j) y ∂lam)
      atTop (𝓝 0) := by
  sorry

/-- **The comparison** (S1)-(S4): the Bergman measures of `(μ, φ)` are compared with those of the
auxiliary measures for the smooth weights `v` and `v + t h`. -/
theorem IsCover.eventually_integral_sub_le (hX : IsCover X π D d)
    (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) {v h : Cn m → ℝ} (hv : v ∈ smoothClass K φ)
    (hh : IsSmoothPsh h) {B R : ℝ} (hhB : HasLogGrowth B h) (hR : ∀ y, -R ≤ h y) {t ε η : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      ∀ e₁, IsONBOn X (refMeasure π lam μ (Real.exp (-(ε * k)))) v k e₁ →
      ∀ e₂, IsONBOn X (refMeasure π lam μ (Real.exp (-(ε * k)))) (fun y ↦ v y + t * h y) k e₂ →
        (polyDim X k : ℝ)⁻¹ * (∫ y, h y * bergmanOn (fun x ↦ v x + t * h x) k e₂ y
            ∂refMeasure π lam μ (Real.exp (-(ε * k)))) -
          t⁻¹ * ((polyDim X k : ℝ)⁻¹ * ∫ y, (envelope K φ y - v y) * bergmanOn v k e₁ y
            ∂refMeasure π lam μ (Real.exp (-(ε * k)))) - 2 * ε / t - η ≤
        (polyDim X k : ℝ)⁻¹ * ∫ y, h y * bergmanOn φ k (e k) y ∂μ := by
  sorry

end Pluripotential
