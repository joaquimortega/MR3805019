/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Comparison
public import Pluripotential.Equilibrium
public import Pluripotential.LocalConvergence
public import Pluripotential.Variety.Bergman
public import Pluripotential.Variety.Envelope

/-!
# Convergence of the Bergman measures on a variety

The theorem of Berman, Boucksom and Witt Nyström for a measure `μ` on a compact set `K` of real
points of an affine variety `X ⊆ ℂᵐ`, which may be singular or reducible (`tendsto_bergmanOn`). See
`blueprint/M18_Varieties.md`, sections 7, 8 and 9.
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

/-- **Identification of the limit in the charts.** -/
theorem IsEquilibriumOn.exists_tendsto_chart (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hl : IsLift X π D d lam) (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ)
    (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) {W : Set (Cn n)}
    {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart X W F h) {w₀ : Cn n} (hw₀ : w₀ ∈ W) :
    ∃ r > 0, ball w₀ r ⊆ W ∧ ∀ f : Cn n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ ball w₀ r →
        Tendsto (fun j ↦ ∫ w, f w * maDensity (fun x ↦ v j (F x)) w) atTop
          (𝓝 (∫ y in F '' W, f (h y) ∂ν)) := by
  sorry

/-- The limit on the good part, for test functions that are smooth on `ℂᵐ` near it. -/
theorem IsEquilibriumOn.tendsto_integral_liftDensity (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hl : IsLift X π D d lam) (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ)
    (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) {f : Cn m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : ∀ y ∈ tsupport f, polyEval D (π y) ≠ 0) :
    Tendsto (fun j ↦ ∫ y, f y * liftDensity X π (v j) y ∂lam) atTop
      (𝓝 (∫ y in goodPart X π D, f y ∂ν)) := by
  sorry

/-- The equilibrium measure has at least the mass `d` on the good part. -/
theorem IsEquilibriumOn.le_measureReal_goodPart (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) : (d : ℝ) ≤ ν.real (goodPart X π D) := by
  sorry

/-- The equilibrium measure has no mass outside the good part. -/
theorem IsEquilibriumOn.compl_goodPart_eq_zero (hν : IsEquilibriumOn n X K φ ν)
    (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) : ν (goodPart X π D)ᶜ = 0 := by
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

/-- **Theorem of Berman, Boucksom and Witt Nyström on a variety.** Let `μ` be a finite nondegenerate
measure on a compact set `K` of real points of `X`, with the Bernstein–Markov property for the
continuous weight `φ`, and let the envelope be locally bounded on `X`. Then the equilibrium measure
is carried by `K`, and the normalized Bergman measures converge to it after normalization. -/
theorem tendsto_bergmanOn (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ)
    (hKr : K ⊆ range toCn) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ)
    (hBM : HasBernsteinMarkov μ K φ) {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) (hν : IsEquilibriumOn n X K φ ν)
    (hνr : ν (range toCn)ᶜ = 0) :
    ν Kᶜ = 0 ∧ ∀ f : Cn m → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k ↦ (polyDim X k : ℝ)⁻¹ * ∫ y, f y * bergmanOn φ k (e k) y ∂μ) atTop
        (𝓝 ((ν.real univ)⁻¹ * ∫ y, f y ∂ν)) := by
  sorry

end Pluripotential
