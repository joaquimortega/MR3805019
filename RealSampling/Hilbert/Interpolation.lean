/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Hilbert.OffDiagonal
public import RealSampling.Hilbert.Transport
public import RealSampling.Equilibrium

/-!
# Necessary condition for interpolation

Theorem 5 of the paper: the proof of the paper, from the Plancherel–Pólya inequality in degree `k
+ 1`, and a version for all weighted measures. See `blueprint/M05_Interpolation.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)} {μ : Measure M} {φ : M → ℝ} {K : ℕ → M → M → ℝ}
  {Λ : ℕ → Finset M}

theorem IsInterpolating.card_le (hμ : IsWeightedMeasure M μ φ)
    (hΛ : IsInterpolating M μ φ K Λ) (hK : IsPolyKernel M μ φ K) {k : ℕ} (hk : 1 ≤ k) :
    (Λ k).card ≤ dimPoly M k := by
  sorry

/-- The Plancherel–Pólya inequality (3.2). -/
theorem IsInterpolating.exists_sum_le (hμ : IsWeightedMeasure M μ φ)
    (hΛ : IsInterpolating M μ φ K Λ) (hK : IsPolyKernel M μ φ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
      ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ C * ∫ x, f x ^ 2 ∂weightedMeasure μ φ k := by
  sorry

/-- The estimate in the proof of Theorem 5, with the hypothesis that the paper obtains from
Corollary 13: the Plancherel–Pólya inequality holds also in degree `k + 1`. -/
theorem IsInterpolating.exists_abs_le_of_bessel (hμ : IsWeightedMeasure M μ φ)
    (hK : IsPolyKernel M μ φ K) (hΛ : IsInterpolating M μ φ K Λ)
    (hB : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M (k + 1),
      ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ C * ∫ x, f x ^ 2 ∂weightedMeasure μ φ k) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ κ : M → ℝ, (∀ x, 0 ≤ κ x ∧ κ x ≤ K k x x) ∧
      Integrable κ (weightedMeasure μ φ k) ∧ ∀ (f : M → ℝ) (L : ℝ≥0), LipschitzWith L f →
        |(dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ k, f a -
            (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * κ x ∂weightedMeasure μ φ k| ≤ C * L / √k := by
  sorry

/-- The same estimate for every weighted measure, for bounded Lipschitz functions. -/
theorem IsInterpolating.exists_abs_le (hμ : IsWeightedMeasure M μ φ)
    (hK : IsPolyKernel M μ φ K) (hΛ : IsInterpolating M μ φ K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 2 ≤ k → ∃ κ : M → ℝ, (∀ x, 0 ≤ κ x ∧ κ x ≤ K k x x) ∧
      Integrable κ (weightedMeasure μ φ k) ∧ ∀ (f : M → ℝ) (L B : ℝ≥0), LipschitzWith L f →
        (∀ x, |f x| ≤ B) →
        |(dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ k, f a -
            (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * κ x ∂weightedMeasure μ φ k| ≤ C * (L + B) / √k := by
  sorry

/-- **Theorem 5**, for a weak limit of the Bergman measures, from the estimate of the transport
plan. -/
theorem limsupLE_of_abs_le (hM : IsClosed M) (hμ : IsWeightedMeasure M μ φ)
    (hK : IsPolyKernel M μ φ K) {C : ℝ}
    (h : ∀ k : ℕ, 2 ≤ k → ∃ κ : M → ℝ, (∀ x, 0 ≤ κ x ∧ κ x ≤ K k x x) ∧
      Integrable κ (weightedMeasure μ φ k) ∧ ∀ (f : M → ℝ) (L B : ℝ≥0), LipschitzWith L f →
        (∀ x, |f x| ≤ B) →
        |(dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ k, f a -
            (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * κ x ∂weightedMeasure μ φ k| ≤ C * (L + B) / √k)
    {μeq : Measure M} [IsProbabilityMeasure μeq] (hlim : BergmanConvergence M μ φ K μeq) :
    LimsupLE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) μeq := by
  sorry

end RealSampling
