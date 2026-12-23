/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Estimates.Bernstein
public import RealSampling.Estimates.Peak
public import RealSampling.Hilbert.OffDiagonal

/-!
# The kernel of a compact submanifold with a volume form

The estimates (1.4) of Theorem 2 and their consequences. See `blueprint/M09_Estimates.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)} {μ : Measure M} {K : ℕ → M → M → ℝ}

theorem weightedMeasure_zero (μ : Measure M) (k : ℕ) :
    weightedMeasure μ (fun _ ↦ 0) k = μ := by
  sorry

theorem IsVolumeForm.exists_integral_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hμ : IsVolumeForm n M μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : M → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      ∫ x, f x ∂μ ≤ C * ∫ x, f x ∂vol n M ∧ ∫ x, f x ∂vol n M ≤ C * ∫ x, f x ∂μ := by
  sorry

theorem IsVolumeForm.isWeightedMeasure (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hμ : IsVolumeForm n M μ) : IsWeightedMeasure M μ fun _ ↦ 0 := by
  sorry

theorem IsVolumeForm.support_eq (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (hμ : IsVolumeForm n M μ) : μ.support = univ := by
  sorry

/-- **Theorem 2**, the estimates (1.4): `kⁿ / C ≤ K_k(x, x) ≤ C kⁿ`. -/
theorem IsVolumeForm.exists_kernel_bounds (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ)
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x,
      C⁻¹ * (k : ℝ) ^ n ≤ K k x x ∧ K k x x ≤ C * (k : ℝ) ^ n := by
  sorry

theorem IsVolumeForm.bernsteinMarkov (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ)
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K) : BernsteinMarkov μ (fun _ ↦ 0) K := by
  sorry

theorem IsVolumeForm.moderateGrowth (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ)
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K) : ModerateGrowth μ K := by
  sorry

/-- `N_k` is comparable to `kⁿ`. -/
theorem exists_dimPoly_bounds (hM : IsCompact M) (hne : M.Nonempty) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      C⁻¹ * (k : ℝ) ^ n ≤ dimPoly M k ∧ (dimPoly M k : ℝ) ≤ C * (k : ℝ) ^ n := by
  sorry

/-- The estimates (2.4): a weak limit of the Bergman measures is comparable to the volume of `M`.
-/
theorem IsVolumeForm.exists_limit_bounds (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ)
    (hK : IsPolyKernel M μ (fun _ ↦ 0) K) {μeq : Measure M} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence M μ (fun _ ↦ 0) K μeq) :
    ∃ D : ℝ≥0, 0 < D ∧ μeq ≤ D • vol n M ∧ vol n M ≤ D • μeq := by
  sorry

end RealSampling
