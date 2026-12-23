/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Estimates.Carleson

/-!
# Separation of sampling and interpolating sequences

Propositions 14 and 15 of the paper. See `blueprint/M11_Discrete.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)} {μ : Measure M} {K : ℕ → M → M → ℝ} {Λ : ℕ → Finset M}

/-- **Proposition 14**: a sampling sequence contains a uniformly separated sampling sequence. -/
theorem proposition14 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ) (hK : IsPolyKernel M μ (fun _ ↦ 0) K)
    (hΛ : IsSampling M μ (fun _ ↦ 0) K Λ) :
    ∃ Λ' : ℕ → Finset M, (∀ k, Λ' k ⊆ Λ k) ∧ UniformlySeparated Λ' ∧
      IsSampling M μ (fun _ ↦ 0) K Λ' := by
  sorry

/-- **Proposition 15**: an interpolating sequence is uniformly separated. -/
theorem proposition15 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ) (hK : IsPolyKernel M μ (fun _ ↦ 0) K)
    (hΛ : IsInterpolating M μ (fun _ ↦ 0) K Λ) : UniformlySeparated Λ := by
  sorry

/-- The Plancherel–Pólya inequality in degree `k + 1` for an interpolating sequence, which is used
in the proof of Theorem 5. -/
theorem IsInterpolating.exists_sum_le_succ (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ) (hK : IsPolyKernel M μ (fun _ ↦ 0) K)
    (hΛ : IsInterpolating M μ (fun _ ↦ 0) K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M (k + 1),
      ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ C * ∫ x, f x ^ 2 ∂weightedMeasure μ (fun _ ↦ 0) k := by
  sorry

end RealSampling
