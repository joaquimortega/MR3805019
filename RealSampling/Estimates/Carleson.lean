/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Estimates.Kernel

/-!
# Carleson measures and the Plancherel–Pólya inequality

Proposition 12 and Corollary 13 of the paper. See `blueprint/M11_Discrete.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The sufficiency in Proposition 12, for all the exponents `1 ≤ q < ∞`. -/
theorem exists_lintegral_rpow_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ A : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ (ν : Measure M) (B : ℝ≥0),
      (∀ x, ν (ball x (1 / k)) ≤ B * ((k : ℝ≥0∞) ^ n)⁻¹) → ∀ q : ℝ, 1 ≤ q → ∀ f ∈ polySpace M k,
        ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂ν ≤
          A ^ q * B * ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂vol n M := by
  sorry

/-- **Proposition 12**: the characterization of the sequences of Carleson measures. -/
theorem proposition12 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (ν : ℕ → Measure M) :
    IsCarlesonSeq n M ν ↔
      ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x, ν k (ball x (1 / k)) ≤ C * ((k : ℝ≥0∞) ^ n)⁻¹ := by
  sorry

/-- A sequence of finite sets is a finite union of uniformly separated sequences if and only if
the number of points in the balls of radius `1 / k` is bounded. -/
theorem exists_union_iff (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) (Λ : ℕ → Finset M) :
    (∃ (N : ℕ) (L : Fin N → ℕ → Finset M), (∀ i, UniformlySeparated (L i)) ∧
        ∀ k : ℕ, 1 ≤ k → (Λ k : Set M) = ⋃ i, (L i k : Set M)) ↔
      ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ x, {a | a ∈ Λ k ∧ dist a x < 1 / k}.ncard ≤ C := by
  sorry

/-- **Corollary 13**, the Plancherel–Pólya inequality. -/
theorem corollary13 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (Λ : ℕ → Finset M) :
    (∃ (N : ℕ) (L : Fin N → ℕ → Finset M), (∀ i, UniformlySeparated (L i)) ∧
        ∀ k : ℕ, 1 ≤ k → (Λ k : Set M) = ⋃ i, (L i k : Set M)) ↔
      ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
        ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, f a ^ 2 ≤ C * ∫ x, f x ^ 2 ∂vol n M := by
  sorry

end RealSampling
