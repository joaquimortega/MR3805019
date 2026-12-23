/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.OneVariable.Jackson
public import RealSampling.Geometry.Volume

/-!
# The lower bound of the kernel

The lower bound in (1.4), with explicit peak polynomials instead of `∂̄`-estimates. It does not
need that `M` is algebraic. See `blueprint/M09_Estimates.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- Peak polynomials on a compact submanifold. -/
theorem exists_peak_polySpace (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : M, ∃ f ∈ polySpace M k, f x = 1 ∧
      (∀ y, dist y x ≤ c / k → 1 / 2 ≤ f y) ∧ ∫ y, f y ^ 2 ∂vol n M ≤ C * ((k : ℝ) ^ n)⁻¹ := by
  sorry

end RealSampling
