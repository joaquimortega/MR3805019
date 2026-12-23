/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Tube.Majorant

/-!
# The Bernstein inequality and the upper bound of the kernel

Theorem 9 and the upper bound in (1.4). See `blueprint/M09_Estimates.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- **Theorem 9**: the Bernstein inequality in `L^q(M)`, `1 ≤ q ≤ ∞`. -/
theorem theorem9 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) (ha : HasAlgebraicDimLE n M)
    {q : ℝ≥0∞} (hq : 1 ≤ q) : BernsteinInequality n M q := by
  sorry

/-- The values of a polynomial in terms of its norm in `L²(M)`: the upper bound in (1.4). -/
theorem exists_sq_le_mul_integral (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k, ∀ x,
      f x ^ 2 ≤ C * (k : ℝ) ^ n * ∫ y, f y ^ 2 ∂vol n M := by
  sorry

/-- The Bernstein inequality in `L^∞` in the form of a Lipschitz estimate. -/
theorem exists_abs_sub_le_sup (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k, ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      ∀ x x', dist x x' ≤ 1 / (2 * k) → |f x - f x'| ≤ C * B * (k * dist x x') := by
  sorry

end RealSampling
