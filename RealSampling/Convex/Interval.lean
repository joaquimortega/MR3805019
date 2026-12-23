/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.OneVariable.Jackson

/-!
# The Christoffel function of an interval

Upper and lower bounds for the kernel of the polynomials of degree `k` on `[-1, 1]` with Lebesgue
measure, which the paper quotes from Nevai. See `blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- Upper bound. Both `k / √(1 - t²)` and `k²` bound the kernel. -/
theorem exists_sq_eval_le_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : Polynomial ℝ, p.natDegree ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      √(1 - t ^ 2) * p.eval t ^ 2 ≤ C * k * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 ∧
        p.eval t ^ 2 ≤ C * (k : ℝ) ^ 2 * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 := by
  sorry

/-- Lower bound: for every `t` there is a polynomial with `p(t) = 1` and small norm. -/
theorem exists_peak_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1, ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧
      p.eval t = 1 ∧
        ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 ≤ C * (√(1 - t ^ 2) / k + 1 / (k : ℝ) ^ 2) := by
  sorry

end RealSampling
