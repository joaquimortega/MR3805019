/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit

/-!
# Jackson kernels

Powers of Fejér kernels, which are used as peak functions. See `blueprint/M06_OneVariable.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- For every `N` there are trigonometric polynomials `J` of degree at most `k`, even, with `J(0)
= 1` and `0 ≤ J(θ) ≤ C (1 + k |θ|)^{-2N}` for `|θ| ≤ π`. They are polynomials in `cos θ`. -/
theorem exists_jackson (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ Q : Polynomial ℝ, Q.natDegree ≤ k ∧ Q.eval 1 = 1 ∧
      ∀ θ : ℝ, 0 ≤ Q.eval (Real.cos θ) ∧ Q.eval (Real.cos θ) ≤ 1 ∧
        (|θ| ≤ Real.pi → Q.eval (Real.cos θ) ≤ C * ((1 + k * |θ|) ^ (2 * N))⁻¹) := by
  sorry

/-- Polynomial peak functions on `[0, 1]`: `Q(0) = 1`, `0 ≤ Q(t) ≤ C (1 + k √t)^{-2N}`, and `Q(t)
≥ 1/2` for `√t ≤ c / k`. -/
theorem exists_peak (N : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∃ Q : Polynomial ℝ, Q.natDegree ≤ k ∧ Q.eval 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Q.eval t ∧ Q.eval t ≤ C * ((1 + k * √t) ^ (2 * N))⁻¹ ∧
        (√t ≤ c / k → 1 / 2 ≤ Q.eval t) := by
  sorry

end RealSampling
