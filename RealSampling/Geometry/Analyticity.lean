/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs

/-!
# Smooth functions that satisfy a polynomial relation are analytic

See `blueprint/M07_Geometry.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ}

/-- The one-dimensional case. -/
theorem analyticAt_of_relation_one {h : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {a : ℝ} (ha : a ∈ U)
    (hh : ContDiffOn ℝ ∞ h U) {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0)
    (hrel : ∀ x ∈ U, (P.map (Polynomial.evalRingHom x)).eval (h x) = 0) : AnalyticAt ℝ h a := by
  sorry

/-- A smooth function on an open set of `ℝⁿ` that satisfies a nontrivial polynomial relation is
real analytic. -/
theorem analyticOnNhd_of_relation {h : Rn n → ℝ} {U : Set (Rn n)} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) {P : Polynomial (MvPolynomial (Fin n) ℝ)} (hP : P ≠ 0)
    (hrel : ∀ x ∈ U, (P.map (MvPolynomial.eval fun i ↦ x i)).eval (h x) = 0) :
    AnalyticOnNhd ℝ h U := by
  sorry

end RealSampling
