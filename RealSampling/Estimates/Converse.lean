/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Geometry.Volume

/-!
# A submanifold with a Bernstein inequality is algebraic

Theorem 11 of the paper. See `blueprint/M10_Converse.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The Poincaré inequality on a cube, for continuously differentiable functions. -/
theorem integral_sub_average_rpow_le {F : Rn n → ℝ} {a : Rn n} {s : ℝ} (hs : 0 < s)
    (hF : ∃ V : Set (Rn n), IsOpen V ∧ {u | ∀ i, |u i - a i| ≤ s} ⊆ V ∧ ContDiffOn ℝ 1 F V)
    {q : ℝ} (hq : 1 ≤ q) :
    ∫ u in {u : Rn n | ∀ i, |u i - a i| ≤ s},
        |F u - ⨍ v in {v : Rn n | ∀ i, |v i - a i| ≤ s}, F v| ^ q ≤
      2 ^ n * (2 * √n * s) ^ q *
        ∫ u in {u : Rn n | ∀ i, |u i - a i| ≤ s}, ‖fderiv ℝ F u‖ ^ q := by
  sorry

/-- **Theorem 11**: a compact submanifold with a Bernstein inequality in some `L^q`, `1 ≤ q ≤ ∞`,
is algebraic. -/
theorem theorem11 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (h : BernsteinInequality n M q) : HasAlgebraicDimLE n M := by
  sorry

end RealSampling
