/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Geometry.Volume
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic

/-!
# A submanifold with a Bernstein inequality is algebraic

Theorem 11 of the paper. See `blueprint/M10_Converse.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- **Theorem 11**: a compact submanifold with a Bernstein inequality in some `L^q`, `1 ≤ q ≤ ∞`,
is algebraic. -/
theorem theorem11 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (h : BernsteinInequality n M q) : HasAlgebraicDimLE n M := by
  sorry

end RealSampling
