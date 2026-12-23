/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Algebra.HilbertFunction

/-!
# An oval of an elliptic curve

The bounded component of `y² = x³ - x` is a compact submanifold contained in an algebraic curve,
so it satisfies the Bernstein inequality, but it is not the set of zeros of polynomials. This
shows that in Theorem 3 "algebraic" cannot mean "set of zeros of polynomials". See
`blueprint/M15_Examples.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- The bounded component of the real elliptic curve `y² = x³ - x`. -/
def oval : Set (Rn 2) := {x | x 1 ^ 2 = x 0 ^ 3 - x 0 ∧ x 0 ≤ 0}

theorem isCompact_oval : IsCompact oval := by
  sorry

theorem isSmoothSubmanifold_oval : IsSmoothSubmanifold 1 oval := by
  sorry

theorem hasAlgebraicDimLE_oval : HasAlgebraicDimLE 1 oval := by
  sorry

theorem not_isAlgebraicSet_oval : ¬ IsAlgebraicSet oval := by
  sorry

end RealSampling
