/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Equilibrium

/-!
# The lower bound of the extremal function

An explicit function of the Lelong class that is comparable to `|Im z|` near `M`: the lower bound
in (2.3). See `blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)}

/-- The imaginary part of a vector of `ℂᵐ`. -/
def imPart (z : Cn m) : Rn m := WithLp.toLp 2 fun i ↦ (z i).im

theorem exists_isLelong_ge (hM : Bornology.IsBounded M) :
    ∃ u : Cn m → ℝ, IsLelong u ∧ (∀ x ∈ M, u (toCn x) = 0) ∧
      ∀ R : ℝ, ∃ c > (0 : ℝ), ∀ z : Cn m, ‖z‖ ≤ R → c * ‖imPart z‖ ≤ u z := by
  sorry

end RealSampling
