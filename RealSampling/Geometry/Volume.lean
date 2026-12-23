/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Geometry.Charts
public import RealSampling.Hilbert.Kernel

/-!
# The volume of a compact submanifold

See `blueprint/M07_Geometry.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The volume in a chart is comparable to Lebesgue measure: upper bound. -/
theorem exists_lintegral_le_chart (m n : ℕ) :
    ∃ C : ℝ≥0, ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r}, F y ∂vol n M ≤ C * ∫⁻ u in cube n r, F (g u) := by
  sorry

/-- The volume in a chart is comparable to Lebesgue measure: lower bound. -/
theorem exists_lintegral_chart_le (m n : ℕ) :
    ∃ C : ℝ≥0, ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ S ⊆ cube n ρ, MeasurableSet S → ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ u in S, F (g u) ≤ C * ∫⁻ y in {y : M | (y : Rn m) ∈ g '' S}, F y ∂vol n M := by
  sorry

theorem isFiniteMeasure_vol (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    IsFiniteMeasure (vol n M) := by
  sorry

/-- The volume of a ball is at most `C rⁿ`. -/
theorem exists_vol_ball_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : M) (r : ℝ), 0 < r → (vol n M).real (closedBall x r) ≤ C * r ^ n := by
  sorry

/-- The volume of a ball of radius at most `1` is at least `c rⁿ`. -/
theorem exists_le_vol_ball (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : M) (r : ℝ), 0 < r → r ≤ 1 → c * r ^ n ≤ (vol n M).real (ball x r) := by
  sorry

/-- A function of `H_k(M)` that vanishes almost everywhere is zero. -/
theorem isL2Space_vol (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) (k : ℕ) :
    IsL2Space (polySpace M k) (vol n M) := by
  sorry

end RealSampling
