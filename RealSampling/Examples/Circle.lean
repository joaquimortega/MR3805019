/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Equilibrium
public import RealSampling.Algebra.PolySpace

/-!
# The circle

Example 6 of the paper: on the circle, `H_k(M)` is the space of trigonometric polynomials of
degree at most `k`, and the complexification is parametrized by `ℂ*`. See
`blueprint/M15_Examples.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- The unit circle of `ℝ²`. -/
def circle : Set (Rn 2) := {x | x 0 ^ 2 + x 1 ^ 2 = 1}

/-- The point of the circle with angle `θ`. -/
def circlePoint (θ : ℝ) : circle := ⟨!₂[Real.cos θ, Real.sin θ], by simp [circle]⟩

/-- **Example 6**: the functions of `H_k(M)` are the trigonometric polynomials of degree at most
`k`. -/
theorem mem_polySpace_circle_iff (k : ℕ) (f : circle → ℝ) :
    f ∈ polySpace circle k ↔ ∃ a b : ℕ → ℝ, ∀ θ : ℝ, f (circlePoint θ) =
      ∑ j ∈ Finset.range (k + 1), (a j * Real.cos (j * θ) + b j * Real.sin (j * θ)) := by
  sorry

/-- **Example 6**: `τ ↦ ((τ + τ⁻¹) / 2, (τ - τ⁻¹) / 2i)` maps `ℂ*` onto the complexification of
the circle, one to one, and the points of the circle correspond to `|τ| = 1`. -/
theorem bijOn_complexification_circle :
    BijOn (fun τ : ℂ ↦ (!₂[(τ + τ⁻¹) / 2, (τ - τ⁻¹) / (2 * Complex.I)] : Cn 2)) {τ | τ ≠ 0}
        (complexification circle) ∧
      ∀ τ : ℂ, τ ≠ 0 → (‖τ‖ = 1 ↔
        (!₂[(τ + τ⁻¹) / 2, (τ - τ⁻¹) / (2 * Complex.I)] : Cn 2) ∈ toCn '' circle) := by
  sorry

end RealSampling
