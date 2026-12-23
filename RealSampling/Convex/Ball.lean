/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Convex.Interval
public import RealSampling.Hilbert.Kernel
public import RealSampling.Algebra.HilbertFunction

/-!
# Comparison sets: cubes and balls

Lower bound for the kernel of a cube and upper bound for the kernel of a ball. See
`blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ}

/-- The values on the sphere of a polynomial of degree at most `k`, in terms of its norm in `L²`
of the sphere: the kernel of the sphere is constant, by invariance, and its integral is the
dimension. -/
theorem exists_sq_le_sphere (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k →
      ∀ ξ : sphere (0 : Rn n) 1, MvPolynomial.eval (fun i ↦ (ξ : Rn n) i) p ^ 2 ≤
        C * (k : ℝ) ^ (n - 1) *
          ∫ η, MvPolynomial.eval (fun i ↦ (η : Rn n) i) p ^ 2
            ∂(volume : Measure (Rn n)).toSphere := by
  sorry

/-- The upper bound for the ball of centre `a` and radius `r`, at a point at distance `d` from the
sphere. -/
theorem exists_sq_eval_le_ball (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k →
      ∀ (a : Rn n) (r : ℝ), 0 < r → ∀ x ∈ ball a r,
        √((r - dist x a) / r) * MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤
            C * (k : ℝ) ^ n * (r ^ n)⁻¹ *
              ∫ y in ball a r, MvPolynomial.eval (fun i ↦ y i) p ^ 2 ∧
          MvPolynomial.eval (fun i ↦ x i) p ^ 2 ≤ C * (k : ℝ) ^ (n + 1) * (r ^ n)⁻¹ *
              ∫ y in ball a r, MvPolynomial.eval (fun i ↦ y i) p ^ 2 := by
  sorry

/-- The lower bound for a cube of side `2R`, at a point at distance `d ≤ R` from the centre of a
face, on the axis. The face is orthogonal to the unit vector `ν` and `b` is its centre; the
polynomial is small on every subset `Ω` of the cylinder. -/
theorem exists_peak_cube (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ (b ν : Rn n), ‖ν‖ = 1 → ∀ d : ℝ, 0 ≤ d → d ≤ R →
      ∀ Ω : Set (Rn n), MeasurableSet Ω → (∀ y ∈ Ω, dist y b ≤ R ∧ inner ℝ (y - b) ν ≤ 0) →
      ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ k ∧
        MvPolynomial.eval (fun i ↦ (b - d • ν) i) p = 1 ∧
        ∫ y in Ω, MvPolynomial.eval (fun i ↦ y i) p ^ 2 ≤
          C * (√d / (k : ℝ) ^ n + 1 / (k : ℝ) ^ (n + 1)) := by
  sorry

end RealSampling
