/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Tube.Complexification
public import RealSampling.Extremal.LowerBound

/-!
# The upper bound of the extremal function

Functions of the Lelong class are approximated by logarithms of polynomials (Siciak), with
Hörmander's theorem; with the Bernstein–Walsh inequality they are uniformly bounded near `M`, and
the upper bound in (2.3) follows from the maximum principle in one variable. See
`blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- **Siciak**: if every polynomial satisfies a Bernstein–Walsh inequality at the point `z` with
respect to the compact set `M`, then the functions of the Lelong class that are nonpositive on `M`
are bounded at `z`. -/
theorem IsLelong.le_of_bernsteinWalsh (hM : IsCompact M) {D : ℝ} (hD : 1 ≤ D) {z : Cn m}
    (hz : ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → ∀ B : ℝ,
      (∀ x ∈ M, ‖MvPolynomial.eval (fun i ↦ (x i : ℂ)) p‖ ≤ B) →
        ‖MvPolynomial.eval (fun i ↦ z i) p‖ ≤ D ^ k * B)
    {u : Cn m → ℝ} (hu : IsLelong u) (h0 : ∀ x ∈ M, u (toCn x) ≤ 0) : u z ≤ 2 * Real.log D := by
  sorry

/-- A subharmonic function in the unit disc that is at most `B` and is nonpositive on the real
diameter is at most `C B |Im z|`. -/
theorem exists_subharmonic_le_mul_im :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℂ → ℝ) (B : ℝ), 0 ≤ B → UpperSemicontinuousOn v (closedBall 0 1) →
      BddBelow (v '' closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ r > (0 : ℝ), closedBall z r ⊆ ball 0 1 →
        v z ≤ (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, v (z + r * Complex.exp (θ * Complex.I))) →
      (∀ z ∈ closedBall (0 : ℂ) 1, v z ≤ B) → (∀ t : ℝ, |t| ≤ 1 → v t ≤ 0) →
      ∀ z ∈ closedBall (0 : ℂ) (1 / 2), v z ≤ C * B * |z.im| := by
  sorry

/-- **Proposition 7**, the estimates (2.3): the extremal function `v_M` is comparable to `|Im z|`
in a neighbourhood of `M` in its complexification. -/
theorem proposition7 (hM : IsCompact M) (h : IsNonsingularVariety n M) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ z ∈ complexTube M r,
      BddAbove ((fun u ↦ u z) '' lelongBelow (univ : Set M) fun _ ↦ 0) ∧
        C⁻¹ * ‖imPart z‖ ≤ extremal (univ : Set M) (fun _ ↦ 0) z ∧
        extremal (univ : Set M) (fun _ ↦ 0) z ≤ C * ‖imPart z‖ := by
  sorry

end RealSampling
