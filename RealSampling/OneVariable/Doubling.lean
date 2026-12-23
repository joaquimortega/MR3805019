/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit

/-!
# Holomorphic functions that take every value a bounded number of times

The growth of a holomorphic function in a disc in terms of the number of times that it takes each
value (Cartan's identity). It replaces Sadullaev's theorem. See `blueprint/M06_OneVariable.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- **Doubling.** Let `f` be holomorphic near the closed disc of radius `R`, `|f| ≤ m` in the disc
of radius `r < R`, and suppose that, except for finitely many values `c`, the function `f - c` has
at most `p` zeros in the closed disc of radius `R`, with multiplicity. Then `|f| ≤ 2 m (R / r) ^
(3 p)` in the disc of radius `R / 2`. -/
theorem norm_le_of_card_zeros_le {f : ℂ → ℂ} {r R m : ℝ} (hr : 0 < r) (hrR : r < R) (hm : 0 < m)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hfm : ∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ m) {p : ℕ}
    {S : Set ℂ} (hS : S.Finite)
    (hp : ∀ c ∉ S, ∑ᶠ z, MeromorphicOn.divisor (fun z ↦ f z - c) (closedBall 0 R) z ≤ p)
    {z : ℂ} (hz : ‖z‖ ≤ R / 2) : ‖f z‖ ≤ 2 * m * (R / r) ^ (3 * p) := by
  sorry

/-- A polynomial relation `A(z, f(z)) = 0`, of degree at most `p` in `z`, bounds the number of
times that `f` takes a value. -/
theorem exists_finite_forall_divisor_le {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) {A : Polynomial (Polynomial ℂ)} (hA : A ≠ 0) {p : ℕ}
    (hp : ∀ j, (A.coeff j).natDegree ≤ p)
    (hrel : ∀ z ∈ closedBall (0 : ℂ) R, (A.map (Polynomial.evalRingHom z)).eval (f z) = 0) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ c ∉ S,
      ∑ᶠ z, MeromorphicOn.divisor (fun z ↦ f z - c) (closedBall 0 R) z ≤ p := by
  sorry

/-- A polynomial of degree at most `N` on a complex disc, in terms of its integral on an interval.
-/
theorem exists_norm_eval_le_mul_integral :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ Q : Polynomial ℂ, Q.natDegree ≤ N → ∀ r > (0 : ℝ),
      ∀ z ∈ closedBall (0 : ℂ) r,
        ‖Q.eval z‖ ≤ C ^ N * (r⁻¹ * ∫ t in -r..r, ‖Q.eval (t : ℂ)‖) := by
  sorry

/-- There is a radius `r` such that a function that satisfies a doubling inequality between the
discs of radius `r` and `1`, with constant `D ^ k`, is bounded in the disc of radius `r` by its
integral on the interval `(-r, r)`. -/
theorem exists_radius_norm_le_mul_integral :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (closedBall 0 1) →
      (∀ B : ℝ, (∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ B) →
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ D ^ k * B) →
      ∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ C ^ k * ∫ t in -r..r, ‖f t‖ := by
  sorry

end RealSampling
