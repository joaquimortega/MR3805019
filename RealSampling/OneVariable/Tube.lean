/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit

/-!
# The tube estimate in one variable

A function with exponential bounds in a disc is controlled in the strip `|Im z| < a / k` by its
values on the real line. It replaces the theorems of Demailly and of Guillemin and Stenzel. See
`blueprint/M06_OneVariable.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- Bernstein's inequality in `L^q` for trigonometric polynomials of degree `N`, on horizontal
lines: `‖T(· + i b)‖_q ≤ e^{N |b|} ‖T‖_q`. The polynomial is `T(θ) = e^{-iNθ} P(e^{iθ})`. -/
theorem integral_norm_trigPoly_rpow_le {N : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ 2 * N)
    {T : ℂ → ℂ}
    (hT : ∀ θ, T θ = Complex.exp (-(N * θ * Complex.I)) * P.eval (Complex.exp (θ * Complex.I)))
    {q : ℝ} (hq : 1 ≤ q) (b : ℝ) :
    ∫ a in -Real.pi..Real.pi, ‖T (a + b * Complex.I)‖ ^ q ≤
      Real.exp (q * N * |b|) * ∫ a in -Real.pi..Real.pi, ‖T a‖ ^ q := by
  sorry

/-- **The tube estimate in one variable.** Let `f` be holomorphic near the closed unit disc with
`|f| ≤ E ^ k I` there. Then the integral of `|f| ^ q` in the strip `|x| < 1/2`, `|y| < a/k` is at
most `(C ^ q / k) (∫_{-1}^1 |f| ^ q + I ^ q)`. -/
theorem exists_setIntegral_tube_le {E a : ℝ} (hE : 1 ≤ E) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 1 ≤ q → ∀ (f : ℂ → ℂ) (I : ℝ), 0 ≤ I →
      AnalyticOnNhd ℂ f (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ E ^ k * I) →
      ∫ z in {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2 ∧ |z.im| < a / k}, ‖f z‖ ^ q ≤
        C ^ q / k * ((∫ t in (-1 : ℝ)..1, ‖f t‖ ^ q) + I ^ q) := by
  sorry

end RealSampling
