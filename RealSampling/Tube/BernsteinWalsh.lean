/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.OneVariable.Doubling
public import RealSampling.Geometry.Volume

/-!
# The Bernstein–Walsh inequality

A polynomial of degree `k` on `M` is at most `C ^ k ∫_M |p|` in a fixed neighbourhood of `M` in
its complexification. See `blueprint/M08_Tube.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- A holomorphic function in the unit polydisc that satisfies a polynomial relation of degree at
most `J k` in the variables is bounded, in a smaller polydisc, by its integral on the real cube.
-/
theorem exists_norm_le_of_relation (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ J : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ F : Cn n → ℂ,
      AnalyticOnNhd ℂ F (polydisc n 1) →
      (∃ A : Polynomial (MvPolynomial (Fin n) ℂ), A ≠ 0 ∧ (∀ j, (A.coeff j).totalDegree ≤ J * k) ∧
        ∀ z ∈ polydisc n 1, (A.map (MvPolynomial.eval fun i ↦ z i)).eval (F z) = 0) →
      ∀ z ∈ polydisc n r, ‖F z‖ ≤ C ^ k * ∫ u in cube n r, ‖F (toCn u)‖ := by
  sorry

/-- **The Bernstein–Walsh inequality** with the norm of `L¹(M)`, in every complex chart. -/
theorem exists_norm_chart_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : Rn m) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
        IsComplexChart M a ρ P g G → ∀ k : ℕ, 1 ≤ k →
          ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
          ∀ z ∈ polydisc n (θ * ρ), ‖cEval p (G z)‖ ≤ C ^ k * ∫ x, |polyFun M p x| ∂vol n M := by
  sorry

end RealSampling
