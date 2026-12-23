/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.OneVariable.Tube
public import RealSampling.Tube.BernsteinWalsh

/-!
# The tube estimate

The integral of `|p| ^ q` in a tube of radius `a / k`, in a chart (Theorem 10), and its main
consequence: a majorant `S` on `M` that controls the values and the differences of `p` at
distances `1 / k`. The results of Sections 2.4 and 2.5 follow from the majorant. See
`blueprint/M08_Tube.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The tube `{x + iy : |xᵢ| < r / 2, |yᵢ| < min (r / 2) (a / k)}` in `ℂⁿ`. -/
def tube (n : ℕ) (r a : ℝ) (k : ℕ) : Set (Cn n) :=
  {z | ∀ i, |(z i).re| < r / 2 ∧ |(z i).im| < r / 2 ∧ |(z i).im| < a / k}

/-- The tube estimate for functions with exponential bounds in a polydisc. -/
theorem exists_setIntegral_tube_le_pi (n : ℕ) {E a r : ℝ} (hE : 1 ≤ E) (ha : 0 < a) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 1 ≤ q → ∀ (F : Cn n → ℂ) (I : ℝ), 0 ≤ I →
      AnalyticOnNhd ℂ F (polydisc n r) → (∀ z ∈ polydisc n r, ‖F z‖ ≤ E ^ k * I) →
      ∫ z in tube n r a k, ‖F z‖ ^ q ≤
        C ^ q * ((k : ℝ) ^ n)⁻¹ * ((∫ u in cube n r, ‖F (toCn u)‖ ^ q) + I ^ q) := by
  sorry

/-- **Theorem 10** in a chart: the integral of `|p| ^ q` in the tube of radius `a / k` is at most
`C ^ q k⁻ⁿ ∫_M |p| ^ q`. -/
theorem exists_setIntegral_tube_chart_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ b > (0 : ℝ), ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : Rn m) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
        IsComplexChart M a ρ P g G → ∀ k : ℕ, 1 ≤ k →
          ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
          ∀ q : ℝ, 1 ≤ q → ∫ z in tube n (θ * ρ) b k, ‖cEval p (G z)‖ ^ q ≤
            C ^ q * ((k : ℝ) ^ n)⁻¹ * ∫ x, |polyFun M p x| ^ q ∂vol n M := by
  sorry

/-- `S` is a majorant of `|f| ^ q` at scale `1 / k`: it controls the values of `f` and its
differences in the balls of radius `1 / k`. -/
structure IsMajorant (n : ℕ) (M : Set (Rn m)) (k : ℕ) (q C : ℝ) (f S : M → ℝ) : Prop where
  measurable : Measurable S
  nonneg : ∀ y, 0 ≤ S y
  integrable : Integrable S (vol n M)
  integral_le : ∫ y, S y ∂vol n M ≤ C ^ q * ∫ y, |f y| ^ q ∂vol n M
  value : ∀ x y, dist x y ≤ 1 / k → |f x| ^ q ≤ S y
  diff : ∀ x x' y, dist x y ≤ 1 / k → dist x' y ≤ 1 / k →
    |f x - f x'| ^ q ≤ (k * dist x x') ^ q * S y

/-- **Existence of majorants.** The constant depends only on `M`. -/
theorem exists_isMajorant (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 1 ≤ q → ∀ f ∈ polySpace M k,
      ∃ S : M → ℝ, IsMajorant n M k q C f S := by
  sorry

end RealSampling
