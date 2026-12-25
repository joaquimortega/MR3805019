/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.BernsteinWalsh
public import Pluripotential.Variety.Gram

/-!
# The Bergman measures on a variety do not lose mass at the ends of the good part

The mass of the Bergman measures where the exhaustion function is greater than `A` is `O(A^{-1/2})`,
with a constant that depends only on a few bounds of the measure and of the weight. The proof is
Jensen's inequality for the multiples of a power of the polynomial `D`. See
`blueprint/M18_Varieties.md`, section 5.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- **Tightness.** -/
theorem IsCover.exists_tightness (hX : IsCover X π D d) {a : Cn n} {r : ℝ} (hr : 0 < r)
    (hD : ∀ w ∈ closedBall a r, polyEval D w ≠ 0) (C₁ : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ A : ℝ, 1 ≤ A → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ρ : Measure (Cn m)) (ψ : Cn m → ℝ), Measurable ψ → IsFiniteMeasure ρ → ρ.real univ ≤ C₁ →
        (∀ y, logWeight y - C₁ ≤ ψ y) → IsAdmissibleOn X ρ ψ k →
        (∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → ∀ y ∈ goodPart X π D,
          π y ∈ closedBall a r → ‖polyEval p y‖ ^ 2 ≤
            Real.exp (C₁ * k) * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂ρ) →
        ∀ e, IsONBOn X ρ ψ k e →
          (polyDim X k : ℝ)⁻¹ * ∫ y in {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}ᶜ,
            bergmanOn ψ k e y ∂ρ ≤ C' / √A := by
  sorry

end Pluripotential
