/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Tube.Majorant

/-!
# The tube around `M` in its complexification

Theorem 10 and Lemma 8 of the paper, in terms of the volume of the complexification `X`. See
`blueprint/M08_Tube.md`.
The estimates in `L^q` are for `k ≥ k₀`: for small `k` the tube can contain singular points of `X`.
The polynomials are real; the estimates for complex polynomials follow, with another constant, from
`p = p₁ + i p₂`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The neighbourhood `U_r = {z ∈ X : d(z, M) < r}` of `M` in its complexification. -/
def complexTube (M : Set (Rn m)) (r : ℝ) : Set (Cn m) :=
  complexification M ∩ thickening r (toCn '' M)

/-- Near a point of `M`, the complexification of a nonsingular variety is the image of the complex
chart. -/
theorem IsNonsingularVariety.exists_complexTube_subset (hM : IsCompact M)
    (h : IsNonsingularVariety n M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
      IsComplexChart M a ρ P g G ∧ G '' polydisc n ρ ⊆ complexification M ∧
        ∃ s : ℝ, 0 < s ∧ complexification M ∩ ball (toCn a) s ⊆ G '' polydisc n ρ := by
  sorry

/-- **Theorem 10**, with the exponents `1 ≤ q < ∞` of the remark that follows it. The volume of
`X` is the Hausdorff measure of dimension `2n`. -/
theorem theorem10 (hM : IsCompact M) (h : IsNonsingularVariety n M) :
    ∃ (C : ℝ≥0) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
      ∀ q : ℝ, 1 ≤ q →
        ∫⁻ z in complexTube M (1 / k), ENNReal.ofReal (‖cEval p z‖ ^ q)
            ∂Measure.hausdorffMeasure (2 * n) ≤
          C ^ q * ((k : ℝ≥0∞) ^ n)⁻¹ * ∫⁻ x, ENNReal.ofReal (|polyFun M p x| ^ q) ∂vol n M := by
  sorry

/-- **Theorem 10**, `q = ∞`. -/
theorem theorem10_sup (hM : IsCompact M) (h : IsNonsingularVariety n M) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
      ∀ B : ℝ, (∀ x, |polyFun M p x| ≤ B) → ∀ z ∈ complexTube M (1 / k), ‖cEval p z‖ ≤ C * B := by
  sorry

/-- **Lemma 8**: the integral of `|p|²` on `M` is at most a constant times its mean in the tube of
radius `1 / k`. -/
theorem lemma8 (hM : IsCompact M) (h : IsNonsingularVariety n M) :
    ∃ (C : ℝ≥0) (k₀ : ℕ), ∀ k : ℕ, k₀ ≤ k → ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
      Measure.hausdorffMeasure (2 * n) (complexTube M (1 / k)) *
          ∫⁻ x, ENNReal.ofReal (polyFun M p x ^ 2) ∂vol n M ≤
        C * ∫⁻ z in complexTube M (1 / k), ENNReal.ofReal (‖cEval p z‖ ^ 2)
            ∂Measure.hausdorffMeasure (2 * n) := by
  sorry

end RealSampling
