/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Hilbert.OffDiagonal
public import RealSampling.Hilbert.Transport
public import RealSampling.Equilibrium

/-!
# Necessary condition for sampling

Theorem 1 of the paper, for every weak limit of the Bergman measures. The moderate growth (2.2) is
not needed. See `blueprint/M04_Sampling.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)} {μ : Measure M} {φ : M → ℝ} {K : ℕ → M → M → ℝ}
  {Λ : ℕ → Finset M}

/-- The Bessel inequality bounds the number of points: `#Λ_k ≤ C N_k`. -/
theorem IsSampling.exists_card_le (hμ : IsWeightedMeasure M μ φ) (hK : IsPolyKernel M μ φ K)
    (hΛ : IsSampling M μ φ K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ((Λ k).card : ℝ) ≤ C * dimPoly M k := by
  sorry

/-- The estimate of the distance between `σ_k` and `β_k` in the proof of Theorem 1, in dual form:
there are weights `0 ≤ c_λ ≤ 1` with `|N_k⁻¹ ∑ c_λ f(λ) - N_k⁻¹ ∫ f B_k dμ| ≤ C Lip(f) / √k`. The
points are those of `Λ_{k+1}`. -/
theorem IsSampling.exists_weights (hμ : IsWeightedMeasure M μ φ) (hK : IsPolyKernel M μ φ K)
    (hΛ : IsSampling M μ φ K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ c : M → ℝ, (∀ a ∈ Λ (k + 1), 0 ≤ c a ∧ c a ≤ 1) ∧
      ∀ (f : M → ℝ) (L : ℝ≥0), LipschitzWith L f →
        |(dimPoly M k : ℝ)⁻¹ * ∑ a ∈ Λ (k + 1), c a * f a -
            (dimPoly M k : ℝ)⁻¹ * ∫ x, f x * K k x x ∂weightedMeasure μ φ k| ≤ C * L / √k := by
  sorry

/-- **Theorem 1**, for a weak limit `μeq` of the Bergman measures `N_k⁻¹ B_k μ`, without the
theorem that identifies it with the equilibrium measure. -/
theorem IsSampling.liminfGE (hM : IsClosed M) (hμ : IsWeightedMeasure M μ φ)
    (hK : IsPolyKernel M μ φ K) (hΛ : IsSampling M μ φ K Λ) {μeq : Measure M}
    [IsProbabilityMeasure μeq] (hlim : BergmanConvergence M μ φ K μeq) :
    LiminfGE (fun k ↦ countingMeasure (dimPoly M k) (Λ k)) μeq := by
  sorry

end RealSampling
