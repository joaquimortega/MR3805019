/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Hilbert.Kernel
public import RealSampling.Algebra.HilbertFunction

/-!
# The off-diagonal estimate of the reproducing kernel

Theorem 17 of the paper. See `blueprint/M03_OffDiagonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

section Abstract

variable {X : Type*} [MeasurableSpace X] {V W : Submodule ℝ (X → ℝ)} {ν : Measure X}
  {K : X → X → ℝ}

/-- The claim on p. 812, in terms of an orthonormal basis: `½ ∬ |f(x) - f(y)|² K(x, y)²` is the
trace of `T_{f²} - T_f²`, where `T_f` is the Toeplitz operator with symbol `f`. -/
theorem IsKernel.integral_sub_sq_mul_sq [SFinite ν] (hV : IsL2Space V ν) (hK : IsKernel V ν K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → X → ℝ} (he : IsONB V ν e) {f : X → ℝ}
    (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B) :
    ∫ x, ∫ y, (f x - f y) ^ 2 * K x y ^ 2 ∂ν ∂ν =
      2 * (∑ i, ∫ x, f x ^ 2 * e i x ^ 2 ∂ν - ∑ i, ∑ j, (∫ x, f x * e i x * e j x ∂ν) ^ 2) := by
  sorry

/-- The estimate behind Theorem 17: if multiplication by `f` maps `W ≤ V` to `V`, the integral of
`|f(x) - f(y)|² K(x, y)²` is at most `2 sup |f|² (dim V - dim W)`. -/
theorem IsKernel.integral_sub_sq_mul_sq_le [SFinite ν] (hV : IsL2Space V ν) (hK : IsKernel V ν K)
    (hW : W ≤ V) {f : X → ℝ} (hf : AEStronglyMeasurable f ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |f x| ≤ B)
    (hfW : ∀ g ∈ W, f * g ∈ V) :
    ∫ x, ∫ y, (f x - f y) ^ 2 * K x y ^ 2 ∂ν ∂ν ≤
      2 * B ^ 2 * (Module.finrank ℝ V - Module.finrank ℝ W) := by
  sorry

end Abstract

variable {m : ℕ} {M : Set (Rn m)}

theorem IsWeightedMeasure.isL2Space {μ : Measure M} {φ : M → ℝ} (h : IsWeightedMeasure M μ φ)
    (j k : ℕ) : IsL2Space (polySpace M j) (weightedMeasure μ φ k) := by
  sorry

/-- The off-diagonal estimate in terms of the increments of the dimension. It holds for every
finite non-degenerate measure with support in a ball. -/
theorem integral_dist_sq_mul_sq_le {ν : Measure M} [IsFiniteMeasure ν] {k : ℕ}
    (hV : IsL2Space (polySpace M (k + 1)) ν) {R : ℝ} (hR : ∀ᵐ x : M ∂ν, ‖(x : Rn m)‖ ≤ R)
    {K : M → M → ℝ} (hK : IsKernel (polySpace M (k + 1)) ν K) :
    ∫ x, ∫ y, dist x y ^ 2 * K x y ^ 2 ∂ν ∂ν ≤
      2 * m * R ^ 2 * (dimPoly M (k + 1) - dimPoly M k) := by
  sorry

/-- **Theorem 17.** Let `M` be an `n`-dimensional real algebraic variety, possibly singular, and
let `ν k` be finite non-degenerate measures on `M` with support in a fixed compact set. Then `k⁻ⁿ
∬ K_k(x, y)² |x - y|² ≤ C / k`. -/
theorem theorem17 {n : ℕ} (hM : HasAlgebraicDimLE n M) {ν : ℕ → Measure M}
    (hν : ∀ k, IsFiniteMeasure (ν k)) (hV : ∀ k, IsL2Space (polySpace M k) (ν k))
    {S : Set M} (hS : IsCompact S) (hνS : ∀ k, ν k Sᶜ = 0) {K : ℕ → M → M → ℝ}
    (hK : ∀ k, IsKernel (polySpace M k) (ν k) (K k)) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) ^ n)⁻¹ * ∫ x, ∫ y, K k x y ^ 2 * dist x y ^ 2 ∂ν k ∂ν k ≤ C / k := by
  sorry

end RealSampling
