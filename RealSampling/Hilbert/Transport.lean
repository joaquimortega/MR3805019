/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Hilbert.Kernel

/-!
# Transport plans and weak limits

The estimate of a transport plan of the form `∑ δ_a × v_a g_a`, and the passage from Lipschitz
functions to `LiminfGE` and `LimsupLE`. See `blueprint/M04_Sampling.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

section Plan

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
  {ν : Measure X}

/-- The transport plan `∑ δ_a × v_a g_a ν`: the integral of a Lipschitz function with respect to
the difference of its marginals. -/
theorem abs_sum_sub_integral_le (s : Finset X) {v g : X → X → ℝ} {f : X → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hv : ∀ a ∈ s, MemLp (v a) 2 ν) (hg : ∀ a ∈ s, MemLp (g a) 2 ν)
    (hdv : ∀ a ∈ s, MemLp (fun x ↦ dist a x * v a x) 2 ν) {A B : ℝ}
    (hA : ∑ a ∈ s, ∫ x, dist a x ^ 2 * v a x ^ 2 ∂ν ≤ A) (hB : ∑ a ∈ s, ∫ x, g a x ^ 2 ∂ν ≤ B) :
    |∑ a ∈ s, (∫ x, v a x * g a x ∂ν) * f a - ∫ x, f x * ∑ a ∈ s, v a x * g a x ∂ν| ≤
      L * √(A * B) := by
  sorry

end Plan

section Weak

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {σ : ℕ → Measure X} {σ₀ : Measure X} [IsProbabilityMeasure σ₀]

/-- It is enough to test `LiminfGE` with nonnegative Lipschitz functions of compact support. -/
theorem liminfGE_of_lipschitz
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → HasCompactSupport f →
      ∫⁻ x, f x ∂σ₀ ≤ liminf (fun k ↦ ∫⁻ x, f x ∂σ k) atTop) : LiminfGE σ σ₀ := by
  sorry

/-- `LiminfGE` on open sets. -/
theorem LiminfGE.measure_le (h : LiminfGE σ σ₀) {Ω : Set X} (hΩ : IsOpen Ω) :
    σ₀ Ω ≤ liminf (fun k ↦ σ k Ω) atTop := by
  sorry

/-- `LiminfGE` on sets whose boundary has measure zero. -/
theorem LiminfGE.measure_le_of_frontier (h : LiminfGE σ σ₀) {Ω : Set X}
    (hΩ : σ₀ (frontier Ω) = 0) : σ₀ Ω ≤ liminf (fun k ↦ σ k Ω) atTop := by
  sorry

/-- It is enough to test `LimsupLE` with nonnegative bounded Lipschitz functions. -/
theorem limsupLE_of_lipschitz
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → (∃ B, ∀ x, f x ≤ B) →
      limsup (fun k ↦ ∫⁻ x, f x ∂σ k) atTop ≤ ∫⁻ x, f x ∂σ₀) : LimsupLE σ σ₀ := by
  sorry

/-- `LimsupLE` on sets whose boundary has measure zero. -/
theorem LimsupLE.measure_le_of_frontier (h : LimsupLE σ σ₀) {Ω : Set X}
    (hΩ : σ₀ (frontier Ω) = 0) : limsup (fun k ↦ σ k Ω) atTop ≤ σ₀ Ω := by
  sorry

end Weak

end RealSampling
