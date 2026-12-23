/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Hilbert.Transport
public import RealSampling.Hilbert.Kernel

/-!
# Zeros of orthogonal polynomials

Section 3.4 of the paper: the zeros of the orthogonal polynomials are simultaneously sampling and
interpolating. See `blueprint/M14_Orthogonal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- The polynomials of degree at most `k`, as functions on `ℝ`. -/
def polyLE (k : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ f = fun x ↦ p.eval x}
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, (Polynomial.natDegree_add_le p q).trans (max_le hp hq), by ext x; simp⟩
  zero_mem' := ⟨0, by simp, by ext x; simp⟩
  smul_mem' := by
    rintro c _ ⟨p, hp, rfl⟩
    exact ⟨c • p, (Polynomial.natDegree_smul_le c p).trans hp, by ext x; simp⟩

/-- `q` is a sequence of orthogonal polynomials for the measure `μ`. -/
structure IsOrthogonalSeq (μ : Measure ℝ) (q : ℕ → Polynomial ℝ) : Prop where
  natDegree_eq : ∀ k, (q k).natDegree = k
  ne_zero : ∀ k, q k ≠ 0
  integral_eq_zero : ∀ j k, j ≠ k → ∫ x, (q j).eval x * (q k).eval x ∂μ = 0

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {q : ℕ → Polynomial ℝ}

/-- The `k + 1` zeros of `q_{k+1}` are real and distinct, and they are contained in the convex
hull of the support of `μ`. -/
theorem IsOrthogonalSeq.card_roots (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) (k : ℕ) :
    (q (k + 1)).roots.toFinset.card = k + 1 ∧
      ∀ x ∈ (q (k + 1)).roots.toFinset, x ∈ convexHull ℝ μ.support := by
  sorry

/-- The kernel vanishes at the pairs of different zeros. -/
theorem IsOrthogonalSeq.kernel_eq_zero (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {k : ℕ} {K : ℝ → ℝ → ℝ} (hK : IsKernel (polyLE k) μ K) {x y : ℝ}
    (hx : x ∈ (q (k + 1)).roots.toFinset) (hy : y ∈ (q (k + 1)).roots.toFinset) (hxy : x ≠ y) :
    K x y = 0 := by
  sorry

/-- The sampling equality at the zeros of `q_{k+1}`. -/
theorem IsOrthogonalSeq.integral_sq_eq (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {k : ℕ} {K : ℝ → ℝ → ℝ} (hK : IsKernel (polyLE k) μ K)
    {f : ℝ → ℝ} (hf : f ∈ polyLE k) :
    ∫ x, f x ^ 2 ∂μ = ∑ x ∈ (q (k + 1)).roots.toFinset, f x ^ 2 / K x x := by
  sorry

/-- The normalized counting measures of the zeros and the measures `K_k(x, x) μ / (k + 1)` have
the same weak limits. -/
theorem IsOrthogonalSeq.tendsto_sub (hq : IsOrthogonalSeq μ q) (hc : IsCompact μ.support)
    (hi : μ.support.Infinite) {K : ℕ → ℝ → ℝ → ℝ} (hK : ∀ k, IsKernel (polyLE k) μ (K k))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹ * ∑ x ∈ (q (k + 1)).roots.toFinset, f x -
      (k + 1 : ℝ)⁻¹ * ∫ x, f x * K k x x ∂μ) atTop (𝓝 0) := by
  sorry

end RealSampling
