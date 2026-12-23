/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Convex.Ball
public import RealSampling.Hilbert.Sampling

/-!
# Smoothly bounded convex domains

The estimates (1.5) of Theorem 4 and their consequences. See `blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ} {Ω : Set (Rn n)}
  {K : ℕ → ↥(univ : Set (Rn n)) → ↥(univ : Set (Rn n)) → ℝ}

/-- A domain with smooth boundary contains, at each boundary point, a tangent ball of fixed
radius. -/
theorem IsSmoothConvexDomain.exists_interior_ball (hΩ : IsSmoothConvexDomain Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ω, ∃ a : Rn n, ball a r ⊆ Ω ∧ x ∈ ball a r ∧
      min r (infDist x Ωᶜ) ≤ r - dist x a := by
  sorry

theorem IsSmoothConvexDomain.isWeightedMeasure (hΩ : IsSmoothConvexDomain Ω) :
    IsWeightedMeasure univ (domainMeasure Ω) fun _ ↦ 0 := by
  sorry

/-- **Theorem 4**, the estimates (1.5): `K_k(x, x)` is comparable to `min (kⁿ / √d(x)) k^{n+1}`.
-/
theorem IsSmoothConvexDomain.exists_kernel_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : (univ : Set (Rn n)), (x : Rn n) ∈ Ω →
      C⁻¹ * min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1)) ≤ K k x x ∧
        K k x x ≤ C * min ((k : ℝ) ^ n / √(infDist (x : Rn n) Ωᶜ)) ((k : ℝ) ^ (n + 1)) := by
  sorry

theorem IsSmoothConvexDomain.bernsteinMarkov (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    BernsteinMarkov (domainMeasure Ω) (fun _ ↦ 0) K := by
  sorry

theorem IsSmoothConvexDomain.moderateGrowth (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K) :
    ModerateGrowth (domainMeasure Ω) K := by
  sorry

/-- The measure `d(x)^{-1/2} dx` on `Ω`, where `d(x)` is the distance to the boundary. -/
def boundaryMeasure (Ω : Set (Rn n)) : Measure (univ : Set (Rn n)) :=
  (domainMeasure Ω).withDensity fun x ↦ ENNReal.ofReal (√(infDist (x : Rn n) Ωᶜ))⁻¹

/-- A weak limit of the Bergman measures is comparable to `d(x)^{-1/2} dx`, as the paper says
before Theorem 4. -/
theorem IsSmoothConvexDomain.exists_limit_bounds (hn : 1 ≤ n) (hΩ : IsSmoothConvexDomain Ω)
    (hK : IsPolyKernel univ (domainMeasure Ω) (fun _ ↦ 0) K)
    {μeq : Measure (univ : Set (Rn n))} [IsProbabilityMeasure μeq]
    (hlim : BergmanConvergence univ (domainMeasure Ω) (fun _ ↦ 0) K μeq) :
    ∃ D : ℝ≥0, 0 < D ∧ μeq ≤ D • boundaryMeasure Ω ∧ boundaryMeasure Ω ≤ D • μeq := by
  sorry

end RealSampling
