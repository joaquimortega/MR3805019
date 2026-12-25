/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Algebra
public import Pluripotential.Variety.Convergence
public import RealSampling.Algebra.HilbertFunction
public import RealSampling.Equilibrium
public import RealSampling.Extremal.LeviForm

/-!
# The theorem of Berman, Boucksom and Witt Nyström on real algebraic varieties

The hypothesis `BermanBoucksomWittNystrom` of the main theorems is a theorem, for every subset `M`
of `ℝᵐ`, every measure and every weight (`bermanBoucksomWittNystrom`). The convergence is
`Pluripotential.tendsto_bergmanOn` on the complexification `X` of `M`; here the objects of the paper
are compared with those of that theorem. See `blueprint/M18_Varieties.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The complexification is the smallest complex algebraic set that contains `M`. -/
theorem complexification_eq_zariskiHull (M : Set (Rn m)) :
    complexification M = Pluripotential.zariskiHull (toCn '' M) := by
  sorry

/-- The real and the complex dimension of the spaces of polynomials are equal. -/
theorem polyDim_complexification (M : Set (Rn m)) (k : ℕ) :
    Pluripotential.polyDim (complexification M) k = dimPoly M k := by
  sorry

/-- On the complexification the extremal function is the supremum of the smooth class. The function
`Φ` is any continuous extension of the weight. -/
theorem extremal_eq_envelope {K : Set M} (hK : IsCompact K) {φ : M → ℝ}
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x) {z : Cn m}
    (hz : ∃ B : ℝ, ∀ u ∈ lelongBelow K φ, u z ≤ B) :
    extremal K φ z = Pluripotential.envelope ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ z := by
  sorry

/-- The functions of the smooth class are in the Lelong class of the paper. -/
theorem mem_lelongBelow_of_mem_smoothClass {K : Set M} {φ : M → ℝ} {Φ : Cn m → ℝ}
    (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x) {v : Cn m → ℝ}
    (hv : v ∈ Pluripotential.smoothClass ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ) :
    v ∈ lelongBelow K φ := by
  sorry

/-- The image in `ℂᵐ` of the equilibrium measure of the paper. -/
theorem IsEquilibriumMeasure.isEquilibriumOn_map {K : Set M} (hK : IsCompact K) {φ : M → ℝ}
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ K, Φ (toCn x) = φ x) {ν : Measure M}
    (hν : IsEquilibriumMeasure n M K φ ν) :
    Pluripotential.IsLocallyBoundedOn (complexification M) ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ ∧
      Pluripotential.IsEquilibriumOn n (complexification M)
        ((fun x : M ↦ toCn (x : Rn m)) '' K) Φ (ν.map fun x : M ↦ toCn (x : Rn m)) := by
  sorry

/-- **Theorem of Berman, Boucksom and Witt Nyström** on real algebraic varieties, which may be
singular and reducible, for every weighted measure with the Bernstein–Markov property. -/
theorem bermanBoucksomWittNystrom (n : ℕ) (M : Set (Rn m)) (μ : Measure M) (φ : M → ℝ)
    (K : ℕ → M → M → ℝ) : BermanBoucksomWittNystrom n M μ φ K := by
  sorry

end RealSampling
