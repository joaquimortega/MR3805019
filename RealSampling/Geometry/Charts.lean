/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Geometry.Analyticity
public import RealSampling.Geometry.Relation
public import RealSampling.Equilibrium

/-!
# Charts of a compact submanifold

A compact submanifold is, near each of its points and in a cube of fixed size, the graph of a
function over an `n`-dimensional plane; if it is algebraic the parametrization is holomorphic in a
polydisc of fixed size. See `blueprint/M07_Geometry.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The closed cube of `ℝⁿ` with centre `0` and side `2r`. -/
def cube (n : ℕ) (r : ℝ) : Set (Rn n) := {u | ∀ i, |u i| ≤ r}

/-- The closed polydisc of `ℂⁿ` with centre `0` and radius `r`. -/
def polydisc (n : ℕ) (r : ℝ) : Set (Cn n) := {z | ∀ i, ‖z i‖ ≤ r}

/-- The value of a real polynomial at a point of `ℂᵐ`. -/
def cEval (p : MvPolynomial (Fin m) ℝ) (z : Cn m) : ℂ := MvPolynomial.aeval (fun i ↦ z i) p

/-- `g` parametrizes `M` near `a` by the cube of side `2ρ`, as a graph over an `n`-dimensional
plane: `P` is the projection. -/
structure IsGraphChart (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) :
    Prop where
  map_zero : g 0 = a
  norm_le : ‖P‖ ≤ 1
  proj : ∀ u ∈ cube n ρ, P (g u - a) = u
  contDiffOn : ∃ V : Set (Rn n), IsOpen V ∧ cube n ρ ⊆ V ∧ ContDiffOn ℝ ∞ g V
  dist_le : ∀ u ∈ cube n ρ, ∀ v ∈ cube n ρ, dist (g u) (g v) ≤ 2 * dist u v
  mem : ∀ u ∈ cube n ρ, g u ∈ M
  exists_eq : ∀ y ∈ M, dist y a ≤ ρ → ∃ u ∈ cube n ρ, g u = y

/-- `G` is the holomorphic extension of the chart `g` to the polydisc of radius `ρ`. -/
structure IsComplexChart (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m)
    (G : Cn n → Cn m) : Prop extends IsGraphChart M a ρ P g where
  analyticOnNhd : AnalyticOnNhd ℂ G (polydisc n ρ)
  real : ∀ u ∈ cube n ρ, G (toCn u) = toCn (g u)
  dist_le_complex : ∀ z ∈ polydisc n ρ, ∀ w ∈ polydisc n ρ, dist (G z) (G w) ≤ 2 * dist z w

theorem exists_graphChart (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g := by
  sorry

theorem exists_complexChart (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
      IsComplexChart M a ρ P g G := by
  sorry

/-- The projection of a complex chart: the formula of `IsGraphChart.proj` holds in the polydisc. -/
theorem IsComplexChart.proj_complex {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}
    {G : Cn n → Cn m} (h : IsComplexChart M a ρ P g G) {z : Cn n} (hz : z ∈ polydisc n ρ)
    (i : Fin n) : ∑ j, (P (EuclideanSpace.single j 1) i : ℂ) * (G z j - a j) = z i := by
  sorry

theorem continuous_tangentialGradient (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (p : MvPolynomial (Fin m) ℝ) : Continuous (tangentialGradient M p) := by
  sorry

/-- The tangential gradient at the centre of a chart is at most the gradient in the chart. -/
theorem IsGraphChart.norm_tangentialGradient_le {a : M} {ρ : ℝ} (hρ : 0 < ρ)
    {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (h : IsGraphChart M a ρ P g)
    (p : MvPolynomial (Fin m) ℝ) :
    ‖tangentialGradient M p a‖ ≤
      ‖fderiv ℝ (fun u ↦ MvPolynomial.eval (fun i ↦ g u i) p) 0‖ := by
  sorry

/-- The gradient in a chart is at most twice the tangential gradient. -/
theorem IsGraphChart.norm_fderiv_le {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}
    (h : IsGraphChart M a ρ P g) (p : MvPolynomial (Fin m) ℝ) {u : Rn n} (hu : ∀ i, |u i| < ρ)
    {x : M} (hx : g u = x) :
    ‖fderiv ℝ (fun u ↦ MvPolynomial.eval (fun i ↦ g u i) p) u‖ ≤
      2 * ‖tangentialGradient M p x‖ := by
  sorry

end RealSampling
