/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Mass
public import Pluripotential.Variety.Defs

/-!
# Plurisubharmonic functions on open sets

Smooth plurisubharmonic functions on open subsets of `ℂⁿ`: composition with holomorphic maps, the
Monge–Ampère density under a holomorphic change of variables, the sub-mean value property, extension
from a ball to `ℂⁿ`. See `blueprint/M18_Varieties.md`, section 2.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

/-- A smooth plurisubharmonic function on `ℂⁿ` is one on every set. -/
theorem IsSmoothPsh.isSmoothPshOn {u : Cn n → ℝ} (hu : IsSmoothPsh u) (Ω : Set (Cn n)) :
    IsSmoothPshOn u Ω := by
  sorry

/-- Composition with a holomorphic map. -/
theorem IsSmoothPshOn.comp {u : Cn m → ℝ} {O : Set (Cn m)} (hu : IsSmoothPshOn u O) (hO : IsOpen O)
    {F : Cn n → Cn m} {W : Set (Cn n)} (hW : IsOpen W) (hF : DifferentiableOn ℂ F W)
    (hFO : MapsTo F W O) : IsSmoothPshOn (fun w ↦ u (F w)) W := by
  sorry

/-- The Monge–Ampère density and a holomorphic change of variables. -/
theorem maDensity_comp {u : Cn n → ℝ} {T : Cn n → Cn n} {z : Cn n} (hu : ContDiffAt ℝ 2 u (T z))
    (hT : AnalyticAt ℂ T z) :
    maDensity (fun w ↦ u (T w)) z =
      ‖LinearMap.det (fderiv ℂ T z : Cn n →ₗ[ℂ] Cn n)‖ ^ 2 * maDensity u (T z) := by
  sorry

/-- The function `log |g|²` is pluriharmonic where the holomorphic function `g` does not vanish. -/
theorem complexHessian_log_sq_norm {g : Cn n → ℂ} {z : Cn n} (hg : AnalyticAt ℂ g z)
    (h0 : g z ≠ 0) : complexHessian (fun w ↦ Real.log (‖g w‖ ^ 2)) z = 0 := by
  sorry

/-- The function `log (|p|² + τ)` is smooth and plurisubharmonic. -/
theorem isSmoothPsh_log_sq_norm_add (p : MvPolynomial (Fin n) ℂ) {τ : ℝ} (hτ : 0 < τ) :
    IsSmoothPsh fun z ↦ Real.log (‖polyEval p z‖ ^ 2 + τ) := by
  sorry

/-- The Monge–Ampère density increases if a plurisubharmonic function is added. -/
theorem maDensity_le_maDensity_add {u v : Cn n → ℝ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hu : IsSmoothPshOn u Ω) (hv : IsSmoothPshOn v Ω) {z : Cn n} (hz : z ∈ Ω) :
    maDensity u z ≤ maDensity (fun w ↦ u w + v w) z := by
  sorry

/-- The sub-mean value property on the circles of the complex lines. -/
theorem IsSmoothPshOn.le_circle_integral {u : Cn n → ℝ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hu : IsSmoothPshOn u Ω) {z w : Cn n} (h : ∀ t : ℂ, ‖t‖ ≤ 1 → z + t • w ∈ Ω) :
    u z ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, u (z + Complex.exp (θ * Complex.I) • w) := by
  sorry

/-- A smooth plurisubharmonic function on a ball is equal, on a smaller ball, to one on `ℂⁿ`. -/
theorem IsSmoothPshOn.exists_isSmoothPsh_eqOn {u : Cn n → ℝ} {z₀ : Cn n} {r r' : ℝ} (hr : r' < r)
    (hu : IsSmoothPshOn u (ball z₀ r)) : ∃ v : Cn n → ℝ, IsSmoothPsh v ∧ EqOn v u (ball z₀ r') := by
  sorry

end Pluripotential
