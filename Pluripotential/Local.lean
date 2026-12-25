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

Composition with holomorphic maps, gluing with a function on `ℂⁿ`, and the local convergence
theorem: an increasing and a decreasing sequence of smooth plurisubharmonic functions with the same limit
almost everywhere have Monge–Ampère measures with the same limit
(`exists_tendsto_integral_maDensity`). See `blueprint/M18_Varieties.md`, sections 2 and 8.1.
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

/-- **Local convergence of Monge–Ampère measures.** On a ball let `v j` be an increasing and `w i` a
decreasing sequence of smooth plurisubharmonic functions, `v j ≤ w i`, uniformly bounded, with
`w j - v j → 0` almost everywhere. Then their Monge–Ampère measures converge to the same limit. -/
theorem exists_tendsto_integral_maDensity {z₀ : Cn n} {r : ℝ} {v w : ℕ → Cn n → ℝ}
    (hv : ∀ j, IsSmoothPshOn (v j) (ball z₀ r)) (hw : ∀ j, IsSmoothPshOn (w j) (ball z₀ r))
    (hvm : ∀ z ∈ ball z₀ r, Monotone fun j ↦ v j z)
    (hwm : ∀ z ∈ ball z₀ r, Antitone fun j ↦ w j z)
    (hle : ∀ i j, ∀ z ∈ ball z₀ r, v j z ≤ w i z) {B : ℝ} (hvB : ∀ j, ∀ z ∈ ball z₀ r, -B ≤ v j z)
    (hwB : ∀ j, ∀ z ∈ ball z₀ r, w j z ≤ B)
    (hlim : ∀ᵐ z ∂volume.restrict (ball z₀ r), Tendsto (fun j ↦ w j z - v j z) atTop (𝓝 0))
    {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ ball z₀ r) :
    ∃ I : ℝ, Tendsto (fun j ↦ ∫ z, f z * maDensity (v j) z) atTop (𝓝 I) ∧
      Tendsto (fun j ↦ ∫ z, f z * maDensity (w j) z) atTop (𝓝 I) := by
  sorry

end Pluripotential
