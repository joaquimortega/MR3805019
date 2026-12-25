/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Local
public import Pluripotential.Piola

/-!
# Local convergence of Monge–Ampère measures

An increasing and a decreasing sequence of smooth plurisubharmonic functions on a ball, with the same
limit almost everywhere, have Monge–Ampère measures with the same limit. The proof uses the energy
of functions that are equal to a fixed function outside a compact set, and no Bedford–Taylor theory.
See `blueprint/M18_Varieties.md`, section 8.1.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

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
