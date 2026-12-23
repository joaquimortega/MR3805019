/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Equilibrium

/-!
# Hörmander's theorem: definitions

The files of this directory contain Hörmander's theorem for `∂̄` on `ℂⁿ` with a smooth strictly
plurisubharmonic weight. They are copied, with changes only in the names of the files and of the
namespace, from the formalization of J. Ortega-Cerdà, A. Schuster, D. Varolin, *Interpolation and
sampling hypersurfaces for the Bargmann–Fock space in higher dimensions* (MR2217685), directory
`FockHypersurfaces` of the project MR3459956.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace RealSampling.Hormander

variable {n : ℕ}

/-- The Levi form `(∂∂̄u)(v, v̄) = ¼ (D²u(v, v) + D²u(iv, iv))` of `u` at `z`. -/
def levi (u : Cn n → ℝ) (z v : Cn n) : ℝ :=
  (fderiv ℝ (fderiv ℝ u) z v v + fderiv ℝ (fderiv ℝ u) z (I • v) (I • v)) / 4

/-- `χ` is a real test function on the open set `U`: smooth, with compact support in `U`. -/
structure IsTest (U : Set (Cn n)) (χ : Cn n → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) χ
  hasCompactSupport : HasCompactSupport χ
  tsupport_subset : tsupport χ ⊆ U

end RealSampling.Hormander
