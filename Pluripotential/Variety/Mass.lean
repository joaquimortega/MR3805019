/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Cover

/-!
# The total Monge–Ampère mass on a branched covering

A smooth plurisubharmonic function on `ℂᵐ` with the growth `L log (1 + ‖z‖²)` has Monge–Ampère mass
at most `d Lⁿ` on a covering with `d` sheets. Gluing and integration by parts in the sheets. See
`blueprint/M18_Varieties.md`, section 6.2.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- **Total mass.** -/
theorem IsCover.integral_liftDensity_le (hX : IsCover X π D d) {lam : Measure (Cn m)}
    (hl : IsLift X π D d lam) {u : Cn m → ℝ} (hu : IsSmoothPsh u) {L : ℝ} (hL : 0 ≤ L)
    (hg : HasLogGrowth L u) :
    Integrable (liftDensity X π u) lam ∧ ∫ y, liftDensity X π u y ∂lam ≤ d * L ^ n := by
  sorry

end Pluripotential
