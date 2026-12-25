/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Cover

/-!
# The inequality of Bernstein and Walsh on a branched covering

A smooth plurisubharmonic function on `ℂᵐ` of logarithmic growth that is bounded on the part of the
good set over a ball of `ℂⁿ` is controlled on the whole good set. See `blueprint/M18_Varieties.md`,
section 3.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- **Bernstein–Walsh** for smooth plurisubharmonic functions. -/
theorem IsCover.le_add_log (hX : IsCover X π D d) {v : Cn m → ℝ} (hv : IsSmoothPsh v)
    (hg : HasLogGrowth 1 v) {a : Cn n} {r B : ℝ} (hr : 0 < r)
    (hB : ∀ y ∈ goodPart X π D, π y ∈ closedBall a r → v y ≤ B) {y : Cn m}
    (hy : y ∈ goodPart X π D) : v y ≤ B + 2 * Real.log (max 1 (‖π y - a‖ / r)) := by
  sorry

/-- **Bernstein–Walsh** for polynomials. The constant does not depend on the degree. -/
theorem IsCover.exists_sq_norm_polyEval_le (hX : IsCover X π D d) (a : Cn n) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) (p : MvPolynomial (Fin m) ℂ), p.totalDegree ≤ k → ∀ M : ℝ,
      (∀ y ∈ goodPart X π D, π y ∈ closedBall a r → ‖polyEval p y‖ ^ 2 ≤ M) →
        ∀ y ∈ goodPart X π D, ‖polyEval p y‖ ^ 2 ≤ M * C ^ k * (1 + ‖y‖ ^ 2) ^ k := by
  sorry

end Pluripotential
