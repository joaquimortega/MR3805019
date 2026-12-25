/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Elimination
public import Pluripotential.Variety.Noether

/-!
# Algebraic sets are branched coverings

An algebraic set of dimension `n` in `ℂᵐ` is a branched covering of `ℂⁿ`
(`exists_isCover`): sections of the projection, dimensions of the spaces of polynomials, null sets in
the charts. See `blueprint/M18_Varieties.md`, section 1.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

/-- **An algebraic set is a branched covering of `ℂⁿ`.** Let `X` be the smallest algebraic set that
contains `S`. If the dimensions of the spaces of polynomials on `S` are `O(kⁿ)` and `X` has a
regular chart of dimension `n`, then `X` is a branched covering of `ℂⁿ` in the sense of
`IsCover`. -/
theorem exists_isCover {S : Set (Cn m)} (hS : S.Nonempty)
    (hdim : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (polyDim S k : ℝ) ≤ C * (k : ℝ) ^ n) {W : Set (Cn n)}
    {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart (zariskiHull S) W F h) (hW : W.Nonempty) :
    ∃ (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (d : ℕ),
      IsCover (zariskiHull S) π D d := by
  sorry

end Pluripotential
