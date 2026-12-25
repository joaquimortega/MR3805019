/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Defs

/-!
# Algebraic sets are branched coverings

An algebraic set of dimension `n` in `ℂᵐ` is a branched covering of `ℂⁿ`
(`exists_isCover`): linear Noether normalization with control of the degrees, primitive element,
dimensions of the spaces of polynomials. See `blueprint/M18_Varieties.md`, section 1.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

/-- **Noether normalization with control of the degrees.** After a linear change of variables every
polynomial of degree at most `k` is, on `S`, a combination of finitely many polynomials `g i` with
coefficients that are polynomials in the first `r` variables, without increase of the degree; and
these variables are independent on `S`. -/
theorem exists_linear_normalization_degree {S : Set (Cn m)} (hS : S.Nonempty) :
    ∃ (r : ℕ) (π : Cn m →L[ℂ] Cn r) (s : ℕ) (g : Fin s → MvPolynomial (Fin m) ℂ),
      Function.Surjective π ∧
      (∀ q : MvPolynomial (Fin r) ℂ, (∀ y ∈ S, polyEval q (π y) = 0) → q = 0) ∧
      ∀ (k : ℕ) (p : MvPolynomial (Fin m) ℂ), p.totalDegree ≤ k →
        ∃ q : Fin s → MvPolynomial (Fin r) ℂ,
          (∀ i, q i ≠ 0 → (q i).totalDegree + (g i).totalDegree ≤ k) ∧
          ∀ y ∈ S, polyEval p y = ∑ i, polyEval (q i) (π y) * polyEval (g i) y := by
  sorry

/-- **An algebraic set is a branched covering of `ℂⁿ`.** Let `X` be the smallest algebraic set that
contains `S`. If the dimensions of the spaces of polynomials on `S` are `O(kⁿ)` and `X` has a
regular chart of dimension `n`, then `X` is a branched covering of `ℂⁿ` in the sense of `IsCover`. -/
theorem exists_isCover {S : Set (Cn m)} (hS : S.Nonempty)
    (hdim : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (polyDim S k : ℝ) ≤ C * (k : ℝ) ^ n) {W : Set (Cn n)}
    {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart (zariskiHull S) W F h) (hW : W.Nonempty) :
    ∃ (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (d : ℕ),
      IsCover (zariskiHull S) π D d := by
  sorry

end Pluripotential
