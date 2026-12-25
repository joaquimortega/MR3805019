/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Defs

/-!
# Linear Noether normalization with control of the degrees

On a subset `S` of `ℂᵐ`, after a linear change of variables, every polynomial is a combination of
finitely many fixed polynomials with coefficients in the first variables, without increase of the
degree. See `blueprint/M18_Varieties.md`, sections 1.1 and 10.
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

/-- The polynomials on `S` and on the smallest algebraic set that contains it. -/
theorem polyDim_zariskiHull (S : Set (Cn m)) (k : ℕ) :
    polyDim (zariskiHull S) k = polyDim S k := by
  sorry

end Pluripotential
