/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Algebra.HilbertFunction

/-!
# Algebraic relations on a variety of dimension `n`

Every polynomial on `M` is algebraic over `n` linear functions, with control of the degrees. See
`blueprint/M07_Geometry.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- If the smallest algebraic set that contains `M` has dimension at most `n`, then for all affine
functions `ℓ₁, …, ℓₙ` and every polynomial `p` of degree at most `k` there is a relation `A(ℓ₁, …,
ℓₙ, p) = 0` on `M`, with `A ≠ 0` of degree at most `J` in `p` and at most `J k` in the other
variables. The number `J` depends only on `M`. -/
theorem HasAlgebraicDimLE.exists_relation (h : HasAlgebraicDimLE n M) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ (ℓ : Fin n → MvPolynomial (Fin m) ℝ), (∀ i, (ℓ i).totalDegree ≤ 1) →
      ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
        ∃ A : Polynomial (MvPolynomial (Fin n) ℝ), A ≠ 0 ∧ A.natDegree ≤ J ∧
          (∀ j, (A.coeff j).totalDegree ≤ J * k) ∧
          ∀ x : M,
            (A.map (MvPolynomial.eval fun i ↦ polyFun M (ℓ i) x)).eval (polyFun M p x) = 0 := by
  sorry

end RealSampling
