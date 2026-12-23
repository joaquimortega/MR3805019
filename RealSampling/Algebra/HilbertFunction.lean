/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Algebra.PolySpace

/-!
# The Hilbert function of a real algebraic variety

The dimension `N_k` of `H_k(M)` is a polynomial in `k` for large `k`, of degree the dimension of
the smallest algebraic set that contains `M`. See `blueprint/M01_Hilbert.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)}

/-- **Hilbert–Serre**: `N_k` is a polynomial in `k` for large `k`. -/
theorem exists_hilbertPolynomial (M : Set (Rn m)) :
    ∃ P : Polynomial ℚ, ∀ᶠ k : ℕ in atTop, (dimPoly M k : ℚ) = P.eval (k : ℚ) := by
  sorry

/-- The increments of the Hilbert function are `O(N_k / k)`. -/
theorem exists_dimPoly_succ_sub_le (M : Set (Rn m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (dimPoly M (k + 1) : ℝ) - dimPoly M k ≤
      C * (dimPoly M (k + 1) / (k + 1)) := by
  sorry

/-- The quotients `N_{k+1} / N_k` have limit `1`. -/
theorem tendsto_dimPoly_succ_div (hM : M.Nonempty) :
    Tendsto (fun k : ℕ ↦ (dimPoly M (k + 1) : ℝ) / dimPoly M k) atTop (𝓝 1) := by
  sorry

/-- The smallest algebraic set that contains `M` has dimension at most `n` if and only if `N_k =
O(kⁿ)`. -/
theorem hasAlgebraicDimLE_iff {n : ℕ} :
    HasAlgebraicDimLE n M ↔ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (dimPoly M k : ℝ) ≤ C * (k : ℝ) ^ n := by
  sorry

/-- The increments of the Hilbert function are `O(k^{n-1})`. -/
theorem HasAlgebraicDimLE.exists_dimPoly_succ_sub_le {n : ℕ} (h : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (dimPoly M (k + 1) : ℝ) - dimPoly M k ≤ C * ((k + 1 : ℝ) ^ n / (k + 1)) := by
  sorry

end RealSampling
