/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Estimates.Carleson
public import RealSampling.Estimates.Converse

/-!
# Fine nets are sampling

Proposition 16 and Theorem 3 of the paper. See `blueprint/M11_Discrete.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- There are `ε`-nets for all small `ε`, with a constant that depends only on `M`. -/
theorem exists_isNet (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ Λ : ℕ → Finset M, IsNet ε C Λ := by
  sorry

/-- The number of points of a uniformly separated sequence is `O(kⁿ)`. -/
theorem UniformlySeparated.exists_card_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    {Λ : ℕ → Finset M} (hΛ : UniformlySeparated Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ((Λ k).card : ℝ) ≤ C * (k : ℝ) ^ n := by
  sorry

/-- **Proposition 16**: for every constant `C` there is `ε₀` such that all the `ε`-nets with
constant `C` and `ε < ε₀` satisfy the Marcinkiewicz–Zygmund inequalities in all the `L^q`, `1 ≤ q
< ∞`. -/
theorem proposition16 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (C : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Λ : ℕ → Finset M, IsNet ε C Λ →
      ∀ q : ℝ, 1 ≤ q → IsMZ n M q Λ := by
  sorry

/-- **Proposition 16**, `q = ∞`. -/
theorem proposition16_sup (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ ε₀ A : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (C : ℕ) (Λ : ℕ → Finset M), IsNet ε C Λ →
      ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k, ∀ B : ℝ, (∀ a ∈ Λ k, |f a| ≤ B) →
        ∀ x, |f x| ≤ A * B := by
  sorry

/-- The last step in the proof of Theorem 3: a submanifold with a uniformly separated sequence
that satisfies the Marcinkiewicz–Zygmund inequalities is algebraic. -/
theorem IsMZ.hasAlgebraicDimLE (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) {q : ℝ}
    (hq : 1 ≤ q) {Λ : ℕ → Finset M} (hΛ : UniformlySeparated Λ) (h : IsMZ n M q Λ) :
    HasAlgebraicDimLE n M := by
  sorry

end RealSampling
