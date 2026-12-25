/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Gram
public import Pluripotential.Variety.Defs

/-!
# Gram determinants for the polynomials on a variety

The polynomials of degree at most `k` are considered as functions on `X`. Orthonormal bases, the
Bergman function, and the two inequalities for the logarithm of the Gram determinant, as in
`Pluripotential/Gram.lean` for `X = ℂⁿ`; and an estimate of the integral of the Bergman function
over a set from an estimate on a subspace.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

/-- The measure `ρ` is carried by `X`, all the polynomials of degree at most `k` are square
integrable for the weight `e^{-kψ}`, and the norm is not zero for those that do not vanish on `X`. -/
structure IsAdmissibleOn (X : Set (Cn m)) (ρ : Measure (Cn m)) (ψ : Cn m → ℝ) (k : ℕ) : Prop where
  compl_eq_zero : ρ Xᶜ = 0
  integrable : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k →
    Integrable (fun y ↦ ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))) ρ
  pos : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → (∃ y ∈ X, polyEval p y ≠ 0) →
    0 < ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ

/-- There are polynomials of degree at most `k` whose restrictions are a basis of `polySpaceOn`. -/
theorem exists_basisOn (X : Set (Cn m)) (k : ℕ) :
    ∃ b : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ, (∀ i, (b i).totalDegree ≤ k) ∧
      LinearIndependent ℂ (fun i ↦ evalOn X (b i)) ∧
      Submodule.span ℂ (range fun i ↦ evalOn X (b i)) = polySpaceOn X k := by
  sorry

/-- A fixed basis of `polySpaceOn X k`. -/
noncomputable def basisOn (X : Set (Cn m)) (k : ℕ) : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ :=
  (exists_basisOn X k).choose

/-- `L_k(ρ, ψ) = -(k N_k)⁻¹ log det` of the Gram matrix of the basis `basisOn X k`. -/
noncomputable def logGramOn (X : Set (Cn m)) (ρ : Measure (Cn m)) (ψ : Cn m → ℝ) (k : ℕ) : ℝ :=
  -((k : ℝ) * polyDim X k)⁻¹ * Real.log (Matrix.of fun i j ↦
    polyInner ρ ψ k (basisOn X k j) (basisOn X k i)).det.re

variable {X : Set (Cn m)} {ρ : Measure (Cn m)} {ψ : Cn m → ℝ} {k : ℕ}

theorem IsAdmissibleOn.exists_isONBOn (h : IsAdmissibleOn X ρ ψ k) : ∃ e, IsONBOn X ρ ψ k e := by
  sorry

variable {e : Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}

/-- The integral of the Bergman function is the dimension. -/
theorem IsONBOn.integral_bergmanOn (h : IsAdmissibleOn X ρ ψ k) (he : IsONBOn X ρ ψ k e) :
    Integrable (bergmanOn ψ k e) ρ ∧ ∫ y, bergmanOn ψ k e y ∂ρ = polyDim X k := by
  sorry

theorem IsONBOn.sq_norm_le (h : IsAdmissibleOn X ρ ψ k) (he : IsONBOn X ρ ψ k e)
    {p : MvPolynomial (Fin m) ℂ} (hp : p.totalDegree ≤ k) {y : Cn m} (hy : y ∈ X) :
    ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ≤
      bergmanOn ψ k e y * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂ρ := by
  sorry

theorem IsONBOn.bergmanOn_le (h : IsAdmissibleOn X ρ ψ k) (he : IsONBOn X ρ ψ k e) {y : Cn m}
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k →
      ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ≤
        M * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂ρ) :
    bergmanOn ψ k e y ≤ M := by
  sorry

/-- (G1): comparison of the two norms. -/
theorem logGramOn_le_add {ρ' : Measure (Cn m)} {ψ' : Cn m → ℝ} (hk : 1 ≤ k) (hX : X.Nonempty)
    (h : IsAdmissibleOn X ρ ψ k) (h' : IsAdmissibleOn X ρ' ψ' k) {c : ℝ} (hc : 0 < c)
    (hle : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k →
      ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ ≤
        c * ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ' y)) ∂ρ') :
    logGramOn X ρ' ψ' k ≤ logGramOn X ρ ψ k + (k : ℝ)⁻¹ * Real.log c := by
  sorry

/-- (G2): change of the weight. -/
theorem logGramOn_sub_le {ψ' : Cn m → ℝ} (hk : 1 ≤ k) (hX : X.Nonempty)
    (h : IsAdmissibleOn X ρ ψ k) (h' : IsAdmissibleOn X ρ ψ' k) (he : IsONBOn X ρ ψ k e)
    (hint : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → Integrable (fun y ↦
      (ψ' y - ψ y) * (‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)))) ρ) :
    logGramOn X ρ ψ' k - logGramOn X ρ ψ k ≤
      (polyDim X k : ℝ)⁻¹ * ∫ y, (ψ' y - ψ y) * bergmanOn ψ k e y ∂ρ := by
  sorry

/-- If the functions of the subspace `V` have at most the part `τ` of their norm on the set `E`,
then the integral of the Bergman function over `E` is at most `codim V + τ dim V`. -/
theorem IsONBOn.setIntegral_bergmanOn_le (h : IsAdmissibleOn X ρ ψ k) (he : IsONBOn X ρ ψ k e)
    {V : Submodule ℂ (X → ℂ)} (hV : V ≤ polySpaceOn X k) {E : Set (Cn m)} (hE : MeasurableSet E)
    {τ : ℝ} (hτ : ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → evalOn X p ∈ V →
      ∫ y in E, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ ≤
        τ * ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ) :
    ∫ y in E, bergmanOn ψ k e y ∂ρ ≤
      polyDim X k - Module.finrank ℂ V + τ * Module.finrank ℂ V := by
  sorry

end Pluripotential
