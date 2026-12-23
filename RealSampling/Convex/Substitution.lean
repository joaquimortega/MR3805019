/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Algebra.PolySpace

/-!
# Polynomials on `ℝⁿ` and substitutions

Two facts used for the comparison sets of Theorem 4 of Berman and Ortega-Cerdà: the value of a
polynomial after a substitution, and the continuity of polynomials on `ℝⁿ`. See
`blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ}

/-- The value of `p` after the substitution `X i ↦ g i` is the value of `p` at the values of the
`g i`. -/
theorem eval_mvPolynomial_aeval {σ τ : Type*} (g : σ → MvPolynomial τ ℝ) (y : τ → ℝ)
    (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval y (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval y (g i)) p := by
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  rfl

/-- A polynomial in the coordinates is continuous on `ℝⁿ`. -/
theorem continuous_eval_coord (p : MvPolynomial (Fin n) ℝ) :
    Continuous fun x : Rn n ↦ MvPolynomial.eval (fun i ↦ x i) p :=
  (MvPolynomial.continuous_eval p).comp (by fun_prop)

/-- The value after the substitution of one-variable polynomials. -/
theorem eval_polynomial_aeval {σ : Type*} (g : σ → Polynomial ℝ) (t : ℝ)
    (p : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval g p).eval t = MvPolynomial.eval (fun i ↦ (g i).eval t) p := by
  rw [← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.aeval_eq_eval]
  exact MvPolynomial.comp_aeval_apply _ _ p

end RealSampling
