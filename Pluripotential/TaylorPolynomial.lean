/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Defs
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Polynomial approximation of entire functions

The truncation of the Taylor series of an entire function of several variables, with the error on
the smaller balls (`exists_mvPolynomial_approx`). See `blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff Real

@[expose] public noncomputable section

namespace Pluripotential

variable {m : ℕ}

/-- The homogeneous part of degree `j` of the Taylor series of `f` at `0`, as a polynomial. -/
private def taylorPart (f : Cn m → ℂ) (j : ℕ) : MvPolynomial (Fin m) ℂ :=
  ∑ r : Fin j → Fin m, MvPolynomial.C ((j.factorial : ℂ)⁻¹ *
    iteratedFDeriv ℂ j f 0 fun i ↦ EuclideanSpace.single (r i) 1) * ∏ i, MvPolynomial.X (r i)

private theorem totalDegree_taylorPart_le (f : Cn m → ℂ) (j : ℕ) :
    (taylorPart f j).totalDegree ≤ j := by
  refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

private theorem eval_taylorPart (f : Cn m → ℂ) (j : ℕ) (z : Cn m) :
    MvPolynomial.eval (fun i ↦ z i) (taylorPart f j) =
      (j.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ j f 0 fun _ ↦ z := by
  have hz : (∑ i, z i • EuclideanSpace.single i (1 : ℂ)) = z := by
    simpa using (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr z
  have h : (iteratedFDeriv ℂ j f 0 fun _ ↦ z) =
      ∑ r : Fin j → Fin m, (∏ i, z (r i)) *
        iteratedFDeriv ℂ j f 0 fun i ↦ EuclideanSpace.single (r i) 1 := by
    conv_lhs => rw [← hz]
    rw [← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  rw [h, taylorPart, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  ring

/-- Cauchy's estimate for the coefficients of `f` on the line through `z`. -/
private theorem norm_taylorCoeff_le {f : Cn m → ℂ} (hf : Differentiable ℂ f) {R S q : ℝ}
    (hR : 0 < R) (hS0 : 0 ≤ S) (hS : ∀ x : Cn m, ‖x‖ = R → ‖f x‖ ≤ S) {z : Cn m}
    (hz : ‖z‖ ≤ q * R) (hq0 : 0 ≤ q) {j : ℕ} (hj : 1 ≤ j) :
    ‖(j.factorial : ℂ)⁻¹ * iteratedDeriv j (fun t : ℂ ↦ f (t • z)) 0‖ ≤ q ^ j * S := by
  have : NeZero j := ⟨by omega⟩
  have hg : Differentiable ℂ fun t : ℂ ↦ f (t • z) :=
    hf.comp ((ContinuousLinearMap.id ℂ ℂ).smulRight z).differentiable
  rcases eq_or_ne z 0 with h | h
  · have : iteratedDeriv j (fun t : ℂ ↦ f (t • z)) 0 = 0 := by
      simp only [h, smul_zero, iteratedDeriv_const, ite_eq_right (NeZero.ne j)]
    rw [this, mul_zero, norm_zero]
    exact mul_nonneg (pow_nonneg hq0 _) hS0
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h
  have hr : 0 < R / ‖z‖ := div_pos hR hz0
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (hg.diffContOnCl) (C := S) (c := 0) fun t ht ↦ by
      refine hS _ ?_
      rw [mem_sphere_zero_iff_norm] at ht
      rw [norm_smul, ht, div_mul_cancel₀ _ hz0.ne']
  have h2 : (‖z‖ / R) ^ j ≤ q ^ j :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hR).2 hz) j
  have hj0 : (0 : ℝ) < j.factorial := by positivity
  simp only [norm_mul, norm_inv, RCLike.norm_natCast]
  rw [inv_mul_le_iff₀ hj0]
  refine h1.trans ?_
  rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (pow_pos hR j)]
  rw [div_pow, div_le_iff₀ (pow_pos hR j)] at h2
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hj0.le hS0)
  nlinarith

/-- The Taylor series of an entire function, truncated: the error is geometrically small inside a
sphere on which the function is bounded. -/
theorem exists_mvPolynomial_approx {f : Cn m → ℂ} (hf : Differentiable ℂ f) {R S : ℝ}
    (hR : 0 < R) (hS0 : 0 ≤ S) (hS : ∀ x : Cn m, ‖x‖ = R → ‖f x‖ ≤ S) (N : ℕ) :
    ∃ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ N ∧ ∀ (z : Cn m) (q : ℝ), ‖z‖ ≤ q * R →
      0 < q → q ≤ 1 / 2 → ‖f z - MvPolynomial.eval (fun i ↦ z i) p‖ ≤ 2 * q ^ (N + 1) * S := by
  refine ⟨∑ j ∈ Finset.range (N + 1), taylorPart f j, ?_, fun z q hz hq0 hq ↦ ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
    exact (totalDegree_taylorPart_le f j).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  -- the restriction of `f` to the line through `z`
  set L : ℂ →L[ℂ] Cn m := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  set g : ℂ → ℂ := fun t ↦ f (t • z)
  have hg : Differentiable ℂ g := hf.comp L.differentiable
  have hfs : ContDiff ℂ ∞ f := by
    have : AnalyticOnNhd ℂ f univ :=
      (hf.differentiableOn).analyticOnNhd_of_finiteDimensional isOpen_univ
    exact contDiffOn_univ.1 (this.contDiffOn uniqueDiffOn_univ)
  have hder : ∀ j, iteratedDeriv j g 0 = iteratedFDeriv ℂ j f 0 fun _ ↦ z := by
    intro j
    have h := L.iteratedFDeriv_comp_right hfs 0 (i := j) (by exact_mod_cast le_top)
    rw [iteratedDeriv_eq_iteratedFDeriv, show g = f ∘ L from rfl, h, map_zero,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun _ ↦ one_smul ℂ z)
  set a : ℕ → ℂ := fun j ↦ (j.factorial : ℂ)⁻¹ * iteratedDeriv j g 0 with ha
  have hsum : HasSum a (f z) := by
    have h := Complex.hasSum_taylorSeries_of_entire hg 0 1
    have hg1 : g 1 = f z := congrArg f (one_smul ℂ z)
    rw [hg1] at h
    refine h.congr_fun fun j ↦ ?_
    simp [ha]
  have heval : MvPolynomial.eval (fun i ↦ z i) (∑ j ∈ Finset.range (N + 1), taylorPart f j) =
      ∑ j ∈ Finset.range (N + 1), a j := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_taylorPart, ← hder]
  have hcoef : ∀ j, 1 ≤ j → ‖a j‖ ≤ q ^ j * S := fun j hj ↦
    norm_taylorCoeff_le hf hR hS0 hS hz hq0.le hj
  have htail : HasSum (fun j ↦ a (j + (N + 1))) (f z - ∑ j ∈ Finset.range (N + 1), a j) :=
    (hasSum_nat_add_iff' (N + 1)).2 hsum
  have hgeo : HasSum (fun j ↦ q ^ (j + (N + 1)) * S) (q ^ (N + 1) * (1 - q)⁻¹ * S) := by
    have := ((hasSum_geometric_of_lt_one hq0.le (by linarith)).mul_left (q ^ (N + 1))).mul_right S
    refine this.congr_fun fun j ↦ ?_
    rw [pow_add, mul_comm (q ^ j)]
  rw [heval, ← htail.tsum_eq]
  refine (tsum_of_norm_bounded hgeo fun j ↦ hcoef _ (by omega)).trans ?_
  have h1 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0.le (N + 1))
  have := mul_le_mul_of_nonneg_right this hS0
  linarith

end Pluripotential
