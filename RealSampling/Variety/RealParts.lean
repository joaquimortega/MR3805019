/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Equilibrium
public import RealSampling.Equilibrium
public import RealSampling.Extremal.Proposition7
public import RealSampling.Hilbert.OffDiagonal

/-!
# Complex polynomials at the real points, and the image of a measure in `ℂᵐ`

A complex polynomial is `re + i im`, where `re` and `im` have the real and the imaginary parts of
the coefficients. With this, the integrals of `|p|²` and the Bernstein–Markov property for the image
in `ℂᵐ` of a measure on `M ⊆ ℝᵐ` follow from the real ones.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)}

/-- The real polynomial with the real parts of the coefficients. -/
noncomputable abbrev reCoeff (p : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℝ :=
  coeffPart Complex.reCLM.toLinearMap.toAddMonoidHom p

/-- The real polynomial with the imaginary parts of the coefficients. -/
noncomputable abbrev imCoeff (p : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℝ :=
  coeffPart Complex.imCLM.toLinearMap.toAddMonoidHom p

/-- A complex polynomial is `re + i im`, with the real and imaginary parts of the coefficients. -/
theorem polyEval_eq_re_add_im (p : MvPolynomial (Fin m) ℂ) (z : Cn m) :
    Pluripotential.polyEval p z =
      Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) (reCoeff p)) z +
        Complex.I * Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) (imCoeff p)) z := by
  have h : p = MvPolynomial.map (algebraMap ℝ ℂ) (reCoeff p) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (imCoeff p) := by
    ext d
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, reCoeff, imCoeff, coeff_coeffPart,
      Complex.coe_algebraMap]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  conv_lhs => rw [h]
  simp only [Pluripotential.polyEval, map_add, map_mul, MvPolynomial.eval_C]

/-- The value of a real polynomial at a real point. -/
theorem polyEval_map_toCn (q : MvPolynomial (Fin m) ℝ) (x : Rn m) :
    Pluripotential.polyEval (MvPolynomial.map (algebraMap ℝ ℂ) q) (toCn x) =
      (MvPolynomial.eval (fun i ↦ x i) q : ℂ) :=
  (MvPolynomial.map_eval (algebraMap ℝ ℂ) (fun i ↦ x i) q).symm

/-- The value of a complex polynomial at a real point. -/
theorem polyEval_toCn (p : MvPolynomial (Fin m) ℂ) (x : Rn m) :
    Pluripotential.polyEval p (toCn x) = (MvPolynomial.eval (fun i ↦ x i) (reCoeff p) : ℂ) +
      Complex.I * (MvPolynomial.eval (fun i ↦ x i) (imCoeff p) : ℂ) := by
  rw [polyEval_eq_re_add_im, polyEval_map_toCn, polyEval_map_toCn]

/-- The inclusion of `M` in `ℂᵐ` is continuous. -/
theorem continuous_toCn_val :
    Continuous fun x : M ↦ toCn (x : Rn m) :=
  Pluripotential.continuous_toCn.comp continuous_subtypeVal

/-- The set of real points of `ℂᵐ` is measurable. -/
theorem measurableSet_range_toCn :
    MeasurableSet (range (Pluripotential.toCn : Rn m → Cn m)) := by
  have h : range (Pluripotential.toCn : Rn m → Cn m) =
      {z | Pluripotential.toCn (Pluripotential.reCn z) = z} := by
    refine Subset.antisymm ?_ fun z hz ↦ ⟨_, hz⟩
    rintro _ ⟨x, rfl⟩
    exact congrArg Pluripotential.toCn (Pluripotential.reCn_toCn x)
  rw [h]
  exact (isClosed_eq (Pluripotential.continuous_toCn.comp Pluripotential.reCn.continuous)
    continuous_id).measurableSet

/-- The image in `ℂᵐ` of a measure on `M` is carried by the real points. -/
theorem map_toCn_compl_range (ν : Measure M) :
    (ν.map fun x : M ↦ toCn (x : Rn m)) (range (Pluripotential.toCn : Rn m → Cn m))ᶜ = 0 := by
  rw [Measure.map_apply continuous_toCn_val.measurable measurableSet_range_toCn.compl]
  exact measure_mono_null (t := ∅) (fun x hx ↦ hx (mem_range_self _)) measure_empty

/-- The integral for the weighted measure. -/
theorem integral_weightedMeasure_eq {μ : Measure M} {φ : M → ℝ} (hφ : Continuous φ) (k : ℕ)
    (f : M → ℝ) :
    ∫ x, f x ∂weightedMeasure μ φ k = ∫ x, f x * Real.exp (-(k * φ x)) ∂μ := by
  rw [weightedMeasure, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]

/-- The integral of `|p|² e^{-kΦ}` for the image of the measure in `ℂᵐ`. -/
theorem integral_sq_norm_map {μ : Measure M} {φ : M → ℝ} (hμ : IsWeightedMeasure M μ φ)
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ μ.support, Φ (toCn x) = φ x) {k : ℕ}
    {p : MvPolynomial (Fin m) ℂ} (hp : p.totalDegree ≤ k) :
    ∫ z, ‖Pluripotential.polyEval p z‖ ^ 2 * Real.exp (-(k * Φ z))
        ∂(μ.map fun x : M ↦ toCn (x : Rn m)) =
      (∫ x, polyFun M (reCoeff p) x ^ 2 ∂weightedMeasure μ φ k) +
        ∫ x, polyFun M (imCoeff p) x ^ 2 ∂weightedMeasure μ φ k := by
  have hL := hμ.isL2Space k k
  have hmem (q : MvPolynomial (Fin m) ℝ) (hq : q.totalDegree ≤ p.totalDegree) :
      polyFun M q ∈ polySpace M k := mem_polySpace_iff.2 ⟨q, hq.trans hp, rfl⟩
  have hre := hmem _ (totalDegree_coeffPart_le Complex.reCLM.toLinearMap.toAddMonoidHom p)
  have him := hmem _ (totalDegree_coeffPart_le Complex.imCLM.toLinearMap.toAddMonoidHom p)
  have hc : Continuous fun z : Cn m ↦
      ‖Pluripotential.polyEval p z‖ ^ 2 * Real.exp (-(k * Φ z)) :=
    ((Pluripotential.continuous_polyEval p).norm.pow 2).mul (by fun_prop)
  rw [integral_map continuous_toCn_val.measurable.aemeasurable hc.aestronglyMeasurable,
    ← integral_add (hL.memLp _ hre).integrable_sq (hL.memLp _ him).integrable_sq,
    integral_weightedMeasure_eq hμ.continuous]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae] with x hx
  rw [hΦφ x hx, Complex.sq_norm, polyEval_toCn, mul_comm Complex.I, Complex.normSq_add_mul_I,
    polyFun_apply, polyFun_apply]

/-- The Bernstein–Markov property for the image of the measure in `ℂᵐ`. -/
theorem hasBernsteinMarkov_map {μ : Measure M} {φ : M → ℝ} {K : ℕ → M → M → ℝ}
    (hBM : BernsteinMarkov μ φ K) (hμ : IsWeightedMeasure M μ φ) (hK : IsPolyKernel M μ φ K)
    {Φ : Cn m → ℝ} (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ μ.support, Φ (toCn x) = φ x) :
    Pluripotential.HasBernsteinMarkov (μ.map fun x : M ↦ toCn (x : Rn m))
      ((fun x : M ↦ toCn (x : Rn m)) '' μ.support) Φ := by
  intro ε hε
  obtain ⟨C, hC⟩ := hBM ε hε
  refine ⟨C, fun k _ p hp ↦ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hL := hμ.isL2Space k k
  have key (q : MvPolynomial (Fin m) ℝ) (hq : q.totalDegree ≤ p.totalDegree) :
      polyFun M q x ^ 2 * Real.exp (-(k * φ x)) ≤
        C * Real.exp (ε * k) * ∫ y, polyFun M q y ^ 2 ∂weightedMeasure μ φ k := by
    have h := (hK k).sq_le hL (mem_polySpace_iff.2 ⟨q, hq.trans hp, rfl⟩) x
    refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hC k x hx) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [integral_sq_norm_map hμ hΦ hΦφ hp, mul_add, hΦφ x hx, Complex.sq_norm, polyEval_toCn,
    mul_comm Complex.I, Complex.normSq_add_mul_I, add_mul]
  exact add_le_add (key _ (totalDegree_coeffPart_le Complex.reCLM.toLinearMap.toAddMonoidHom p))
    (key _ (totalDegree_coeffPart_le Complex.imCLM.toLinearMap.toAddMonoidHom p))

end RealSampling
