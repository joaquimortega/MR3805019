/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Mass
public import Pluripotential.Variety.Defs
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Plurisubharmonic functions on open sets

Smooth plurisubharmonic functions on open subsets of `ℂⁿ`: composition with holomorphic maps, the
Monge–Ampère density under a holomorphic change of variables, the sub-mean value property, extension
from a ball to `ℂⁿ`. See `blueprint/M18_Varieties.md`, section 2.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder ComplexConjugate

public section

namespace Pluripotential

variable {m n : ℕ}

/-- A smooth plurisubharmonic function on `ℂⁿ` is one on every set. -/
theorem IsSmoothPsh.isSmoothPshOn {u : Cn n → ℝ} (hu : IsSmoothPsh u) (Ω : Set (Cn n)) :
    IsSmoothPshOn u Ω :=
  ⟨hu.contDiff.contDiffOn, fun z _ ↦ hu.posSemidef z⟩

/-- A smooth plurisubharmonic function on an open set is `C²` at its points. -/
theorem IsSmoothPshOn.contDiffAt {u : Cn n → ℝ} {Ω : Set (Cn n)} (hu : IsSmoothPshOn u Ω)
    (hΩ : IsOpen Ω) {z : Cn n} (hz : z ∈ Ω) : ContDiffAt ℝ 2 u z :=
  (hu.contDiffOn.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast)

/-- The complex Hessian is positive semidefinite if and only if the Levi form is nonnegative. -/
private theorem posSemidef_iff_re_leviForm {u : Cn n → ℝ} {z : Cn n}
    (hu : ContDiffAt ℝ 2 u z) :
    (complexHessian u z).PosSemidef ↔ ∀ v, 0 ≤ (TauCeti.leviForm u z v v).re := by
  rw [posSemidef_complexHessian_iff hu]
  refine forall_congr' fun v ↦ ?_
  rw [TauCeti.re_leviForm_apply]
  constructor <;> intro h <;> linarith

/-- Composition with a holomorphic map. -/
theorem IsSmoothPshOn.comp {u : Cn m → ℝ} {O : Set (Cn m)} (hu : IsSmoothPshOn u O) (hO : IsOpen O)
    {F : Cn n → Cn m} {W : Set (Cn n)} (hW : IsOpen W) (hF : DifferentiableOn ℂ F W)
    (hFO : MapsTo F W O) : IsSmoothPshOn (fun w ↦ u (F w)) W := by
  have hFa : ∀ w ∈ W, AnalyticAt ℂ F w := fun w hw ↦
    hF.analyticAt_of_finiteDimensional (hW.mem_nhds hw)
  have hFs : ContDiffOn ℝ ∞ F W := fun w hw ↦
    ((hFa w hw).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  refine ⟨hu.contDiffOn.comp hFs hFO, fun w hw ↦ ?_⟩
  have hu2 := hu.contDiffAt hO (hFO hw)
  have hF2 : ContDiffAt ℂ 2 F w := (hFa w hw).contDiffAt
  have hc : ContDiffAt ℝ 2 (u ∘ F) w := hu2.comp w (hF2.restrict_scalars ℝ)
  refine (posSemidef_iff_re_leviForm hc).2 fun v ↦ ?_
  rw [TauCeti.leviForm_comp_apply hu2 hF2]
  exact (posSemidef_iff_re_leviForm hu2).1 (hu.posSemidef _ (hFO hw)) _

/-- The complex Hessian of `u ∘ T` is `Aᵀ H Ā`, where `A` is the matrix of the derivative of the
holomorphic map `T`. -/
private theorem complexHessian_comp {u : Cn n → ℝ} {T : Cn n → Cn n} {z : Cn n}
    (hu : ContDiffAt ℝ 2 u (T z)) (hT : AnalyticAt ℂ T z) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, fderiv ℂ T z (EuclideanSpace.single j 1) =
      ∑ k, A k j • EuclideanSpace.single k 1) :
    complexHessian (fun w ↦ u (T w)) z =
      A.transpose * complexHessian u (T z) * A.transpose.conjTranspose := by
  have hT2 : ContDiffAt ℂ 2 T z := hT.contDiffAt
  have hc : ContDiffAt ℝ 2 (u ∘ T) z := hu.comp z (hT2.restrict_scalars ℝ)
  ext i j
  change complexHessian (u ∘ T) z i j = _
  rw [complexHessian_apply_leviForm hc, TauCeti.leviForm_comp_apply hu hT2, hA, hA]
  simp only [map_sum, LinearMap.map_smulₛₗ, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    complexHessian_apply_leviForm hu, Finset.mul_sum, Finset.sum_mul, RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The Monge–Ampère density and a holomorphic change of variables. -/
theorem maDensity_comp {u : Cn n → ℝ} {T : Cn n → Cn n} {z : Cn n} (hu : ContDiffAt ℝ 2 u (T z))
    (hT : AnalyticAt ℂ T z) :
    maDensity (fun w ↦ u (T w)) z =
      ‖LinearMap.det (fderiv ℂ T z : Cn n →ₗ[ℂ] Cn n)‖ ^ 2 * maDensity u (T z) := by
  set b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis with hb
  set A := LinearMap.toMatrix b b (fderiv ℂ T z : Cn n →ₗ[ℂ] Cn n) with hAdef
  have hA : ∀ j, fderiv ℂ T z (EuclideanSpace.single j 1) =
      ∑ k, A k j • EuclideanSpace.single k 1 := fun j ↦ by
    have h := b.sum_repr (fderiv ℂ T z (b j))
    simp only [hb, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [hAdef, hb, LinearMap.toMatrix_apply]
  have hdet : LinearMap.det (fderiv ℂ T z : Cn n →ₗ[ℂ] Cn n) = A.det :=
    (LinearMap.det_toMatrix b _).symm
  have hr : (complexHessian u (T z)).det = ((complexHessian u (T z)).det.re : ℂ) := by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [starRingEnd_apply, ← Matrix.det_conjTranspose, (isHermitian_complexHessian hu).eq]
  rw [maDensity, maDensity, complexHessian_comp hu hT A hA, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, Matrix.det_transpose, hdet, mul_right_comm, RCLike.star_def,
    Complex.mul_conj', hr, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.ofReal_re]
  ring

/-- The function `log |g|²` is pluriharmonic where the holomorphic function `g` does not vanish. -/
theorem complexHessian_log_sq_norm {g : Cn n → ℂ} {z : Cn n} (hg : AnalyticAt ℂ g z)
    (h0 : g z ≠ 0) : complexHessian (fun w ↦ Real.log (‖g w‖ ^ 2)) z = 0 := by
  have hg2 : ContDiffAt ℂ 2 g z := hg.contDiffAt
  have hc : ContDiffAt ℝ 2 (fun w ↦ Real.log (‖g w‖ ^ 2)) z :=
    ((hg2.restrict_scalars ℝ).norm_sq ℂ).log (by positivity)
  ext i j
  rw [complexHessian_apply_leviForm hc, TauCeti.leviForm_log_norm_sq_eq_zero hg2 h0]
  simp

/-- A polynomial is a holomorphic function. -/
private theorem differentiable_polyEval (p : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (polyEval p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : polyEval (n := n) (MvPolynomial.C a) = fun _ ↦ a := by
      funext z
      simp [polyEval]
    rw [h]
    exact differentiable_const a
  | add p q hp hq =>
    have h : polyEval (p + q) = polyEval p + polyEval q := by
      funext z
      simp [polyEval]
    rw [h]
    exact hp.add hq
  | mul_X p i hp =>
    have h : polyEval (p * MvPolynomial.X i) = polyEval p * fun z ↦ z i := by
      funext z
      simp [polyEval]
    rw [h]
    exact hp.mul (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable

/-- The function `log (|p|² + τ)` is smooth and plurisubharmonic. -/
theorem isSmoothPsh_log_sq_norm_add (p : MvPolynomial (Fin n) ℂ) {τ : ℝ} (hτ : 0 < τ) :
    IsSmoothPsh fun z ↦ Real.log (‖polyEval p z‖ ^ 2 + τ) := by
  set F : Cn n → Cn 1 := fun z ↦ (polyEval p z / (Real.sqrt τ : ℂ)) •
    EuclideanSpace.single (0 : Fin 1) (1 : ℂ) with hF
  have hFd : Differentiable ℂ F := fun z ↦
    ((differentiable_polyEval p z).mul_const (Real.sqrt τ : ℂ)⁻¹).smul_const _
  have h := (isSmoothPsh_logWeight.isSmoothPshOn (univ : Set (Cn 1))).comp isOpen_univ
    isOpen_univ hFd.differentiableOn (mapsTo_univ F univ)
  have h' : IsSmoothPsh fun z ↦ logWeight (F z) :=
    ⟨contDiffOn_univ.1 h.contDiffOn, fun z ↦ h.posSemidef z (mem_univ z)⟩
  have heq : (fun z ↦ Real.log (‖polyEval p z‖ ^ 2 + τ)) =
      fun z ↦ logWeight (F z) + Real.log τ := by
    funext z
    have h1 : (0 : ℝ) < 1 + ‖F z‖ ^ 2 := by positivity
    rw [logWeight, ← Real.log_mul h1.ne' hτ.ne']
    congr 1
    simp only [hF, norm_smul, PiLp.norm_single, norm_one, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg τ), div_pow, Real.sq_sqrt hτ.le]
    field_simp
    ring
  rw [heq]
  exact h'.add_const _

/-- The Monge–Ampère density increases if a plurisubharmonic function is added. -/
theorem maDensity_le_maDensity_add {u v : Cn n → ℝ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hu : IsSmoothPshOn u Ω) (hv : IsSmoothPshOn v Ω) {z : Cn n} (hz : z ∈ Ω) :
    maDensity u z ≤ maDensity (fun w ↦ u w + v w) z := by
  rw [maDensity, maDensity, complexHessian_add (hu.contDiffAt hΩ hz) (hv.contDiffAt hΩ hz)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Complex.le_def.1 ((hu.posSemidef z hz).det_le_det_add (hv.posSemidef z hz))).1

/-- The maximum principle in the unit disc: a `C²` function with nonnegative Levi form is at the
centre at most its supremum on the circle. -/
private theorem le_of_forall_sphere_le {f : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hVc : closedBall (0 : ℂ) 1 ⊆ V) (hf : ContDiffOn ℝ 2 f V)
    (hL : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ (TauCeti.leviForm f t 1 1).re) {M : ℝ}
    (hM : ∀ t ∈ sphere (0 : ℂ) 1, f t ≤ M) : f 0 ≤ M := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set g : ℂ → ℝ := fun t ↦ f t + η * ‖t‖ ^ 2 with hg
  have hq : ContDiff ℝ 2 fun t : ℂ ↦ ‖t‖ ^ 2 := contDiff_norm_sq ℂ
  have hgc : ContinuousOn g (closedBall 0 1) :=
    (hf.continuousOn.mono hVc).add (continuous_const.mul hq.continuous).continuousOn
  obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    (nonempty_closedBall.2 zero_le_one) hgc
  have h0 : g 0 ≤ g t₀ := hmax (mem_closedBall_self zero_le_one)
  have hsph : t₀ ∈ sphere (0 : ℂ) 1 := by
    refine mem_sphere.2 (le_antisymm (mem_closedBall.1 ht₀) (not_lt.1 fun hlt ↦ ?_))
    have hf2 : ContDiffAt ℝ 2 f t₀ := hf.contDiffAt (hV.mem_nhds (hVc ht₀))
    have hq2 : ContDiffAt ℝ 2 (η • fun t : ℂ ↦ ‖t‖ ^ 2) t₀ := hq.contDiffAt.const_smul η
    have hloc : IsLocalMax g t₀ := hmax.isLocalMax
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.2 hlt)) ball_subset_closedBall)
    have hle := TauCeti.re_leviForm_nonpos_of_isLocalMax (f := g) (x := t₀)
      (hf2.add hq2) hloc 1
    rw [show g = f + η • fun t : ℂ ↦ ‖t‖ ^ 2 from rfl, TauCeti.leviForm_add hf2 hq2,
      TauCeti.leviForm_smul, TauCeti.leviForm_norm_sq] at hle
    have h1 := hL t₀ (mem_ball.2 hlt)
    simp [inner_self_eq_norm_sq_to_K] at hle h1
    linarith
  have h1 : ‖t₀‖ = 1 := by simpa using hsph
  have := hM t₀ hsph
  simp only [hg, norm_zero, h1] at h0
  linarith

/-- The real part of a trigonometric polynomial is that of a holomorphic polynomial on the unit
circle. -/
private theorem exists_polynomial_re_eq {T : ℝ} {q : C(AddCircle T, ℂ)}
    (hq : q ∈ Submodule.span ℂ (range (@AddCircle.fourier T))) (c : ℂ) :
    ∃ P : Polynomial ℂ, ∀ x : AddCircle T, (c * q x).re = (P.eval (x.toCircle : ℂ)).re := by
  induction hq using Submodule.span_induction generalizing c with
  | mem q hq =>
    obtain ⟨k, rfl⟩ := hq
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · refine ⟨Polynomial.C c * Polynomial.X ^ k, fun x ↦ ?_⟩
      simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]
    · refine ⟨Polynomial.C (conj c) * Polynomial.X ^ k, fun x ↦ ?_⟩
      have h : AddCircle.fourier (-(k : ℤ)) x = conj ((x.toCircle : ℂ) ^ k) := by
        rw [AddCircle.fourier_neg]
        simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]
      rw [h, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← Complex.conj_re, map_mul, Complex.conj_conj]
  | zero => exact ⟨0, by simp⟩
  | add q r _ _ hq hr =>
    obtain ⟨P, hP⟩ := hq c
    obtain ⟨Q, hQ⟩ := hr c
    exact ⟨P + Q, fun x ↦ by
      rw [add_apply, mul_add, Complex.add_re, hP, hQ, Polynomial.eval_add,
        Complex.add_re]⟩
  | smul a q _ hq =>
    obtain ⟨P, hP⟩ := hq (c * a)
    exact ⟨P, fun x ↦ by rw [smul_apply, smul_eq_mul, ← mul_assoc, hP]⟩

/-- The real parts of the holomorphic polynomials are dense in the continuous functions on the
unit circle. -/
private theorem exists_polynomial_near {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1)) {ε : ℝ}
    (hε : 0 < ε) : ∃ P : Polynomial ℂ, ∀ t ∈ sphere (0 : ℂ) 1, |f t - (P.eval t).re| < ε := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmem : ∀ x : AddCircle (2 * Real.pi), (x.toCircle : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  let G : C(AddCircle (2 * Real.pi), ℂ) := ⟨fun x ↦ (f x.toCircle : ℂ),
    Complex.continuous_ofReal.comp (hf.comp_continuous
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle) hmem)⟩
  have hG : G ∈
      (Submodule.span ℂ (range (@AddCircle.fourier (2 * Real.pi)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨q, hq, hqG⟩ := Metric.mem_closure_iff.1 hG ε hε
  have key := exists_polynomial_re_eq hq
  obtain ⟨P, hP⟩ := key 1
  refine ⟨P, fun t ht ↦ ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : AddCircle (2 * Real.pi), (x.toCircle : ℂ) = t := by
    obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').surjective ⟨t, ht⟩
    rw [AddCircle.homeomorphCircle_apply] at hx
    exact ⟨x, by rw [hx]⟩
  have h1 : ‖G x - q x‖ < ε := by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist x).trans_lt hqG
  have h2 := (Complex.abs_re_le_norm (G x - q x)).trans_lt h1
  have h3 := hP x
  rw [one_mul] at h3
  rw [Complex.sub_re, h3, hx] at h2
  simpa [G, hx] using h2

/-- The mean of the real part of a polynomial on the unit circle is its value at the centre. -/
private theorem integral_re_eval_exp (P : Polynomial ℂ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (P.eval (Complex.exp (θ * Complex.I))).re =
      2 * Real.pi * (P.eval 0).re := by
  have h : Real.circleAverage (fun t ↦ P.eval t) 0 1 = P.eval 0 :=
    P.differentiable.diffContOnCl.circleAverage
  have hc : Continuous fun θ : ℝ ↦ P.eval (Complex.exp (θ * Complex.I)) :=
    P.continuous.comp (by fun_prop)
  have h2 := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    (hc.intervalIntegrable 0 (2 * Real.pi))
  simp only [Complex.reCLM_apply] at h2
  simp only [Real.circleAverage_def, circleMap, Complex.ofReal_one, one_mul, zero_add] at h
  rw [h2, ← h, Complex.smul_re, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- The sub-mean value property in the unit disc. -/
private theorem le_circle_mean {f : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hVc : closedBall (0 : ℂ) 1 ⊆ V) (hf : ContDiffOn ℝ 2 f V)
    (hL : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ (TauCeti.leviForm f t 1 1).re) :
    f 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp (θ * Complex.I)) := by
  have hfs : ContinuousOn f (sphere 0 1) :=
    hf.continuousOn.mono (sphere_subset_closedBall.trans hVc)
  have hexp : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by simp
  have hfc : Continuous fun θ : ℝ ↦ f (Complex.exp (θ * Complex.I)) :=
    hfs.comp_continuous (by fun_prop) hexp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨P, hP⟩ := exists_polynomial_near hfs (half_pos hε)
  have hPd : ContDiff ℂ 2 fun t ↦ P.eval t := by
    simpa using P.contDiff_aeval (𝕜 := ℂ) 2
  have hPr : ContDiff ℝ 2 fun t ↦ (P.eval t).re :=
    Complex.reCLM.contDiff.comp (hPd.restrict_scalars ℝ)
  -- the maximum principle for `f - Re P`
  have hmax : f 0 + (-1 : ℝ) * (P.eval 0).re ≤ ε / 2 := by
    refine le_of_forall_sphere_le (f := fun t ↦ f t + (-1 : ℝ) * (P.eval t).re) hV hVc
      (hf.add (contDiff_const.mul hPr).contDiffOn) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hf2 : ContDiffAt ℝ 2 f t :=
        hf.contDiffAt (hV.mem_nhds (hVc (ball_subset_closedBall ht)))
      have hP2 : ContDiffAt ℝ 2 ((-1 : ℝ) • fun t ↦ (P.eval t).re) t :=
        hPr.contDiffAt.const_smul (-1 : ℝ)
      rw [show (fun t ↦ f t + (-1 : ℝ) * (P.eval t).re) =
          f + (-1 : ℝ) • fun t ↦ (P.eval t).re from rfl, TauCeti.leviForm_add hf2 hP2,
        TauCeti.leviForm_smul, TauCeti.leviForm_re_eq_zero hPd.contDiffAt]
      simpa using hL t ht
    · have := (abs_lt.1 (hP t ht)).2
      linarith
  -- the mean of `Re P` is at most that of `f` up to `ε / 2`
  have hPc : Continuous fun θ : ℝ ↦ (P.eval (Complex.exp (θ * Complex.I))).re :=
    hPr.continuous.comp (by fun_prop)
  have hint := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    (hPc.intervalIntegrable _ _)
    ((hfc.add (continuous_const : Continuous fun _ : ℝ ↦ ε / 2)).intervalIntegrable _ _)
    fun θ _ ↦ by
      have := (abs_lt.1 (hP _ (hexp θ))).1
      change _ ≤ f (Complex.exp (θ * Complex.I)) + ε / 2
      linarith
  simp only [Pi.add_apply] at hint
  rw [integral_re_eval_exp, intervalIntegral.integral_add (hfc.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have h2 : (P.eval 0).re ≤ (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..2 * Real.pi, f (Complex.exp (θ * Complex.I))) + ε / 2 := by
    rw [inv_mul_eq_div, div_add' _ _ _ Real.two_pi_pos.ne', le_div_iff₀ Real.two_pi_pos]
    linarith
  linarith

/-- The sub-mean value property on the circles of the complex lines. -/
theorem IsSmoothPshOn.le_circle_integral {u : Cn n → ℝ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hu : IsSmoothPshOn u Ω) {z w : Cn n} (h : ∀ t : ℂ, ‖t‖ ≤ 1 → z + t • w ∈ Ω) :
    u z ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, u (z + Complex.exp (θ * Complex.I) • w) := by
  set g : ℂ → Cn n := fun t ↦ z + t • w with hg
  have hgd : ContDiff ℂ 2 g := by fun_prop
  have hd : ∀ t : ℂ, fderiv ℂ g t 1 = w := fun t ↦ by
    have : HasDerivAt g w t := by
      have h := ((hasDerivAt_id t).smul_const w).const_add z
      rw [one_smul] at h
      exact h
    rw [fderiv_apply_one_eq_deriv, this.deriv]
  have hV : IsOpen (g ⁻¹' Ω) := hΩ.preimage hgd.continuous
  have key := le_circle_mean (f := u ∘ g) hV
    (fun t ht ↦ h t (mem_closedBall_zero_iff.1 ht))
    ((hu.contDiffOn.of_le (by norm_cast)).comp (hgd.restrict_scalars ℝ).contDiffOn
      (mapsTo_preimage g Ω)) fun t ht ↦ by
    have hgt : g t ∈ Ω := h t (mem_ball_zero_iff.1 ht).le
    have hu2 := hu.contDiffAt hΩ hgt
    rw [TauCeti.leviForm_comp_apply hu2 hgd.contDiffAt, hd]
    exact (posSemidef_iff_re_leviForm hu2).1 (hu.posSemidef _ hgt) w
  simpa [hg] using key

/-- The regularized maximum at a point: if `θ` is smooth and convex with `0 ≤ θ' ≤ 1`, then the
Hessian of `v + θ (w - v)` is positive semidefinite where those of `v` and `w` are. -/
private theorem posSemidef_regularizedMax {v w : Cn n → ℝ} {z : Cn n}
    (hv2 : ContDiffAt ℝ 2 v z) (hw2 : ContDiffAt ℝ 2 w z)
    (hv : (complexHessian v z).PosSemidef) (hw : (complexHessian w z).PosSemidef)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ s, 0 ≤ deriv θ s) (h1 : ∀ s, deriv θ s ≤ 1)
    (h2 : ∀ s, 0 ≤ deriv (deriv θ) s) :
    (complexHessian (fun y ↦ v y + θ (w y - v y)) z).PosSemidef := by
  have hθ2 : ContDiff ℝ 2 θ := hθ.of_le (by norm_cast)
  have hg : ContDiffAt ℝ 2 (w - v) z := hw2.sub hv2
  have hc : ContDiffAt ℝ 2 (θ ∘ (w - v)) z := hθ2.contDiffAt.comp z hg
  have hsum : ContDiffAt ℝ 2 (fun y ↦ v y + θ (w y - v y)) z := hv2.add hc
  refine (posSemidef_complexHessian_iff hsum).2 fun x ↦ ?_
  have hV := (posSemidef_complexHessian_iff hv2).1 hv x
  have hW := (posSemidef_complexHessian_iff hw2).1 hw x
  have hD : fderiv ℝ (fderiv ℝ (w - v)) z =
      fderiv ℝ (fderiv ℝ w) z - fderiv ℝ (fderiv ℝ v) z := by
    have h := TauCeti.fderiv_fderiv_add (𝕜 := ℝ) (x := z) hg hv2
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hfun : (fun y ↦ v y + θ (w y - v y)) = v + θ ∘ (w - v) := rfl
  have hit : iteratedDeriv 2 θ ((w - v) z) = deriv (deriv θ) ((w - v) z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfun, TauCeti.fderiv_fderiv_add hv2 hc]
  simp only [add_apply,
    TauCeti.fderiv_fderiv_scalar_comp_apply (𝕜 := ℝ) hθ2.contDiffAt hg, hD, hit,
    sub_apply, smul_eq_mul]
  set s := (w - v) z
  set a := fderiv ℝ (w - v) z x
  set b := fderiv ℝ (w - v) z (Complex.I • x)
  nlinarith [mul_nonneg (sub_nonneg.2 (h1 s)) hV, mul_nonneg (h0 s) hW,
    mul_nonneg (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b)) (h2 s)]

/-- The function `Λ (‖z - z₀‖² - c)`, `Λ ≥ 0`, is smooth plurisubharmonic. -/
private theorem isSmoothPsh_mul_norm_sub_sq (z₀ : Cn n) {Λ : ℝ} (hΛ : 0 ≤ Λ) (c : ℝ) :
    IsSmoothPsh fun z ↦ Λ * (‖z - z₀‖ ^ 2 - c) := by
  have hq : ContDiff ℝ ∞ fun z : Cn n ↦ ‖z - z₀‖ ^ 2 :=
    (contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)
  have hpsh : IsSmoothPsh fun z : Cn n ↦ ‖z - z₀‖ ^ 2 := by
    refine ⟨hq, fun z ↦ ?_⟩
    refine (posSemidef_iff_re_leviForm (hq.of_le (by norm_cast)).contDiffAt).2 fun v ↦ ?_
    have hg : ContDiffAt ℂ 2 (fun y : Cn n ↦ y - z₀) z := contDiffAt_id.sub contDiffAt_const
    have hn : ContDiffAt ℝ 2 (fun y : Cn n ↦ ‖y‖ ^ 2) (z - z₀) :=
      (contDiff_norm_sq ℂ).contDiffAt
    rw [show (fun z : Cn n ↦ ‖z - z₀‖ ^ 2) = (fun y : Cn n ↦ ‖y‖ ^ 2) ∘ fun y ↦ y - z₀ from rfl,
      TauCeti.leviForm_comp_apply (g := fun y : Cn n ↦ y - z₀) (b := z) hn hg,
      TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply]
    exact inner_self_nonneg (𝕜 := ℂ)
  have h := (hpsh.combo hpsh hΛ le_rfl).add_const (-(Λ * c))
  have heq : (fun z : Cn n ↦ Λ * (‖z - z₀‖ ^ 2 - c)) =
      fun z ↦ Λ * ‖z - z₀‖ ^ 2 + 0 * ‖z - z₀‖ ^ 2 + -(Λ * c) := by
    funext z
    ring
  rw [heq]
  exact h

/-- The regularized maximum of `g`, smooth plurisubharmonic on `ℂⁿ`, and of `u`, smooth
plurisubharmonic on a ball, is defined on `ℂⁿ` if `u + 1 < g` on a sphere inside the ball. -/
private theorem exists_glue_ball {u g : Cn n → ℝ} {z₀ : Cn n} {r b : ℝ}
    (hu : IsSmoothPshOn u (ball z₀ r)) (hgs : IsSmoothPsh g) (hbr : b < r) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (h0 : ∀ s, 0 ≤ deriv θ s) (h1 : ∀ s, deriv θ s ≤ 1)
    (h2 : ∀ s, 0 ≤ deriv (deriv θ) s) (hl : ∀ s ≤ -1, θ s = 0)
    (hsph : ∀ z, ‖z - z₀‖ = b → u z - g z < -1) :
    ∃ v : Cn n → ℝ, IsSmoothPsh v ∧ (∀ z, ‖z - z₀‖ < b → v z = g z + θ (u z - g z)) ∧
      ∀ z, b ≤ ‖z - z₀‖ → v z = g z := by
  set f : Cn n → ℝ := fun z ↦ g z + θ (u z - g z) with hf
  set v : Cn n → ℝ := fun z ↦ if ‖z - z₀‖ < b then f z else g z with hv
  have hnorm : Continuous fun z : Cn n ↦ ‖z - z₀‖ := by fun_prop
  have hzr (z : Cn n) (hz : ‖z - z₀‖ ≤ b) : z ∈ ball z₀ r := by
    rw [mem_ball_iff_norm]
    exact hz.trans_lt hbr
  -- near the sphere of radius `b` and outside it, `v` is `g`
  have hout (z : Cn n) (hz : b ≤ ‖z - z₀‖) : v =ᶠ[𝓝 z] g := by
    rcases hz.lt_or_eq with h | h
    · filter_upwards [(isOpen_lt continuous_const hnorm).mem_nhds h] with y hy
      exact ite_eq_right (not_lt.2 (le_of_lt hy))
    · have hcont : ContinuousAt (fun y ↦ u y - g y) z :=
        (hu.contDiffAt isOpen_ball (hzr z h.ge)).continuousAt.sub
          hgs.contDiff.continuous.continuousAt
      filter_upwards [hcont.eventually_lt_const (hsph z h.symm)] with y hy
      simp only [hv, hf, hl _ hy.le, add_zero, ite_self]
  have hin (z : Cn n) (hz : ‖z - z₀‖ < b) : v =ᶠ[𝓝 z] f := by
    filter_upwards [(isOpen_lt hnorm continuous_const).mem_nhds hz] with y hy
    exact ite_eq_left hy
  refine ⟨v, ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_, fun z ↦ ?_⟩,
    fun z hz ↦ (hin z hz).self_of_nhds, fun z hz ↦ (hout z hz).self_of_nhds⟩
  · rcases lt_or_ge ‖z - z₀‖ b with h | h
    · have huz : ContDiffAt ℝ ∞ u z :=
        hu.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hzr z h.le))
      exact (hgs.contDiff.contDiffAt.add (hθ.contDiffAt.comp z
        (huz.sub hgs.contDiff.contDiffAt))).congr_of_eventuallyEq (hin z h)
    · exact hgs.contDiff.contDiffAt.congr_of_eventuallyEq (hout z h)
  · rcases lt_or_ge ‖z - z₀‖ b with h | h
    · rw [complexHessian_congr (hin z h)]
      exact posSemidef_regularizedMax (hgs.contDiff.of_le (by norm_cast)).contDiffAt
        (hu.contDiffAt isOpen_ball (hzr z h.le)) (hgs.posSemidef z)
        (hu.posSemidef z (hzr z h.le)) hθ h0 h1 h2
    · rw [complexHessian_congr (hout z h)]
      exact hgs.posSemidef z

/-- **Extension from a ball.** A smooth plurisubharmonic function `u` on the ball of radius `r`
is equal, on a smaller ball of radius `r'`, to a smooth plurisubharmonic function on `ℂⁿ` which
is `Λ (‖z - z₀‖² - c)`, `Λ > 0`, outside the ball of some radius `b < r`. -/
theorem IsSmoothPshOn.exists_isSmoothPsh_eqOn_quadratic {u : Cn n → ℝ} {z₀ : Cn n} {r r' : ℝ}
    (hr' : 0 ≤ r') (hr : r' < r) (hu : IsSmoothPshOn u (ball z₀ r)) :
    ∃ v : Cn n → ℝ, IsSmoothPsh v ∧ EqOn v u (ball z₀ r') ∧
      ∃ b Λ c : ℝ, b < r ∧ 0 < Λ ∧ ∀ z, b ≤ ‖z - z₀‖ → v z = Λ * (‖z - z₀‖ ^ 2 - c) := by
  obtain ⟨θ, hθ, h0, h1, h2, hl, hr1, -⟩ := exists_smooth_convex_pos_part
  set b : ℝ := (r' + r) / 2 with hb
  have hrb : r' < b := by linarith
  have hbr : b < r := by linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ b).exists_bound_of_continuousOn
    (hu.contDiffOn.continuousOn.mono (closedBall_subset_ball hbr))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM z₀ (mem_closedBall_self (hr'.trans hrb.le)))
  set d : ℝ := (b ^ 2 - r' ^ 2) / 2 with hd
  have hd0 : 0 < d := by
    have := pow_lt_pow_left₀ hrb hr' two_ne_zero
    linarith
  set Λ : ℝ := (M + 2) / d
  have hΛ0 : 0 < Λ := div_pos (by linarith) hd0
  have hΛd : Λ * d = M + 2 := div_mul_cancel₀ _ hd0.ne'
  set c : ℝ := (r' ^ 2 + b ^ 2) / 2 with hc
  set g : Cn n → ℝ := fun z ↦ Λ * (‖z - z₀‖ ^ 2 - c) with hg
  have hgs : IsSmoothPsh g := isSmoothPsh_mul_norm_sub_sq z₀ hΛ0.le c
  have hsph : ∀ z, ‖z - z₀‖ = b → u z - g z < -1 := fun z h ↦ by
    have huz := (le_abs_self _).trans (hM z (by rw [mem_closedBall_iff_norm]; exact h.le))
    have hgz : g z = M + 2 := by
      rw [← hΛd]
      simp only [hg, h, hc, hd]
      ring
    linarith
  obtain ⟨v, hvs, hin, hout⟩ := exists_glue_ball hu hgs hbr hθ h0 h1 h2 hl hsph
  refine ⟨v, hvs, fun z hz ↦ ?_, b, Λ, c, hbr, hΛ0, hout⟩
  rw [mem_ball_iff_norm] at hz
  have hzb : ‖z - z₀‖ < b := hz.trans hrb
  have huz := (neg_le_abs _).trans
    (hM z (by rw [mem_closedBall_iff_norm]; exact hzb.le))
  have hgz : g z ≤ -(M + 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
    have : Λ * (‖z - z₀‖ ^ 2 - c) ≤ Λ * (-d) :=
      mul_le_mul_of_nonneg_left (by linarith) hΛ0.le
    rw [mul_neg, hΛd] at this
    exact this
  rw [hin z hzb, hr1 (u z - g z) (by linarith)]
  ring

/-- A smooth plurisubharmonic function on a ball is equal, on a smaller ball, to one on `ℂⁿ`. -/
theorem IsSmoothPshOn.exists_isSmoothPsh_eqOn {u : Cn n → ℝ} {z₀ : Cn n} {r r' : ℝ} (hr : r' < r)
    (hu : IsSmoothPshOn u (ball z₀ r)) : ∃ v : Cn n → ℝ, IsSmoothPsh v ∧ EqOn v u (ball z₀ r') := by
  rcases le_or_gt 0 r' with hr' | hr'
  · obtain ⟨v, hv, he, -⟩ := hu.exists_isSmoothPsh_eqOn_quadratic hr' hr
    exact ⟨v, hv, he⟩
  · refine ⟨_, isSmoothPsh_logWeight, ?_⟩
    simp [ball_eq_empty.2 hr'.le]

end Pluripotential
