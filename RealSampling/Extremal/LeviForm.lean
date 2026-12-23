/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Equilibrium
public import RealSampling.Extremal.Hormander.Levi

/-!
# Smoothing of the functions of the Lelong class

A smooth function with the sub-mean value property on complex lines has a nonnegative Levi form;
the circled averages of a function of the Lelong class are such functions, and they decrease
towards it. Also: `log (‖z - a‖² + κ)` has a nonnegative Levi form. See
`blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff Real

@[expose] public noncomputable section

namespace RealSampling

open Hormander

variable {m : ℕ}

/-- A `C²` function with the sub-mean value property on complex lines has a nonnegative Levi
form. -/
theorem levi_nonneg_of_submean {w : Cn m → ℝ} (hw : ContDiff ℝ 2 w)
    (hsub : ∀ z v : Cn m, w z ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, w (z + cexp (θ * I) • v))
    (z v : Cn m) : 0 ≤ levi w z v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [levi]
  by_contra! hneg
  have : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  set ε : ℝ := -levi w z v / (2 * ‖v‖ ^ 2) with hε
  have hε0 : 0 < ε := div_pos (neg_pos.2 hneg) (by positivity)
  have hεv : ε * ‖v‖ ^ 2 = -levi w z v / 2 := by
    rw [hε]
    field_simp
  have hev : ∀ᶠ x in 𝓝 z, levi w x v < -(ε * ‖v‖ ^ 2) := by
    refine (continuous_levi hw v).continuousAt.eventually_lt_const ?_
    linarith
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
  set r : ℝ := ρ / (2 * ‖v‖)
  have hr : 0 < r := div_pos hρ (mul_pos two_pos (norm_pos_iff.2 hv))
  set h : Cn m → ℝ := fun x ↦ (-1) * w x + (-ε) * ‖x - z‖ ^ 2 with hh
  have hsq : ContDiff ℝ 2 fun x : Cn m ↦ ‖x - z‖ ^ 2 :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hhc : ContDiff ℝ 2 h := (contDiff_const.mul hw).add (contDiff_const.mul hsq)
  have hlevi : ∀ x v', levi h x v' = -levi w x v' - ε * ‖v'‖ ^ 2 := by
    intro x v'
    rw [hh, levi_add (contDiff_const.mul hw).contDiffAt (contDiff_const.mul hsq).contDiffAt,
      levi_const_mul _ hw.contDiffAt, levi_const_mul _ hsq.contDiffAt, levi_norm_sub_sq]
    ring
  have hrv : ∀ t : ℂ, ‖t‖ ≤ 1 → 0 ≤ levi h (z + t • (r : ℂ) • v) ((r : ℂ) • v) := by
    intro t ht
    rw [levi_smul hhc.contDiffAt]
    refine mul_nonneg (sq_nonneg _) ?_
    have hd : dist (z + t • (r : ℂ) • v) z < ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      refine (mul_le_of_le_one_left (by positivity) ht).trans_lt ?_
      have : r * ‖v‖ = ρ / 2 := by
        simp only [r]
        field_simp
      linarith
    have := hρs hd
    rw [hlevi]
    linarith
  have h1 := le_circle_integral isOpen_univ hhc.contDiffOn (z := z) (v := (r : ℂ) • v)
    (fun t _ ↦ mem_univ _) hrv
  have h2 : ∀ θ : ℝ, h (z + cexp (θ * I) • (r : ℂ) • v) =
      -w (z + cexp (θ * I) • (r : ℂ) • v) - ε * (r * ‖v‖) ^ 2 := by
    intro θ
    simp only [hh, add_sub_cancel_left, norm_smul, norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
    ring
  have h3 : IntervalIntegrable (fun θ : ℝ ↦ w (z + cexp (θ * I) • (r : ℂ) • v)) volume 0 (2 * π) :=
    (hw.continuous.comp (by fun_prop)).intervalIntegrable _ _
  have h4 : h z = -w z := by simp [hh]
  have h6 : ∫ θ in (0 : ℝ)..2 * π, h (z + cexp (θ * I) • (r : ℂ) • v) =
      -(∫ θ in (0 : ℝ)..2 * π, w (z + cexp (θ * I) • (r : ℂ) • v)) -
        2 * π * (ε * (r * ‖v‖) ^ 2) := by
    have h7 := intervalIntegral.integral_add (h3.const_mul (-1))
      (intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * π)
        (c := -(ε * (r * ‖v‖) ^ 2)))
    simp only [neg_one_mul, ← sub_eq_add_neg, intervalIntegral.integral_neg,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h7
    simp only [h2]
    exact h7
  rw [h4, h6, mul_sub, mul_neg, inv_mul_cancel_left₀ Real.two_pi_pos.ne'] at h1
  have h5 := hsub z ((r : ℂ) • v)
  have : 0 < ε * (r * ‖v‖) ^ 2 := by
    have := norm_pos_iff.2 hv
    positivity
  linarith

/-- The Levi form of `log (‖z - a‖² + κ)` is nonnegative. -/
theorem levi_log_norm_sub_sq_add_nonneg (a z v : Cn m) {κ : ℝ} (hκ : 0 < κ) :
    0 ≤ levi (fun x ↦ Real.log (‖x - a‖ ^ 2 + κ)) z v := by
  set f : Cn m → ℝ := fun x ↦ ‖x - a‖ ^ 2 with hf
  set φ : ℝ → ℝ := fun t ↦ Real.log (t + κ)
  have hfc : ContDiff ℝ 2 f := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hN : 0 < f z + κ := add_pos_of_nonneg_of_pos (sq_nonneg _) hκ
  have hφ : ContDiffAt ℝ 2 φ (f z) := (contDiffAt_id.add contDiffAt_const).log hN.ne'
  have hd1 : deriv φ = fun t ↦ (t + κ)⁻¹ := by
    funext t
    change deriv (fun t ↦ Real.log (t + κ)) t = _
    rw [deriv_comp_add_const, Real.deriv_log]
  have hd2 : iteratedDeriv 2 φ (f z) = -((f z + κ) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have := (hasDerivAt_inv hN.ne').comp_add_const (f z) κ
    exact this.deriv
  have hDf : ∀ u : Cn m, fderiv ℝ f z u = 2 * inner ℝ (z - a) u := by
    intro u
    have : HasFDerivAt f (2 • innerSL ℝ (z - a)) z :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).norm_sq
    rw [this.fderiv, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hlevi : levi (fun x ↦ Real.log (‖x - a‖ ^ 2 + κ)) z v =
      (f z + κ)⁻¹ * ‖v‖ ^ 2 -
        ((f z + κ) ^ 2)⁻¹ * (inner ℝ (z - a) v ^ 2 + inner ℝ (z - a) (I • v) ^ 2) := by
    rw [levi_eq_re_leviForm, show (fun x ↦ Real.log (‖x - a‖ ^ 2 + κ)) = φ ∘ f from rfl,
      TauCeti.leviForm_scalar_comp_apply hφ hfc.contDiffAt, hd2, hd1]
    have h1 : (TauCeti.leviForm f z v v).re = ‖v‖ ^ 2 := by
      rw [← levi_eq_re_leviForm]
      exact levi_norm_sub_sq a z v
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1]
    have h2 : ((4 : ℂ)⁻¹ * (starRingEnd ℂ (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f z) v) *
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f z) v)).re =
        inner ℝ (z - a) v ^ 2 + inner ℝ (z - a) (I • v) ^ 2 := by
      rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by simp,
        ← Complex.ofReal_mul, Complex.ofReal_re, StrongDual.extendRCLike_apply, hDf, hDf]
      simp [Complex.normSq_apply]
      ring
    rw [h2]
    ring
  have hle : inner ℝ (z - a) v ^ 2 + inner ℝ (z - a) (I • v) ^ 2 ≤ f z * ‖v‖ ^ 2 := by
    have h1 : inner ℝ (z - a) v = (inner ℂ (z - a) v).re := by
      simp only [PiLp.inner_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Complex.inner, RCLike.inner_apply]
    have h2 : inner ℝ (z - a) (I • v) = -(inner ℂ (z - a) v).im := by
      simp only [PiLp.inner_apply, Complex.im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Complex.inner, RCLike.inner_apply]
      ring
    have h3 : ‖inner ℂ (z - a) v‖ ^ 2 ≤ (‖z - a‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    rw [Complex.sq_norm, normSq_apply, mul_pow] at h3
    rw [h1, h2, hf]
    nlinarith
  rw [hlevi, sub_nonneg]
  have h5 : inner ℝ (z - a) v ^ 2 + inner ℝ (z - a) (I • v) ^ 2 ≤ (f z + κ) * ‖v‖ ^ 2 :=
    hle.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
  field_simp

/-- Lebesgue measure is invariant under the multiplication by a complex number of modulus one. -/
private theorem integral_comp_smul_circle {c : ℂ} (hc : ‖c‖ = 1) (g : Cn m → ℝ) :
    ∫ ζ, g (c • ζ) = ∫ ζ, g ζ := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  let e : Cn m ≃ₗᵢ[ℝ] Cn m :=
    { (LinearEquiv.smulOfNeZero ℂ (Cn m) c hc0).restrictScalars ℝ with
      norm_map' := fun x ↦ show ‖c • x‖ = ‖x‖ by rw [norm_smul, hc, one_mul] }
  exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g

/-- A function of the Lelong class is bounded on bounded sets. -/
theorem IsLelong.exists_abs_le {u : Cn m → ℝ} (hu : IsLelong u) (R : ℝ) :
    ∃ B : ℝ, ∀ y : Cn m, ‖y‖ ≤ R → |u y| ≤ B := by
  obtain ⟨A, hA⟩ := hu.bddBelow
  obtain ⟨C, hC⟩ := hu.growth
  refine ⟨max |A| (|Real.log (1 + R ^ 2) + C|), fun y hy ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le A).trans (hA ⟨y, rfl⟩))
  · refine le_trans ((hC y).trans ?_) ((le_abs_self _).trans (le_max_right _ _))
    have h1 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    gcongr

/-- **Smoothing**: a function of the Lelong class is below smooth functions with nonnegative Levi
form, which are at most the supremum of the function on a ball of small radius. -/
theorem IsLelong.exists_smoothing {u : Cn m → ℝ} (hu : IsLelong u) {τ : ℝ} (hτ : 0 < τ) :
    ∃ w : Cn m → ℝ, ContDiff ℝ ∞ w ∧ (∀ z v, 0 ≤ levi w z v) ∧ (∀ z, u z ≤ w z) ∧
      ∀ (z : Cn m) (B : ℝ), (∀ y ∈ closedBall z τ, u y ≤ B) → w z ≤ B := by
  obtain ⟨k, hk⟩ := exists_isCutoff m (half_pos hτ) (half_lt_self hτ)
  have hkI := hk.integral_pos (half_pos hτ)
  set J : ℝ := ∫ ζ, k ζ
  have hkc : Continuous k := hk.isTest.contDiff.continuous
  have hki : Integrable k := hkc.integrable_of_hasCompactSupport hk.isTest.hasCompactSupport
  have hk0 : ∀ ζ, 0 ≤ k ζ := fun ζ ↦ (hk.mem_Icc ζ).1
  have hksupp : ∀ ζ, k ζ ≠ 0 → ‖ζ‖ ≤ τ := fun ζ h ↦ by
    have := hk.isTest.tsupport_subset (subset_tsupport k h)
    exact (mem_ball_zero_iff.1 this).le
  have hum : Measurable u := hu.upperSemicontinuous.measurable
  have hloc : LocallyIntegrable u := by
    intro x
    obtain ⟨B, hB⟩ := hu.exists_abs_le (‖x‖ + 1)
    refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
    refine IntegrableOn.of_bound measure_closedBall_lt_top hum.aestronglyMeasurable B
      (ae_restrict_of_forall_mem measurableSet_closedBall fun y hy ↦ ?_)
    refine hB y ?_
    rw [mem_closedBall, dist_eq_norm] at hy
    have := norm_le_norm_add_norm_sub' y x
    linarith
  -- integrability of the translates, jointly in the angle
  have hbound : ∀ (z : Cn m) (p : Cn m × ℝ → Cn m), Measurable p → (∀ q, ‖p q‖ ≤ ‖q.1‖ + ‖z‖) →
      Integrable (fun q : Cn m × ℝ ↦ k q.1 * u (p q))
        (volume.prod (volume.restrict (Ioc 0 (2 * π)))) := by
    intro z p hp hpn
    obtain ⟨B, hB⟩ := hu.exists_abs_le (τ + ‖z‖)
    have hdom : Integrable (fun q : Cn m × ℝ ↦ k q.1 * B)
        (volume.prod (volume.restrict (Ioc 0 (2 * π)))) :=
      hki.mul_prod (integrable_const B)
    refine hdom.mono' ((hkc.measurable.comp measurable_fst).mul
      (hum.comp hp)).aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hk0 _), Real.norm_eq_abs]
    rcases eq_or_ne (k q.1) 0 with h | h
    · simp [h]
    refine mul_le_mul_of_nonneg_left (hB _ ?_) (hk0 _)
    exact (hpn q).trans (add_le_add (hksupp _ h) le_rfl)
  have hint : ∀ z : Cn m, Integrable fun ζ ↦ k ζ * u (z + ζ) := by
    intro z
    have h1 : LocallyIntegrable fun ζ ↦ u (z + ζ) := by
      intro x
      obtain ⟨B, hB⟩ := hu.exists_abs_le (‖z‖ + ‖x‖ + 1)
      refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
      refine IntegrableOn.of_bound measure_closedBall_lt_top
        (hum.comp (measurable_const_add z)).aestronglyMeasurable B
        (ae_restrict_of_forall_mem measurableSet_closedBall fun y hy ↦ hB _ ?_)
      rw [mem_closedBall, dist_eq_norm] at hy
      have := norm_le_norm_add_norm_sub' y x
      have := norm_add_le z y
      linarith
    exact h1.integrable_smul_left_of_hasCompactSupport hkc hk.isTest.hasCompactSupport
  set w : Cn m → ℝ := fun z ↦ J⁻¹ * ∫ ζ, k ζ * u (z + ζ) with hw
  have hwc : ContDiff ℝ ∞ w := by
    have h1 : ContDiff ℝ ∞ (convolution k u (ContinuousLinearMap.lsmul ℝ ℝ) volume) :=
      hk.isTest.hasCompactSupport.contDiff_convolution_left _ hk.isTest.contDiff hloc
    have h2 : w = fun z ↦ J⁻¹ * convolution k u (ContinuousLinearMap.lsmul ℝ ℝ) volume z := by
      funext z
      have h3 : ∫ ζ, k ζ * u (z + ζ) = ∫ t, k t * u (z - t) := by
        rw [← integral_neg_eq_self (fun t ↦ k t * u (z - t))]
        refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
        have := hk.circled (-1) (by simp) ζ
        rw [neg_one_smul] at this
        simp only [this, sub_neg_eq_add]
      simp only [hw, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, h3]
    rw [h2]
    exact contDiff_const.mul h1
  have havg : ∀ (g : ℝ → ℝ), ∫ θ in (0 : ℝ)..2 * π, g θ = ∫ θ in Ioc 0 (2 * π), g θ :=
    fun g ↦ intervalIntegral.integral_of_le Real.two_pi_pos.le
  have hwsub : ∀ z v : Cn m,
      w z ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, w (z + cexp (θ * I) • v) := by
    intro z v
    set F : Cn m → ℝ → ℝ := fun ζ θ ↦ k ζ * u (z + cexp (θ * I) • v + ζ) with hF
    have hFi : Integrable (Function.uncurry F)
        (volume.prod (volume.restrict (Ioc 0 (2 * π)))) := by
      obtain ⟨B, hB⟩ := hu.exists_abs_le (‖z‖ + ‖v‖ + τ)
      have hdom : Integrable (fun q : Cn m × ℝ ↦ k q.1 * B)
          (volume.prod (volume.restrict (Ioc 0 (2 * π)))) :=
        hki.mul_prod (integrable_const B)
      have hp : Measurable fun q : Cn m × ℝ ↦ z + cexp (q.2 * I) • v + q.1 :=
        (by fun_prop : Continuous fun q : Cn m × ℝ ↦ z + cexp (q.2 * I) • v + q.1).measurable
      refine hdom.mono' ((hkc.measurable.comp measurable_fst).mul
        (hum.comp hp)).aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
      change ‖k q.1 * u (z + cexp (q.2 * I) • v + q.1)‖ ≤ k q.1 * B
      rw [norm_mul, Real.norm_of_nonneg (hk0 _), Real.norm_eq_abs]
      rcases eq_or_ne (k q.1) 0 with h | h
      · simp [h]
      refine mul_le_mul_of_nonneg_left (hB _ ?_) (hk0 _)
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (hksupp _ h))
      rw [norm_smul, norm_exp_ofReal_mul_I, one_mul]
    have h2 : ∫ ζ, k ζ * u (z + ζ) ≤ ∫ ζ, (2 * π)⁻¹ * ∫ θ in Ioc 0 (2 * π), F ζ θ := by
      refine integral_mono (hint z) (hFi.integral_prod_left.const_mul _) fun ζ ↦ ?_
      have h3 := mul_le_mul_of_nonneg_left (hu.submean (z + ζ) v) (hk0 ζ)
      rw [havg] at h3
      refine h3.trans_eq ?_
      simp only [hF, integral_const_mul, add_right_comm z ζ]
      ring
    rw [integral_const_mul, integral_integral_swap hFi] at h2
    have h4 : (fun θ : ℝ ↦ w (z + cexp (θ * I) • v)) = fun θ ↦ J⁻¹ * ∫ ζ, F ζ θ := rfl
    rw [havg, h4, integral_const_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hkI.le)
  refine ⟨w, hwc, fun z v ↦ levi_nonneg_of_submean (hwc.of_le (by norm_cast)) hwsub z v,
    fun z ↦ ?_, fun z B hB ↦ ?_⟩
  · set F : Cn m → ℝ → ℝ := fun ζ θ ↦ k ζ * u (z + cexp (θ * I) • ζ) with hF
    have hFi : Integrable (Function.uncurry F)
        (volume.prod (volume.restrict (Ioc 0 (2 * π)))) := by
      have hp : Measurable fun q : Cn m × ℝ ↦ z + cexp (q.2 * I) • q.1 :=
        (by fun_prop : Continuous fun q : Cn m × ℝ ↦ z + cexp (q.2 * I) • q.1).measurable
      refine hbound z _ hp fun q ↦ (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_exp_ofReal_mul_I, one_mul, add_comm]
    have h2 : ∫ ζ, k ζ * u z ≤ ∫ ζ, (2 * π)⁻¹ * ∫ θ in Ioc 0 (2 * π), F ζ θ := by
      refine integral_mono (hki.mul_const _) (hFi.integral_prod_left.const_mul _) fun ζ ↦ ?_
      have h3 := mul_le_mul_of_nonneg_left (hu.submean z ζ) (hk0 ζ)
      rw [havg] at h3
      refine h3.trans_eq ?_
      simp only [hF, integral_const_mul]
      ring
    rw [integral_const_mul, integral_integral_swap hFi, integral_mul_const] at h2
    have h3 : ∀ θ : ℝ, ∫ ζ, F ζ θ = ∫ ζ, k ζ * u (z + ζ) := by
      intro θ
      have hc := norm_exp_ofReal_mul_I θ
      rw [← integral_comp_smul_circle hc fun ζ ↦ k ζ * u (z + ζ)]
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      simp only [hF, hk.circled _ hc]
    simp only [h3, setIntegral_const, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero,
      smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne'] at h2
    simp only [hw]
    rw [le_inv_mul_iff₀ hkI]
    exact h2
  · have h1 : ∫ ζ, k ζ * u (z + ζ) ≤ ∫ ζ, k ζ * B := by
      refine integral_mono (hint z) (hki.mul_const _) fun ζ ↦ ?_
      rcases eq_or_ne (k ζ) 0 with h | h
      · simp [h]
      refine mul_le_mul_of_nonneg_left (hB _ ?_) (hk0 _)
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact hksupp ζ h
    rw [integral_mul_const] at h1
    simp only [hw]
    rw [inv_mul_le_iff₀ hkI]
    exact h1

end RealSampling
