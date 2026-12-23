/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The two constants theorem in the half disc

A function with the sub-mean value property in the unit disc which is at most `B`, and nonpositive
on the real diameter, is at most `B` times the harmonic measure of the upper half circle. See
`blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal NNReal Real

@[expose] public noncomputable section

namespace RealSampling

/-- The harmonic measure of the upper half circle in the upper half disc, extended by its boundary
values. -/
private def halfMeasure (z : ℂ) : ℝ :=
  if ‖z‖ < 1 then 2 / π * Real.arctan (2 * z.im / (1 - ‖z‖ ^ 2))
  else if 0 < z.im then 1 else 0

private theorem one_sub_norm_sq_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z]

private theorem halfMeasure_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ halfMeasure z := by
  unfold halfMeasure
  split_ifs with h
  · have := one_sub_norm_sq_pos h
    exact mul_nonneg (by positivity) (Real.arctan_nonneg.2 (by positivity))
  · exact zero_le_one
  · exact le_rfl

private theorem halfMeasure_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : halfMeasure z = 0 := by
  simp [halfMeasure, hz]

/-- `halfMeasure` is the imaginary part of a holomorphic function in the unit disc. -/
private theorem halfMeasure_eq_im_log {z : ℂ} (hz : ‖z‖ < 1) :
    halfMeasure z = 2 / π * (log ((1 + z) / (1 - z))).im ∧ 0 < ((1 + z) / (1 - z)).re := by
  have h1z : (1 - z) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hz
    exact lt_irrefl _ hz
  have hN : 0 < normSq (1 - z) := normSq_pos.2 h1z
  have hpos := one_sub_norm_sq_pos hz
  have hsq : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, normSq_apply]
  have hre : ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / normSq (1 - z) := by
    rw [div_re, ← add_div, hsq]
    congr 1
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im]
    ring
  have him : ((1 + z) / (1 - z)).im = 2 * z.im / normSq (1 - z) := by
    rw [div_im, ← sub_div]
    congr 1
    simp only [add_re, sub_re, one_re, add_im, sub_im, one_im]
    ring
  have hre0 : 0 < ((1 + z) / (1 - z)).re := hre ▸ div_pos hpos hN
  refine ⟨?_, hre0⟩
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre0))
  rw [halfMeasure, ite_eq_left hz, log_im, ← Real.arctan_tan harg.1 harg.2, tan_arg, hre, him,
    div_div_div_cancel_right₀ hN.ne']

/-- The mean value property of `halfMeasure`. -/
private theorem circleAverage_halfMeasure {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : closedBall c r ⊆ ball 0 1) : Real.circleAverage halfMeasure c r = halfMeasure c := by
  set f : ℂ → ℂ := fun z ↦ log ((1 + z) / (1 - z))
  have hr' : |r| = r := abs_of_pos hr
  have hd : ∀ z ∈ closedBall c |r|, DifferentiableAt ℂ f z := by
    intro z hz
    rw [hr'] at hz
    have hz1 := mem_ball_zero_iff.1 (h hz)
    have h1z : (1 - z) ≠ 0 := by
      intro h'
      rw [sub_eq_zero] at h'
      rw [← h', norm_one] at hz1
      exact lt_irrefl _ hz1
    refine DifferentiableAt.clog ?_ (Or.inl (halfMeasure_eq_im_log hz1).2)
    exact (differentiableAt_id.const_add 1).div (differentiableAt_id.const_sub 1) h1z
  have hmean : Real.circleAverage f c r = f c := by
    refine DiffContOnCl.circleAverage (DifferentiableOn.diffContOnCl fun z hz ↦ ?_)
    exact (hd z (closure_ball_subset_closedBall hz)).differentiableWithinAt
  have hint : CircleIntegrable f c r := by
    refine ContinuousOn.circleIntegrable hr.le fun z hz ↦ ?_
    exact (hd z (hr'.symm ▸ sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hc : c ∈ ball (0 : ℂ) 1 := h (mem_closedBall_self hr.le)
  have heq : Real.circleAverage halfMeasure c r =
      Real.circleAverage (fun z ↦ (2 / π) • imCLM (f z)) c r := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    rw [hr'] at hz
    exact (halfMeasure_eq_im_log
      (mem_ball_zero_iff.1 (h (sphere_subset_closedBall hz)))).1
  rw [heq, Real.circleAverage_fun_smul, (halfMeasure_eq_im_log (mem_ball_zero_iff.1 hc)).1]
  have := imCLM.circleAverage_comp_comm hint
  rw [hmean] at this
  rw [smul_eq_mul]
  exact congrArg _ this

private theorem lowerSemicontinuousOn_halfMeasure :
    LowerSemicontinuousOn halfMeasure (closedBall 0 1 ∩ {z | 0 ≤ z.im}) := by
  rintro x ⟨hx1, hx2 : 0 ≤ x.im⟩ y hy
  rcases hx2.eq_or_lt with h0 | h0
  · rw [halfMeasure_of_im_eq_zero h0.symm] at hy
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hy.trans_le (halfMeasure_nonneg hz.2)
  have him : ∀ᶠ z in 𝓝 x, 0 < z.im := continuous_im.continuousAt.eventually_const_lt h0
  rw [mem_closedBall_zero_iff] at hx1
  rcases hx1.lt_or_eq with h1 | h1
  · have hev : halfMeasure =ᶠ[𝓝 x] fun z ↦ 2 / π * Real.arctan (2 * z.im / (1 - ‖z‖ ^ 2)) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const h1] with z hz
      exact ite_eq_left hz
    have hc : ContinuousAt halfMeasure x := by
      refine (ContinuousAt.congr ?_ hev.symm)
      refine continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp ?_)
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (one_sub_norm_sq_pos h1).ne'
    exact (hc.eventually_const_lt hy).filter_mono nhdsWithin_le_nhds
  · have hx : halfMeasure x = 1 := by simp [halfMeasure, h1, h0]
    rw [hx] at hy
    set a := max (π / 2 * y) 0
    have haπ : a < π / 2 := by
      refine max_lt ?_ (by positivity)
      have := mul_lt_mul_of_pos_left hy (show 0 < π / 2 by positivity)
      rwa [mul_one] at this
    have ha0 : -(π / 2) < a := lt_of_lt_of_le (by linarith [Real.pi_pos]) (le_max_right _ _)
    have h2 : ∀ᶠ z in 𝓝 x, Real.tan a * (1 - ‖z‖ ^ 2) < 2 * z.im := by
      refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      rw [h1]
      linarith
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [him, h2] with z hz hz2
    unfold halfMeasure
    split_ifs with h
    · have h3 : a < Real.arctan (2 * z.im / (1 - ‖z‖ ^ 2)) := by
        rw [← Real.arctan_tan ha0 haπ]
        exact Real.arctan_strictMono ((lt_div_iff₀ (one_sub_norm_sq_pos h)).2 hz2)
      have h4 := (le_max_left (π / 2 * y) 0).trans_lt h3
      have := mul_lt_mul_of_pos_left h4 (show 0 < 2 / π by positivity)
      rwa [← mul_assoc, show 2 / π * (π / 2) = 1 by field_simp, one_mul] at this
    · exact hy

private theorem halfMeasure_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hz0 : 0 ≤ z.im) :
    halfMeasure z ≤ 2 * z.im := by
  have h1 : ‖z‖ < 1 := by linarith
  have h2 : (3 : ℝ) / 4 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h3 := one_sub_norm_sq_pos h1
  set t := 2 * z.im / (1 - ‖z‖ ^ 2) with ht
  have ht0 : 0 ≤ t := by positivity
  have h4 : Real.arctan t ≤ t := by
    have := Real.le_tan (Real.arctan_nonneg.2 ht0) (Real.arctan_lt_pi_div_two t)
    rwa [Real.tan_arctan] at this
  have h5 : t ≤ 8 / 3 * z.im := by
    rw [ht, div_le_iff₀ h3]
    nlinarith
  have h6 : 2 / π ≤ 2 / 3 :=
    div_le_div_of_nonneg_left zero_le_two three_pos Real.pi_gt_three.le
  rw [halfMeasure, ite_eq_left h1, ← ht]
  have := mul_le_mul h6 (h4.trans h5) (Real.arctan_nonneg.2 ht0) (by norm_num)
  linarith

/-- The maximum principle in the upper half disc. -/
private theorem le_mul_halfMeasure {v : ℂ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (husc : UpperSemicontinuousOn v (closedBall 0 1)) (hbdd : BddBelow (v '' closedBall 0 1))
    (hsub : ∀ z ∈ ball (0 : ℂ) 1, ∀ r > (0 : ℝ), closedBall z r ⊆ ball 0 1 →
      v z ≤ Real.circleAverage v z r)
    (hle : ∀ z ∈ closedBall (0 : ℂ) 1, v z ≤ B) (hreal : ∀ t : ℝ, |t| ≤ 1 → v t ≤ 0)
    {x : ℂ} (hx : ‖x‖ ≤ 1) (hx0 : 0 ≤ x.im) {β : ℝ} (hβ : 0 < β) :
    v x - B * halfMeasure x - β ≤ 0 := by
  set K : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}
  set w : ℂ → ℝ := fun z ↦ v z - B * halfMeasure z - β with hw
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_im)
  have hxK : x ∈ K := ⟨mem_closedBall_zero_iff.2 hx, hx0⟩
  have hwusc : UpperSemicontinuousOn w K := by
    intro a ha y hy
    set d := (y - w a) / 2 with hd
    have hd0 : 0 < d := by simp only [hd]; linarith
    have h1 : ∀ᶠ z in 𝓝[K] a, v z < v a + d :=
      (husc.mono inter_subset_left) a ha _ (by linarith)
    have h2 : ∀ᶠ z in 𝓝[K] a, B * halfMeasure a - d < B * halfMeasure z := by
      rcases hB.eq_or_lt with h | h
      · exact Eventually.of_forall fun z ↦ by simp [← h, hd0]
      have : halfMeasure a - d / B < halfMeasure a := by linarith [div_pos hd0 h]
      filter_upwards [lowerSemicontinuousOn_halfMeasure a ha _ this] with z hz
      have := mul_lt_mul_of_pos_left hz h
      rwa [mul_sub, mul_div_cancel₀ _ h.ne'] at this
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [hw, hd] at hz1 hz2 ⊢
    linarith
  obtain ⟨a, haK, hmax⟩ := hwusc.exists_isMaxOn ⟨x, hxK⟩ hKc
  refine (hmax hxK).trans ?_
  by_contra! hpos
  -- among the points of maximum, take one of maximal imaginary part
  obtain ⟨F, hF, hFK⟩ := upperSemicontinuousOn_iff_preimage_Ici.1 hwusc (w a)
  have hSc : IsCompact (K ∩ w ⁻¹' Ici (w a)) := hFK ▸ hKc.inter_right hF
  obtain ⟨b, ⟨hbK, hb : w a ≤ w b⟩, hbmax⟩ :=
    hSc.exists_isMaxOn ⟨a, haK, le_refl (w a)⟩ continuous_im.continuousOn
  have hb1 : ‖b‖ ≤ 1 := mem_closedBall_zero_iff.1 hbK.1
  have hbim : 0 < b.im := by
    refine lt_of_le_of_ne hbK.2 fun h ↦ ?_
    have hbre : (b.re : ℂ) = b := by
      apply Complex.ext <;> simp [← h]
    have h1 : v b ≤ 0 := by
      rw [← hbre]
      exact hreal _ ((abs_re_le_norm b).trans hb1)
    have h2 : w b ≤ 0 := by
      simp only [hw, halfMeasure_of_im_eq_zero h.symm]
      linarith
    linarith
  have hblt : ‖b‖ < 1 := by
    refine lt_of_le_of_ne hb1 fun h ↦ ?_
    have h1 : halfMeasure b = 1 := by simp [halfMeasure, h, hbim]
    have h2 : w b ≤ 0 := by
      simp only [hw, h1]
      linarith [hle b hbK.1]
    linarith
  set r := min ((1 - ‖b‖) / 2) (b.im / 2)
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hsubset : closedBall b r ⊆ ball 0 1 := by
    refine closedBall_subset_ball' ?_
    rw [dist_zero_right]
    linarith [min_le_left ((1 - ‖b‖) / 2) (b.im / 2)]
  have hmemK : ∀ θ, circleMap b r θ ∈ K := by
    intro θ
    have h1 : circleMap b r θ ∈ closedBall b r := circleMap_mem_closedBall _ hr0.le _
    refine ⟨ball_subset_closedBall (hsubset h1), ?_⟩
    have h2 : |(circleMap b r θ - b).im| ≤ r := by
      refine (abs_im_le_norm _).trans ?_
      rwa [← dist_eq_norm, ← mem_closedBall]
    rw [sub_im] at h2
    have := (abs_le.1 h2).1
    have := min_le_right ((1 - ‖b‖) / 2) (b.im / 2)
    change 0 ≤ (circleMap b r θ).im
    linarith
  -- integrability on the circle
  obtain ⟨m, hm⟩ := hbdd
  have hmeas : Measurable fun θ ↦ v (circleMap b r θ) := by
    refine UpperSemicontinuous.measurable fun θ y hy ↦ ?_
    have h1 := husc (circleMap b r θ) (hmemK θ).1 y hy
    have h2 : Tendsto (circleMap b r) (𝓝 θ) (𝓝[closedBall 0 1] circleMap b r θ) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_circleMap b r).continuousAt,
        Eventually.of_forall fun t ↦ (hmemK t).1⟩
    exact h2.eventually h1
  have hint : CircleIntegrable v b r := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ max |m| B) intervalIntegrable_const
      hmeas.aestronglyMeasurable (Eventually.of_forall fun θ ↦ ?_)
    have h1 := hm ⟨_, (hmemK θ).1, rfl⟩
    have h2 := hle _ (hmemK θ).1
    change ‖v (circleMap b r θ)‖ ≤ max |m| B
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le m).trans h1),
      h2.trans (le_max_right _ _)⟩
  have hint2 : CircleIntegrable halfMeasure b r := by
    have h1 : ContinuousOn halfMeasure (sphere b r) := by
      intro z hz
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hsubset (sphere_subset_closedBall hz))
      have hev : halfMeasure =ᶠ[𝓝 z]
          fun z ↦ 2 / π * (Complex.log ((1 + z) / (1 - z))).im := by
        filter_upwards [continuous_norm.continuousAt.eventually_lt_const hz1] with y hy
        exact (halfMeasure_eq_im_log hy).1
      have h1z : (1 - z) ≠ 0 := by
        intro h'
        rw [sub_eq_zero] at h'
        rw [← h', norm_one] at hz1
        exact lt_irrefl _ hz1
      refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
      refine continuousAt_const.mul (continuous_im.continuousAt.comp (ContinuousAt.clog ?_ ?_))
      · exact ContinuousAt.div (by fun_prop) (by fun_prop) h1z
      · exact Or.inl (halfMeasure_eq_im_log hz1).2
    exact h1.circleIntegrable hr0.le
  have hint3 : CircleIntegrable w b r :=
    (hint.sub (hint2.const_fun_smul (a := B))).sub (circleIntegrable_const β b r)
  have havg : Real.circleAverage w b r =
      Real.circleAverage v b r - B * halfMeasure b - β := by
    have h1 : Real.circleAverage (fun z ↦ v z - B * halfMeasure z) b r =
        Real.circleAverage v b r - B * halfMeasure b := by
      rw [Real.circleAverage_fun_sub hint (f₂ := fun z ↦ B * halfMeasure z)
        (hint2.const_fun_smul (a := B))]
      congr 1
      rw [← circleAverage_halfMeasure hr0 hsubset]
      simpa only [smul_eq_mul] using
        Real.circleAverage_fun_smul (a := B) (f := halfMeasure) (c := b) (R := r)
    rw [show w = fun z ↦ (v z - B * halfMeasure z) - β from rfl,
      Real.circleAverage_fun_sub (f₁ := fun z ↦ v z - B * halfMeasure z) (f₂ := fun _ ↦ β)
        (hint.sub (hint2.const_fun_smul (a := B))) (circleIntegrable_const β b r), h1,
      Real.circleAverage_const]
  have h1 : w b ≤ Real.circleAverage w b r := by
    rw [havg]
    have := hsub b (mem_ball_zero_iff.2 hblt) r hr0 hsubset
    simp only [hw]
    linarith
  have h2 : Real.circleAverage w b r < w a := by
    have hlt : ∫ θ in (0 : ℝ)..2 * π, w (circleMap b r θ) < ∫ _ in (0 : ℝ)..2 * π, w a := by
      refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
        Real.two_pi_pos.le hint3 intervalIntegrable_const
        (Eventually.of_forall fun θ ↦ hmax (hmemK θ)) ?_
      have hsub' : Ioo 0 π ⊆ {θ | w (circleMap b r θ) < w a} := by
        intro θ hθ
        refine lt_of_le_of_ne (hmax (hmemK θ)) fun h ↦ ?_
        have h1 : (circleMap b r θ).im ≤ b.im := hbmax ⟨hmemK θ, h.ge⟩
        have h2 : (circleMap b r θ).im = b.im + r * Real.sin θ := by
          simp [circleMap, exp_ofReal_mul_I_im]
        have := mul_pos hr0 (Real.sin_pos_of_mem_Ioo hθ)
        linarith
      refine (lt_of_lt_of_le ?_ (measure_mono hsub')).ne'
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 ((Ioo_subset_Ioc_self).trans
          (Ioc_subset_Ioc_right (by linarith [Real.pi_pos]))), Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.2 Real.pi_pos
    rw [Real.circleAverage_def, smul_eq_mul, inv_mul_lt_iff₀ Real.two_pi_pos]
    simpa using hlt
  linarith

/-- A subharmonic function in the unit disc that is at most `B` and is nonpositive on the real
diameter is at most `2 B |Im z|` in the disc of radius `1 / 2`. -/
theorem le_two_mul_abs_im {v : ℂ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (husc : UpperSemicontinuousOn v (closedBall 0 1)) (hbdd : BddBelow (v '' closedBall 0 1))
    (hsub : ∀ z ∈ ball (0 : ℂ) 1, ∀ r > (0 : ℝ), closedBall z r ⊆ ball 0 1 →
      v z ≤ Real.circleAverage v z r)
    (hle : ∀ z ∈ closedBall (0 : ℂ) 1, v z ≤ B) (hreal : ∀ t : ℝ, |t| ≤ 1 → v t ≤ 0)
    {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hx0 : 0 ≤ x.im) : v x ≤ 2 * B * x.im := by
  have h : v x - B * halfMeasure x ≤ 0 := by
    refine le_of_forall_pos_le_add fun β hβ ↦ ?_
    have := le_mul_halfMeasure hB husc hbdd hsub hle hreal (by linarith) hx0 hβ
    linarith
  have := mul_le_mul_of_nonneg_left (halfMeasure_le hx hx0) hB
  linarith

end RealSampling
