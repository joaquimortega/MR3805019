/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Piola
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Total mass and weak continuity of the Monge–Ampère density

* The Monge–Ampère mass of a smooth plurisubharmonic function `u ≤ L log (1 + ‖z‖²) + C` is at
  most `Lⁿ` (`IsSmoothPsh.integral_maDensity_le`), and for `|u - log (1 + ‖z‖²)| ≤ C` all the mass
  `1` up to `η` is in a ball whose radius depends only on `C` and `η`
  (`exists_le_setIntegral_maDensity`). Both follow by gluing `u` with a multiple of the logarithmic
  weight (`exists_glue`, a regularized maximum) and using that two functions equal outside a ball
  have the same mass in the ball.
* The integral of a test function against the Monge–Ampère density is Lipschitz in the potential,
  for the uniform distance on the support of the test function
  (`exists_abs_integral_maDensity_sub_le`). The difference of the determinants is written as an
  integral along the segment between the potentials, and the adjugate is bounded with the
  determinant of the potential plus the logarithmic weight (`trace_adjugate_mul_le_det_add`).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-- A smooth convex function which is `0` on `(-∞, -1]` and the identity on `[1, ∞)`. -/
theorem exists_smooth_convex_pos_part : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, 0 ≤ deriv θ s) ∧
    (∀ s, deriv θ s ≤ 1) ∧ (∀ s, 0 ≤ deriv (deriv θ) s) ∧ (∀ s ≤ -1, θ s = 0) ∧
    (∀ s, 1 ≤ s → θ s = s) ∧ ∀ s, max s 0 ≤ θ s := by
  set d : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t + 1) / 2) with hd
  have hds : ContDiff ℝ ∞ d :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hdc : Continuous d := hds.continuous
  set θ : ℝ → ℝ := fun s ↦ ∫ t in (-1 : ℝ)..s, d t with hθ
  have hder (s : ℝ) : HasDerivAt θ (d s) s := hdc.integral_hasStrictDerivAt (-1) s |>.hasDerivAt
  have hderiv : deriv θ = d := funext fun s ↦ (hder s).deriv
  have hsmooth : ContDiff ℝ ∞ θ := by
    rw [contDiff_infty_iff_deriv, hderiv]
    exact ⟨fun s ↦ (hder s).differentiableAt, hds⟩
  have h0 (s : ℝ) : 0 ≤ deriv θ s := by
    rw [hderiv]
    exact Real.smoothTransition.nonneg _
  have h1 (s : ℝ) : deriv θ s ≤ 1 := by
    rw [hderiv]
    exact Real.smoothTransition.le_one _
  have h2 (s : ℝ) : 0 ≤ deriv (deriv θ) s := by
    rw [hderiv]
    have hm : Monotone d := fun a b hab ↦
      Real.smoothTransition.monotone (by linarith)
    exact hm.deriv_nonneg
  have hl (s : ℝ) (hs : s ≤ -1) : θ s = 0 := by
    have : EqOn d (fun _ ↦ 0) (uIcc (-1) s) := fun t ht ↦ by
      rw [uIcc_of_ge hs] at ht
      exact Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
    simp only [hθ]
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
  have hsym (t : ℝ) : d t + d (-t) = 1 := by
    have h (x : ℝ) : Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
      have := (Real.smoothTransition.pos_denom x).ne'
      simp only [Real.smoothTransition, sub_sub_cancel]
      rw [add_comm (expNegInvGlue (1 - x)), ← add_div, div_self this]
    have e : (-t + 1) / 2 = 1 - (t + 1) / 2 := by ring
    simp only [hd, e]
    exact h _
  have hone : θ 1 = 1 := by
    have hn : ∫ t in (-1 : ℝ)..1, d (-t) = ∫ t in (-1 : ℝ)..1, d t := by
      rw [intervalIntegral.integral_comp_neg, neg_neg]
    have : (∫ t in (-1 : ℝ)..1, d t) + ∫ t in (-1 : ℝ)..1, d (-t) = 2 := by
      rw [← intervalIntegral.integral_add (hdc.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t ↦ d (-t)).intervalIntegrable _ _)]
      simp only [hsym, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [hn] at this
    simp only [hθ]
    linarith
  have hr (s : ℝ) (hs : 1 ≤ s) : θ s = s := by
    have : EqOn d (fun _ ↦ 1) (uIcc 1 s) := fun t ht ↦ by
      rw [uIcc_of_le hs] at ht
      exact Real.smoothTransition.one_of_one_le (by linarith [ht.1])
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hdc.intervalIntegrable (-1) 1) (hdc.intervalIntegrable 1 s)
    rw [intervalIntegral.integral_congr this] at hadd
    simp only [hθ] at hone ⊢
    rw [← hadd, hone]
    simp
  refine ⟨θ, hsmooth, h0, h1, h2, hl, hr, fun s ↦ ?_⟩
  have hdiff : Differentiable ℝ θ := fun s ↦ (hder s).differentiableAt
  have hm : Monotone θ := monotone_of_deriv_nonneg hdiff h0
  have hm2 : Monotone fun t ↦ t - θ t := by
    refine monotone_of_deriv_nonneg (differentiable_id.sub hdiff) fun t ↦ ?_
    have : HasDerivAt (fun t ↦ t - θ t) (1 - deriv θ t) t :=
      (hasDerivAt_id t).sub (hdiff t).hasDerivAt
    rw [this.deriv]
    linarith [h1 t]
  refine max_le ?_ ?_
  · have := hm2 (le_max_left s 1)
    simp only [hr _ (le_max_right s 1)] at this
    linarith
  · have := hm (min_le_left s (-1))
    rwa [hl _ (min_le_right s (-1))] at this

/-- **Gluing.** Let `v` and `w` be smooth and plurisubharmonic, `v + 1 ≤ w` on the ball of radius
`r` and `w + 1 < v` on the sphere of radius `R > r`. There is a smooth plurisubharmonic function
equal to `w` on the ball of radius `r` and to `v` outside the ball of radius `R`, and at least
`max v w` in the ball of radius `R`. -/
theorem exists_glue {v w : Cn n → ℝ} (hv : IsSmoothPsh v) (hw : IsSmoothPsh w) {r R : ℝ}
    (hrR : r < R) (h1 : ∀ z ∈ closedBall (0 : Cn n) r, v z + 1 ≤ w z)
    (h2 : ∀ z ∈ sphere (0 : Cn n) R, w z + 1 < v z) :
    ∃ g : Cn n → ℝ, IsSmoothPsh g ∧ (∀ z ∈ closedBall (0 : Cn n) r, g z = w z) ∧
      (∀ z, R ≤ ‖z‖ → g z = v z) ∧ ∀ z ∈ closedBall (0 : Cn n) R, max (v z) (w z) ≤ g z := by
  obtain ⟨θ, hθ, h0, h1', h2', hl, hr', hmax⟩ := exists_smooth_convex_pos_part
  set f : Cn n → ℝ := fun z ↦ v z + θ (w z - v z) with hf
  have hfs : IsSmoothPsh f := hv.regularizedMax hw hθ h0 h1' h2'
  set g : Cn n → ℝ := fun z ↦ if ‖z‖ < R then f z else v z with hg
  have hloc (z : Cn n) : g =ᶠ[𝓝 z] f ∨ g =ᶠ[𝓝 z] v := by
    rcases lt_trichotomy ‖z‖ R with h | h | h
    · left
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      exact ite_eq_left hy
    · right
      have hc : Continuous fun y ↦ w y - v y :=
        hw.contDiff.continuous.sub hv.contDiff.continuous
      have hz : w z - v z < -1 := by
        have := h2 z (by simpa using h)
        linarith
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hz] with y hy
      simp only [hg, hf, hl _ (le_of_lt hy), add_zero, ite_self]
    · right
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
      exact ite_eq_right (not_lt.2 (le_of_lt hy))
  have hgs : IsSmoothPsh g := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_, fun z ↦ ?_⟩
    · rcases hloc z with h | h
      · exact hfs.contDiff.contDiffAt.congr_of_eventuallyEq h
      · exact hv.contDiff.contDiffAt.congr_of_eventuallyEq h
    · rcases hloc z with h | h
      · rw [complexHessian_congr h]
        exact hfs.posSemidef z
      · rw [complexHessian_congr h]
        exact hv.posSemidef z
  have hout (z : Cn n) (hz : R ≤ ‖z‖) : g z = v z := ite_eq_right (not_lt.2 hz)
  refine ⟨g, hgs, fun z hz ↦ ?_, hout, fun z hz ↦ ?_⟩
  · have hzR : ‖z‖ < R := lt_of_le_of_lt (by simpa using hz) hrR
    have := h1 z hz
    simp only [hg, ite_eq_left hzR, hf, hr' (w z - v z) (by linarith)]
    ring
  · rcases (show ‖z‖ ≤ R by simpa using hz).lt_or_eq with h | h
    · have := hmax (w z - v z)
      simp only [hg, ite_eq_left h, hf]
      refine max_le ?_ ?_
      · linarith [le_max_right (w z - v z) 0]
      · linarith [le_max_left (w z - v z) 0]
    · have := h2 z (by simpa using h)
      rw [hout z h.ge]
      exact max_le le_rfl (by linarith)

/-- Smooth plurisubharmonic functions that are equal outside a ball have the same Monge–Ampère mass
in the ball. -/
theorem setIntegral_maDensity_eq_of_eqOn {u v : Cn n → ℝ} (hu : IsSmoothPsh u) (hv : IsSmoothPsh v)
    {R : ℝ} (h : ∀ z, R ≤ ‖z‖ → u z = v z) :
    ∫ z in ball (0 : Cn n) R, maDensity u z = ∫ z in ball (0 : Cn n) R, maDensity v z := by
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have hdu : Continuous fun z ↦ (complexHessian u z).det :=
    (contDiff_det_complexHessian hu.contDiff).continuous
  have hdv : Continuous fun z ↦ (complexHessian v z).det :=
    (contDiff_det_complexHessian hv.contDiff).continuous
  have hc : HasCompactSupport fun z ↦ u z - v z := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) R) fun z hz ↦ ?_
    rw [h z (le_of_lt (by simpa using hz)), sub_self]
  have h0 := integral_det_sub_eq_zero hu.contDiff hv.contDiff hc
  have hout : ∀ z ∉ closedBall (0 : Cn n) R,
      (complexHessian u z).det - (complexHessian v z).det = 0 := by
    intro z hz
    have hz' : R < ‖z‖ := by simpa using hz
    have he : u =ᶠ[𝓝 z] v := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with y hy
      exact h y (le_of_lt hy)
    rw [complexHessian_congr he, sub_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout] at h0
  have hae : closedBall (0 : Cn n) R =ᵐ[volume] ball (0 : Cn n) R := by
    refine (ae_eq_set.2 ⟨?_, by simp [sdiff_eq_empty.2 ball_subset_closedBall]⟩)
    rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere_of_ne_zero volume _ hR.ne'
  rw [setIntegral_congr_set hae] at h0
  have hiu : IntegrableOn (fun z ↦ (complexHessian u z).det) (ball (0 : Cn n) R) :=
    (hdu.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hiv : IntegrableOn (fun z ↦ (complexHessian v z).det) (ball (0 : Cn n) R) :=
    (hdv.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [integral_sub hiu hiv, sub_eq_zero] at h0
  simp only [maDensity, integral_const_mul]
  have e1 := integral_re hiu
  have e2 := integral_re hiv
  simp only [RCLike.re_eq_complex_re] at e1 e2
  rw [e1, e2, h0]

/-- The Monge–Ampère density of a smooth plurisubharmonic function is integrable on balls. -/
private lemma integrableOn_maDensity {u : Cn n → ℝ} (hu : IsSmoothPsh u) (R : ℝ) :
    IntegrableOn (maDensity u) (ball (0 : Cn n) R) :=
  (hu.continuous_maDensity.continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Cn n) R)).mono_set ball_subset_closedBall

/-- The Monge–Ampère density at a point depends only on the germ of the function. -/
private lemma maDensity_congr {u v : Cn n → ℝ} {z : Cn n} (h : u =ᶠ[𝓝 z] v) :
    maDensity u z = maDensity v z := by
  rw [maDensity, maDensity, complexHessian_congr h]

/-- Functions that agree on the closed ball have the same mass in the open ball. -/
private lemma setIntegral_maDensity_congr {u v : Cn n → ℝ} {R : ℝ}
    (h : ∀ z ∈ closedBall (0 : Cn n) R, u z = v z) :
    ∫ z in ball (0 : Cn n) R, maDensity u z = ∫ z in ball (0 : Cn n) R, maDensity v z := by
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ maDensity_congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact h y (ball_subset_closedBall hy)

/-- `a log (1 + ‖z‖²) + b` is smooth and plurisubharmonic for `a ≥ 0`. -/
private lemma isSmoothPsh_const_mul_logWeight_add {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsSmoothPsh fun z : Cn n ↦ a * logWeight z + b := by
  have h := (isSmoothPsh_logWeight (n := n)).combo isSmoothPsh_logWeight ha le_rfl
  simpa only [zero_mul, add_zero] using h.add_const b

/-- The Monge–Ampère density of `a log (1 + ‖z‖²) + b` is `aⁿ` times that of the weight. -/
private lemma maDensity_const_mul_logWeight_add (a b : ℝ) (z : Cn n) :
    maDensity (fun w : Cn n ↦ a * logWeight w + b) z = a ^ n * maDensity logWeight z := by
  rw [maDensity, maDensity, complexHessian_add_const (fun w ↦ a * logWeight w),
    complexHessian_const_mul a, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  ring

/-- The mass of `a log (1 + ‖z‖²) + b` in a ball is `aⁿ` times that of the weight. -/
private lemma setIntegral_maDensity_const_mul_logWeight_add (a b R : ℝ) :
    ∫ z in ball (0 : Cn n) R, maDensity (fun w : Cn n ↦ a * logWeight w + b) z =
      a ^ n * ∫ z in ball (0 : Cn n) R, maDensity logWeight z := by
  simp only [maDensity_const_mul_logWeight_add, integral_const_mul]

/-- The value of the logarithmic weight on the sphere of radius `R`. -/
private lemma logWeight_eq_of_mem_sphere {R : ℝ} {z : Cn n} (hz : z ∈ sphere (0 : Cn n) R) :
    logWeight z = Real.log (1 + R ^ 2) := by
  rw [logWeight, show ‖z‖ = R by simpa using hz]

/-- The logarithmic weight on the ball of radius `R` is at most its value on the sphere. -/
private lemma logWeight_le_of_mem_closedBall {R : ℝ} {z : Cn n}
    (hz : z ∈ closedBall (0 : Cn n) R) : logWeight z ≤ Real.log (1 + R ^ 2) := by
  have h : ‖z‖ ≤ R := by simpa using hz
  exact Real.log_le_log (by positivity) (by gcongr)

/-- `log (1 + R²)` tends to infinity with `R`. -/
private lemma eventually_lt_log_one_add_sq (M : ℝ) :
    ∀ᶠ R : ℝ in atTop, M < Real.log (1 + R ^ 2) :=
  (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))).eventually_gt_atTop M

/-- The mass in a ball is at most `(L + ε)ⁿ`, by comparison with `(L + ε) log (1 + ‖z‖²)`. -/
private lemma setIntegral_maDensity_le_add_pow {u : Cn n → ℝ} (hu : IsSmoothPsh u) {L : ℝ}
    (hL : 0 ≤ L) (hg : HasLogGrowth L u) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z in ball (0 : Cn n) R, maDensity u z ≤ (L + ε) ^ n := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : Cn n) R).bddBelow_image
    hu.contDiff.continuous.continuousOn
  set A := (L + ε) * Real.log (1 + R ^ 2) - m + 1 with hA
  set v : Cn n → ℝ := fun z ↦ (L + ε) * logWeight z + -A with hv
  have hLε : 0 ≤ L + ε := by positivity
  have hvs : IsSmoothPsh v := isSmoothPsh_const_mul_logWeight_add hLε _
  obtain ⟨R', hR', hlog⟩ := ((eventually_gt_atTop R).and
    (eventually_lt_log_one_add_sq ((1 + A + C) / ε))).exists
  have h1 : ∀ z ∈ closedBall (0 : Cn n) R, v z + 1 ≤ u z := by
    intro z hz
    have hmz : m ≤ u z := hm (mem_image_of_mem u hz)
    have := mul_le_mul_of_nonneg_left (logWeight_le_of_mem_closedBall hz) hLε
    simp only [hv, hA]
    linarith
  have h2 : ∀ z ∈ sphere (0 : Cn n) R', u z + 1 < v z := by
    intro z hz
    have hz' := hC z
    rw [logWeight_eq_of_mem_sphere hz] at hz'
    rw [div_lt_iff₀ hε] at hlog
    simp only [hv, logWeight_eq_of_mem_sphere hz]
    linarith
  obtain ⟨g, hgs, hin, hout, -⟩ := exists_glue hvs hu hR' h1 h2
  calc ∫ z in ball (0 : Cn n) R, maDensity u z
      = ∫ z in ball (0 : Cn n) R, maDensity g z :=
        setIntegral_maDensity_congr fun z hz ↦ (hin z hz).symm
    _ ≤ ∫ z in ball (0 : Cn n) R', maDensity g z :=
        setIntegral_mono_set (integrableOn_maDensity hgs R')
          (Eventually.of_forall hgs.maDensity_nonneg)
          (ae_of_all _ (ball_subset_ball hR'.le))
    _ = ∫ z in ball (0 : Cn n) R', maDensity v z :=
        setIntegral_maDensity_eq_of_eqOn hgs hvs hout
    _ = (L + ε) ^ n * ∫ z in ball (0 : Cn n) R', maDensity logWeight z :=
        setIntegral_maDensity_const_mul_logWeight_add _ _ _
    _ ≤ (L + ε) ^ n * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hLε n)
        rw [← integral_maDensity_logWeight (n := n)]
        exact setIntegral_le_integral integrable_maDensity_logWeight
          (Eventually.of_forall isSmoothPsh_logWeight.maDensity_nonneg)
    _ = (L + ε) ^ n := mul_one _

/-- **Total mass**: a smooth plurisubharmonic function with `u ≤ L log (1 + ‖z‖²) + C` has
Monge–Ampère mass at most `Lⁿ`. -/
theorem IsSmoothPsh.integral_maDensity_le {u : Cn n → ℝ} (hu : IsSmoothPsh u) {L : ℝ} (hL : 0 ≤ L)
    (hg : HasLogGrowth L u) :
    Integrable (maDensity u) ∧ ∫ z, maDensity u z ≤ L ^ n := by
  have hb (R : ℝ) : ∫ z in ball (0 : Cn n) R, maDensity u z ≤ L ^ n := by
    have hc : Tendsto (fun ε : ℝ ↦ (L + ε) ^ n) (𝓝[>] 0) (𝓝 (L ^ n)) := by
      have : Continuous fun ε : ℝ ↦ (L + ε) ^ n := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun ε hε ↦
      setIntegral_maDensity_le_add_pow hu hL hg R hε)
  have hcov : AECover (volume : Measure (Cn n)) atTop fun R : ℝ ↦ ball (0 : Cn n) R :=
    aecover_ball tendsto_id
  have hi : Integrable (maDensity u) :=
    hcov.integrable_of_integral_bounded_of_nonneg_ae (L ^ n) (integrableOn_maDensity hu)
      (Eventually.of_forall hu.maDensity_nonneg) (Eventually.of_forall hb)
  exact ⟨hi, le_of_tendsto' (hcov.integral_tendsto_of_countably_generated hi) hb⟩

/-- **Lower bound of the mass**, uniform in the class `|u - log (1 + ‖z‖²)| ≤ C`. -/
theorem exists_le_setIntegral_maDensity (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ u : Cn n → ℝ, IsSmoothPsh u → (∀ z, |u z - logWeight z| ≤ C) →
      1 - η ≤ ∫ z in ball (0 : Cn n) R, maDensity u z := by
  have hcov : AECover (volume : Measure (Cn n)) atTop fun R : ℝ ↦ ball (0 : Cn n) R :=
    aecover_ball tendsto_id
  have ht := hcov.integral_tendsto_of_countably_generated
    (integrable_maDensity_logWeight (n := n))
  rw [integral_maDensity_logWeight] at ht
  obtain ⟨R, hR, -⟩ := ((ht.eventually_const_lt (show 1 - η / 2 < 1 by linarith)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  set I := ∫ z in ball (0 : Cn n) R, maDensity logWeight z
  have hεt : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ n * I) (𝓝[>] 0) (𝓝 I) := by
    have : Continuous fun ε : ℝ ↦ (1 - ε) ^ n * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0, hε1⟩ := ((hεt.eventually_const_lt (show 1 - η < I by linarith)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  set A := ε * Real.log (1 + R ^ 2) + C + 1 with hA
  obtain ⟨R', hR', hlog⟩ := ((eventually_gt_atTop R).and
    (eventually_lt_log_one_add_sq ((A + 1 + C) / ε))).exists
  refine ⟨R', fun u hu hC ↦ ?_⟩
  set w : Cn n → ℝ := fun z ↦ (1 - ε) * logWeight z + A with hw
  have hws : IsSmoothPsh w := isSmoothPsh_const_mul_logWeight_add (by linarith) _
  have h1 : ∀ z ∈ closedBall (0 : Cn n) R, u z + 1 ≤ w z := by
    intro z hz
    have hz' := (abs_le.1 (hC z)).2
    have := mul_le_mul_of_nonneg_left (logWeight_le_of_mem_closedBall hz) hε0.le
    simp only [hw, hA]
    linarith
  have h2 : ∀ z ∈ sphere (0 : Cn n) R', w z + 1 < u z := by
    intro z hz
    have hz' := (abs_le.1 (hC z)).1
    rw [logWeight_eq_of_mem_sphere hz] at hz'
    rw [div_lt_iff₀ hε0] at hlog
    simp only [hw, logWeight_eq_of_mem_sphere hz]
    linarith
  obtain ⟨g, hgs, hin, hout, -⟩ := exists_glue hu hws hR' h1 h2
  calc 1 - η ≤ (1 - ε) ^ n * I := hε.le
    _ = ∫ z in ball (0 : Cn n) R, maDensity w z :=
        (setIntegral_maDensity_const_mul_logWeight_add _ _ _).symm
    _ = ∫ z in ball (0 : Cn n) R, maDensity g z :=
        setIntegral_maDensity_congr fun z hz ↦ (hin z hz).symm
    _ ≤ ∫ z in ball (0 : Cn n) R', maDensity g z :=
        setIntegral_mono_set (integrableOn_maDensity hgs R')
          (Eventually.of_forall hgs.maDensity_nonneg)
          (ae_of_all _ (ball_subset_ball hR'.le))
    _ = ∫ z in ball (0 : Cn n) R', maDensity u z :=
        setIntegral_maDensity_eq_of_eqOn hgs hu hout

/-- `det A + tr (adj A · B) ≤ det (A + B)` for `A` positive definite. -/
private lemma det_add_trace_adjugate_mul_le_of_posDef {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    A.det.re + (A.adjugate * B).trace.re ≤ (A + B).det.re := by
  have hdet : 0 < A.det := hA.det_pos
  have hu : IsUnit A.det := hdet.ne'.isUnit
  have hre : A.det = (A.det.re : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.lt_def.1 hdet).2.symm)
  have hpos : 0 < A.det.re := (Complex.lt_def.1 hdet).1
  obtain ⟨C, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hB
  have h1 := (hA.posSemidef.inv.mul_mul_conjTranspose_same C).one_add_re_trace_le_re_det_one_add
  have h2 : A + C.conjTranspose * C = A * (1 + A⁻¹ * C.conjTranspose * C) := by
    rw [mul_add, mul_one, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left A _ hu]
  have h3 : A.adjugate = A.det • A⁻¹ :=
    Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv A hu)
  have h4 : (1 + A⁻¹ * C.conjTranspose * C).det = (1 + C * A⁻¹ * C.conjTranspose).det := by
    rw [Matrix.det_one_add_mul_comm, Matrix.mul_assoc]
  have h5 : (A⁻¹ * (C.conjTranspose * C)).trace = (C * A⁻¹ * C.conjTranspose).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h2, Matrix.det_mul, h4, h3, Matrix.smul_mul, Matrix.trace_smul, h5, hre]
  simp only [smul_eq_mul, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    at h1 ⊢
  nlinarith

/-- `tr (adj A · B) ≤ det (A + B)` for positive semidefinite matrices. -/
theorem trace_adjugate_mul_le_det_add {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (A.adjugate * B).trace.re ≤ (A + B).det.re := by
  have h (t : ℝ) (ht : 0 < t) := det_add_trace_adjugate_mul_le_of_posDef
    (A := A + (t : ℂ) • 1) (Matrix.PosDef.posSemidef_add hA
      (Matrix.PosDef.one.smul (by exact_mod_cast ht : (0 : ℂ) < (t : ℂ)))) hB
  have hc1 : Continuous fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det.re +
      ((A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).adjugate * B).trace.re := by fun_prop
  have hc2 : Continuous fun t : ℝ ↦
      (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + B).det.re := by fun_prop
  have hlim := le_of_tendsto_of_tendsto ((hc1.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hc2.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ)) fun t ht ↦ h t ht)
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at hlim
  have h0 := (Complex.le_def.1 hA.det_nonneg).1
  rw [Complex.zero_re] at h0
  linarith

open scoped MatrixOrder in
/-- The adjugate of a positive semidefinite matrix is positive semidefinite. -/
private lemma posSemidef_adjugate {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    A.adjugate.PosSemidef := by
  have h (t : ℝ) (ht : 0 < t) : (A + (t : ℂ) • 1).adjugate.PosSemidef := by
    have hp : (A + (t : ℂ) • 1).PosDef := Matrix.PosDef.posSemidef_add hA
      (Matrix.PosDef.one.smul (by exact_mod_cast ht : (0 : ℂ) < (t : ℂ)))
    rw [Matrix.adjugate_eq_det_smul_of_mul_eq_one
      (Matrix.mul_nonsing_inv _ hp.det_pos.ne'.isUnit)]
    exact hp.posSemidef.inv.smul hp.det_pos.le
  have hc : Continuous fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).adjugate := by
    fun_prop
  have hl : Tendsto (fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).adjugate)
      (𝓝[>] 0) (𝓝 A.adjugate) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcl : IsClosed {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef} := by
    simp only [← Matrix.nonneg_iff_posSemidef]
    exact isClosed_Ici
  exact hcl.mem_of_tendsto hl (eventually_nhdsWithin_of_forall fun t ht ↦ h t ht)

/-- `tr (adj A · X) ≥ 0` for positive semidefinite `A` and `X`. -/
private lemma re_trace_adjugate_mul_nonneg {A X : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hX : X.PosSemidef) : 0 ≤ (A.adjugate * X).trace.re := by
  obtain ⟨C, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hX
  have h := ((posSemidef_adjugate hA).mul_mul_conjTranspose_same C).trace_nonneg
  have h2 : (A.adjugate * (C.conjTranspose * C)).trace =
      (C * A.adjugate * C.conjTranspose).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h2]
  exact (Complex.le_def.1 h).1

/-- A Hermitian matrix is at most the sum of the norms of its entries, times the identity. -/
private lemma posSemidef_smul_one_sub {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) {b : ℝ}
    (hb : ∑ i, ∑ j, ‖M i j‖ ≤ b) : ((b : ℂ) • 1 - M).PosSemidef := by
  have hH : ((b : ℂ) • 1 - M).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  set N := ∑ i, ‖x i‖ ^ 2 with hN
  have hx (i : Fin n) : ‖x i‖ ^ 2 ≤ N :=
    Finset.single_le_sum (f := fun i ↦ ‖x i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hxx : star x ⬝ᵥ x = (N : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hN, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.star_def, Complex.conj_mul']
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖star x ⬝ᵥ M.mulVec x‖ ≤ b * N := by
    have h1 : ‖star x ⬝ᵥ M.mulVec x‖ ≤ ∑ i, ∑ j, ‖M i j‖ * N := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [norm_mul, norm_mul, norm_star, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      nlinarith [hx i, hx j, sq_nonneg (‖x i‖ - ‖x j‖)]
    refine h1.trans ?_
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hb hN0
  have him : (star x ⬝ᵥ M.mulVec x).im = 0 := by
    simpa using hM.im_star_dotProduct_mulVec_self x
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    hxx, smul_eq_mul, Complex.le_def]
  refine ⟨?_, ?_⟩
  · have := (Complex.re_le_norm _).trans hle
    simp only [Complex.zero_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    linarith
  · simp [him]

/-- The trace against `adj A` is controlled by a matrix `P` with `-P ≤ X ≤ P`. -/
private lemma norm_trace_adjugate_mul_le {A X P : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hX : X.IsHermitian) (h1 : (P - X).PosSemidef) (h2 : (P + X).PosSemidef) :
    ‖(A.adjugate * X).trace‖ ≤ (A.adjugate * P).trace.re := by
  have hadj := (posSemidef_adjugate hA).isHermitian
  have him : (A.adjugate * X).trace.im = 0 := by
    have h : star (A.adjugate * X).trace = (A.adjugate * X).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hadj.eq,
        Matrix.trace_mul_comm]
    exact Complex.conj_eq_iff_im.1 h
  have e1 := re_trace_adjugate_mul_nonneg hA h1
  have e2 := re_trace_adjugate_mul_nonneg hA h2
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at e1
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at e2
  have he : (A.adjugate * X).trace = ((A.adjugate * X).trace.re : ℂ) :=
    Complex.ext rfl (by simpa using him)
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- If `A ≥ 0`, `H ≥ a` with `a > 0`, and `F` is Hermitian with entries of total norm at most `b`,
then `‖tr (adj A · F)‖ ≤ (b / a) det (A + H)`. -/
private lemma norm_trace_adjugate_mul_le_det_add {A F H : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hF : F.IsHermitian) (hH : H.PosSemidef) {a b : ℝ} (ha : 0 < a)
    (hHa : (H - (a : ℂ) • 1).PosSemidef) (hb : ∑ i, ∑ j, ‖F i j‖ ≤ b) :
    ‖(A.adjugate * F).trace‖ ≤ b / a * (A + H).det.re := by
  have hb0 : 0 ≤ b :=
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hb
  have hPa : (((b / a : ℝ) : ℂ) • H - (b : ℂ) • 1).PosSemidef := by
    have h := hHa.smul (show (0 : ℂ) ≤ ((b / a : ℝ) : ℂ) by
      exact_mod_cast div_nonneg hb0 ha.le)
    rwa [smul_sub, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ b ha.ne'] at h
  have hm : (((b / a : ℝ) : ℂ) • H - F).PosSemidef := by
    have h := hPa.add (posSemidef_smul_one_sub hF hb)
    rwa [sub_add_sub_cancel] at h
  have hp : (((b / a : ℝ) : ℂ) • H + F).PosSemidef := by
    have h := hPa.add (posSemidef_smul_one_sub hF.neg (b := b) (by simpa using hb))
    rwa [sub_add_sub_cancel, sub_neg_eq_add] at h
  refine (norm_trace_adjugate_mul_le hA hF hm hp).trans ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (trace_adjugate_mul_le_det_add hA hH) (div_nonneg hb0 ha.le)

/-- **Weak continuity** of the Monge–Ampère density. The constant depends only on `f` and `L`. -/
theorem exists_abs_integral_maDensity_sub_le {f : Cn n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : Cn n → ℝ, IsSmoothPsh u → HasLogGrowth L u → IsSmoothPsh v →
      HasLogGrowth L v → ∀ δ : ℝ, 0 ≤ δ → (∀ z ∈ tsupport f, |u z - v z| ≤ δ) →
        |∫ z, f z * (maDensity u z - maDensity v z)| ≤ C * δ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Cn n)
  obtain ⟨a, ha, hℓ⟩ := exists_smul_one_le_complexHessian_logWeight (n := n) R
  have hHf (i j : Fin n) : Continuous fun z ↦ complexHessian f z i j :=
    (contDiff_complexHessian_apply hf i j).continuous
  have hHc : HasCompactSupport fun z ↦ ∑ i, ∑ j, ‖complexHessian f z i j‖ :=
    HasCompactSupport.intro hc.isCompact fun z hz ↦ by
      simp [complexHessian_eq_zero_of_notMem_tsupport hz]
  obtain ⟨b, hb⟩ := (show Continuous fun z ↦ ∑ i, ∑ j, ‖complexHessian f z i j‖ by
    fun_prop).bounded_above_of_compact_support hHc
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have hc0 : (0 : ℝ) < n.factorial / Real.pi ^ n := by positivity
  refine ⟨b / a * (L + 1) ^ n, by positivity, fun u v hu hgu hv hgv δ hδ huv ↦ ?_⟩
  have hdu : Continuous fun z ↦ (complexHessian u z).det :=
    (contDiff_det_complexHessian hu.contDiff).continuous
  have hdv : Continuous fun z ↦ (complexHessian v z).det :=
    (contDiff_det_complexHessian hv.contDiff).continuous
  set F : Cn n → ℂ := fun z ↦
    (f z : ℂ) * ((complexHessian u z).det - (complexHessian v z).det) with hF
  have hFi : Integrable F := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hf.continuous).mul (hdu.sub hdv)
    · exact HasCompactSupport.intro hc.isCompact fun z hz ↦ by
        simp [hF, image_eq_zero_of_notMem_tsupport hz]
  have hLHS : ∫ z, f z * (maDensity u z - maDensity v z) =
      n.factorial / Real.pi ^ n * (∫ z, F z).re := by
    have e := integral_re hFi
    simp only [RCLike.re_eq_complex_re] at e
    rw [← e, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [maDensity, hF, Complex.re_ofReal_mul, Complex.sub_re]
    ring
  have hbound : ‖∫ z, F z‖ ≤ δ * (b / a) * ((L + 1) ^ n / (n.factorial / Real.pi ^ n)) := by
    rw [hF, integral_mul_det_sub hu.contDiff hv.contDiff hf hc]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := δ * (b / a) * ((L + 1) ^ n / (n.factorial / Real.pi ^ n))) fun s hs ↦ ?_).trans
      (by simp)
    rw [uIoc_of_le zero_le_one] at hs
    set ws : Cn n → ℝ := fun w ↦ v w + s * (u w - v w) with hws
    have hwss : IsSmoothPsh ws := by
      have h := hu.combo hv hs.1.le (sub_nonneg.2 hs.2)
      have e : ws = fun z ↦ s * u z + (1 - s) * v z := by
        funext z
        simp only [hws]
        ring
      rwa [e]
    set W : Cn n → ℝ := fun z ↦ 1 * ws z + 1 * logWeight z with hW
    have hWs : IsSmoothPsh W := hwss.combo isSmoothPsh_logWeight zero_le_one zero_le_one
    have hWg : HasLogGrowth (L + 1) W := by
      obtain ⟨Cu, hCu⟩ := hgu
      obtain ⟨Cv, hCv⟩ := hgv
      refine ⟨s * Cu + (1 - s) * Cv, fun z ↦ ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (hCu z) hs.1.le
      have h2 := mul_le_mul_of_nonneg_left (hCv z) (sub_nonneg.2 hs.2)
      simp only [hW, hws]
      linear_combination h1 + h2
    obtain ⟨hWi, hWle⟩ := hWs.integral_maDensity_le (by positivity) hWg
    have hpt (z : Cn n) : ‖((u z - v z : ℝ) : ℂ) *
        ((complexHessian ws z).adjugate * complexHessian f z).trace‖ ≤
          δ * (b / a) / (n.factorial / Real.pi ^ n) * maDensity W z := by
      have hrhs : δ * (b / a) / (n.factorial / Real.pi ^ n) * maDensity W z =
          δ * (b / a * (complexHessian W z).det.re) := by
        rw [maDensity]
        field_simp
      rw [hrhs]
      have hdet : 0 ≤ (complexHessian W z).det.re := by
        simpa using (Complex.le_def.1 (hWs.posSemidef z).det_nonneg).1
      by_cases hz : z ∈ tsupport f
      swap
      · rw [complexHessian_eq_zero_of_notMem_tsupport hz]
        simp only [mul_zero, Matrix.trace_zero, norm_zero]
        positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (huv z hz) ?_ (norm_nonneg _) hδ
      have h2 {g : Cn n → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiffAt ℝ 2 g z :=
        (contDiff_infty.1 hg 2).contDiffAt
      have hsplit : complexHessian W z =
          complexHessian ws z + complexHessian (logWeight : Cn n → ℝ) z := by
        have e : W = fun z ↦ ws z + logWeight z := by
          funext z
          simp only [hW, one_mul]
        rw [e, complexHessian_add (h2 hwss.contDiff) (h2 isSmoothPsh_logWeight.contDiff)]
      rw [hsplit]
      exact norm_trace_adjugate_mul_le_det_add (hwss.posSemidef z)
        (isHermitian_complexHessian (h2 hf)) (isSmoothPsh_logWeight.posSemidef z) ha
        (hℓ z (by simpa using hR hz)) ((Real.le_norm_self _).trans (hb z))
    refine (norm_integral_le_of_norm_le (hWi.const_mul _) (Eventually.of_forall hpt)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hWle
      (div_nonneg (mul_nonneg hδ (div_nonneg hb0 ha.le)) hc0.le)).trans_eq ?_
    ring
  rw [hLHS, abs_mul, abs_of_pos hc0]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hbound) hc0.le).trans_eq ?_
  field_simp

end Pluripotential
