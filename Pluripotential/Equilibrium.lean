/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Comparison
import Pluripotential.Mass
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# The limit is the equilibrium measure

Let `K ⊆ ℝⁿ ⊆ ℂⁿ` be compact and `φ` a continuous weight on `K` with continuous envelope `V`, and
let `μeq` be a probability measure on `ℝⁿ` which is, up to a constant `c`, the limit of the
Monge–Ampère measures of the decreasing sequences of smooth plurisubharmonic functions with limit
`V` (`IsMongeAmpereLimit`). Under the Bernstein–Markov property the Bergman measures of `(μ, φ)`
converge to `μeq` (`tendsto_bergman`).

The constant `a = n! / (πⁿ c)`, for which the densities `maDensity (u i)` tend to `a μeq`, is at
least `1` by the lower bound of the mass. Every smooth `g` with compact support in `ℝⁿ` is extended
to a smooth plurisubharmonic function of logarithmic growth (`exists_isSmoothPsh_extension`), to
which the lower bound of `Pluripotential.Comparison` applies; applying it to `g` and `-g` gives the
limit, and continuous functions are then approximated uniformly by smooth ones.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

variable {K : Set (Cn n)} {φ : Cn n → ℝ}

/-- `μeq` is `c` times the Monge–Ampère measure of `V`, tested on the decreasing sequences of smooth
plurisubharmonic functions with limit `V` on `ℂⁿ`. -/
@[expose] def IsMongeAmpereLimit (V : Cn n → ℝ) (c : ℝ) (μeq : Measure (Cn n)) : Prop :=
  ∀ u : ℕ → Cn n → ℝ, (∀ i, IsSmoothPsh (u i)) → (∀ z, Antitone fun i ↦ u i z) →
    (∀ z, Tendsto (fun i ↦ u i z) atTop (𝓝 (V z))) →
    ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ c * ∫ z, f z * (complexHessian (u i) z).det.re) atTop (𝓝 (∫ z, f z ∂μeq))

/-- The real part, as a map from `ℂⁿ` to `ℝⁿ`. -/
noncomputable def reCn : Cn n →L[ℝ] Rn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ (z i).re
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- The imaginary part, as a map from `ℂⁿ` to `ℝⁿ`. -/
noncomputable def imCn : Cn n →L[ℝ] Rn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ (z i).im
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- The real part of a real point is the point. -/
@[simp]
theorem reCn_toCn (x : Rn n) : reCn (toCn x) = x := by
  ext i
  simp [reCn, toCn]

/-- The imaginary part of a real point is `0`. -/
@[simp]
theorem imCn_toCn (x : Rn n) : imCn (toCn x) = 0 := by
  ext
  simp [imCn, toCn]

/-- A point of `ℂⁿ` is the sum of its real part and `i` times its imaginary part. -/
theorem toCn_reCn_add_I_smul (z : Cn n) : toCn (reCn z) + Complex.I • toCn (imCn z) = z := by
  ext i
  simp [toCn, reCn, imCn, mul_comm Complex.I, Complex.re_add_im]

/-- The inclusion of `ℝⁿ` in `ℂⁿ` is continuous. -/
theorem continuous_toCn : Continuous (toCn : Rn n → Cn n) := by
  unfold toCn
  fun_prop

/-- The real part of `i v` is minus the imaginary part of `v`. -/
private lemma reCn_I_smul (v : Cn n) : reCn (Complex.I • v) = -imCn v := by
  ext i
  simp [reCn, imCn]

/-- The imaginary part of `i v` is the real part of `v`. -/
private lemma imCn_I_smul (v : Cn n) : imCn (Complex.I • v) = reCn v := by
  ext i
  simp [reCn, imCn]

/-- The inclusion of `ℝⁿ` in `ℂⁿ` preserves the norm. -/
private lemma norm_toCn (x : Rn n) : ‖toCn x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, toCn]

/-- The imaginary part does not increase the norm. -/
private lemma norm_imCn_le (z : Cn n) : ‖imCn z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [imCn] using Complex.abs_im_le_norm (z i)) 2

/-- The second derivative of a smooth function with compact support is bounded. -/
private lemma exists_norm_fderiv_fderiv_le {g : Rn n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) : ∃ Λ : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ Λ := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_cast)
  have h1 : HasCompactSupport (iteratedFDeriv ℝ 2 g) := hgc.iteratedFDeriv 2
  have h2 : Continuous (iteratedFDeriv ℝ 2 g) := hg2.continuous_iteratedFDeriv le_rfl
  obtain ⟨C, hC⟩ := h2.bounded_above_of_compact_support h1
  refine ⟨C, fun x ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC x)) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg ((norm_nonneg _).trans (hC x)) (norm_nonneg _)) fun w ↦ ?_
  have h := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (hC x) (by positivity))

/-- The function `g (Re z) + Λ ‖Im z‖²` is plurisubharmonic if `Λ` bounds the second derivative
of `g`. -/
private lemma isSmoothPsh_comp_reCn_add {g : Rn n → ℝ} (hg : ContDiff ℝ ∞ g) {Λ : ℝ}
    (hΛ : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ Λ) :
    IsSmoothPsh fun z : Cn n ↦ g (reCn z) + Λ * ‖imCn z‖ ^ 2 := by
  have h1 : ContDiff ℝ ∞ fun z : Cn n ↦ g (reCn z) := hg.comp reCn.contDiff
  have h2 : ContDiff ℝ ∞ fun z : Cn n ↦ Λ * ‖imCn z‖ ^ 2 :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp imCn.contDiff)
  refine ⟨h1.add h2, fun z ↦ ?_⟩
  have hs : ContDiff ℝ 2 fun z : Cn n ↦ g (reCn z) + Λ * ‖imCn z‖ ^ 2 :=
    (h1.add h2).of_le (by norm_cast)
  refine (posSemidef_complexHessian_iff hs.contDiffAt).2 fun v ↦ ?_
  have hD1 (a : Cn n) : fderiv ℝ (fderiv ℝ fun z : Cn n ↦ g (reCn z)) z a a =
      fderiv ℝ (fderiv ℝ g) (reCn z) (reCn a) (reCn a) := by
    have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_cast)
    have h := reCn.iteratedFDeriv_comp_right hg2 z (i := 2) le_rfl
    have h' := congrArg (fun L ↦ L ![a, a]) h
    simpa [iteratedFDeriv_two_apply, Function.comp_def] using h'
  have hD2 (a : Cn n) : fderiv ℝ (fderiv ℝ fun z : Cn n ↦ Λ * ‖imCn z‖ ^ 2) z a a =
      2 * Λ * ‖imCn a‖ ^ 2 := by
    have hd : (fderiv ℝ fun z : Cn n ↦ Λ * ‖imCn z‖ ^ 2) =
        fun z ↦ (2 * Λ) • ((innerSL ℝ).bilinearComp imCn imCn z) := by
      funext y
      have h := ((imCn (n := n)).hasFDerivAt (x := y)).norm_sq.const_mul Λ
      rw [h.fderiv]
      ext b
      change Λ * (2 • inner ℝ (imCn y) (imCn b)) = 2 * Λ * inner ℝ (imCn y) (imCn b)
      rw [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hd' : HasFDerivAt (fun z : Cn n ↦ (2 * Λ) • ((innerSL ℝ).bilinearComp imCn imCn z))
        ((2 * Λ) • (innerSL ℝ).bilinearComp imCn imCn) z :=
      (((innerSL ℝ).bilinearComp imCn imCn).hasFDerivAt).const_smul (2 * Λ)
    rw [hd, hd'.fderiv]
    simp
  have hadd : fderiv ℝ (fderiv ℝ fun z : Cn n ↦ g (reCn z) + Λ * ‖imCn z‖ ^ 2) z =
      fderiv ℝ (fderiv ℝ fun z : Cn n ↦ g (reCn z)) z +
        fderiv ℝ (fderiv ℝ fun z : Cn n ↦ Λ * ‖imCn z‖ ^ 2) z :=
    TauCeti.fderiv_fderiv_add (𝕜 := ℝ) (h1.of_le (by norm_cast)).contDiffAt
      (h2.of_le (by norm_cast)).contDiffAt
  have hb (x y : Rn n) : -(Λ * ‖y‖ ^ 2) ≤ fderiv ℝ (fderiv ℝ g) x y y := by
    have h := (fderiv ℝ (fderiv ℝ g) x).le_opNorm₂ y y
    rw [Real.norm_eq_abs] at h
    have h' : ‖fderiv ℝ (fderiv ℝ g) x‖ * ‖y‖ * ‖y‖ ≤ Λ * ‖y‖ ^ 2 := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hΛ x) (by positivity)
    exact (neg_le_neg (h.trans h')).trans (neg_abs_le _)
  have hΛ0 : 0 ≤ Λ := (ContinuousLinearMap.opNorm_nonneg _).trans (hΛ 0)
  rw [hadd]
  simp only [add_apply, hD1, hD2, reCn_I_smul, imCn_I_smul, map_neg, neg_apply, neg_neg]
  nlinarith [hb (reCn z) (reCn v), hb (reCn z) (imCn v),
    mul_nonneg hΛ0 (sq_nonneg ‖reCn v‖), mul_nonneg hΛ0 (sq_nonneg ‖imCn v‖)]

/-- Every smooth function `g` with compact support in `ℝⁿ` is the restriction of a smooth
plurisubharmonic function of logarithmic growth, on a given ball: `g (x) + Λ |y|²` glued to a
multiple of `logWeight`. The same applies to `-g`. -/
theorem exists_isSmoothPsh_extension {g : Rn n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) (r : ℝ) :
    ∃ (h : Cn n → ℝ) (B : ℝ), IsSmoothPsh h ∧ 0 ≤ B ∧ HasLogGrowth B h ∧ (∀ z, -M ≤ h z) ∧
      (∀ x : Rn n, ‖x‖ ≤ r → h (toCn x) = g x) ∧ ∀ x : Rn n, g x ≤ h (toCn x) := by
  obtain ⟨ρ, hρ1, hrρ⟩ : ∃ ρ : ℝ, 1 ≤ ρ ∧ r ≤ ρ := ⟨max r 1, le_max_right _ _, le_max_left _ _⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  -- the bound of the second derivative
  obtain ⟨Λ, hΛ⟩ := exists_norm_fderiv_fderiv_le hg hgc
  have hΛ0 : 0 ≤ Λ := (ContinuousLinearMap.opNorm_nonneg _).trans (hΛ 0)
  set w : Cn n → ℝ := fun z ↦ g (reCn z) + Λ * ‖imCn z‖ ^ 2 with hw
  have hws : IsSmoothPsh w := isSmoothPsh_comp_reCn_add hg hΛ
  set R : ℝ := ρ + 2
  set M' : ℝ := M + Λ * R ^ 2 with hM'
  have hMM' : M ≤ M' := le_add_of_nonneg_right (by positivity)
  set ℓ : ℝ → ℝ := fun t ↦ Real.log (1 + t ^ 2)
  have hℓmono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : ℓ s < ℓ t :=
    Real.log_lt_log (by positivity) (by gcongr)
  set γ : ℝ := ℓ (ρ + 1) - ℓ ρ with hγ
  have hγ0 : 0 < γ := sub_pos.2 (hℓmono (by linarith) (by linarith))
  set B : ℝ := 2 * (M' + 1) / γ
  have hB0 : 0 < B := by
    have : 0 < M' + 1 := by linarith
    positivity
  have hBγ : B * γ = 2 * (M' + 1) := div_mul_cancel₀ _ hγ0.ne'
  set A : ℝ := B * ℓ ρ + M' + 1 with hA
  set v : Cn n → ℝ := fun z ↦ B * logWeight z - A with hv
  have hvs : IsSmoothPsh v := by
    have h := (isSmoothPsh_logWeight.combo (isSmoothPsh_logWeight (n := n)) hB0.le
      le_rfl).add_const (-A)
    simpa [hv, sub_eq_add_neg] using h
  have hwlow (z : Cn n) : -M ≤ w z := by
    have h1 := (abs_le.1 (hM (reCn z))).1
    have h2 : 0 ≤ Λ * ‖imCn z‖ ^ 2 := by positivity
    simp only [hw]
    linarith
  have hwup (z : Cn n) (hz : ‖z‖ ≤ R) : w z ≤ M' := by
    have h1 := (abs_le.1 (hM (reCn z))).2
    have h2 : Λ * ‖imCn z‖ ^ 2 ≤ Λ * R ^ 2 := by
      gcongr
      exact (norm_imCn_le z).trans hz
    simp only [hw, hM']
    linarith
  have hvout (z : Cn n) (hz : R ≤ ‖z‖) : M' + 1 < v z := by
    have h1 : ℓ (ρ + 1) < logWeight z := hℓmono (by linarith) (by linarith)
    have h2 := mul_lt_mul_of_pos_left h1 hB0
    have : B * ℓ (ρ + 1) = B * γ + B * ℓ ρ := by rw [hγ]; ring
    simp only [hv, hA]
    linarith
  have h1 : ∀ z ∈ closedBall (0 : Cn n) ρ, v z + 1 ≤ w z := fun z hz ↦ by
    have hz' : ‖z‖ ≤ ρ := by simpa using hz
    have h2 : logWeight z ≤ ℓ ρ :=
      Real.log_le_log (by positivity) (by gcongr)
    have h3 := mul_le_mul_of_nonneg_left h2 hB0.le
    have h4 := hwlow z
    simp only [hv, hA]
    linarith
  have h2 : ∀ z ∈ sphere (0 : Cn n) R, w z + 1 < v z := fun z hz ↦ by
    have hz' : ‖z‖ = R := by simpa using hz
    linarith [hvout z hz'.ge, hwup z hz'.le]
  obtain ⟨h, hhs, hin, hout, hmax⟩ := exists_glue hvs hws (by linarith : ρ < R) h1 h2
  have hreal (x : Rn n) : w (toCn x) = g x := by simp [hw, reCn_toCn, imCn_toCn]
  refine ⟨h, B, hhs, hB0.le, ?_, fun z ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Cn n) R).exists_bound_of_continuousOn
      hhs.contDiff.continuous.continuousOn
    refine ⟨max C (-A), fun z ↦ ?_⟩
    rcases le_total ‖z‖ R with hz | hz
    · have h3 := (Real.le_norm_self _).trans (hC z (by simpa using hz))
      have h4 := mul_nonneg hB0.le (logWeight_nonneg z)
      linarith [le_max_left C (-A)]
    · rw [hout z hz]
      simp only [hv]
      linarith [le_max_right C (-A)]
  · rcases le_total ‖z‖ R with hz | hz
    · exact (hwlow z).trans ((le_max_right _ _).trans (hmax z (by simpa using hz)))
    · rw [hout z hz]
      linarith [hvout z hz]
  · rw [hin (toCn x) (by simpa [norm_toCn] using hx.trans hrρ), hreal]
  · rcases le_total ‖toCn x‖ R with hz | hz
    · rw [← hreal x]
      exact (le_max_right _ _).trans (hmax _ (by simpa using hz))
    · rw [hout _ hz]
      linarith [hvout _ hz, (abs_le.1 (hM x)).2]

/-- The limit in the hypothesis, written with `maDensity`. -/
private lemma tendsto_integral_mul_maDensity {V : Cn n → ℝ} {c : ℝ} (hc : c ≠ 0)
    {μeq : Measure (Cn n)} (hμeq : IsMongeAmpereLimit V c μeq) {u : ℕ → Cn n → ℝ}
    (hu : ∀ i, IsSmoothPsh (u i)) (ha : ∀ z, Antitone fun i ↦ u i z)
    (hl : ∀ z, Tendsto (fun i ↦ u i z) atTop (𝓝 (V z))) {f : Cn n → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Tendsto (fun i ↦ ∫ z, f z * maDensity (u i) z) atTop
      (𝓝 (n.factorial / Real.pi ^ n / c * ∫ z, f z ∂μeq)) := by
  refine ((hμeq u hu ha hl f hf hfc).const_mul (n.factorial / Real.pi ^ n / c)).congr fun i ↦ ?_
  have h : (fun z ↦ f z * maDensity (u i) z) =
      fun z ↦ n.factorial / Real.pi ^ n * (f z * (complexHessian (u i) z).det.re) :=
    funext fun z ↦ by
      rw [maDensity]
      ring
  rw [h, integral_const_mul]
  field_simp

/-- The constant of the hypothesis is not `0`, because `μeq` is a probability measure. -/
private lemma ne_zero_of_isMongeAmpereLimit {V : Cn n → ℝ} {c : ℝ} {μeq : Measure (Cn n)}
    [IsProbabilityMeasure μeq] (h : IsMongeAmpereLimit V c μeq) {u : ℕ → Cn n → ℝ}
    (hu : ∀ i, IsSmoothPsh (u i)) (ha : ∀ z, Antitone fun i ↦ u i z)
    (hl : ∀ z, Tendsto (fun i ↦ u i z) atTop (𝓝 (V z))) : c ≠ 0 := by
  rintro rfl
  have h0 : ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → ∫ z, f z ∂μeq = 0 := by
    intro f hf hc
    have := h u hu ha hl f hf hc
    simp only [zero_mul] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have : μeq = 0 := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    simpa using h0 f f.continuous f.hasCompactSupport
  exact IsProbabilityMeasure.ne_zero μeq this

/-- The constant `a` in `∫ f maDensity (u i) → a ∫ f dμeq` is at least `1`, by the lower bound of
the mass. -/
private lemma one_le_of_tendsto_integral_maDensity {μeq : Measure (Cn n)}
    [IsProbabilityMeasure μeq] {a C : ℝ} {u : ℕ → Cn n → ℝ} (hu : ∀ i, IsSmoothPsh (u i))
    (huC : ∀ i z, |u i z - logWeight z| ≤ C)
    (hlim : ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ z, f z * maDensity (u i) z) atTop (𝓝 (a * ∫ z, f z ∂μeq))) :
    1 ≤ a := by
  have key : ∀ η : ℝ, 0 < η → η < 1 → 1 - η ≤ a := by
    intro η hη hη1
    obtain ⟨R, hR⟩ := exists_le_setIntegral_maDensity (n := n) C hη
    let χ : ContDiffBump (0 : Cn n) :=
      ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
    have h1 (i : ℕ) : 1 - η ≤ ∫ z, χ z * maDensity (u i) z := by
      have hi : Integrable fun z ↦ χ z * maDensity (u i) z :=
        (χ.continuous.mul (hu i).continuous_maDensity).integrable_of_hasCompactSupport
          χ.hasCompactSupport.mul_right
      have heq : ∫ z in ball (0 : Cn n) R, maDensity (u i) z =
          ∫ z in ball (0 : Cn n) R, χ z * maDensity (u i) z := by
        refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
        have : χ z = 1 :=
          χ.one_of_mem_closedBall (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (le_max_left R 1)) hz)
        simp [this]
      refine (hR (u i) (hu i) (huC i)).trans (heq.trans_le (setIntegral_le_integral hi ?_))
      exact Eventually.of_forall fun z ↦ mul_nonneg χ.nonneg ((hu i).maDensity_nonneg z)
    have h2 : 1 - η ≤ a * ∫ z, χ z ∂μeq :=
      ge_of_tendsto' (hlim χ χ.continuous χ.hasCompactSupport) h1
    have h3 : 0 ≤ ∫ z, χ z ∂μeq := integral_nonneg fun _ ↦ χ.nonneg
    have h4 : ∫ z, χ z ∂μeq ≤ 1 := by
      have := integral_mono (μ := μeq) (f := fun z ↦ χ z) (g := fun _ ↦ (1 : ℝ))
        (χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport)
        (integrable_const 1) fun _ ↦ χ.le_one
      simpa using this
    have h5 : 0 < a := pos_of_mul_pos_left (lt_of_lt_of_le (by linarith) h2) h3
    exact h2.trans (mul_le_of_le_one_right h5.le h4)
  by_contra! ha
  have := key (min ((1 - a) / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num))
  linarith [min_le_left ((1 - a) / 2) (1 / 2 : ℝ)]

/-- Cut-offs with a large radius recover the integral. -/
private lemma exists_cutoff_le_integral {μ : Measure (Cn n)} {f : Cn n → ℝ}
    (hf : Integrable f μ) {η : ℝ} (hη : 0 < η) :
    ∃ χ : Cn n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      ∫ z, f z ∂μ - η ≤ ∫ z, χ z * f z ∂μ := by
  let χ (m : ℕ) : ContDiffBump (0 : Cn n) :=
    ⟨m + 1, m + 2, by positivity, by linarith⟩
  have ht : Tendsto (fun m ↦ ∫ z, χ m z * f z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖)
      (fun m ↦ (χ m).continuous.aestronglyMeasurable.mul hf.1) hf.norm (fun m ↦ ?_) ?_
    · refine Eventually.of_forall fun z ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (χ m).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ m).le_one
    · refine Eventually.of_forall fun z ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with m hm
      have : χ m z = 1 := by
        refine (χ m).one_of_mem_closedBall ?_
        rw [mem_closedBall_zero_iff]
        exact (Nat.ceil_le.1 hm).trans (le_add_of_nonneg_right zero_le_one)
      rw [this, one_mul]
  obtain ⟨m, hm⟩ := (ht.eventually_const_lt (sub_lt_self _ hη)).exists
  exact ⟨χ m, (χ m).contDiff, (χ m).hasCompactSupport,
    fun z ↦ ⟨(χ m).nonneg, (χ m).le_one⟩, hm.le⟩

/-- The lower bound for a smooth function `g` with compact support in `ℝⁿ`: the integrals of
`g ∘ Re` against the Bergman measures are asymptotically at least `∫ g ∘ Re dμeq`. -/
private lemma eventually_integral_reCn_le {μ : Measure (Cn n)} [IsFiniteMeasure μ]
    (hK : IsCompact K) (hKr : K ⊆ range toCn) (hμ : μ Kᶜ = 0) (hφ : Continuous φ)
    (hgr : HasGrowthBound K φ) (hV : Continuous (polyEnvelope K φ)) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ} (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k))
    {μeq : Measure (Cn n)} [IsProbabilityMeasure μeq] (hμr : μeq (range toCn)ᶜ = 0)
    {u : ℕ → Cn n → ℝ} (hu : ∀ i, IsSmoothPsh (u i)) (hug : ∀ i, HasLogGrowth 1 (u i))
    (hlim : TendstoLocallyUniformly u (polyEnvelope K φ) atTop) {a : ℝ} (ha : 1 ≤ a)
    (hMA : ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ z, f z * maDensity (u i) z) atTop (𝓝 (a * ∫ z, f z ∂μeq)))
    {g : Rn n → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∫ z, g (reCn z) ∂μeq - η ≤
      (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, g (reCn z) * bergmanFun φ k (e k) z ∂μ := by
  have haeK : ∀ᵐ z ∂μ, z ∈ K := mem_ae_iff.2 hμ
  have haeR : ∀ᵐ z ∂μeq, z ∈ range (toCn : Rn n → Cn n) := mem_ae_iff.2 hμr
  obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Cn n)
  obtain ⟨h, B, hhs, hB0, hhB, hhM, hheq, hhge⟩ :=
    exists_isSmoothPsh_extension hg hgc (M := M) (fun x ↦ (Real.norm_eq_abs _) ▸ hM x) r
  have hgre : Integrable (fun z : Cn n ↦ g (reCn z)) μeq :=
    Integrable.of_bound (hg.continuous.comp reCn.continuous).aestronglyMeasurable M
      (Eventually.of_forall fun z ↦ hM _)
  have hgM : ∫ z, (g (reCn z) + M) ∂μeq = ∫ z, g (reCn z) ∂μeq + M := by
    rw [integral_add hgre (integrable_const _)]
    simp
  obtain ⟨χ, hχ, hχc, hχ01, hχle⟩ :=
    exists_cutoff_le_integral (hgre.add (integrable_const M)) (half_pos hη)
  simp only [Pi.add_apply] at hχle
  set F : Cn n → ℝ := fun z ↦ χ z * (h z + M)
  have hFc : Continuous F := hχ.continuous.mul (hhs.contDiff.continuous.add continuous_const)
  have hFs : HasCompactSupport F := hχc.mul_right
  have hFle : ∫ z, χ z * (g (reCn z) + M) ∂μeq ≤ a * ∫ z, F z ∂μeq := by
    have hF0 : 0 ≤ ∫ z, F z ∂μeq :=
      integral_nonneg fun z ↦ mul_nonneg (hχ01 z).1 (by linarith [hhM z])
    refine le_trans ?_ (le_mul_of_one_le_left hF0 ha)
    refine integral_mono_ae ?_ (hFc.integrable_of_hasCompactSupport hFs) ?_
    · refine (hgre.add (integrable_const M)).bdd_mul (c := 1)
        hχ.continuous.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hχ01 z).1]
      exact (hχ01 z).2
    · filter_upwards [haeR] with z hz
      obtain ⟨x, rfl⟩ := hz
      rw [reCn_toCn]
      exact mul_le_mul_of_nonneg_left (by linarith [hhge x]) (hχ01 _).1
  obtain ⟨k₀, i₀, hk⟩ := exists_forall_le_integral_bergman hK hμ hφ hgr hV hBM he hu hug
    hlim hhs hB0 hhB hhM hχ hχc hχ01 (half_pos hη)
  filter_upwards [eventually_ge_atTop k₀] with k hk₀
  have hle : a * ∫ z, F z ∂μeq - M - η / 2 ≤
      (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, h z * bergmanFun φ k (e k) z ∂μ := by
    refine le_of_tendsto (((hMA F hFc hFs).sub_const M).sub_const (η / 2)) ?_
    filter_upwards [eventually_ge_atTop i₀] with i hi
    exact hk k hk₀ i hi
  have heq : ∫ z, h z * bergmanFun φ k (e k) z ∂μ =
      ∫ z, g (reCn z) * bergmanFun φ k (e k) z ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [haeK] with z hz
    obtain ⟨x, rfl⟩ := hKr hz
    rw [reCn_toCn, hheq x (by simpa [norm_toCn] using hr hz)]
  rw [heq] at hle
  linarith

/-- Weak convergence of the measures `N_k⁻¹ B_k μ` of mass one, supported in `ℝⁿ`, to a probability
measure on `ℝⁿ` follows from the convergence on the smooth functions with compact support of
`ℝⁿ`. -/
private lemma tendsto_of_tendsto_comp_reCn {μ ν : Measure (Cn n)} [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ z ∂μ, z ∈ range (toCn : Rn n → Cn n))
    (hν : ∀ᵐ z ∂ν, z ∈ range (toCn : Rn n → Cn n)) {B : ℕ → Cn n → ℝ} {N : ℕ → ℝ}
    (hN : ∀ k, 0 < N k) (hB0 : ∀ k z, 0 ≤ B k z)
    (hB : ∀ k, 1 ≤ k → Integrable (B k) μ ∧ ∫ z, B k z ∂μ = N k)
    (hsm : ∀ g : Rn n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      Tendsto (fun k ↦ (N k)⁻¹ * ∫ z, g (reCn z) * B k z ∂μ) atTop (𝓝 (∫ z, g (reCn z) ∂ν)))
    {f : Cn n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun k ↦ (N k)⁻¹ * ∫ z, f z * B k z ∂μ) atTop (𝓝 (∫ z, f z ∂ν)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hfr : HasCompactSupport (f ∘ toCn : Rn n → ℝ) := by
    obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Cn n)
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Rn n) r) fun x hx ↦ ?_
    refine image_eq_zero_of_notMem_tsupport fun h ↦ hx ?_
    have h' := hr (tsupport_comp_subset_preimage f continuous_toCn h)
    simpa [norm_toCn] using h'
  obtain ⟨g, hg, hgf, hgs⟩ := (hf.comp continuous_toCn).exists_contDiff_approx ⊤
    (ε := fun _ ↦ η / 4) continuous_const fun _ ↦ by positivity
  have hgc : HasCompactSupport g := hfr.mono hgs
  have hclose (z : Cn n) (hz : z ∈ range (toCn : Rn n → Cn n)) :
      ‖f z - g (reCn z)‖ ≤ η / 4 := by
    obtain ⟨x, rfl⟩ := hz
    rw [reCn_toCn, ← dist_eq_norm, dist_comm]
    exact (hgf x).le
  obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hgre : Continuous fun z : Cn n ↦ g (reCn z) := hg.continuous.comp reCn.continuous
  have h2 : ‖∫ z, f z ∂ν - ∫ z, g (reCn z) ∂ν‖ ≤ η / 4 := by
    rw [← integral_sub (hf.integrable_of_hasCompactSupport hfc)
      (Integrable.of_bound hgre.aestronglyMeasurable M (Eventually.of_forall fun z ↦ hM _))]
    refine (norm_integral_le_of_norm_le_const (C := η / 4) ?_).trans (by simp)
    filter_upwards [hν] with z hz
    exact hclose z hz
  filter_upwards [Metric.tendsto_nhds.1 (hsm g hg hgc) (η / 4) (by positivity),
    eventually_ge_atTop 1] with k h1 hk
  have h3 : ‖∫ z, f z * B k z ∂μ - ∫ z, g (reCn z) * B k z ∂μ‖ ≤ η / 4 * N k := by
    have hi (F : Cn n → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ z, ‖F z‖ ≤ C) :
        Integrable (fun z ↦ F z * B k z) μ :=
      (hB k hk).1.bdd_mul hF.aestronglyMeasurable (Eventually.of_forall hC)
    obtain ⟨Mf, hMf⟩ := hf.bounded_above_of_compact_support hfc
    rw [← integral_sub (hi f hf Mf hMf) (hi _ hgre M fun z ↦ hM _), ← (hB k hk).2,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hB k hk).1.const_mul _) ?_
    filter_upwards [hμ] with z hz
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hB0 k z)]
    exact mul_le_mul_of_nonneg_right (hclose z hz) (hB0 k z)
  have h4 : ‖(N k)⁻¹ * ∫ z, f z * B k z ∂μ - (N k)⁻¹ * ∫ z, g (reCn z) * B k z ∂μ‖ ≤ η / 4 := by
    rw [← mul_sub, norm_mul, norm_inv, Real.norm_of_nonneg (hN k).le, inv_mul_le_iff₀ (hN k),
      mul_comm (N k)]
    exact h3
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  rw [Real.norm_eq_abs, abs_le] at h2 h4
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

/-- **Theorem of Berman, Boucksom and Witt Nyström** for a finite measure `μ` on a compact set
`K ⊆ ℝⁿ ⊆ ℂⁿ` and a continuous weight `φ`. Hypotheses: the envelope of `φ` on `K` is finite, with
logarithmic growth (`HasGrowthBound`), and continuous; `(μ, φ)` has the Bernstein–Markov property;
`μeq` is a probability measure on `ℝⁿ` which is a multiple of the Monge–Ampère measure of the
envelope (`IsMongeAmpereLimit`; that there is one is not proved here). Then the Bergman measures
`N_k⁻¹ B_k μ`, where `N_k = #(Idx n k)` is the dimension of the space of polynomials of degree at
most `k`, converge weakly to `μeq`. -/
theorem tendsto_bergman {μ : Measure (Cn n)} [IsFiniteMeasure μ] (hK : IsCompact K)
    (hKr : K ⊆ range toCn) (hμ : μ Kᶜ = 0) (hφ : Continuous φ)
    (hgr : HasGrowthBound K φ)
    (hV : Continuous (polyEnvelope K φ)) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Idx n k → MvPolynomial (Fin n) ℂ} (he : ∀ k, 1 ≤ k → IsPolyONB μ φ k (e k))
    {μeq : Measure (Cn n)} [IsProbabilityMeasure μeq] (hμr : μeq (range toCn)ᶜ = 0) {c : ℝ}
    (hμeq : IsMongeAmpereLimit (polyEnvelope K φ) c μeq) {f : Cn n → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Tendsto (fun k : ℕ ↦ (Fintype.card (Idx n k) : ℝ)⁻¹ * ∫ z, f z * bergmanFun φ k (e k) z ∂μ)
      atTop (𝓝 (∫ z, f z ∂μeq)) := by
  have hbdd : BddBelow (φ '' K) := (hK.image hφ).bddBelow
  -- the smooth decreasing approximation of the envelope
  obtain ⟨u, hu, hua, hub, huu⟩ := (isSubmean_polyEnvelope hgr hbdd hV).exists_antitone
    (uniformContinuous_polyEnvelope hK hφ.continuousOn hgr hV)
  obtain ⟨C₁, hC₁⟩ := hgr.hasLogGrowth hbdd
  obtain ⟨C₂, hC₂⟩ := exists_logWeight_sub_le_polyEnvelope hK hbdd hgr
  have huC (i : ℕ) (z : Cn n) : |u i z - logWeight z| ≤ max (C₁ + 1) C₂ := by
    have h1 := hC₁ z
    have h2 := hC₂ z
    have h3 := hub i z
    rw [abs_le]
    constructor <;> linarith [le_max_left (C₁ + 1) C₂, le_max_right (C₁ + 1) C₂]
  have hug (i : ℕ) : HasLogGrowth 1 (u i) := ⟨max (C₁ + 1) C₂, fun z ↦ by
    linarith [(abs_le.1 (huC i z)).2]⟩
  have hul (z : Cn n) : Tendsto (fun i ↦ u i z) atTop (𝓝 (polyEnvelope K φ z)) :=
    huu.tendsto_at z
  have hc0 : c ≠ 0 := ne_zero_of_isMongeAmpereLimit hμeq hu hua hul
  set a : ℝ := n.factorial / Real.pi ^ n / c
  have hMA (f : Cn n → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
      Tendsto (fun i ↦ ∫ z, f z * maDensity (u i) z) atTop (𝓝 (a * ∫ z, f z ∂μeq)) :=
    tendsto_integral_mul_maDensity hc0 hμeq hu hua hul hf hfc
  have ha : 1 ≤ a := one_le_of_tendsto_integral_maDensity hu huC hMA
  -- the Bergman functions
  have hN (k : ℕ) : (0 : ℝ) < Fintype.card (Idx n k) := cast_card_idx_pos n k
  have hB (k : ℕ) (hk : 1 ≤ k) : Integrable (bergmanFun φ k (e k)) μ ∧
      ∫ z, bergmanFun φ k (e k) z ∂μ = Fintype.card (Idx n k) :=
    (he k hk).integral_bergmanFun (IsAdmissible.of_isPolyONB (fun p _ ↦
      integrable_of_compl_null hK hμ (by
        have := continuous_polyEval p
        fun_prop)) (he k hk))
  have haeμ : ∀ᵐ z ∂μ, z ∈ range (toCn : Rn n → Cn n) :=
    Eventually.mono (mem_ae_iff.2 hμ : ∀ᵐ z ∂μ, z ∈ K) fun z hz ↦ hKr hz
  refine tendsto_of_tendsto_comp_reCn haeμ (mem_ae_iff.2 hμr) hN
    (fun k z ↦ bergmanFun_nonneg φ k (e k) z) hB (fun g hg hgc ↦ ?_) hf hfc
  -- the limit for smooth functions on `ℝⁿ`, from the lower bound for `g` and `-g`
  have hlow (g : Rn n → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (η : ℝ)
      (hη : 0 < η) := eventually_integral_reCn_le hK hKr hμ hφ hgr hV hBM he hμr hu hug
    huu.tendstoLocallyUniformly ha hMA hg hgc hη
  rw [Metric.tendsto_nhds]
  intro η hη
  have hneg := hlow (-g) hg.neg (hgc.comp_left neg_zero) (η / 2) (half_pos hη)
  filter_upwards [hlow g hg hgc (η / 2) (half_pos hη), hneg] with k h1 h2
  simp only [Pi.neg_apply, neg_mul, integral_neg, mul_neg] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Pluripotential
