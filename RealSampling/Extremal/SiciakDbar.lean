/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Extremal.LeviForm
public import RealSampling.Extremal.SiciakAux
public import RealSampling.Extremal.Hormander.Solution

/-!
# The `∂̄`-problem of Siciak's theorem

For a smooth weight `w` on `ℂᵐ` with nonnegative Levi form and every `k`, Hörmander's theorem
applied with the weight `k w + m log (‖y - z₀‖² + κ) + ε ‖y‖²`, `κ` small, gives an entire function
that is at least `1 / 2` at `z₀` and is controlled by `e^{k (w - a) / 2}` far from `z₀`, where `a`
is a lower bound of `w` near `z₀` (`exists_entire_of_weight`). This is the analytic step of the
upper bound in (2.3) of M. Berman and J. Ortega-Cerdà (MR3805019). See
`blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ}

open Hormander in
/-- The weight of the `∂̄`-problem of Siciak's theorem. -/
private def siciakWeight (w : Cn m → ℝ) (z₀ : Cn m) (k : ℕ) (κ ε : ℝ) (y : Cn m) : ℝ :=
  k * w y + m * Real.log (‖y - z₀‖ ^ 2 + κ) + ε * ‖y - 0‖ ^ 2

private theorem contDiff_siciakWeight {w : Cn m → ℝ} (hw : ContDiff ℝ ∞ w) (z₀ : Cn m) (k : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (ε : ℝ) : ContDiff ℝ ∞ (siciakWeight w z₀ k κ ε) := by
  have hN : ∀ y : Cn m, ‖y - z₀‖ ^ 2 + κ ≠ 0 := fun y ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg _) hκ).ne'
  exact ((contDiff_const.mul hw).add (contDiff_const.mul
    (((contDiff_id.sub contDiff_const).norm_sq ℝ |>.add contDiff_const).log hN))).add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

open Hormander in
private theorem le_levi_siciakWeight {w : Cn m → ℝ} (hw : ContDiff ℝ ∞ w)
    (hlevi : ∀ z v, 0 ≤ levi w z v) (z₀ : Cn m) (k : ℕ) {κ : ℝ} (hκ : 0 < κ) (ε : ℝ)
    (z v : Cn m) : ε * ‖v‖ ^ 2 ≤ levi (siciakWeight w z₀ k κ ε) z v := by
  have hN : ‖z - z₀‖ ^ 2 + κ ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) hκ).ne'
  have hw2 : ContDiffAt ℝ 2 w z := (hw.of_le (by norm_cast)).contDiffAt
  have hlog : ContDiffAt ℝ 2 (fun y : Cn m ↦ Real.log (‖y - z₀‖ ^ 2 + κ)) z :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ |>.add contDiff_const).contDiffAt).log hN
  have hsq : ContDiffAt ℝ 2 (fun y : Cn m ↦ ‖y - 0‖ ^ 2) z :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have h1 : ContDiffAt ℝ 2 (fun y ↦ (k : ℝ) * w y) z := contDiffAt_const.mul hw2
  have h2 : ContDiffAt ℝ 2 (fun y : Cn m ↦ (m : ℝ) * Real.log (‖y - z₀‖ ^ 2 + κ)) z :=
    contDiffAt_const.mul hlog
  have h3 : ContDiffAt ℝ 2 (fun y : Cn m ↦ ε * ‖y - 0‖ ^ 2) z := contDiffAt_const.mul hsq
  unfold siciakWeight
  rw [levi_add (h1.add h2) h3, levi_add h1 h2, levi_const_mul _ hw2, levi_const_mul _ hlog,
    levi_const_mul _ hsq, levi_norm_sub_sq]
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hlevi z v)
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (levi_log_norm_sub_sq_add_nonneg z₀ z v hκ)
  linarith

private theorem exp_neg_siciakWeight (w : Cn m → ℝ) (z₀ : Cn m) (k : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (ε : ℝ) (y : Cn m) :
    Real.exp (-siciakWeight w z₀ k κ ε y) =
      Real.exp (-(k * w y)) * ((‖y - z₀‖ ^ 2 + κ) ^ m)⁻¹ * Real.exp (-(ε * ‖y‖ ^ 2)) := by
  have hN : 0 < ‖y - z₀‖ ^ 2 + κ := add_pos_of_nonneg_of_pos (sq_nonneg _) hκ
  simp only [siciakWeight, sub_zero, neg_add, Real.exp_add]
  rw [Real.exp_neg (m * _), Real.exp_natCast_mul, Real.exp_log hN]

open Hormander TauCeti in
/-- A smooth function equal to `1` on `B(z₀, s)` and to `0` outside `B(z₀, 2s)`, and the support of
its `∂̄`. -/
private theorem exists_dbar_cutoff (z₀ : Cn m) {s : ℝ} (hs : 0 < s) :
    ∃ χ : Cn m → ℂ, ContDiff ℝ ∞ χ ∧ (∀ y ∈ ball z₀ s, χ =ᶠ[𝓝 y] fun _ ↦ 1) ∧
      (∀ y, 2 * s < dist y z₀ → χ y = 0) ∧
      (∀ y, conjWirtingerDeriv χ y ≠ 0 → s ≤ dist y z₀ ∧ dist y z₀ ≤ 2 * s) ∧
      HasCompactSupport (conjWirtingerDeriv χ) := by
  obtain ⟨χ₀, hχ₀⟩ := exists_isCutoff m hs (show s < 2 * s by linarith)
  set χ : Cn m → ℂ := fun y ↦ (χ₀ (y - z₀) : ℂ) with hχdef
  have hχ : ContDiff ℝ ∞ χ :=
    Complex.ofRealCLM.contDiff.comp (hχ₀.isTest.contDiff.comp (contDiff_id.sub contDiff_const))
  set g := conjWirtingerDeriv χ
  have hχ1 : ∀ y ∈ ball z₀ s, χ =ᶠ[𝓝 y] fun _ ↦ 1 := by
    intro y hy
    filter_upwards [isOpen_ball.mem_nhds hy] with x hx
    have : x - z₀ ∈ closedBall (0 : Cn m) s := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (mem_ball.1 hx).le
    simp [hχdef, hχ₀.eq_one _ this]
  have hχ0 : ∀ y, 2 * s < dist y z₀ → χ y = 0 ∧ χ =ᶠ[𝓝 y] fun _ ↦ 0 := by
    intro y hy
    have h0 : ∀ x, 2 * s < dist x z₀ → χ x = 0 := by
      intro x hx
      have : χ₀ (x - z₀) = 0 := by
        by_contra h
        have := mem_ball_zero_iff.1 (hχ₀.isTest.tsupport_subset (subset_tsupport _ h))
        rw [← dist_eq_norm] at this
        linarith
      simp [hχdef, this]
    refine ⟨h0 y hy, ?_⟩
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hy]
      with x hx using h0 x hx
  have hgconst : ∀ (y : Cn m) (c : ℂ), (χ =ᶠ[𝓝 y] fun _ ↦ c) → g y = 0 := by
    intro y c h
    ext v
    simp [g, conjWirtingerDeriv_apply, h.fderiv_eq]
  have hgsupp : ∀ y, g y ≠ 0 → s ≤ dist y z₀ ∧ dist y z₀ ≤ 2 * s := by
    intro y hy
    constructor
    · by_contra! h
      exact hy (hgconst y 1 (hχ1 y h))
    · by_contra! h
      exact hy (hgconst y 0 (hχ0 y h).2)
  have hgc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (2 * s))
      fun y hy ↦ (hgsupp y hy).2
  exact ⟨χ, hχ, hχ1, fun y hy ↦ (hχ0 y hy).1, hgsupp, hgc⟩

open Hormander TauCeti in
/-- The right-hand side of Hörmander's estimate: on the support of `∂̄χ` the weight is at least
`k a + 2 m log s`, uniformly in `κ`. -/
private theorem norm_sq_mul_exp_neg_siciakWeight_le {w : Cn m → ℝ} {z₀ y : Cn m} {s ε a κ : ℝ}
    (hs : 0 < s) (hε : 0 ≤ ε) (hκ : 0 < κ) (k : ℕ) {g : Cn m → (Cn m →L⋆[ℂ] ℂ)}
    (hgsupp : ∀ y, g y ≠ 0 → s ≤ dist y z₀ ∧ dist y z₀ ≤ 2 * s)
    (ha : ∀ y ∈ closedBall z₀ (2 * s), a ≤ w y) :
    ‖g y‖ ^ 2 * Real.exp (-siciakWeight w z₀ k κ ε y) ≤
      Real.exp (-(k * a)) * (‖g y‖ ^ 2 * (s ^ (2 * m))⁻¹) := by
  have hN : 0 < ‖y - z₀‖ ^ 2 + κ := add_pos_of_nonneg_of_pos (sq_nonneg _) hκ
  rcases eq_or_ne (g y) 0 with h | h
  · simp [h]
  obtain ⟨hys, hy2⟩ := hgsupp y h
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have e1 : Real.exp (-(k * w y)) ≤ Real.exp (-(k * a)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (ha y hy2) k.cast_nonneg))
  have e2 : ((‖y - z₀‖ ^ 2 + κ) ^ m)⁻¹ ≤ (s ^ (2 * m))⁻¹ := by
    rw [pow_mul]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (sq_nonneg _) ?_ m)
    rw [dist_eq_norm] at hys
    have := pow_le_pow_left₀ hs.le hys 2
    linarith
  have e3 : Real.exp (-(ε * ‖y‖ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hε (sq_nonneg _)))
  rw [exp_neg_siciakWeight w z₀ k hκ ε]
  refine (mul_le_of_le_one_right (mul_nonneg (Real.exp_nonneg _)
    (inv_nonneg.2 (pow_nonneg hN.le _))) e3).trans ?_
  exact mul_le_mul e1 e2 (inv_nonneg.2 (pow_nonneg hN.le _)) (Real.exp_nonneg _)

open Hormander in
/-- The circled averages of `‖F‖²`, `F` holomorphic in the ball, are bounded by the integral of a
function `V` that dominates them. -/
private theorem norm_sq_mul_integral_le {F : Cn m → ℂ} {x : Cn m} {r : ℝ} {κ : Cn m → ℝ}
    (hκ : IsCircledKernel r κ) (hF : DifferentiableOn ℂ F (ball x r)) {V : Cn m → ℝ}
    (hV0 : ∀ y, 0 ≤ V y) (hVi : Integrable V) {E : ℝ} (hVE : ∫ y, V y ≤ E) {K : ℝ} (hK : 0 ≤ K)
    (hle : ∀ ζ, κ ζ ≠ 0 → κ ζ * ‖F (x + ζ)‖ ^ 2 ≤ K * V (x + ζ)) :
    ‖F x‖ ^ 2 * ∫ ζ, κ ζ ≤ K * E := by
  have h := weighted_submean (M := 0) (p := 2) le_rfl two_pos hκ (F := F) (φ := fun _ ↦ 0)
    (z := x) hF contDiffOn_const (fun y _ u ↦ by simp [levi])
  simp only [neg_zero, Real.exp_zero, mul_one, Real.rpow_two, mul_zero, zero_mul, one_mul] at h
  refine h.trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ζ ↦
    mul_nonneg (hκ.nonneg ζ) (sq_nonneg _)) ((hVi.comp_add_left x).const_mul K)
    (Eventually.of_forall fun ζ ↦ ?_)).trans ?_
  · rcases eq_or_ne (κ ζ) 0 with h0 | h0
    · simp only [h0, zero_mul]
      exact mul_nonneg hK (hV0 _)
    exact hle ζ h0
  · rw [integral_const_mul, integral_add_left_eq_self V x]
    exact mul_le_mul_of_nonneg_left hVE hK

open Hormander in
/-- The solution `v` of the `∂̄`-problem is small at `z₀` if `κ` is so small that the integral of
`(‖ζ‖² + κ)^{-m}` near `0` is large. -/
private theorem norm_le_half_of_le_integral {w v : Cn m → ℝ} {z₀ : Cn m} {F : Cn m → ℂ}
    {k : ℕ} {κ ε s U E : ℝ} (hε : 0 ≤ ε) (hκ : 0 < κ) {χ : Cn m → ℝ}
    (hχ : IsCutoff (s / 2) s χ) (hF : DifferentiableOn ℂ F (ball z₀ s))
    (hU : ∀ y ∈ closedBall z₀ s, w y ≤ U)
    (hv : v = fun y ↦ ‖F y‖ ^ 2 * Real.exp (-siciakWeight w z₀ k κ ε y))
    (hvi : Integrable v) (hvE : ∫ y, v y ≤ E)
    (hA : 4 * (Real.exp (k * U) * Real.exp (ε * (‖z₀‖ + s) ^ 2) * E) + 1 ≤
      ∫ ζ in ball (0 : Cn m) (s / 2), ((‖ζ‖ ^ 2 + κ) ^ m)⁻¹) :
    ‖F z₀‖ ≤ 1 / 2 := by
  have hv0 : ∀ y, 0 ≤ v y := fun y ↦ hv ▸ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hE : 0 ≤ E := (integral_nonneg hv0).trans hvE
  set B : ℝ := Real.exp (k * U) * Real.exp (ε * (‖z₀‖ + s) ^ 2) * E with hB
  have : 0 ≤ B := by positivity
  set K : Cn m → ℝ := fun ζ ↦ χ ζ * ((‖ζ‖ ^ 2 + κ) ^ m)⁻¹ with hKdef
  have hpos : ∀ ζ : Cn m, 0 < (‖ζ‖ ^ 2 + κ) ^ m := fun ζ ↦
    pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hκ) m
  have hKc : Continuous K := hχ.isTest.contDiff.continuous.mul
    ((((continuous_norm.pow 2).add continuous_const).pow m).inv₀ fun ζ ↦ (hpos ζ).ne')
  have hK : IsCircledKernel s K := by
    refine ⟨hKc, fun ζ ↦ mul_nonneg (hχ.mem_Icc ζ).1 (inv_nonneg.2 (hpos ζ).le),
      hχ.isTest.hasCompactSupport.mul_right,
      (tsupport_mul_subset_left).trans hχ.isTest.tsupport_subset, fun c hc ζ ↦ ?_⟩
    simp only [hKdef, hχ.circled c hc, norm_smul, hc, one_mul]
  have h4 : ‖F z₀‖ ^ 2 * ∫ ζ, K ζ ≤ B := by
    rw [hB]
    refine norm_sq_mul_integral_le hK hF hv0 hvi hvE (by positivity) fun ζ hζ ↦ ?_
    have hζs := mem_ball_zero_iff.1 (hK.tsupport_subset (subset_tsupport _ hζ))
    set y := z₀ + ζ
    have hyz : y - z₀ = ζ := add_sub_cancel_left _ _
    have hyU : w y ≤ U := by
      refine hU y ?_
      rw [mem_closedBall, dist_eq_norm, hyz]
      exact hζs.le
    have hyn : ‖y‖ ≤ ‖z₀‖ + s := (norm_add_le _ _).trans (add_le_add le_rfl hζs.le)
    have hφy : K ζ * Real.exp (siciakWeight w z₀ k κ ε y) ≤
        Real.exp (k * U) * Real.exp (ε * (‖z₀‖ + s) ^ 2) := by
      have e : ((‖ζ‖ ^ 2 + κ) ^ m)⁻¹ * Real.exp (siciakWeight w z₀ k κ ε y) =
          Real.exp (k * w y) * Real.exp (ε * ‖y‖ ^ 2) := by
        have := exp_neg_siciakWeight w z₀ k hκ ε y
        rw [hyz] at this
        rw [← neg_neg (siciakWeight w z₀ k κ ε y), Real.exp_neg, this, mul_inv, mul_inv, inv_inv,
          ← Real.exp_neg, ← Real.exp_neg, neg_neg, neg_neg]
        have := (hpos ζ).ne'
        field_simp
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (inv_nonneg.2 (hpos ζ).le)
        (hχ.mem_Icc ζ).2) (Real.exp_nonneg _)).trans (e.trans_le ?_)
      gcongr
    have hvV : ‖F y‖ ^ 2 = v y * Real.exp (siciakWeight w z₀ k κ ε y) := by
      simp only [hv, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hvV, mul_left_comm, mul_comm (_ * _) (v y)]
    exact mul_le_mul_of_nonneg_left hφy (hv0 y)
  have h5 : 4 * B + 1 ≤ ∫ ζ, K ζ := by
    refine hA.trans ?_
    have hi : Integrable K := hKc.integrable_of_hasCompactSupport hK.hasCompactSupport
    refine le_trans (le_of_eq ?_) (setIntegral_le_integral hi (Eventually.of_forall hK.nonneg)
      (s := ball (0 : Cn m) (s / 2)))
    refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
    simp only [hKdef, hχ.eq_one ζ (ball_subset_closedBall hζ), one_mul]
  have h7 := (mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖F z₀‖)).trans h4
  have h8 : ‖F z₀‖ ^ 2 ≤ (1 / 2) ^ 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h.le (show 0 ≤ 4 * B + 1 by positivity)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h8

open Hormander TauCeti in
/-- The solution of the `∂̄`-problem: for a smooth weight `w` with nonnegative Levi form, which is
at least `a` near `z₀`, and every `k`, an entire function which is at least `1 / 2` at `z₀` and
satisfies `|f|² ≤ C e^{k (w - a)}` far from `z₀`, up to factors that do not depend on `k`. -/
theorem exists_entire_of_weight (hm : 1 ≤ m) {w : Cn m → ℝ} (hw : ContDiff ℝ ∞ w)
    (hlevi : ∀ z v, 0 ≤ levi w z v) (z₀ : Cn m) {s ε a t : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (ha : ∀ y ∈ closedBall z₀ (2 * s), a ≤ w y) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∃ f : Cn m → ℂ, Differentiable ℂ f ∧ 1 / 2 ≤ ‖f z₀‖ ∧
      ∀ (x : Cn m) (U Y : ℝ), (∀ y ∈ ball x t, 2 * s < dist y z₀) → (∀ y ∈ ball x t, w y ≤ U) →
        (∀ y ∈ ball x t, ‖y‖ ≤ Y) →
        ‖f x‖ ^ 2 ≤
          C * ((Y + ‖z₀‖) ^ 2 + 1) ^ m * Real.exp (ε * Y ^ 2) * Real.exp (k * (U - a)) := by
  -- the cut-off functions
  obtain ⟨χ₁, hχ₁⟩ := exists_isCutoff m (half_pos hs) (half_lt_self hs)
  obtain ⟨χ₂, hχ₂⟩ := exists_isCutoff m (half_pos ht) (half_lt_self ht)
  have hI := hχ₂.integral_pos (half_pos ht)
  set I₂ : ℝ := ∫ ζ, χ₂ ζ
  obtain ⟨χ, hχ, hχ1, hχ0, hgsupp, hgc⟩ := exists_dbar_cutoff z₀ hs
  set g := conjWirtingerDeriv χ
  have hg : IsClosedForm g := isClosedForm_dbar hχ
  have hg2 : HasCompactSupport fun y ↦ ‖g y‖ ^ 2 :=
    hgc.comp_left (g := fun L ↦ ‖L‖ ^ 2) (by simp)
  have hg2c : Continuous fun y ↦ ‖g y‖ ^ 2 := hg.contDiff.continuous.norm.pow 2
  set C₁ : ℝ := ∫ y, ‖g y‖ ^ 2 * (s ^ (2 * m))⁻¹
  have hC₁i : Integrable fun y ↦ ‖g y‖ ^ 2 * (s ^ (2 * m))⁻¹ :=
    (hg2c.integrable_of_hasCompactSupport hg2).mul_const _
  have : 0 ≤ C₁ := integral_nonneg fun y ↦ by positivity
  refine ⟨ε⁻¹ * C₁ / I₂, by positivity, fun k ↦ ?_⟩
  set E : ℝ := ε⁻¹ * (Real.exp (-(k * a)) * C₁) with hE
  have : 0 ≤ E := by positivity
  -- the choice of `κ`
  obtain ⟨U₀, hU₀⟩ := (isCompact_closedBall z₀ s).bddAbove_image hw.continuous.continuousOn
  set B : ℝ := Real.exp (k * U₀) * Real.exp (ε * (‖z₀‖ + s) ^ 2) * E
  have : 0 ≤ B := by positivity
  obtain ⟨κ, hκ0, hκ1, hκA⟩ := exists_le_integral_inv_pow hm (half_pos hs) (4 * B + 1)
  have hN : ∀ y : Cn m, 0 < ‖y - z₀‖ ^ 2 + κ := fun y ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) hκ0
  set φ := siciakWeight w z₀ k κ ε
  have hφ : ContDiff ℝ ∞ φ := contDiff_siciakWeight hw z₀ k hκ0 ε
  have hφlevi : ∀ z v, ε * ‖v‖ ^ 2 ≤ levi φ z v := le_levi_siciakWeight hw hlevi z₀ k hκ0 ε
  have hexp : ∀ y, Real.exp (-φ y) = Real.exp (-(k * w y)) * ((‖y - z₀‖ ^ 2 + κ) ^ m)⁻¹ *
      Real.exp (-(ε * ‖y‖ ^ 2)) := exp_neg_siciakWeight w z₀ k hκ0 ε
  have hgφ : ∀ y, ‖g y‖ ^ 2 * Real.exp (-φ y) ≤
      Real.exp (-(k * a)) * (‖g y‖ ^ 2 * (s ^ (2 * m))⁻¹) := fun y ↦
    norm_sq_mul_exp_neg_siciakWeight_le hs hε.le hκ0 k hgsupp ha
  have hgφi : Integrable fun y ↦ ‖g y‖ ^ 2 * Real.exp (-φ y) :=
    (hg2c.mul (Real.continuous_exp.comp hφ.continuous.neg)).integrable_of_hasCompactSupport
      hg2.mul_right
  obtain ⟨v, hv, hdv, hvi, hvle⟩ := hormander hφ hε hφlevi hg hgφi
  set V : Cn m → ℝ := fun y ↦ ‖v y‖ ^ 2 * Real.exp (-φ y)
  have hVE : ∫ y, V y ≤ E := by
    refine hvle.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hε.le))
    refine (integral_mono hgφi (hC₁i.const_mul _) hgφ).trans_eq ?_
    rw [integral_const_mul]
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hvV : ∀ y, ‖v y‖ ^ 2 = V y * Real.exp (φ y) := by
    intro y
    simp only [V, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  set f : Cn m → ℂ := fun y ↦ χ y - v y with hfdef
  have hf : Differentiable ℂ f :=
    differentiable_sub_of_conjWirtingerDeriv_eq (hχ.differentiable (by simp))
      (hv.differentiable (by simp)) fun y ↦ by rw [hdv]
  refine ⟨f, hf, ?_, fun x U Y hfar hU hY ↦ ?_⟩
  · -- at `z₀` the solution is small
    have hvd : DifferentiableOn ℂ v (ball z₀ s) := by
      have : DifferentiableOn ℂ (fun y ↦ 1 - f y) (ball z₀ s) :=
        (hf.const_sub 1).differentiableOn
      refine this.congr fun y hy ↦ ?_
      simp only [hfdef, (hχ1 y hy).eq_of_nhds]
      ring
    have h6 : ‖v z₀‖ ≤ 1 / 2 :=
      norm_le_half_of_le_integral hε.le hκ0 hχ₁ hvd (fun y hy ↦ hU₀ ⟨y, hy, rfl⟩) rfl hvi hVE
        hκA
    have h9 : χ z₀ = 1 := (hχ1 z₀ (mem_ball_self hs)).eq_of_nhds
    have := norm_sub_norm_le (χ z₀) (v z₀)
    rw [h9, norm_one] at this
    simp only [hfdef, h9]
    linarith
  · -- far from `z₀` the function `f` is `-v`
    have : 0 ≤ Y := (norm_nonneg _).trans (hY x (mem_ball_self ht))
    set K : ℝ := Real.exp (k * U) * ((Y + ‖z₀‖) ^ 2 + 1) ^ m * Real.exp (ε * Y ^ 2) with hK
    have h4 : ‖f x‖ ^ 2 * I₂ ≤ K * E := by
      refine norm_sq_mul_integral_le hχ₂.isCircledKernel hf.differentiableOn hV0 hvi hVE
        (by positivity) fun ζ hζ ↦ ?_
      have hζt := mem_ball_zero_iff.1 (hχ₂.isTest.tsupport_subset (subset_tsupport _ hζ))
      set y := x + ζ
      have hy : y ∈ ball x t := by
        rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hfy : ‖f y‖ = ‖v y‖ := by
        simp only [hfdef, hχ0 y (hfar y hy), zero_sub, norm_neg]
      have hyz : ‖y - z₀‖ ≤ Y + ‖z₀‖ := (norm_sub_le _ _).trans (add_le_add (hY y hy) le_rfl)
      have hφy : Real.exp (φ y) ≤ K := by
        have e : Real.exp (φ y) = Real.exp (k * w y) * (‖y - z₀‖ ^ 2 + κ) ^ m *
            Real.exp (ε * ‖y‖ ^ 2) := by
          rw [← neg_neg (φ y), Real.exp_neg, hexp y, mul_inv, mul_inv, inv_inv, ← Real.exp_neg,
            ← Real.exp_neg, neg_neg, neg_neg]
        rw [e, hK]
        have := hU y hy
        have := hY y hy
        have := (hN y).le
        gcongr
      refine (mul_le_of_le_one_left (sq_nonneg _) (hχ₂.mem_Icc ζ).2).trans ?_
      rw [hfy, hvV y, mul_comm K]
      exact mul_le_mul_of_nonneg_left hφy (hV0 y)
    have h5 : K * E / I₂ = ε⁻¹ * C₁ / I₂ * ((Y + ‖z₀‖) ^ 2 + 1) ^ m * Real.exp (ε * Y ^ 2) *
        Real.exp (k * (U - a)) := by
      rw [mul_sub, sub_eq_add_neg, Real.exp_add, hK, hE]
      ring
    rw [← h5, le_div_iff₀ hI]
    exact h4

end RealSampling
