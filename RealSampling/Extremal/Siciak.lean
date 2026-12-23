/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Tube.Complexification
public import RealSampling.Extremal.LowerBound
public import RealSampling.Extremal.HalfDisc
public import RealSampling.Extremal.LeviForm
public import RealSampling.Extremal.SiciakAux
public import RealSampling.Extremal.Hormander.Solution

/-!
# The upper bound of the extremal function

Functions of the Lelong class are approximated by logarithms of polynomials (Siciak), with
Hörmander's theorem; with the Bernstein–Walsh inequality they are uniformly bounded near `M`, and
the upper bound in (2.3) follows from the maximum principle in one variable. See
`blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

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
/-- The solution of the `∂̄`-problem: for a smooth weight `w` with nonnegative Levi form, which is
at least `a` near `z₀`, and every `k`, an entire function which is at least `1 / 2` at `z₀` and
satisfies `|f|² ≤ C e^{k (w - a)}` far from `z₀`, up to factors that do not depend on `k`. -/
private theorem exists_entire_of_weight (hm : 1 ≤ m) {w : Cn m → ℝ} (hw : ContDiff ℝ ∞ w)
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
  -- the right-hand side of Hörmander's estimate
  have hgφ : ∀ y, ‖g y‖ ^ 2 * Real.exp (-φ y) ≤
      Real.exp (-(k * a)) * (‖g y‖ ^ 2 * (s ^ (2 * m))⁻¹) := by
    intro y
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
    have e3 : Real.exp (-(ε * ‖y‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    rw [hexp]
    refine (mul_le_of_le_one_right (mul_nonneg (Real.exp_nonneg _)
      (inv_nonneg.2 (pow_nonneg (hN y).le _))) e3).trans ?_
    exact mul_le_mul e1 e2 (inv_nonneg.2 (pow_nonneg (hN y).le _)) (Real.exp_nonneg _)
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
  have hf : Differentiable ℂ f := by
    intro y
    have hχd := hχ.differentiable (by simp) y
    have hvd := hv.differentiable (by simp) y
    refine (differentiableAt_iff_conjWirtingerDeriv_eq_zero (hχd.sub hvd)).2 ?_
    change conjWirtingerDeriv (χ - v) y = 0
    rw [conjWirtingerDeriv_sub hχd hvd, hdv]
    exact sub_self _
  -- averages of `‖F‖²` are bounded by `V`
  have hsub : ∀ (F : Cn m → ℂ) (x : Cn m) (r : ℝ) (κ' : Cn m → ℝ), IsCircledKernel r κ' →
      DifferentiableOn ℂ F (ball x r) → ∀ K : ℝ, 0 ≤ K →
      (∀ ζ, κ' ζ ≠ 0 → κ' ζ * ‖F (x + ζ)‖ ^ 2 ≤ K * V (x + ζ)) →
      ‖F x‖ ^ 2 * ∫ ζ, κ' ζ ≤ K * E := by
    intro F x r κ' hκ' hF K hK hle
    have h := weighted_submean (M := 0) (p := 2) le_rfl two_pos hκ' (F := F) (φ := fun _ ↦ 0)
      (z := x) hF contDiffOn_const (fun y _ u ↦ by simp [levi])
    simp only [neg_zero, Real.exp_zero, mul_one, Real.rpow_two, mul_zero, zero_mul, one_mul] at h
    refine h.trans ?_
    have hVi : Integrable fun ζ ↦ V (x + ζ) := hvi.comp_add_left x
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ζ ↦
      mul_nonneg (hκ'.nonneg ζ) (sq_nonneg _)) (hVi.const_mul K)
      (Eventually.of_forall fun ζ ↦ ?_)).trans ?_
    · rcases eq_or_ne (κ' ζ) 0 with h0 | h0
      · simp only [h0, zero_mul]
        exact mul_nonneg hK (hV0 _)
      exact hle ζ h0
    · rw [integral_const_mul, integral_add_left_eq_self V x]
      exact mul_le_mul_of_nonneg_left hVE hK
  refine ⟨f, hf, ?_, fun x U Y hfar hU hY ↦ ?_⟩
  · -- at `z₀` the solution is small
    set κ' : Cn m → ℝ := fun ζ ↦ χ₁ ζ * ((‖ζ‖ ^ 2 + κ) ^ m)⁻¹ with hκ'def
    have hpos : ∀ ζ : Cn m, 0 < (‖ζ‖ ^ 2 + κ) ^ m := fun ζ ↦
      pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hκ0) m
    have hκ'c : Continuous κ' := hχ₁.isTest.contDiff.continuous.mul
      ((((continuous_norm.pow 2).add continuous_const).pow m).inv₀ fun ζ ↦ (hpos ζ).ne')
    have hκ' : IsCircledKernel s κ' := by
      refine ⟨hκ'c, fun ζ ↦ mul_nonneg (hχ₁.mem_Icc ζ).1 (inv_nonneg.2 (hpos ζ).le),
        hχ₁.isTest.hasCompactSupport.mul_right,
        (tsupport_mul_subset_left).trans hχ₁.isTest.tsupport_subset, fun c hc ζ ↦ ?_⟩
      simp only [hκ'def, hχ₁.circled c hc, norm_smul, hc, one_mul]
    have hvd : DifferentiableOn ℂ v (ball z₀ s) := by
      have : DifferentiableOn ℂ (fun y ↦ 1 - f y) (ball z₀ s) :=
        (hf.const_sub 1).differentiableOn
      refine this.congr fun y hy ↦ ?_
      simp only [hfdef, (hχ1 y hy).eq_of_nhds]
      ring
    have h4 : ‖v z₀‖ ^ 2 * ∫ ζ, κ' ζ ≤ B := by
      refine hsub v z₀ s κ' hκ' hvd _ (by positivity) fun ζ hζ ↦ ?_
      have hζs := mem_ball_zero_iff.1 (hκ'.tsupport_subset (subset_tsupport _ hζ))
      set y := z₀ + ζ
      have hyz : y - z₀ = ζ := add_sub_cancel_left _ _
      have hyU : w y ≤ U₀ := by
        refine hU₀ ⟨y, ?_, rfl⟩
        rw [mem_closedBall, dist_eq_norm, hyz]
        exact hζs.le
      have hyn : ‖y‖ ≤ ‖z₀‖ + s := (norm_add_le _ _).trans (add_le_add le_rfl hζs.le)
      have hφy : κ' ζ * Real.exp (φ y) ≤
          Real.exp (k * U₀) * Real.exp (ε * (‖z₀‖ + s) ^ 2) := by
        have e : ((‖ζ‖ ^ 2 + κ) ^ m)⁻¹ * Real.exp (φ y) =
            Real.exp (k * w y) * Real.exp (ε * ‖y‖ ^ 2) := by
          have := hexp y
          rw [hyz] at this
          rw [← neg_neg (φ y), Real.exp_neg, this, mul_inv, mul_inv, inv_inv, ← Real.exp_neg,
            ← Real.exp_neg, neg_neg, neg_neg]
          have := (hpos ζ).ne'
          field_simp
        rw [hκ'def]
        refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (inv_nonneg.2 (hpos ζ).le)
          (hχ₁.mem_Icc ζ).2) (Real.exp_nonneg _)).trans (e.trans_le ?_)
        gcongr
      rw [hvV y, mul_left_comm, mul_comm (_ * _) (V y)]
      exact mul_le_mul_of_nonneg_left hφy (hV0 y)
    have h5 : 4 * B + 1 ≤ ∫ ζ, κ' ζ := by
      refine hκA.trans ?_
      have hi : Integrable κ' := hκ'c.integrable_of_hasCompactSupport hκ'.hasCompactSupport
      refine le_trans (le_of_eq ?_) (setIntegral_le_integral hi (Eventually.of_forall hκ'.nonneg)
        (s := ball (0 : Cn m) (s / 2)))
      refine setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ ?_
      simp only [hκ'def, hχ₁.eq_one ζ (ball_subset_closedBall hζ), one_mul]
    have h6 : ‖v z₀‖ ≤ 1 / 2 := by
      have h7 := (mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖v z₀‖)).trans h4
      have h8 : ‖v z₀‖ ^ 2 ≤ (1 / 2) ^ 2 := by
        by_contra! h
        nlinarith [mul_le_mul_of_nonneg_right h.le (show 0 ≤ 4 * B + 1 by positivity)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h8
    have h9 : χ z₀ = 1 := (hχ1 z₀ (mem_ball_self hs)).eq_of_nhds
    have := norm_sub_norm_le (χ z₀) (v z₀)
    rw [h9, norm_one] at this
    simp only [hfdef, h9]
    linarith
  · -- far from `z₀` the function `f` is `-v`
    have : 0 ≤ Y := (norm_nonneg _).trans (hY x (mem_ball_self ht))
    set K : ℝ := Real.exp (k * U) * ((Y + ‖z₀‖) ^ 2 + 1) ^ m * Real.exp (ε * Y ^ 2) with hK
    have h4 : ‖f x‖ ^ 2 * I₂ ≤ K * E := by
      refine hsub f x t χ₂ hχ₂.isCircledKernel hf.differentiableOn K (by positivity) fun ζ hζ ↦ ?_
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

private theorem continuous_toCn : Continuous (toCn : Rn m → Cn m) := by
  unfold toCn
  fun_prop

open Hormander in
/-- The choice of the smoothing of `u` and of the radii near `M` and near `z`. -/
private theorem exists_siciak_smoothing (hM : IsCompact M) (hMne : M.Nonempty) {u : Cn m → ℝ}
    (hu : IsLelong u) (h0 : ∀ x ∈ M, u (toCn x) ≤ 0) {z : Cn m} (hzM : z ∉ toCn '' M) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (w : Cn m → ℝ) (t s Cu : ℝ), ContDiff ℝ ∞ w ∧ (∀ y v, 0 ≤ levi w y v) ∧
      0 < t ∧ t ≤ infDist z (toCn '' M) / 2 ∧ t ≤ 1 ∧
      0 < s ∧ s ≤ infDist z (toCn '' M) / 4 ∧ s ≤ 1 ∧
      (∀ x ∈ toCn '' M, ∀ y ∈ ball x t, w y ≤ δ) ∧
      (∀ y ∈ closedBall z (2 * s), u z - δ ≤ w y) ∧
      ∀ y : Cn m, w y ≤ Real.log (1 + (‖y‖ + 1) ^ 2) + Cu := by
  set L : Set (Cn m) := toCn '' M
  have hLc : IsCompact L := hM.image continuous_toCn
  have hd : 0 < infDist z L := (hLc.isClosed.notMem_iff_infDist_pos (hMne.image _)).1 hzM
  set d := infDist z L
  -- the smoothing
  have hLδ : L ⊆ u ⁻¹' Iio δ := by
    rintro _ ⟨x, hx, rfl⟩
    exact (h0 x hx).trans_lt hδ
  obtain ⟨r, hr, hrδ⟩ := hLc.exists_thickening_subset_open
    (hu.upperSemicontinuous.isOpen_preimage δ) hLδ
  set τ : ℝ := min (r / 4) 1
  have hτ : 0 < τ := lt_min (by positivity) one_pos
  set t : ℝ := min (r / 4) (min (d / 2) 1)
  have ht : 0 < t := lt_min (by positivity) (lt_min (half_pos hd) one_pos)
  have htd : t ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨w, hw, hlevi, huw, hwB⟩ := hu.exists_smoothing hτ
  -- `w ≤ δ` near `M`
  have hwM : ∀ x ∈ L, ∀ y ∈ ball x t, w y ≤ δ := by
    intro x hx y hy
    refine hwB y δ fun y' hy' ↦ le_of_lt (hrδ ?_ : y' ∈ u ⁻¹' Iio δ)
    refine mem_thickening_iff.2 ⟨x, hx, ?_⟩
    have h1 := dist_triangle y' y x
    rw [mem_closedBall] at hy'
    rw [mem_ball] at hy
    have h2 : τ ≤ r / 4 := min_le_left _ _
    have h3 : t ≤ r / 4 := min_le_left _ _
    linarith
  -- `w ≥ u z - δ` near `z`
  obtain ⟨s, hs, hsd, hs1, hsw⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ d / 4 ∧ s ≤ 1 ∧
      ∀ y ∈ closedBall z (2 * s), u z - δ ≤ w y := by
    have h1 : ∀ᶠ y in 𝓝 z, u z - δ < w y := by
      refine hw.continuous.continuousAt.eventually_const_lt ?_
      linarith [huw z]
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (ρ / 3) (min (d / 4) 1), lt_min (by positivity) (lt_min (by positivity) one_pos),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun y hy ↦ (hρs ?_).le⟩
    rw [mem_closedBall] at hy
    have := min_le_left (ρ / 3) (min (d / 4) 1)
    linarith
  -- growth of `w`
  obtain ⟨Cu, hCu⟩ := hu.growth
  have hwg : ∀ y : Cn m, w y ≤ Real.log (1 + (‖y‖ + 1) ^ 2) + Cu := by
    intro y
    refine hwB y _ fun y' hy' ↦ (hCu y').trans (add_le_add (Real.log_le_log (by positivity) ?_)
      le_rfl)
    rw [mem_closedBall, dist_eq_norm] at hy'
    have h1 := norm_le_norm_add_norm_sub' y' y
    have h2 : τ ≤ 1 := min_le_right _ _
    have h3 := pow_le_pow_left₀ (norm_nonneg y') (show ‖y'‖ ≤ ‖y‖ + 1 by linarith) 2
    linarith
  exact ⟨w, t, s, Cu, hw, hlevi, ht, htd, ht1, hs, hsd, hs1, hwM, hsw, hwg⟩

/-- **Siciak**: if every polynomial satisfies a Bernstein–Walsh inequality at the point `z` with
respect to the compact set `M`, then the functions of the Lelong class that are nonpositive on `M`
are bounded at `z`. -/
theorem IsLelong.le_of_bernsteinWalsh (hM : IsCompact M) {D : ℝ} (hD : 1 ≤ D) {z : Cn m}
    (hz : ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → ∀ B : ℝ,
      (∀ x ∈ M, ‖MvPolynomial.eval (fun i ↦ (x i : ℂ)) p‖ ≤ B) →
        ‖MvPolynomial.eval (fun i ↦ z i) p‖ ≤ D ^ k * B)
    {u : Cn m → ℝ} (hu : IsLelong u) (h0 : ∀ x ∈ M, u (toCn x) ≤ 0) : u z ≤ 2 * Real.log D := by
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  -- the trivial cases
  rcases M.eq_empty_or_nonempty with hM0 | ⟨x₀, hx₀⟩
  · have h := hz 1 le_rfl 1 (by simp) 0 (by simp [hM0])
    simp at h
    linarith
  by_cases hzM : z ∈ toCn '' M
  · obtain ⟨x, hx, rfl⟩ := hzM
    exact (h0 x hx).trans (by linarith)
  have hm : 1 ≤ m := by
    by_contra! h
    obtain rfl : m = 0 := by omega
    exact hzM ⟨x₀, hx₀, Subsingleton.elim _ _⟩
  -- it suffices to prove the inequality up to `η` and `δ`
  suffices H : ∀ δ > (0 : ℝ), ∀ η : ℝ, 0 < η → η < 1 → u z ≤ 2 * (1 + η) * Real.log D + 2 * δ by
    refine le_of_forall_pos_le_add fun e he ↦ ?_
    have hη : 0 < min (1 / 2) (e / (4 * (Real.log D + 1))) :=
      lt_min (by norm_num) (div_pos he (by positivity))
    have h := H (e / 4) (by positivity) _ hη ((min_le_left _ _).trans_lt (by norm_num))
    have h1 : min (1 / 2) (e / (4 * (Real.log D + 1))) * (4 * (Real.log D + 1)) ≤ e :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [hη.le]
  intro δ hδ η hη hη1
  set L : Set (Cn m) := toCn '' M
  obtain ⟨w, t, s, Cu, hw, hlevi, ht, htd, ht1, hs, hsd, hs1, hwM, hsw, hwg⟩ :=
    exists_siciak_smoothing hM ⟨x₀, hx₀⟩ hu h0 hzM hδ
  have hLc : IsCompact L := hM.image continuous_toCn
  have hLne : L.Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hd : 0 < infDist z L := (hLc.isClosed.notMem_iff_infDist_pos hLne).1 hzM
  set d := infDist z L
  obtain ⟨R₁, hR₁⟩ := hLc.isBounded.exists_norm_le
  set R₀ : ℝ := max 1 (max ‖z‖ R₁)
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  have hzR₀ : ‖z‖ ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hLR₀ : ∀ y ∈ L, ‖y‖ ≤ R₀ := fun y hy ↦
    (hR₁ y hy).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- the choice of the radius `R`
  set C₄ : ℝ := √(5 * Real.exp Cu * Real.exp (-(u z - δ)))
  have hC₄ : 0 < C₄ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨R, hR2, hR4, hRη⟩ : ∃ R : ℝ, 2 * R₀ ≤ R ∧ R₀ + 4 ≤ R ∧
      C₄ * R₀ ^ (1 + η) * R ^ (-η) ≤ Real.exp (-(|u z| + 1)) := by
    have h1 : Tendsto (fun R : ℝ ↦ C₄ * R₀ ^ (1 + η) * R ^ (-η)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hη).const_mul (C₄ * R₀ ^ (1 + η))
    exact ((eventually_ge_atTop (2 * R₀)).and ((eventually_ge_atTop (R₀ + 4)).and
      (h1.eventually_le_const (Real.exp_pos _)))).exists
  have hR0 : 0 < R := by linarith
  set ε : ℝ := (R ^ 2)⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC, hent⟩ := exists_entire_of_weight hm hw hlevi z hs hε hsw ht
  -- the constants on `M` and on the sphere of radius `R`
  set C₂ : ℝ := C * ((R₀ + 1 + ‖z‖) ^ 2 + 1) ^ m * Real.exp (ε * (R₀ + 1) ^ 2)
  set C₃ : ℝ := √(C * ((R + 1 + ‖z‖) ^ 2 + 1) ^ m * Real.exp (ε * (R + 1) ^ 2))
  have : 0 ≤ C₃ := Real.sqrt_nonneg _
  set C₅ : ℝ := √C₂ + 2 * C₃ + 1 with hC₅def
  have hC₅ : 0 < C₅ := by positivity
  -- the inequality for large `k`
  have key : ∀ᶠ k : ℕ in atTop,
      k * (u z / 2 - δ - (1 + η) * Real.log D) ≤ Real.log D + Real.log C₅ + Real.log 4 := by
    have hsmall : ∀ᶠ k : ℕ in atTop, 2 * C₃ * Real.exp (-(k * (|u z| + 1))) ≤ 1 / 4 := by
      have h1 : Tendsto (fun k : ℕ ↦ 2 * C₃ * Real.exp (-(k * (|u z| + 1)))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (|u z| + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (2 * C₃)
      exact h1.eventually_le_const (by norm_num)
    filter_upwards [hsmall, eventually_ge_atTop 1] with k hk hk1
    obtain ⟨f, hf, hfz, hfb⟩ := hent k
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    set e₀ : ℝ := Real.exp (k * (δ - u z / 2))
    have he₀ : e₀ ^ 2 = Real.exp (k * (δ - (u z - δ))) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    -- on `M`
    have hfM : ∀ y ∈ L, ‖f y‖ ≤ √C₂ * e₀ := by
      intro y hy
      have h1 := hfb y δ (R₀ + 1) (fun y' hy' ↦ ?_) (hwM y hy) (fun y' hy' ↦ ?_)
      · have h2 : ‖f y‖ ^ 2 ≤ (√C₂ * e₀) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), he₀]
          exact h1
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
      · rw [mem_ball] at hy'
        have h2 : d ≤ dist z y := infDist_le_dist_of_mem hy
        have h3 := dist_triangle z y' y
        rw [dist_comm z y'] at h3
        linarith
      · rw [mem_ball, dist_eq_norm] at hy'
        have h2 := norm_le_norm_add_norm_sub' y' y
        have h3 := hLR₀ y hy
        linarith
    -- on the sphere
    have hfR : ∀ x : Cn m, ‖x‖ = R → ‖f x‖ ≤ C₃ * (C₄ * R) ^ k := by
      intro x hx
      have hy1 : ∀ y' ∈ ball x t, ‖y'‖ ≤ R + 1 ∧ R - 1 ≤ ‖y'‖ := by
        intro y' hy'
        rw [mem_ball, dist_eq_norm] at hy'
        have h2 := norm_le_norm_add_norm_sub' y' x
        have h3 := norm_le_norm_add_norm_sub y' x
        constructor <;> linarith
      set U : ℝ := Real.log (5 * R ^ 2) + Cu with hU
      have h1 := hfb x U (R + 1) (fun y' hy' ↦ ?_) (fun y' hy' ↦ ?_) (fun y' hy' ↦ (hy1 y' hy').1)
      · have h2 : Real.exp (k * (U - (u z - δ))) = ((C₄ * R) ^ k) ^ 2 := by
          have h3 : (C₄ * R) ^ 2 = Real.exp (U - (u z - δ)) := by
            rw [mul_pow, Real.sq_sqrt (by positivity), hU, sub_eq_add_neg _ (u z - δ),
              Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
            ring
          rw [← pow_mul, mul_comm k 2, pow_mul, h3, ← Real.exp_natCast_mul]
        have h4 : ‖f x‖ ^ 2 ≤ (C₃ * (C₄ * R) ^ k) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← h2]
          exact h1
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h4
      · have h2 := (hy1 y' hy').2
        have h3 := norm_le_norm_add_norm_sub' y' z
        rw [← dist_eq_norm] at h3
        linarith
      · refine (hwg y').trans (add_le_add (Real.log_le_log (by positivity) ?_) le_rfl)
        have h2 := (hy1 y' hy').1
        have h3 := pow_le_pow_left₀ (by positivity) (show ‖y'‖ + 1 ≤ 2 * R by linarith) 2
        have h4 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ (by linarith)
        linarith
    -- truncation
    set N := ⌈(1 + η) * k⌉₊
    have hN1 : (1 + η) * k ≤ N := Nat.le_ceil _
    have hN2 : (N : ℝ) < (1 + η) * k + 1 := Nat.ceil_lt_add_one (by positivity)
    have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
    obtain ⟨p, hpN, hp⟩ := exists_mvPolynomial_approx hf hR0 (S := C₃ * (C₄ * R) ^ k)
      (by positivity) hfR N
    set q : ℝ := R₀ / R with hq
    have hq0 : 0 < q := div_pos (by linarith) hR0
    have hq2 : q ≤ 1 / 2 := by
      rw [hq, div_le_iff₀ hR0]
      linarith
    have htail : ∀ y : Cn m, ‖y‖ ≤ R₀ → ‖f y - MvPolynomial.eval (fun i ↦ y i) p‖ ≤
        2 * C₃ * Real.exp (-(k * (|u z| + 1))) := by
      intro y hy
      refine (hp y q (by rwa [hq, div_mul_cancel₀ _ hR0.ne']) hq0 hq2).trans ?_
      have h1 : q ^ (N + 1) ≤ (q ^ (1 + η)) ^ k := by
        rw [← Real.rpow_natCast (q ^ (1 + η)), ← Real.rpow_mul hq0.le, ← Real.rpow_natCast q]
        refine Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) ?_
        push_cast
        linarith
      have h2 : q ^ (1 + η) * (C₄ * R) = C₄ * R₀ ^ (1 + η) * R ^ (-η) := by
        rw [hq, Real.div_rpow (by linarith) hR0.le, Real.rpow_add hR0, Real.rpow_one,
          Real.rpow_neg hR0.le]
        have := (Real.rpow_pos_of_pos hR0 η).ne'
        field_simp
      have h3 : (q ^ (1 + η) * (C₄ * R)) ^ k ≤ Real.exp (-(k * (|u z| + 1))) := by
        rw [h2, ← mul_neg, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by positivity) hRη k
      calc 2 * q ^ (N + 1) * (C₃ * (C₄ * R) ^ k)
          ≤ 2 * (q ^ (1 + η)) ^ k * (C₃ * (C₄ * R) ^ k) := by gcongr
        _ = 2 * C₃ * (q ^ (1 + η) * (C₄ * R)) ^ k := by rw [mul_pow (q ^ (1 + η))]; ring
        _ ≤ 2 * C₃ * Real.exp (-(k * (|u z| + 1))) := by gcongr
    -- the Bernstein–Walsh inequality
    have hpM : ∀ x ∈ M, ‖MvPolynomial.eval (fun i ↦ (x i : ℂ)) p‖ ≤ C₅ * e₀ := by
      intro x hx
      have hy : toCn x ∈ L := ⟨x, hx, rfl⟩
      have h1 := htail (toCn x) (hLR₀ _ hy)
      have h2 := hfM _ hy
      have h3 := norm_le_norm_add_norm_sub (f (toCn x))
        (MvPolynomial.eval (fun i ↦ toCn x i) p)
      have h4 : Real.exp (-(k * (|u z| + 1))) ≤ e₀ := by
        refine Real.exp_le_exp.2 ?_
        have h5 : -(|u z| + 1) ≤ δ - u z / 2 := by
          linarith [le_abs_self (u z), abs_nonneg (u z)]
        have := mul_le_mul_of_nonneg_left h5 hk0.le
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * C₃ by positivity)
      have h6 : 0 ≤ e₀ := Real.exp_nonneg _
      change ‖MvPolynomial.eval (fun i ↦ toCn x i) p‖ ≤ _
      rw [hC₅def]
      linarith
    have hBW := hz N hNpos p hpN _ hpM
    have hpz : 1 / 4 ≤ ‖MvPolynomial.eval (fun i ↦ z i) p‖ := by
      have h1 := htail z hzR₀
      have h2 := norm_le_norm_add_norm_sub' (f z) (MvPolynomial.eval (fun i ↦ z i) p)
      linarith
    have h1 := Real.log_le_log (by norm_num) (hpz.trans hBW)
    have he₀0 : 0 < e₀ := Real.exp_pos _
    have hD0 : 0 < D := by linarith
    rw [Real.log_mul (pow_pos hD0 _).ne' (mul_pos hC₅ he₀0).ne', Real.log_mul hC₅.ne' he₀0.ne',
      Real.log_pow, Real.log_exp, one_div, Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_right hN2.le hlogD
    linarith
  -- conclusion
  by_contra! hcon
  have hpos : 0 < u z / 2 - δ - (1 + η) * Real.log D := by linarith
  have h1 := (tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_gt_atTop
    (Real.log D + Real.log C₅ + Real.log 4)
  obtain ⟨k, hk1, hk2⟩ := (key.and h1).exists
  linarith

/-- A subharmonic function in the unit disc that is at most `B` and is nonpositive on the real
diameter is at most `C B |Im z|`. -/
theorem exists_subharmonic_le_mul_im :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℂ → ℝ) (B : ℝ), 0 ≤ B → UpperSemicontinuousOn v (closedBall 0 1) →
      BddBelow (v '' closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ r > (0 : ℝ), closedBall z r ⊆ ball 0 1 →
        v z ≤ (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, v (z + r * Complex.exp (θ * Complex.I))) →
      (∀ z ∈ closedBall (0 : ℂ) 1, v z ≤ B) → (∀ t : ℝ, |t| ≤ 1 → v t ≤ 0) →
      ∀ z ∈ closedBall (0 : ℂ) (1 / 2), v z ≤ C * B * |z.im| := by
  refine ⟨2, two_pos, fun v B hB husc hbdd hsub hle hreal z hz ↦ ?_⟩
  have havg : ∀ (u : ℂ → ℝ) (c : ℂ) (r : ℝ), Real.circleAverage u c r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, u (c + r * Complex.exp (θ * Complex.I)) := by
    intro u c r
    simp [Real.circleAverage_def, circleMap]
  have hsub' : ∀ c ∈ ball (0 : ℂ) 1, ∀ r > (0 : ℝ), closedBall c r ⊆ ball 0 1 →
      v c ≤ Real.circleAverage v c r := fun c hc r hr h ↦ havg v c r ▸ hsub c hc r hr h
  rw [mem_closedBall_zero_iff] at hz
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h]
    exact le_two_mul_abs_im hB husc hbdd hsub' hle hreal hz h
  -- the lower half disc: apply the upper case to `v ∘ conj`
  have hconj : ∀ c : ℂ, ∀ r : ℝ, ∀ y ∈ closedBall c r,
      (starRingEnd ℂ) y ∈ closedBall ((starRingEnd ℂ) c) r := by
    intro c r y hy
    rwa [mem_closedBall, Complex.dist_conj_conj]
  have h01 : MapsTo (starRingEnd ℂ) (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun y hy ↦ by
    simpa using hconj 0 1 y hy
  have key := le_two_mul_abs_im (v := fun y ↦ v ((starRingEnd ℂ) y)) hB
    (x := (starRingEnd ℂ) z) ?_ ?_ ?_ (fun y hy ↦ hle _ (h01 hy))
    (fun t ht ↦ by simpa using hreal t ht) (by simpa using hz) (by simpa using h)
  · rw [abs_of_nonpos h]
    simpa using key
  · intro a ha y hy
    have htend : Tendsto (starRingEnd ℂ) (𝓝[closedBall 0 1] a)
        (𝓝[closedBall 0 1] (starRingEnd ℂ) a) :=
      tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_conj.continuousWithinAt,
        eventually_nhdsWithin_of_forall h01⟩
    exact htend.eventually (husc _ (h01 ha) y hy)
  · obtain ⟨m, hm⟩ := hbdd
    exact ⟨m, by rintro _ ⟨y, hy, rfl⟩; exact hm ⟨_, h01 hy, rfl⟩⟩
  · intro c hc r hr hcr
    have hc' : (starRingEnd ℂ) c ∈ ball (0 : ℂ) 1 := by simpa using hc
    have hcr' : closedBall ((starRingEnd ℂ) c) r ⊆ ball 0 1 := fun y hy ↦ by
      have := hcr (by simpa using hconj _ r y hy)
      simpa using this
    have h1 := hsub' _ hc' r hr hcr'
    have h2 : Real.circleAverage (fun y ↦ v ((starRingEnd ℂ) y)) c r =
        Real.circleAverage v ((starRingEnd ℂ) c) r := by
      rw [Real.circleAverage_def, Real.circleAverage_def]
      congr 1
      have h3 : ∀ θ, (starRingEnd ℂ) (circleMap c r θ) =
          circleMap ((starRingEnd ℂ) c) r (2 * Real.pi - θ) := by
        intro θ
        have h4 : (((2 * Real.pi - θ : ℝ)) : ℂ) * Complex.I =
            -(θ * Complex.I) + 2 * Real.pi * Complex.I := by
          push_cast
          ring
        rw [circleMap, circleMap, h4, Complex.exp_periodic, map_add, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      simp only [h3]
      rw [intervalIntegral.integral_comp_sub_left (fun θ ↦ v (circleMap _ r θ))]
      simp
    change v ((starRingEnd ℂ) c) ≤ _
    rwa [h2]

/-! ### Proposition 7 -/

/-- The real polynomial whose coefficients are the images by `f` of those of `p`. -/
private def coeffPart (f : ℂ →+ ℝ) (p : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (f (p.coeff d))

private theorem coeff_coeffPart (f : ℂ →+ ℝ) (p : MvPolynomial (Fin m) ℂ) (d : Fin m →₀ ℕ) :
    (coeffPart f p).coeff d = f (p.coeff d) := by
  classical
  rw [coeffPart, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem totalDegree_coeffPart_le (f : ℂ →+ ℝ) (p : MvPolynomial (Fin m) ℂ) :
    (coeffPart f p).totalDegree ≤ p.totalDegree := by
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hd)

private theorem eval_eq_cEval_add (p : MvPolynomial (Fin m) ℂ) (z : Cn m) :
    MvPolynomial.eval (fun i ↦ z i) p = cEval (coeffPart Complex.reAddGroupHom p) z +
      Complex.I * cEval (coeffPart Complex.imAddGroupHom p) z := by
  have h : p = MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.reAddGroupHom p) +
      MvPolynomial.C Complex.I *
        MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.imAddGroupHom p) := by
    ext d
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, coeff_coeffPart, Complex.coe_algebraMap]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  conv_lhs => rw [h]
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_map, cEval,
    MvPolynomial.aeval_def]

private theorem eval_coeffPart (f : ℂ →L[ℝ] ℝ) (p : MvPolynomial (Fin m) ℂ) (x : Rn m) :
    MvPolynomial.eval (fun i ↦ x i) (coeffPart f.toLinearMap.toAddMonoidHom p) =
      f (MvPolynomial.eval (fun i ↦ (x i : ℂ)) p) := by
  have h : ∀ (c : ℂ) (r : ℝ), f (c * r) = f c * r := by
    intro c r
    rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  conv_rhs => rw [p.as_sum]
  rw [coeffPart, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have h1 : (d.prod fun i k ↦ (x i : ℂ) ^ k) = ((d.prod fun i k ↦ x i ^ k : ℝ) : ℂ) := by
    simp [Finsupp.prod, Complex.ofReal_prod]
  rw [h1, h]
  rfl

/-- A Bernstein–Walsh inequality for the complex polynomials in a complex chart. -/
private theorem exists_bernsteinWalsh_chart (hM : IsCompact M) (hMne : M.Nonempty)
    (hs : IsSmoothSubmanifold n M) (ha : HasAlgebraicDimLE n M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∃ D : ℝ, 1 ≤ D ∧
      ∀ (a : Rn m) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
        IsComplexChart M a ρ P g G → ∀ w ∈ polydisc n (θ * ρ),
          ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → ∀ B : ℝ,
            (∀ x ∈ M, ‖MvPolynomial.eval (fun i ↦ (x i : ℂ)) p‖ ≤ B) →
              ‖MvPolynomial.eval (fun i ↦ G w i) p‖ ≤ D ^ k * B := by
  obtain ⟨θ, hθ0, hθ1, H⟩ := exists_norm_chart_le hM hs ha
  refine ⟨θ, hθ0, hθ1, fun ρ hρ hρ1 ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := H ρ hρ hρ1
  have := isFiniteMeasure_vol hM hs
  set V : ℝ := (vol n M).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨C * (2 * V + 1), one_le_mul_of_one_le_of_one_le hC1 (by linarith),
    fun a P g G hG w hw k hk p hp B hB ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hMne
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀ hx₀)
  have hpart : ∀ f : ℂ →L[ℝ] ℝ, (∀ c, ‖f c‖ ≤ ‖c‖) →
      ‖cEval (coeffPart f.toLinearMap.toAddMonoidHom p) (G w)‖ ≤ C ^ k * (B * V) := by
    intro f hf
    refine (hC a P g G hG k hk _ ((totalDegree_coeffPart_le _ p).trans hp) w hw).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun x ↦ ?_))
    rw [Real.norm_eq_abs, abs_abs]
    change |MvPolynomial.eval (fun i ↦ (x : Rn m) i)
      (coeffPart f.toLinearMap.toAddMonoidHom p)| ≤ B
    rw [eval_coeffPart, ← Real.norm_eq_abs]
    exact (hf _).trans (hB x x.property)
  have h1 := hpart Complex.reCLM fun c ↦ Complex.abs_re_le_norm c
  have h2 := hpart Complex.imCLM fun c ↦ Complex.abs_im_le_norm c
  have h3 : 2 * V ≤ (2 * V + 1) ^ k :=
    (by linarith : 2 * V ≤ 2 * V + 1).trans (le_self_pow₀ (by linarith) (by omega))
  rw [eval_eq_cEval_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, mul_pow]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C ^ k * B by positivity)
  have h5 := add_le_add h1 h2
  refine h5.trans ?_
  linarith

/-- The smoothings of a function of the Lelong class give the sub-mean value property on the
holomorphic curves. -/
private theorem IsLelong.submean_comp {u : Cn m → ℝ} (hu : IsLelong u) {G : Cn n → Cn m}
    {O : Set (Cn n)} (hO : IsOpen O) (hG : ∀ w ∈ O, AnalyticAt ℂ G w) {c v : Cn n}
    (h : ∀ t : ℂ, ‖t‖ ≤ 1 → c + t • v ∈ O) :
    u (G c) ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, u (G (c + Complex.exp (θ * Complex.I) • v)) := by
  have hτ : ∀ j : ℕ, (0 : ℝ) < 1 / (j + 1) := fun j ↦ Nat.one_div_pos_of_nat
  choose W hW hlevi huW hWB using fun j ↦ hu.exists_smoothing (hτ j)
  have hmem : ∀ θ : ℝ, c + Complex.exp (θ * Complex.I) • v ∈ O := fun θ ↦
    h _ (Complex.norm_exp_ofReal_mul_I θ).le
  have hcurve : Continuous fun θ : ℝ ↦ G (c + Complex.exp (θ * Complex.I) • v) := by
    refine continuous_iff_continuousAt.2 fun θ ↦ ?_
    exact ContinuousAt.comp (f := fun θ : ℝ ↦ c + Complex.exp (θ * Complex.I) • v)
      (hG _ (hmem θ)).continuousAt (by fun_prop)
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcurve.continuousOn
  obtain ⟨A, hA⟩ := hu.exists_abs_le (R + 1)
  -- the inequality for the smoothings
  have hj : ∀ j, W j (G c) ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, W j (G (c + Complex.exp (θ * Complex.I) • v)) := by
    intro j
    have hW2 : ContDiff ℝ 2 (W j) := (hW j).of_le (by norm_cast)
    have hGr : ∀ w ∈ O, ContDiffAt ℝ 2 G w := fun w hw ↦
      ((hG w hw).contDiffAt (n := 2)).restrict_scalars ℝ
    refine Hormander.le_circle_integral (u := fun w ↦ W j (G w)) hO
      (fun w hw ↦ (hW2.contDiffAt.comp w (hGr w hw)).contDiffWithinAt) h fun t ht ↦ ?_
    rw [Hormander.levi_comp_analyticAt hW2.contDiffAt (hG _ (h t ht))]
    exact hlevi j _ _
  -- the limit
  have hlim : ∀ p : Cn m, Tendsto (fun j ↦ W j p) atTop (𝓝 (u p)) := by
    intro p
    refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun j ↦ ha.trans_le (huW j p),
      fun a ha ↦ ?_⟩
    obtain ⟨b, hub, hba⟩ := exists_between ha
    obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 (hu.upperSemicontinuous p b hub)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr] with j hjr
    refine (hWB j p b fun y hy ↦ (hrb ?_).le).trans_lt hba
    exact (mem_closedBall.1 hy).trans_lt hjr
  have hint : Tendsto (fun j ↦ ∫ θ in (0 : ℝ)..2 * Real.pi,
      W j (G (c + Complex.exp (θ * Complex.I) • v))) atTop
      (𝓝 (∫ θ in (0 : ℝ)..2 * Real.pi, u (G (c + Complex.exp (θ * Complex.I) • v)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ A)
      (Eventually.of_forall fun j ↦ ?_) (Eventually.of_forall fun j ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ hlim _)
    · exact ((hW j).continuous.comp hcurve).aestronglyMeasurable
    refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [uIoc_of_le Real.two_pi_pos.le] at hθ
    have hθR := hR θ (Ioc_subset_Icc_self hθ)
    have hj1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left j.cast_nonneg
    set p := G (c + Complex.exp (θ * Complex.I) • v)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h1 := abs_le.1 (hA p (by linarith))
      exact h1.1.trans (huW j p)
    · refine hWB j p A fun y hy ↦ (le_abs_self _).trans (hA y ?_)
      rw [mem_closedBall, dist_eq_norm] at hy
      have := norm_le_norm_add_norm_sub' y p
      linarith
  exact le_of_tendsto_of_tendsto' (hlim _) (hint.const_mul _) hj

/-- The imaginary part of a point of a complex chart controls the imaginary part of its
parameter. -/
private theorem IsComplexChart.norm_le_norm_sub {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} {G : Cn n → Cn m} (h : IsComplexChart M a ρ P g G) {w : Cn n}
    (hw : w ∈ polydisc n ρ) :
    (∀ i, ‖w i‖ ≤ ‖G w - toCn a‖) ∧ ‖WithLp.toLp 2 (fun i ↦ (w i).im)‖ ≤ ‖imPart (G w)‖ := by
  set re : Rn m := WithLp.toLp 2 fun j ↦ (G w j - a j).re with hre
  set im : Rn m := imPart (G w) with him
  have hsum : ∀ (v : Rn m) (i : Fin n),
      ∑ j, P (EuclideanSpace.single j 1) i * v j = P v i := by
    intro v i
    have hv : ∑ j, v j • EuclideanSpace.single j (1 : ℝ) = v := by
      simpa using (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
    conv_rhs => rw [← hv, map_sum]
    simp [mul_comm]
  have hwre : ∀ i, (w i).re = P re i := by
    intro i
    rw [← h.proj_complex hw i, Complex.re_sum, ← hsum]
    simp [hre, Complex.mul_re]
  have hwim : ∀ i, (w i).im = P im i := by
    intro i
    rw [← h.proj_complex hw i, Complex.im_sum, ← hsum]
    simp [him, imPart, Complex.mul_im]
  have hP : ∀ v, ‖P v‖ ≤ ‖v‖ := fun v ↦
    (P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.norm_le)
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hsq : ‖re‖ ^ 2 + ‖im‖ ^ 2 = ‖G w - toCn a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.sq_norm (((G w - toCn a) : Cn m) j), Complex.normSq_apply]
      simp [hre, him, imPart, toCn, sq]
    have h1 : ∀ v : Rn m, |P v i| ≤ ‖v‖ := fun v ↦ by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (P v) i).trans (hP v)
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (h1 re) 2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1 im) 2
    rw [sq_abs, ← hwre] at h2
    rw [sq_abs, ← hwim] at h3
    rw [← hsq, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    linarith
  · have : WithLp.toLp 2 (fun i ↦ (w i).im) = P im := by
      ext i
      exact hwim i
    rw [this]
    exact hP _

/-- The upper bound of Proposition 7 in one chart: a function of the Lelong class that is
nonpositive on `M` and at most `B₀` on the image of a polydisc is at most a multiple of `|Im z|` on
the image of a smaller one. -/
private theorem IsLelong.le_mul_norm_imPart {u : Cn m → ℝ} (hu : IsLelong u)
    (h0 : ∀ x ∈ M, u (toCn x) ≤ 0) {a : Rn m} {ρ θ : ℝ} (hρ0 : 0 < ρ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} {G : Cn n → Cn m}
    (hchart : IsComplexChart M a ρ P g G) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hbound : ∀ q ∈ polydisc n (θ * ρ), u (G q) ≤ B₀) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (Hsub : ∀ (v : ℂ → ℝ) (B : ℝ), 0 ≤ B → UpperSemicontinuousOn v (closedBall 0 1) →
      BddBelow (v '' closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ r > (0 : ℝ), closedBall z r ⊆ ball 0 1 →
        v z ≤ (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, v (z + r * Complex.exp (θ * Complex.I))) →
      (∀ z ∈ closedBall (0 : ℂ) 1, v z ≤ B) → (∀ t : ℝ, |t| ≤ 1 → v t ≤ 0) →
      ∀ z ∈ closedBall (0 : ℂ) (1 / 2), v z ≤ C₀ * B * |z.im|)
    {w : Cn n} (hw : w ∈ polydisc n (θ * ρ / 4)) :
    u (G w) ≤ 2 * C₀ * B₀ / (θ * ρ) * ‖imPart (G w)‖ := by
  have hθρ : 0 < θ * ρ := mul_pos hθ0 hρ0
  have hθρρ : θ * ρ < ρ := mul_lt_of_lt_one_left hρ0 hθ1
  have hwρ : w ∈ polydisc n ρ := fun i ↦ (hw i).trans (by linarith)
  set x : Rn n := WithLp.toLp 2 fun i ↦ (w i).re
  set y : Rn n := WithLp.toLp 2 fun i ↦ (w i).im
  have hwxy : toCn x + Complex.I • toCn y = w := by
    ext i
    simp only [x, y, toCn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact Complex.re_add_im _
  have hx4 : ∀ i, |x i| ≤ θ * ρ / 4 := fun i ↦ (Complex.abs_re_le_norm _).trans (hw i)
  have hy4 : ∀ i, |y i| ≤ θ * ρ / 4 := fun i ↦ (Complex.abs_im_le_norm _).trans (hw i)
  have hyim : ‖y‖ ≤ ‖imPart (G w)‖ := (hchart.norm_le_norm_sub hwρ).2
  -- real parameters give points of `M`
  have hreal : ∀ v : Rn n, (∀ i, |v i| ≤ ρ) → u (G (toCn v)) ≤ 0 := by
    intro v hv
    rw [hchart.real v hv]
    exact h0 _ (hchart.mem v hv)
  set Y : ℝ := ‖fun i ↦ y i‖
  have hyY : ∀ i, |y i| ≤ Y := fun i ↦ norm_le_pi_norm (fun i ↦ y i) i
  have hYle : Y ≤ ‖imPart (G w)‖ :=
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ PiLp.norm_apply_le y i).trans hyim
  have hY4 : Y ≤ θ * ρ / 4 := (pi_norm_le_iff_of_nonneg (by positivity)).2 hy4
  rcases (show 0 ≤ Y from norm_nonneg _).eq_or_lt with hY0 | hY0
  · have hy0 : y = 0 := by
      ext i
      exact abs_nonpos_iff.1 (hY0 ▸ hyY i)
    have hwx : w = toCn x := by
      rw [← hwxy, hy0, show toCn (0 : Rn n) = 0 by ext; simp [toCn], smul_zero, add_zero]
    rw [hwx]
    refine (hreal x fun i ↦ (hx4 i).trans (by linarith)).trans ?_
    have := hC₀.le
    positivity
  -- the complex line through `w`
  set τ : ℝ := θ * ρ / 2 / Y with hτ
  have hτ0 : 0 < τ := div_pos (half_pos hθρ) hY0
  set H : ℂ → Cn n := fun ζ ↦ toCn x + (ζ * τ) • toCn y
  have hHi : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ i, ‖H ζ i‖ ≤ 3 / 4 * (θ * ρ) := by
    intro ζ hζ i
    have h1 : ‖(x i : ℂ)‖ ≤ θ * ρ / 4 := by
      rw [Complex.norm_real]
      exact hx4 i
    have h2 : ‖ζ * τ * (y i : ℂ)‖ ≤ θ * ρ / 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hτ0.le,
        Real.norm_eq_abs]
      have h3 : τ * |y i| ≤ θ * ρ / 2 := by
        refine (mul_le_mul_of_nonneg_left (hyY i) hτ0.le).trans_eq ?_
        rw [hτ]
        exact div_mul_cancel₀ _ hY0.ne'
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) hζ).trans h3
    change ‖(x i : ℂ) + ζ * τ * (y i : ℂ)‖ ≤ _
    exact (norm_add_le _ _).trans (by linarith)
  have hHθ : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → H ζ ∈ polydisc n (θ * ρ) := fun ζ hζ i ↦
    (hHi ζ hζ i).trans (by linarith)
  have hHc : Continuous H := by fun_prop
  have hGH : ContinuousOn (fun ζ ↦ G (H ζ)) (closedBall 0 1) := by
    refine ContinuousOn.comp (g := G) (f := H) (t := polydisc n ρ)
      hchart.analyticOnNhd.continuousOn hHc.continuousOn fun ζ hζ i ↦ ?_
    exact (hHθ ζ (mem_closedBall_zero_iff.1 hζ) i).trans hθρρ.le
  set v : ℂ → ℝ := fun ζ ↦ u (G (H ζ))
  have husc : UpperSemicontinuousOn v (closedBall 0 1) := by
    intro ζ hζ b hb
    exact (hGH ζ hζ).eventually (hu.upperSemicontinuous (G (H ζ)) b hb)
  have hbdd : BddBelow (v '' closedBall 0 1) :=
    hu.bddBelow.mono (by rintro _ ⟨ζ, -, rfl⟩; exact mem_range_self _)
  have hmean : ∀ c ∈ ball (0 : ℂ) 1, ∀ r' > (0 : ℝ), closedBall c r' ⊆ ball 0 1 →
      v c ≤ (2 * Real.pi)⁻¹ *
        ∫ θ' in (0 : ℝ)..2 * Real.pi, v (c + r' * Complex.exp (θ' * Complex.I)) := by
    intro c _ r' hr' hcr
    set O : Set (Cn n) := ⋂ i, {q | ‖q i‖ < ρ}
    have hO : IsOpen O := isOpen_iInter_of_finite fun i ↦
      isOpen_lt (PiLp.continuous_apply 2 _ i).norm continuous_const
    have hOG : ∀ q ∈ O, AnalyticAt ℂ G q := fun q hq ↦
      hchart.analyticOnNhd q fun i ↦ (mem_iInter.1 hq i).le
    have hline : ∀ t' : ℂ, H c + t' • ((r' : ℂ) * τ) • toCn y = H (c + r' * t') := by
      intro t'
      simp only [H, add_assoc, smul_smul, ← add_smul]
      congr 2
      ring
    have h1 := hu.submean_comp hO hOG (c := H c) (v := ((r' : ℂ) * τ) • toCn y) fun t' ht' ↦ by
      rw [hline]
      refine mem_iInter.2 fun i ↦ ?_
      have h2 : c + r' * t' ∈ closedBall c r' := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr'.le]
        exact mul_le_of_le_one_right hr'.le ht'
      have h3 := (mem_ball_zero_iff.1 (hcr h2)).le
      exact lt_of_le_of_lt (hHi _ h3 i) (by linarith)
    simpa only [hline] using h1
  have hvB : ∀ ζ ∈ closedBall (0 : ℂ) 1, v ζ ≤ B₀ := fun ζ hζ ↦
    hbound _ (hHθ ζ (mem_closedBall_zero_iff.1 hζ))
  have hvr : ∀ q : ℝ, |q| ≤ 1 → v q ≤ 0 := by
    intro q hq
    have hH : H q = toCn (x + (q * τ) • y) := by
      ext i
      simp [H, toCn]
    change u (G (H q)) ≤ 0
    rw [hH]
    refine hreal _ fun i ↦ ?_
    have h1 := hHi q (by rwa [Complex.norm_real]) i
    rw [hH] at h1
    change ‖(((x + (q * τ) • y) i : ℝ) : ℂ)‖ ≤ _ at h1
    rw [Complex.norm_real] at h1
    exact h1.trans (by linarith)
  set ζ₀ : ℂ := Complex.I * (τ⁻¹ : ℝ)
  have hτinv : τ⁻¹ = 2 * Y / (θ * ρ) := by
    rw [hτ, inv_div]
    field_simp
  have hζ₀ : ζ₀ ∈ closedBall (0 : ℂ) (1 / 2) := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hτ0.le), hτinv, div_le_iff₀ hθρ]
    linarith
  have hHζ₀ : H ζ₀ = w := by
    have : ζ₀ * τ = Complex.I := by
      simp only [ζ₀, Complex.ofReal_inv]
      rw [inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.2 hτ0.ne')]
    simp only [H, this, hwxy]
  have key := Hsub v B₀ hB₀ husc hbdd hmean hvB hvr ζ₀ hζ₀
  have him : |ζ₀.im| = τ⁻¹ := by
    simp only [ζ₀, Complex.I_mul_im, Complex.ofReal_re]
    exact abs_of_nonneg (inv_nonneg.2 hτ0.le)
  rw [him, hτinv] at key
  change u (G (H ζ₀)) ≤ _ at key
  rw [hHζ₀] at key
  refine key.trans ?_
  have h1 : C₀ * B₀ * (2 * Y / (θ * ρ)) = 2 * C₀ * B₀ / (θ * ρ) * Y := by ring
  rw [h1]
  refine mul_le_mul_of_nonneg_left hYle ?_
  have := hC₀.le
  positivity

/-- **Proposition 7**, the estimates (2.3): the extremal function `v_M` is comparable to `|Im z|`
in a neighbourhood of `M` in its complexification. -/
theorem proposition7 (hM : IsCompact M) (h : IsNonsingularVariety n M) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ z ∈ complexTube M r,
      BddAbove ((fun u ↦ u z) '' lelongBelow (univ : Set M) fun _ ↦ 0) ∧
        C⁻¹ * ‖imPart z‖ ≤ extremal (univ : Set M) (fun _ ↦ 0) z ∧
        extremal (univ : Set M) (fun _ ↦ 0) z ≤ C * ‖imPart z‖ := by
  rcases M.eq_empty_or_nonempty with hM0 | hMne
  · refine ⟨1, 1, one_pos, one_pos, fun z hz ↦ ?_⟩
    have := hz.2
    simp [hM0] at this
  have hs := h.isSmoothSubmanifold
  have ha := h.hasAlgebraicDimLE
  obtain ⟨ρ, hρ0, hρ1, Hchart⟩ := h.exists_complexTube_subset hM
  obtain ⟨θ, hθ0, hθ1, HBW⟩ := exists_bernsteinWalsh_chart hM hMne hs ha
  obtain ⟨D, hD1, hD⟩ := HBW ρ hρ0 hρ1
  obtain ⟨C₀, hC₀, Hsub⟩ := exists_subharmonic_le_mul_im
  set B₀ : ℝ := 2 * Real.log D
  have hB₀ : 0 ≤ B₀ := mul_nonneg zero_le_two (Real.log_nonneg hD1)
  -- the covering of a tube by the images of small polydiscs
  choose P g G hchart _ s hs0 hsub using fun a : M ↦ Hchart a a.property
  set t : M → ℝ := fun a ↦ min (s a) (θ * ρ / 4)
  have ht : ∀ a, 0 < t a := fun a ↦ lt_min (hs0 a) (by positivity)
  obtain ⟨F, hF⟩ := hM.elim_finite_subcover (fun a : M ↦ ball (a : Rn m) (t a / 2))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (half_pos (ht _))⟩)
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hMne
    obtain ⟨a, ha, -⟩ := mem_iUnion₂.1 (hF hx)
    exact ⟨a, ha⟩
  set r : ℝ := min 1 (F.inf' hFne fun a ↦ t a / 2)
  have hr : 0 < r := lt_min one_pos ((Finset.lt_inf'_iff _).2 fun a _ ↦ half_pos (ht a))
  have hcover : ∀ z ∈ complexTube M r, ∃ a : M, ∃ w ∈ polydisc n (θ * ρ / 4), G a w = z := by
    rintro z ⟨hzX, hzr⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hzx⟩ := mem_thickening_iff.1 hzr
    obtain ⟨a, haF, hxa⟩ := mem_iUnion₂.1 (hF hx)
    have hza : dist z (toCn a) < t a := by
      have h1 : dist (toCn x) (toCn (a : Rn m)) = dist x a := by
        rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
        refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp only [toCn, Complex.isometry_ofReal.dist_eq]
      have h2 : r ≤ t a / 2 := (min_le_right _ _).trans (Finset.inf'_le _ haF)
      have h3 := dist_triangle z (toCn x) (toCn (a : Rn m))
      rw [mem_ball] at hxa
      linarith
    obtain ⟨w, hw, rfl⟩ := hsub a ⟨hzX, mem_ball.2 (hza.trans_le (min_le_left _ _))⟩
    refine ⟨a, w, fun i ↦ ?_, rfl⟩
    refine (((hchart a).norm_le_norm_sub hw).1 i).trans ?_
    rw [← dist_eq_norm]
    exact (hza.trans_le (min_le_right _ _)).le
  -- the uniform bound
  have hbound : ∀ u : Cn m → ℝ, IsLelong u → (∀ x ∈ M, u (toCn x) ≤ 0) →
      ∀ a : M, ∀ w ∈ polydisc n (θ * ρ), u (G a w) ≤ B₀ := fun u hu h0 a w hw ↦
    hu.le_of_bernsteinWalsh hM hD1 (fun k hk p hp B hB ↦
      hD a (P a) (g a) (G a) (hchart a) w hw k hk p hp B hB) h0
  -- the upper bound
  have hupper : ∀ u : Cn m → ℝ, IsLelong u → (∀ x ∈ M, u (toCn x) ≤ 0) → ∀ z ∈ complexTube M r,
      u z ≤ 2 * C₀ * B₀ / (θ * ρ) * ‖imPart z‖ := by
    intro u hu h0 z hz
    obtain ⟨a, w, hw, rfl⟩ := hcover z hz
    exact hu.le_mul_norm_imPart h0 hρ0 hθ0 hθ1 (hchart a) hB₀ (hbound u hu h0 a) hC₀ Hsub hw
  -- conclusion
  obtain ⟨u₀, hu₀, hu₀M, hu₀low⟩ := exists_isLelong_ge (M := M) hM.isBounded
  obtain ⟨R, hR⟩ := hM.isBounded.exists_norm_le
  obtain ⟨c, hc, hlow⟩ := hu₀low (R + 1)
  set C : ℝ := max c⁻¹ (max 1 (2 * C₀ * B₀ / (θ * ρ)))
  have hC : 0 < C := lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨C, r, hC, hr, fun z hz ↦ ?_⟩
  have hmem : u₀ ∈ lelongBelow (univ : Set M) fun _ ↦ 0 :=
    ⟨hu₀, fun x _ ↦ (hu₀M x x.property).le⟩
  have hup : ∀ q ∈ (fun u ↦ u z) '' lelongBelow (univ : Set M) (fun _ ↦ 0),
      q ≤ C * ‖imPart z‖ := by
    rintro _ ⟨u, ⟨hu, h0⟩, rfl⟩
    refine (hupper u hu (fun x hx ↦ h0 ⟨x, hx⟩ (mem_univ _)) z hz).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)
  have hbdd : BddAbove ((fun u ↦ u z) '' lelongBelow (univ : Set M) fun _ ↦ 0) := ⟨_, hup⟩
  refine ⟨hbdd, ?_, csSup_le ⟨_, u₀, hmem, rfl⟩ hup⟩
  have hzR : ‖z‖ ≤ R + 1 := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hzx⟩ := mem_thickening_iff.1 hz.2
    have h1 : ‖toCn x‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [toCn]
    have h2 := norm_le_norm_add_norm_sub' z (toCn x)
    rw [← dist_eq_norm] at h2
    have h3 : r ≤ 1 := min_le_left _ _
    have h4 := hR x hx
    linarith
  refine le_trans ?_ (le_csSup hbdd ⟨u₀, hmem, rfl⟩)
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hlow z hzR)
  exact inv_le_of_inv_le₀ hc (le_max_left _ _)

end RealSampling
