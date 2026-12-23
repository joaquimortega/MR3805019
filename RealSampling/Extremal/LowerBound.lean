/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Equilibrium
public import TauCeti.Analysis.Complex.JensenFormula

/-!
# The lower bound of the extremal function

An explicit function of the Lelong class that is comparable to `|Im z|` near `M`: the lower bound
in (2.3) of M. Berman and J. Ortega-Cerdà (MR3805019). The function is `2 maxᵢ b(zᵢ / S)`, with
`b(ζ) = |Im arccos ζ|`; its sub-mean value property follows from that of `log |T_N| / N` for the
Chebyshev polynomials `T_N`. See `blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)}

/-! ### The function `b(ζ) = |Im arccos ζ|` -/

/-- Half the sum of the distances of `ζ` to `±1`: the half major axis of the ellipse through
`ζ`. -/
private def halfAxis (ζ : ℂ) : ℝ := (‖ζ - 1‖ + ‖ζ + 1‖) / 2

/-- The modulus of the inverse Joukowski map at `ζ`. -/
private def jouk (ζ : ℂ) : ℝ := halfAxis ζ + √(halfAxis ζ ^ 2 - 1)

/-- `b = log |w|`, where `ζ = (w + w⁻¹) / 2` and `|w| ≥ 1`. -/
private def bFun (ζ : ℂ) : ℝ := Real.log (jouk ζ)

private theorem one_le_halfAxis (ζ : ℂ) : 1 ≤ halfAxis ζ := by
  have h : ‖(ζ + 1) - (ζ - 1)‖ ≤ ‖ζ + 1‖ + ‖ζ - 1‖ := norm_sub_le _ _
  rw [show (ζ + 1) - (ζ - 1) = 2 by ring] at h
  norm_num at h
  unfold halfAxis
  linarith

private theorem one_le_jouk (ζ : ℂ) : 1 ≤ jouk ζ :=
  le_add_of_le_of_nonneg (one_le_halfAxis ζ) (Real.sqrt_nonneg _)

private theorem bFun_nonneg (ζ : ℂ) : 0 ≤ bFun ζ := Real.log_nonneg (one_le_jouk ζ)

private theorem continuous_bFun : Continuous bFun := by
  have h : Continuous jouk := by unfold jouk halfAxis; fun_prop
  exact h.log fun ζ ↦ (zero_lt_one.trans_le (one_le_jouk ζ)).ne'

/-- Every `ζ` is `(w + w⁻¹) / 2` with `|w| = jouk ζ`. -/
private theorem exists_jouk (ζ : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ = jouk ζ ∧ ζ = (w + w⁻¹) / 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (ζ ^ 2 - 1) two_pos
  have hmul : (ζ + s) * (ζ - s) = 1 := by linear_combination -hs
  obtain ⟨w, hw1, hwζ⟩ : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ w ^ 2 - 2 * ζ * w + 1 = 0 := by
    rcases le_total 1 ‖ζ + s‖ with h | h
    · exact ⟨ζ + s, h, by linear_combination hs⟩
    · refine ⟨ζ - s, ?_, by linear_combination hs⟩
      have h1 : ‖ζ + s‖ * ‖ζ - s‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      nlinarith [norm_nonneg (ζ - s), norm_nonneg (ζ + s)]
  have hw0 : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hw1)
  have hζ : ζ = (w + w⁻¹) / 2 := by
    field_simp
    linear_combination -hwζ
  refine ⟨w, hw0, ?_, hζ⟩
  set r := ‖w‖ with hr
  have : 0 < r := zero_lt_one.trans_le hw1
  have h1 : ‖ζ - 1‖ = ‖w - 1‖ ^ 2 / (2 * r) := by
    have : ζ - 1 = (w - 1) ^ 2 / (2 * w) := by rw [hζ]; field_simp; ring
    rw [this, norm_div, norm_pow, norm_mul, Complex.norm_two]
  have h2 : ‖ζ + 1‖ = ‖w + 1‖ ^ 2 / (2 * r) := by
    have : ζ + 1 = (w + 1) ^ 2 / (2 * w) := by rw [hζ]; field_simp; ring
    rw [this, norm_div, norm_pow, norm_mul, Complex.norm_two]
  have hpar : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * r ^ 2 + 2 := by
    have := parallelogram_law_with_norm ℝ w 1
    rw [norm_one, ← hr] at this
    linear_combination this
  have hA : halfAxis ζ = (r + r⁻¹) / 2 := by
    rw [halfAxis, h1, h2, ← add_div, hpar]
    field_simp
  have hsq : halfAxis ζ ^ 2 - 1 = ((r - r⁻¹) / 2) ^ 2 := by rw [hA]; field_simp; ring
  have hrr : r⁻¹ ≤ r := (inv_le_one_of_one_le₀ hw1).trans hw1
  rw [jouk, hsq, Real.sqrt_sq (by linarith), hA]
  ring

private theorem abs_im_le_sinh_bFun (ζ : ℂ) : |ζ.im| ≤ Real.sinh (bFun ζ) := by
  obtain ⟨w, hw0, hw, hζ⟩ := exists_jouk ζ
  have hr1 : 1 ≤ ‖w‖ := hw ▸ one_le_jouk ζ
  have hr0 : 0 < ‖w‖ := zero_lt_one.trans_le hr1
  have him : ζ.im = w.im * (1 - (‖w‖ ^ 2)⁻¹) / 2 := by
    conv_lhs => rw [hζ]
    rw [Complex.sq_norm, Complex.div_ofNat_im, Complex.add_im, Complex.inv_im]
    ring
  have h1 : 0 ≤ 1 - (‖w‖ ^ 2)⁻¹ := by
    have := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) hr1)
    linarith
  rw [bFun, ← hw, Real.sinh_log hr0, him, abs_div, abs_mul, abs_of_nonneg h1, abs_two]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  calc |w.im| * (1 - (‖w‖ ^ 2)⁻¹) ≤ ‖w‖ * (1 - (‖w‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm w) h1
    _ = ‖w‖ - ‖w‖⁻¹ := by field_simp

private theorem bFun_le_log (ζ : ℂ) : bFun ζ ≤ Real.log (2 * ‖ζ‖ + 1) := by
  refine Real.log_le_log (zero_lt_one.trans_le (one_le_jouk ζ)) ?_
  have : halfAxis ζ ≤ ‖ζ‖ + 1 := by
    have ha := norm_sub_le ζ 1
    have hb := norm_add_le ζ 1
    rw [norm_one] at ha hb
    unfold halfAxis
    linarith
  obtain ⟨w, -, hw, hζ⟩ := exists_jouk ζ
  have hr1 : 1 ≤ ‖w‖ := hw ▸ one_le_jouk ζ
  have : 0 < ‖w‖ := zero_lt_one.trans_le hr1
  have h2 : ‖w‖ - ‖w‖⁻¹ ≤ 2 * ‖ζ‖ := by
    have h := norm_sub_norm_le w (-w⁻¹)
    rw [norm_neg, norm_inv, sub_neg_eq_add] at h
    have h3 : w + w⁻¹ = 2 * ζ := by
      conv_rhs => rw [hζ]
      ring
    rwa [h3, norm_mul, Complex.norm_two] at h
  have h3 : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  rw [← hw]
  linarith

/-! ### The sub-mean value property of `b` -/

private theorem eval_chebyshev_jouk {w : ℂ} (hw : w ≠ 0) (N : ℕ) :
    (Polynomial.Chebyshev.T ℂ N).eval ((w + w⁻¹) / 2) = (w ^ N + (w ^ N)⁻¹) / 2 := by
  have hc : ∀ x : ℂ, x ≠ 0 → Complex.cosh (Complex.log x) = (x + x⁻¹) / 2 := fun x hx ↦ by
    rw [Complex.cosh, Complex.exp_neg, Complex.exp_log hx]
  have hN : Complex.cosh (N * Complex.log w) = (w ^ N + (w ^ N)⁻¹) / 2 := by
    rw [Complex.cosh, Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_log hw]
  rw [← hc w hw, Polynomial.Chebyshev.T_complex_cosh, ← hN, Int.cast_natCast]

private theorem norm_eval_chebyshev_le (ζ : ℂ) (N : ℕ) :
    ‖(Polynomial.Chebyshev.T ℂ N).eval ζ‖ ≤ jouk ζ ^ N := by
  obtain ⟨w, hw0, hw, hζ⟩ := exists_jouk ζ
  have h1 : 1 ≤ ‖w‖ ^ N := one_le_pow₀ (hw ▸ one_le_jouk ζ)
  conv_lhs => rw [hζ]
  rw [eval_chebyshev_jouk hw0, norm_div, Complex.norm_two, ← hw]
  have h2 := norm_add_le (w ^ N) (w ^ N)⁻¹
  rw [norm_inv, norm_pow] at h2
  have h3 := inv_le_one_of_one_le₀ h1
  linarith

private theorem le_norm_eval_chebyshev (ζ : ℂ) (N : ℕ) :
    (jouk ζ ^ N - 1) / 2 ≤ ‖(Polynomial.Chebyshev.T ℂ N).eval ζ‖ := by
  obtain ⟨w, hw0, hw, hζ⟩ := exists_jouk ζ
  have h1 : 1 ≤ ‖w‖ ^ N := one_le_pow₀ (hw ▸ one_le_jouk ζ)
  conv_rhs => rw [hζ]
  rw [eval_chebyshev_jouk hw0, norm_div, Complex.norm_two, ← hw]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  have h := norm_sub_norm_le (w ^ N) (-(w ^ N)⁻¹)
  rw [norm_neg, norm_inv, sub_neg_eq_add, norm_pow] at h
  have h3 := inv_le_one_of_one_le₀ h1
  linarith

private theorem bFun_le_circleAverage (c d : ℂ) :
    bFun c ≤ Real.circleAverage (fun t ↦ bFun (c + t * d)) 0 1 := by
  have hbc : Continuous fun t : ℂ ↦ bFun (c + t * d) := continuous_bFun.comp (by fun_prop)
  have hint : CircleIntegrable (fun t ↦ bFun (c + t * d)) 0 1 :=
    hbc.continuousOn.circleIntegrable zero_le_one
  have havg : 0 ≤ Real.circleAverage (fun t ↦ bFun (c + t * d)) 0 1 := by
    have := Real.circleAverage_mono (c := 0) (R := 1)
      (circleIntegrable_const 0 0 1) hint fun t _ ↦ bFun_nonneg (c + t * d)
    rwa [Real.circleAverage_const] at this
  rcases (bFun_nonneg c).eq_or_lt with h | h
  · rwa [← h]
  have hj : 1 < jouk c := (Real.log_pos_iff (zero_le_one.trans (one_le_jouk c))).1 h
  -- the lower bound of `u_N` at `c`
  have key : ∀ᶠ N : ℕ in atTop, bFun c - Real.log 4 / N ≤
      Real.circleAverage (fun t ↦ bFun (c + t * d)) 0 1 := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hj).eventually_ge_atTop 2,
      eventually_ge_atTop 1] with N hN hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    set f : ℂ → ℂ := fun t ↦ (Polynomial.Chebyshev.T ℂ N).eval (c + t * d) with hf
    have hfa : AnalyticOnNhd ℂ f (closedBall 0 |(1 : ℝ)|) := by
      intro t _
      have h1 : AnalyticAt ℂ (fun t : ℂ ↦ c + t * d) t := by fun_prop
      exact (AnalyticOnNhd.eval_polynomial (Polynomial.Chebyshev.T ℂ N) _ (mem_univ _)).comp h1
    have hlow : jouk c ^ N / 4 ≤ ‖f 0‖ := by
      have := le_norm_eval_chebyshev c N
      simp only [hf, zero_mul, add_zero]
      linarith
    have hpos : 0 < jouk c ^ N / 4 := by positivity
    have hf0 : f 0 ≠ 0 := norm_pos_iff.1 (hpos.trans_le hlow)
    have h1 : N * bFun c - Real.log 4 ≤ Real.log ‖f 0‖ := by
      have := Real.log_le_log hpos hlow
      rwa [Real.log_div (by positivity) four_pos.ne', Real.log_pow] at this
    have h2 := AnalyticOnNhd.log_norm_le_circleAverage_log_norm hfa hf0
    have h3 : Real.circleAverage (Real.log ‖f ·‖) 0 1 ≤
        Real.circleAverage (fun t ↦ (N : ℝ) * bFun (c + t * d)) 0 1 := by
      refine Real.circleAverage_mono ?_ ?_ fun t _ ↦ ?_
      · exact (hfa.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
      · exact (hbc.const_smul (N : ℝ)).continuousOn.circleIntegrable zero_le_one
      rcases (norm_nonneg (f t)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]
        exact mul_nonneg hN0.le (bFun_nonneg _)
      · have := Real.log_le_log h0 (norm_eval_chebyshev_le (c + t * d) N)
        rwa [Real.log_pow] at this
    have h4 : Real.circleAverage (fun t ↦ (N : ℝ) * bFun (c + t * d)) 0 1 =
        N * Real.circleAverage (fun t ↦ bFun (c + t * d)) 0 1 := by
      simpa only [smul_eq_mul] using
        Real.circleAverage_fun_smul (a := (N : ℝ)) (f := fun t ↦ bFun (c + t * d)) (c := 0) (R := 1)
    rw [h4] at h3
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hN0]
    nlinarith [h1.trans (h2.trans h3)]
  refine le_of_tendsto ?_ key
  simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).const_sub (bFun c)

/-- The imaginary part of a vector of `ℂᵐ`. -/
def imPart (z : Cn m) : Rn m := WithLp.toLp 2 fun i ↦ (z i).im

/-- The function `2 maxᵢ b(zᵢ / S)`, which gives the lower bound in (2.3). -/
private def lowerFun (S : ℝ) (z : Cn m) : ℝ := 2 * ‖fun i ↦ bFun (z i / S)‖

private theorem bFun_le_norm (ζ : Fin m → ℂ) (i : Fin m) : bFun (ζ i) ≤ ‖fun i ↦ bFun (ζ i)‖ := by
  have := norm_le_pi_norm (fun i ↦ bFun (ζ i)) i
  rwa [Real.norm_of_nonneg (bFun_nonneg _)] at this

private theorem norm_bFun_le (ζ : Fin m → ℂ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, bFun (ζ i) ≤ B) :
    ‖fun i ↦ bFun (ζ i)‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun i ↦ by
    rw [Real.norm_of_nonneg (bFun_nonneg _)]
    exact h i

private theorem bFun_div_le_log {S : ℝ} (hS : 1 ≤ S) (z : Cn m) (i : Fin m) :
    bFun (z i / S) ≤ Real.log (2 * ‖z‖ + 1) := by
  refine (bFun_le_log _).trans (Real.log_le_log (by positivity) ?_)
  have h1 : ‖z i / (S : ℂ)‖ ≤ ‖z‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hS)]
    exact (div_le_self (norm_nonneg _) hS).trans (PiLp.norm_apply_le z i)
  linarith

private theorem continuous_lowerFun (S : ℝ) : Continuous (lowerFun (m := m) S) :=
  ((continuous_pi fun i ↦
    continuous_bFun.comp ((PiLp.continuous_apply 2 _ i).div_const _)).norm).const_mul 2

/-- `lowerFun` has the sub-mean value property on complex lines. -/
private theorem lowerFun_submean (S : ℝ) (z w : Cn m) :
    lowerFun S z ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, lowerFun S (z + Complex.exp (θ * Complex.I) • w) := by
  set u : Cn m → ℝ := lowerFun S
  have huc : Continuous u := continuous_lowerFun S
  have hu0 : ∀ y, 0 ≤ u y := fun y ↦ mul_nonneg zero_le_two (norm_nonneg _)
  have hline : Continuous fun t : ℂ ↦ u (z + t • w) := huc.comp (by fun_prop)
  have hint : CircleIntegrable (fun t ↦ u (z + t • w)) 0 1 :=
    hline.continuousOn.circleIntegrable zero_le_one
  have havg : Real.circleAverage (fun t ↦ u (z + t • w)) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, u (z + Complex.exp (θ * Complex.I) • w) := by
    simp [Real.circleAverage_def, circleMap]
  rw [← havg]
  have hi : ∀ i, 2 * bFun (z i / S) ≤ Real.circleAverage (fun t ↦ u (z + t • w)) 0 1 := by
    intro i
    have h1 := bFun_le_circleAverage (z i / S) (w i / S)
    have h2 : Real.circleAverage (fun t ↦ (2 : ℝ) * bFun (z i / S + t * (w i / S))) 0 1 =
        2 * Real.circleAverage (fun t ↦ bFun (z i / S + t * (w i / S))) 0 1 := by
      simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := (2 : ℝ))
        (f := fun t ↦ bFun (z i / S + t * (w i / S))) (c := 0) (R := 1)
    refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans (h2 ▸ ?_)
    refine Real.circleAverage_mono ?_ hint fun t _ ↦ ?_
    · have h2c : Continuous fun t : ℂ ↦ (2 : ℝ) * bFun (z i / S + t * (w i / S)) :=
        (continuous_bFun.comp (by fun_prop)).const_smul (2 : ℝ)
      exact h2c.continuousOn.circleIntegrable zero_le_one
    have h3 : z i / S + t * (w i / S) = (z + t • w) i / S := by
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (bFun_le_norm (fun i ↦ (z + t • w) i / (S : ℂ)) i)
      zero_le_two
  have h0 : 0 ≤ Real.circleAverage (fun t ↦ u (z + t • w)) 0 1 := by
    have := Real.circleAverage_mono (c := 0) (R := 1) (circleIntegrable_const 0 0 1) hint
      fun t _ ↦ hu0 (z + t • w)
    rwa [Real.circleAverage_const] at this
  have := norm_bFun_le (fun i ↦ z i / (S : ℂ))
    (B := Real.circleAverage (fun t ↦ u (z + t • w)) 0 1 / 2) (by positivity)
    fun i ↦ by linarith [hi i]
  change 2 * ‖fun i ↦ bFun (z i / S)‖ ≤ _
  linarith

/-- `lowerFun S` vanishes at the real points of the cube of side `2 S`. -/
private theorem lowerFun_toCn {S : ℝ} (hS : 0 < S) {x : Rn m} (hx : ∀ i, |x i| ≤ S) :
    lowerFun S (toCn x) = 0 := by
  have h1 : ‖fun i ↦ bFun (toCn x i / S)‖ ≤ 0 := by
    refine norm_bFun_le _ le_rfl fun i ↦ ?_
    have ht : |x i / S| ≤ 1 := by
      rw [abs_div, abs_of_pos hS, div_le_one hS]
      exact hx i
    have hc : toCn x i / (S : ℂ) = ((x i / S : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]
      rfl
    rw [hc]
    set t := x i / S
    have ht' := abs_le.1 ht
    have hA : halfAxis (t : ℂ) = 1 := by
      have h1 : ‖(t : ℂ) - 1‖ = 1 - t := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [ht'.2])]
        ring
      have h2 : ‖(t : ℂ) + 1‖ = t + 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [ht'.1])]
      rw [halfAxis, h1, h2]
      ring
    have hj : jouk (t : ℂ) = 1 := by
      rw [jouk, hA, one_pow, sub_self, Real.sqrt_zero, add_zero]
    rw [bFun, hj, Real.log_one]
  change 2 * ‖fun i ↦ bFun (toCn x i / S)‖ = 0
  rw [le_antisymm h1 (norm_nonneg _), mul_zero]

/-- `lowerFun S` is at least a multiple of `|Im z|` on every ball. -/
private theorem exists_mul_norm_le_lowerFun {S : ℝ} (hS : 1 ≤ S) (R : ℝ) :
    ∃ c > (0 : ℝ), ∀ z : Cn m, ‖z‖ ≤ R → c * ‖imPart z‖ ≤ lowerFun S z := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  set B := Real.log (2 * |R| + 1)
  set K := S * Real.cosh B with hK
  have hK0 : 0 < K := mul_pos hS0 (Real.cosh_pos _)
  refine ⟨(K * (m + 1))⁻¹, by positivity, fun z hz ↦ ?_⟩
  set b : ℝ := ‖fun i ↦ bFun (z i / S)‖
  have hcomp : ∀ i, ‖imPart z i‖ ≤ K * b := by
    intro i
    set β := bFun (z i / S)
    have hβ0 : 0 ≤ β := bFun_nonneg _
    have hβB : β ≤ B := by
      refine (bFun_div_le_log hS z i).trans (Real.log_le_log (by positivity) ?_)
      linarith [hz.trans (le_abs_self R)]
    have h1 : |(z i).im| / S ≤ Real.sinh β := by
      have := abs_im_le_sinh_bFun (z i / S)
      rwa [Complex.div_ofReal_im, abs_div, abs_of_pos hS0] at this
    have h2 : Real.sinh β ≤ β * Real.cosh B := by
      have h3 : Real.sinh β ≤ β * Real.cosh β := by
        have := Convex.image_sub_le_mul_sub_of_deriv_le (D := Icc 0 β) (f := Real.sinh)
          (convex_Icc _ _) Real.continuous_sinh.continuousOn
          Real.differentiable_sinh.differentiableOn (C := Real.cosh β) (fun x hx ↦ by
            rw [interior_Icc] at hx
            rw [Real.deriv_sinh, Real.cosh_le_cosh, abs_of_pos hx.1, abs_of_nonneg hβ0]
            exact hx.2.le) 0 (left_mem_Icc.2 hβ0) β (right_mem_Icc.2 hβ0) hβ0
        simpa [mul_comm] using this
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ hβ0)
      rwa [Real.cosh_le_cosh, abs_of_nonneg hβ0, abs_of_nonneg (hβ0.trans hβB)]
    have h4 := (div_le_iff₀ hS0).1 (h1.trans h2)
    have h5 : ‖imPart z i‖ = |(z i).im| := Real.norm_eq_abs _
    rw [h5, hK]
    refine h4.trans ?_
    have := mul_le_mul_of_nonneg_right (bFun_le_norm (fun i ↦ z i / (S : ℂ)) i)
      (mul_nonneg (Real.cosh_pos B).le hS0.le)
    linear_combination this
  have h0 : 0 ≤ K * b := mul_nonneg hK0.le (norm_nonneg _)
  have hnorm : ‖imPart z‖ ≤ m * (K * b) := by
    have h1 : ‖imPart z‖ ≤ ∑ i, ‖imPart z i‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    refine h1.trans ((Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_le_iff₀ (by positivity)]
  refine hnorm.trans ?_
  change (m : ℝ) * (K * b) ≤ K * (m + 1) * (2 * b)
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  nlinarith [mul_nonneg hm h0]

/-- The lower bound in (2.3): a function of the Lelong class that vanishes on `M` and is at least
a multiple of `|Im z|` on every ball. -/
theorem exists_isLelong_ge (hM : Bornology.IsBounded M) :
    ∃ u : Cn m → ℝ, IsLelong u ∧ (∀ x ∈ M, u (toCn x) = 0) ∧
      ∀ R : ℝ, ∃ c > (0 : ℝ), ∀ z : Cn m, ‖z‖ ≤ R → c * ‖imPart z‖ ≤ u z := by
  obtain ⟨R₀, hR₀⟩ := hM.exists_norm_le
  set S := max R₀ 1
  have hS1 : 1 ≤ S := le_max_right _ _
  refine ⟨lowerFun S, ⟨(continuous_lowerFun S).upperSemicontinuous, lowerFun_submean S,
    ⟨0, ?_⟩, Real.log 8, fun z ↦ ?_⟩, fun x hx ↦ ?_, exists_mul_norm_le_lowerFun hS1⟩
  · rintro _ ⟨z, rfl⟩
    exact mul_nonneg zero_le_two (norm_nonneg _)
  · have h1 := norm_bFun_le (fun i ↦ z i / (S : ℂ))
      (Real.log_nonneg (by linarith [norm_nonneg z])) (bFun_div_le_log hS1 z)
    have h2 : Real.log ((2 * ‖z‖ + 1) ^ 2) ≤ Real.log (8 * (1 + ‖z‖ ^ 2)) :=
      Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (2 * ‖z‖ - 1)])
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Nat.cast_ofNat] at h2
    change 2 * ‖fun i ↦ bFun (z i / S)‖ ≤ _
    linarith
  · refine lowerFun_toCn (zero_lt_one.trans_le hS1) fun i ↦ ?_
    exact (PiLp.norm_apply_le x i).trans ((hR₀ x hx).trans (le_max_left _ _))

end RealSampling
