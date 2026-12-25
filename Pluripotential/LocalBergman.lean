/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Bergman

/-!
# Local estimates for holomorphic functions with a smooth plurisubharmonic weight

Let `F` be holomorphic on the ball `B(z, r)` of `ℂⁿ` and let `χ` be a smooth weight. The value
`|F(z)|² e^{-kχ(z)}` is bounded by the integral of `|F|² e^{-kχ}` on a smaller ball `B(z, ρ)`:

* `exists_sq_norm_mul_exp_le`: with the constant `C kⁿ`, uniformly for `z` in a compact set;
* `eventually_sq_norm_mul_exp_le`: with the constant `kⁿ (maDensity χ z / n! + δ)` for large `k`.

These are the estimates of `Pluripotential.Bergman` for functions that are not defined on the whole
space. See `blueprint/M18_Varieties.md`, section 6.1.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-- The sub-mean value property of `‖F‖²` on the circle through `w`, if `F` is holomorphic on the
disc `{ζ • w : ‖ζ‖ < 1}`. -/
private lemma sq_norm_le_circle_integral {F : Cn n → ℂ} {w : Cn n}
    (hd : DiffContOnCl ℂ (fun ζ : ℂ ↦ F (ζ • w)) (ball 0 1)) :
    ‖F 0‖ ^ 2 ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F (Complex.exp (θ * Complex.I) • w)‖ ^ 2 := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h1 : DiffContOnCl ℂ (fun ζ : ℂ ↦ F (ζ • w) ^ 2) (ball 0 |1|) := by
    rw [abs_one]
    exact ⟨hd.differentiableOn.pow 2, hd.continuousOn.pow 2⟩
  have h := h1.circleAverage
  rw [Real.circleAverage_def] at h
  have h' := congrArg norm h
  simp only [circleMap_zero, Complex.ofReal_one, one_mul, zero_smul,
    norm_smul, norm_inv, Real.norm_of_nonneg hπ, norm_pow] at h'
  rw [← h']
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hπ)
  refine (intervalIntegral.norm_integral_le_integral_norm hπ).trans_eq ?_
  simp only [norm_pow]

/-- The sub-mean value property of `‖F‖²` on the circles, for a function that is holomorphic on the
discs `{ζ • w : ‖ζ‖ < 1}`, `‖w‖ < ρ`, integrated against a weight which is invariant under the
rotations `w ↦ e^{iθ} w`. -/
private lemma sq_norm_mul_le_integral_of_diffContOnCl {F : Cn n → ℂ} (hF : Continuous F) {ρ : ℝ}
    (hd : ∀ w, ‖w‖ < ρ → DiffContOnCl ℂ (fun ζ : ℂ ↦ F (ζ • w)) (ball 0 1)) {g : Cn n → ℝ}
    (hg : Continuous g) (hg0 : ∀ w, 0 ≤ g w)
    (hinv : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ w, g (ζ • w) = g w) :
    ‖F 0‖ ^ 2 * ∫ w in ball 0 ρ, g w ≤ ∫ w in ball 0 ρ, ‖F w‖ ^ 2 * g w := by
  set I := ∫ w in ball 0 ρ, ‖F w‖ ^ 2 * g w
  set c : ℝ → ℂ := fun θ ↦ Complex.exp (θ * Complex.I)
  have hc1 (θ : ℝ) : ‖c θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hcc : Continuous c := by fun_prop
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hball {f : Cn n → ℝ} (hf : Continuous f) : IntegrableOn f (ball 0 ρ) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall
  -- the integral does not change under the rotations
  have hrot (θ : ℝ) : ∫ w in ball 0 ρ, ‖F (c θ • w)‖ ^ 2 * g w = I := by
    have h0 : c θ ≠ 0 := Complex.exp_ne_zero _
    let A : Cn n ≃ₗᵢ[ℝ] Cn n :=
      { (LinearEquiv.smulOfNeZero ℂ (Cn n) (c θ) h0).restrictScalars ℝ with
        norm_map' := fun w ↦ by
          change ‖c θ • w‖ = ‖w‖
          rw [norm_smul, hc1, one_mul] }
    have hA (w : Cn n) : A w = c θ • w := rfl
    have hpre : A ⁻¹' ball 0 ρ = ball 0 ρ := by
      ext w
      simp
    have h := A.measurePreserving.setIntegral_preimage_emb
      A.toHomeomorph.measurableEmbedding (fun w ↦ ‖F w‖ ^ 2 * g w) (ball 0 ρ)
    rw [hpre] at h
    simp only [hA, hinv _ (hc1 θ)] at h
    exact h
  have hjoint : Continuous fun q : ℝ × Cn n ↦ ‖F (c q.1 • q.2)‖ ^ 2 * g q.2 := by fun_prop
  have h1 : ∫ w in ball 0 ρ, ‖F 0‖ ^ 2 * g w ≤ ∫ w in ball 0 ρ,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F (c θ • w)‖ ^ 2 * g w := by
    refine setIntegral_mono_on (hball (by fun_prop)) (hball ?_) measurableSet_ball fun w hw ↦ ?_
    · refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      exact hjoint.comp continuous_swap
    · rw [intervalIntegral.integral_mul_const, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (sq_norm_le_circle_integral (hd w (mem_ball_zero_iff.1 hw)))
        (hg0 w)
  have hswap : ∫ w in ball 0 ρ, ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F (c θ • w)‖ ^ 2 * g w =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ w in ball 0 ρ, ‖F (c θ • w)‖ ^ 2 * g w := by
    refine (MeasureTheory.intervalIntegral_integral_swap ?_).symm
    rw [uIoc_of_le hπ, Measure.prod_restrict]
    exact (hjoint.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall (0 : Cn n) ρ))).mono_set
      (prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  rw [integral_const_mul, integral_const_mul, hswap] at h1
  simp only [hrot, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  rwa [inv_mul_cancel_left₀ (by positivity)] at h1

/-- A continuous function on a closed ball has a continuous extension: compose with the radial
projection. -/
private lemma exists_continuous_eqOn_closedBall {F : Cn n → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousOn F (closedBall 0 ρ)) :
    ∃ G : Cn n → ℂ, Continuous G ∧ EqOn G F (closedBall 0 ρ) := by
  have hm (w : Cn n) : 0 < max ρ ‖w‖ := lt_max_of_lt_left hρ
  refine ⟨fun w ↦ F ((ρ / max ρ ‖w‖) • w), hF.comp_continuous ?_ fun w ↦ ?_, fun w hw ↦ ?_⟩
  · exact (continuous_const.div (by fun_prop) fun w ↦ (hm w).ne').smul continuous_id
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hρ (hm w)).le,
      div_mul_eq_mul_div, div_le_iff₀ (hm w)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le
  · rw [mem_closedBall_zero_iff] at hw
    simp only [max_eq_left hw, div_self hρ.ne', one_smul]

/-- The sub-mean value property of `‖F‖²` for a function that is continuous on a closed ball and
holomorphic on the discs in the ball with centre `0`, integrated on the ball against a weight which
is invariant under the rotations `w ↦ e^{iθ} w`. -/
theorem sq_norm_mul_le_setIntegral {F : Cn n → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousOn F (closedBall 0 ρ))
    (hd : ∀ w, ‖w‖ < ρ → DifferentiableOn ℂ (fun ζ : ℂ ↦ F (ζ • w)) (ball 0 1)) {g : Cn n → ℝ}
    (hg : Continuous g) (hg0 : ∀ w, 0 ≤ g w)
    (hinv : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ w, g (ζ • w) = g w) :
    ‖F 0‖ ^ 2 * ∫ w in ball 0 ρ, g w ≤ ∫ w in ball 0 ρ, ‖F w‖ ^ 2 * g w := by
  obtain ⟨G, hG, hGF⟩ := exists_continuous_eqOn_closedBall hρ hF
  have h := sq_norm_mul_le_integral_of_diffContOnCl hG (ρ := ρ) (fun w hw ↦ ?_) hg hg0 hinv
  · rw [hGF (mem_closedBall_self hρ.le)] at h
    refine h.trans_eq (setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_)
    simp only [hGF (ball_subset_closedBall hw)]
  · refine ⟨(hd w hw).congr fun ζ hζ ↦ hGF ?_, by fun_prop⟩
    rw [mem_ball_zero_iff] at hζ
    rw [mem_closedBall_zero_iff, norm_smul]
    nlinarith [norm_nonneg ζ, norm_nonneg w]

/-- The square of the modulus of `a e^{-kq/2}`. -/
private lemma sq_norm_mul_cexp (a q : ℂ) (k : ℕ) :
    ‖a * Complex.exp (-(k / 2 : ℂ) * q)‖ ^ 2 = ‖a‖ ^ 2 * Real.exp (-(k * q.re)) := by
  have h : (-(k / 2 : ℂ) * q).re = -(k * q.re) / 2 := by
    have hc : (-(k / 2 : ℂ)) = ((-(k / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.re_ofReal_mul]
    ring
  rw [norm_mul, mul_pow, Complex.norm_exp, h, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- If `‖G w‖² = ‖F (z + w)‖² e^{-k L w}` and `χ (z + w) ≤ χ z + L w + Φ w`, then the integral of
`‖G‖² e^{-kΦ}` is at most `e^{kχ z}` times that of `‖F‖² e^{-kχ}` on the ball of centre `z`. -/
private lemma setIntegral_sq_norm_mul_exp_le {χ Φ L : Cn n → ℝ} (hχ : Continuous χ)
    (hΦc : Continuous Φ) {F G : Cn n → ℂ} {z : Cn n} {ρ : ℝ} {k : ℕ}
    (hFz : ContinuousOn (fun w ↦ F (z + w)) (closedBall 0 ρ))
    (hGc : ContinuousOn G (closedBall 0 ρ))
    (hGsq : ∀ w, ‖G w‖ ^ 2 = ‖F (z + w)‖ ^ 2 * Real.exp (-(k * L w)))
    (hTaylor : ∀ w : Cn n, ‖w‖ < ρ → χ (z + w) ≤ χ z + (L w + Φ w)) :
    ∫ w in ball 0 ρ, ‖G w‖ ^ 2 * Real.exp (-(k * Φ w)) ≤
      Real.exp (k * χ z) * ∫ w in ball z ρ, ‖F w‖ ^ 2 * Real.exp (-(k * χ w)) := by
  have hgc : Continuous fun w ↦ Real.exp (-(k * Φ w)) := by fun_prop
  set f : Cn n → ℝ := fun w ↦ ‖F w‖ ^ 2 * Real.exp (-(k * χ w)) with hf
  have hfz : ContinuousOn (fun w ↦ f (z + w)) (closedBall 0 ρ) :=
    (hFz.norm.pow 2).mul (by fun_prop)
  have hshift : ∫ w in ball 0 ρ, f (z + w) = ∫ w in ball z ρ, f w := by
    have h := (measurePreserving_add_left (volume : Measure (Cn n)) z).setIntegral_preimage_emb
      (measurableEmbedding_addLeft z) f (ball z ρ)
    rwa [preimage_add_ball, sub_self] at h
  change _ ≤ _ * ∫ w in ball z ρ, f w
  rw [← hshift, ← integral_const_mul]
  refine setIntegral_mono_on
    ((((hGc.norm.pow 2).mul hgc.continuousOn).integrableOn_compact
      (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall)
    (((hfz.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall).const_mul _) measurableSet_ball fun w hw ↦ ?_
  rw [hGsq, hf]
  beta_reduce
  rw [mul_left_comm (Real.exp (k * χ z)), mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (hTaylor w (mem_ball_zero_iff.1 hw))
    (Nat.cast_nonneg (α := ℝ) k)
  linarith

/-- The pointwise bound for a holomorphic function `F` that follows from a bound
`χ (z + w) ≤ χ z + Re (ℓ w + Q w) + Φ w` near `z`, where `ℓ` is linear, `Q` is holomorphic of
degree two and `Φ` is invariant under rotations and homogeneous of degree two: apply the sub-mean
value property to `F (z + w) e^{-k (ℓ w + Q w) / 2}`. -/
private lemma sq_norm_mul_exp_le {χ : Cn n → ℝ} (hχ : Continuous χ) {Φ : Cn n → ℝ}
    (hΦc : Continuous Φ) (hΦsmul : ∀ (a : ℂ) w, Φ (a • w) = ‖a‖ ^ 2 * Φ w) (ℓ : Cn n →L[ℂ] ℂ)
    {Q : Cn n → ℂ} (hQc : Continuous Q) (hQsmul : ∀ (a : ℂ) w, Q (a • w) = a ^ 2 * Q w)
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ < r) {z : Cn n}
    (hTaylor : ∀ w : Cn n, ‖w‖ < ρ → χ (z + w) ≤ χ z + ((ℓ w + Q w).re + Φ w)) (k : ℕ)
    {F : Cn n → ℂ} (hF : DifferentiableOn ℂ F (ball z r)) :
    ‖F z‖ ^ 2 * Real.exp (-(k * χ z)) ≤
      (∫ w in ball (0 : Cn n) ρ, Real.exp (-(k * Φ w)))⁻¹ *
        ∫ w in ball z ρ, ‖F w‖ ^ 2 * Real.exp (-(k * χ w)) := by
  have hmaps : MapsTo (fun w ↦ z + w) (closedBall 0 ρ) (ball z r) := fun w hw ↦ by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball, dist_self_add_left]
    exact hw.trans_lt hr
  have hFz : ContinuousOn (fun w ↦ F (z + w)) (closedBall 0 ρ) :=
    hF.continuousOn.comp (by fun_prop) hmaps
  set G : Cn n → ℂ := fun w ↦ F (z + w) * Complex.exp (-(k / 2 : ℂ) * (ℓ w + Q w)) with hG
  have hGsq (w : Cn n) :
      ‖G w‖ ^ 2 = ‖F (z + w)‖ ^ 2 * Real.exp (-(k * (ℓ w + Q w).re)) := sq_norm_mul_cexp _ _ k
  have hGc : ContinuousOn G (closedBall 0 ρ) := hFz.mul (by fun_prop)
  have hGd (w : Cn n) (hw : ‖w‖ < ρ) :
      DifferentiableOn ℂ (fun ζ : ℂ ↦ G (ζ • w)) (ball 0 1) := by
    simp only [hG, map_smul, hQsmul]
    refine DifferentiableOn.fun_mul ?_ (by fun_prop)
    refine hF.comp (t := ball z r) (f := fun ζ : ℂ ↦ z + ζ • w) (by fun_prop) fun ζ hζ ↦ ?_
    refine hmaps (mem_closedBall_zero_iff.2 ?_)
    rw [mem_ball_zero_iff] at hζ
    rw [norm_smul]
    nlinarith [norm_nonneg ζ, norm_nonneg w]
  have hgc : Continuous fun w ↦ Real.exp (-(k * Φ w)) := by fun_prop
  have hmain := sq_norm_mul_le_setIntegral hρ hGc hGd hgc (fun _ ↦ (Real.exp_pos _).le)
    (fun a ha w ↦ by rw [hΦsmul, ha, one_pow, one_mul])
  have hG0 : ‖G 0‖ ^ 2 = ‖F z‖ ^ 2 := by
    have hQ0 : Q 0 = 0 := by simpa using hQsmul 0 0
    rw [hGsq, hQ0]
    simp
  rw [hG0] at hmain
  have hbound := setIntegral_sq_norm_mul_exp_le hχ hΦc hFz hGc (L := fun w ↦ (ℓ w + Q w).re)
    hGsq hTaylor
  have h := hmain.trans hbound
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
    div_mul_eq_mul_div, le_div_iff₀ (setIntegral_exp_neg_pos hΦc hρ k),
    mul_comm (∫ w in ball z ρ, ‖F w‖ ^ 2 * Real.exp (-(k * χ w)))]
  exact h

/-- A lower bound for a Gaussian integral on a ball. -/
private lemma exists_le_setIntegral_exp_neg (M : ℝ) (hM : 0 ≤ M) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, 1 ≤ k →
      a * ((k : ℝ) ^ n)⁻¹ ≤ ∫ w in ball (0 : Cn n) ρ, Real.exp (-(k * (M * ‖w‖ ^ 2))) := by
  set V : ℝ := volume.real (ball (0 : Cn n) 1) with hV
  have hV0 : 0 < V := by
    rw [hV, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨Real.exp (-(M * ρ ^ 2)) * (ρ ^ (2 * n) * V), by positivity, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set s : ℝ := ρ * (Real.sqrt k)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hsρ : s ≤ ρ := mul_le_of_le_one_right hρ.le (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk1))
  have hs2 : s ^ 2 = ρ ^ 2 * (k : ℝ)⁻¹ := by
    rw [hs, mul_pow, inv_pow, Real.sq_sqrt hk0.le]
  have hvol : volume.real (ball (0 : Cn n) s) = ρ ^ (2 * n) * ((k : ℝ) ^ n)⁻¹ * V := by
    rw [hV, measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume 0 hs0,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs0.le _),
      finrank_real_Cn, pow_mul, hs2, mul_pow, ← pow_mul, inv_pow]
  have hcont : Continuous fun w : Cn n ↦ Real.exp (-(k * (M * ‖w‖ ^ 2))) := by fun_prop
  have hint : IntegrableOn (fun w : Cn n ↦ Real.exp (-(k * (M * ‖w‖ ^ 2)))) (ball 0 ρ) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall
  calc _ = ∫ _ in ball (0 : Cn n) s, Real.exp (-(M * ρ ^ 2)) := by
        rw [setIntegral_const, hvol, smul_eq_mul]
        ring
    _ ≤ ∫ w in ball (0 : Cn n) s, Real.exp (-(k * (M * ‖w‖ ^ 2))) := by
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          (hint.mono_set (ball_subset_ball hsρ)) measurableSet_ball fun w hw ↦ ?_
        rw [mem_ball_zero_iff] at hw
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have h1 : ‖w‖ ^ 2 ≤ ρ ^ 2 * (k : ℝ)⁻¹ := hs2 ▸ pow_le_pow_left₀ (norm_nonneg w) hw.le 2
        calc k * (M * ‖w‖ ^ 2) ≤ k * (M * (ρ ^ 2 * (k : ℝ)⁻¹)) := by gcongr
          _ = M * ρ ^ 2 := by field_simp
    _ ≤ _ := setIntegral_mono_set hint (.of_forall fun w ↦ (Real.exp_pos _).le)
        (ball_subset_ball hsρ).eventuallySubset

/-- **The local upper bound**, uniform for the centre of the ball in a compact set: `F` is
holomorphic on `B(z, r)` and the integral is on a smaller ball `B(z, ρ)`. -/
theorem exists_sq_norm_mul_exp_le {χ : Cn n → ℝ} (hχ : ContDiff ℝ ∞ χ) {S : Set (Cn n)}
    (hS : IsCompact S) {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ z ∈ S, ∀ F : Cn n → ℂ, DifferentiableOn ℂ F (ball z r) →
      ‖F z‖ ^ 2 * Real.exp (-(k * χ z)) ≤
        C * (k : ℝ) ^ n * ∫ w in ball z ρ, ‖F w‖ ^ 2 * Real.exp (-(k * χ w)) := by
  obtain ⟨M, hM0, hM⟩ := exists_le_add_fderiv_add_sq hχ hS
  set s : ℝ := min ρ 1
  have hs : 0 < s := lt_min hρ one_pos
  obtain ⟨a, ha, haI⟩ := exists_le_setIntegral_exp_neg (n := n) M hM0 hs
  refine ⟨a⁻¹, inv_pos.2 ha, fun k hk z hz F hF ↦ ?_⟩
  have h := sq_norm_mul_exp_le hχ.continuous (Φ := fun w ↦ M * ‖w‖ ^ 2) (by fun_prop)
    (fun a w ↦ by rw [norm_smul]; ring) (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ χ z))
    (Q := fun _ ↦ 0) continuous_const (fun _ _ ↦ by simp) hs ((min_le_left _ _).trans_lt hr)
    (z := z) (fun w hw ↦ ?_) k hF
  · have h0 : ContinuousOn (fun w ↦ ‖F w‖ ^ 2 * Real.exp (-(k * χ w))) (closedBall z ρ) := by
      have := hχ.continuous
      exact ((hF.continuousOn.mono (closedBall_subset_ball hr)).norm.pow 2).mul (by fun_prop)
    have h1 : ∫ w in ball z s, ‖F w‖ ^ 2 * Real.exp (-(k * χ w)) ≤
        ∫ w in ball z ρ, ‖F w‖ ^ 2 * Real.exp (-(k * χ w)) :=
      setIntegral_mono_set
        ((h0.integrableOn_compact (isCompact_closedBall z ρ)).mono_set ball_subset_closedBall)
        (.of_forall fun w ↦ by positivity) (ball_subset_ball (min_le_left _ _)).eventuallySubset
    refine h.trans (mul_le_mul ?_ h1 (integral_nonneg fun w ↦ by positivity) (by positivity))
    rw [← inv_inv ((k : ℝ) ^ n), ← mul_inv]
    exact inv_anti₀ (by positivity) (haI k hk)
  · have h1 : (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ χ z) w).re = fderiv ℝ χ z w := by
      simp [StrongDual.extendRCLike_apply]
    rw [add_zero, h1, ← add_assoc]
    exact hM z hz w (hw.le.trans (min_le_right _ _))

/-- A strict upper bound of `det H / πⁿ` holds also for `H + η` with a small `η > 0`. -/
private lemma exists_pos_det_add_smul_lt (H : Matrix (Fin n) (Fin n) ℂ) {b : ℝ}
    (h : (Real.pi ^ n)⁻¹ * H.det.re < b) :
    ∃ η > (0 : ℝ), (Real.pi ^ n)⁻¹ * (H + (η : ℂ) • 1).det.re < b := by
  have hcont : Continuous fun η : ℝ ↦ (Real.pi ^ n)⁻¹ * (H + (η : ℂ) • 1).det.re :=
    continuous_const.mul (Complex.continuous_re.comp (Continuous.matrix_det (by fun_prop)))
  have h0 : (Real.pi ^ n)⁻¹ * (H + ((0 : ℝ) : ℂ) • 1).det.re < b := by
    rwa [Complex.ofReal_zero, zero_smul, add_zero]
  have h' := (hcont.tendsto 0).eventually_lt_const h0
  obtain ⟨η, h1, h2⟩ := ((h'.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  exact ⟨η, h2, h1⟩

/-- **The local upper bound with the sharp constant** (Berman): `F` is holomorphic on `B(z, r)` and
the integral is on a smaller ball `B(z, ρ)`. -/
theorem eventually_sq_norm_mul_exp_le {χ : Cn n → ℝ} (hχ : IsSmoothPsh χ) (z : Cn n) {ρ r : ℝ}
    (hρ : 0 < ρ) (hr : ρ < r) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ F : Cn n → ℂ, DifferentiableOn ℂ F (ball z r) →
      ‖F z‖ ^ 2 * Real.exp (-(k * χ z)) ≤ (maDensity χ z / n.factorial + δ) * (k : ℝ) ^ n *
        ∫ w in ball z ρ, ‖F w‖ ^ 2 * Real.exp (-(k * χ w)) := by
  have hχc : ContDiff ℝ ∞ χ := hχ.contDiff
  set H := complexHessian χ z
  have hma : maDensity χ z / n.factorial = (Real.pi ^ n)⁻¹ * H.det.re := by
    rw [maDensity]
    field_simp
    rfl
  -- the perturbation `η` of the Hessian
  obtain ⟨η, hη, hηδ⟩ := exists_pos_det_add_smul_lt H (b := maDensity χ z / n.factorial + δ)
    (hma ▸ lt_add_of_pos_right _ hδ)
  set Hη := H + (η : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hHηpos : Hη.PosDef :=
    Matrix.PosDef.posSemidef_add (hχ.posSemidef z) (Matrix.PosDef.one.smul (by exact_mod_cast hη))
  have hΦc := continuous_hermForm Hη
  -- the Gaussian integral
  have hgauss : ∫ w : Cn n, Real.exp (-hermForm Hη w) = Real.pi ^ n / Hη.det.re :=
    integral_exp_neg_hermitian hHηpos
  have hdet : 0 < Hη.det.re := (Complex.pos_iff.1 hHηpos.det_pos).1
  have hgi : Integrable fun w : Cn n ↦ Real.exp (-hermForm Hη w) := by
    by_contra h
    rw [integral_undef h] at hgauss
    exact (div_pos (pow_pos Real.pi_pos n) hdet).ne hgauss
  -- the bound for the functions `F`
  obtain ⟨ρ', hρ', ℓ, Q, hQc, hQsmul, hTaylor⟩ := exists_taylor_hermForm hχc z hη
  set s := min ρ ρ'
  have hs : 0 < s := lt_min hρ hρ'
  set J : ℕ → ℝ := fun k ↦ ∫ w in ball (0 : Cn n) s, Real.exp (-(k * hermForm Hη w))
  have hJ0 (k : ℕ) : 0 < J k := setIntegral_exp_neg_pos hΦc hs k
  have hscale : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ n * J k) atTop (𝓝 (Real.pi ^ n / Hη.det.re)) :=
    hgauss ▸ tendsto_pow_mul_setIntegral_exp_neg (hermForm_smul Hη) hgi hs
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ n * J k)⁻¹) atTop
      (𝓝 ((Real.pi ^ n)⁻¹ * Hη.det.re)) := by
    have h := hscale.inv₀ (div_pos (pow_pos Real.pi_pos n) hdet).ne'
    rwa [inv_div, div_eq_inv_mul] at h
  filter_upwards [hlim.eventually_le_const hηδ, eventually_gt_atTop 0] with k h1 hk F hF
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h := sq_norm_mul_exp_le hχc.continuous hΦc (hermForm_smul Hη) ℓ hQc hQsmul hs
    ((min_le_left _ _).trans_lt hr) (fun w hw ↦ hTaylor w (hw.trans_le (min_le_right _ _))) k hF
  have h0 : ContinuousOn (fun w ↦ ‖F w‖ ^ 2 * Real.exp (-(k * χ w))) (closedBall z ρ) := by
    have := hχc.continuous
    exact ((hF.continuousOn.mono (closedBall_subset_ball hr)).norm.pow 2).mul (by fun_prop)
  have h2 : ∫ w in ball z s, ‖F w‖ ^ 2 * Real.exp (-(k * χ w)) ≤
      ∫ w in ball z ρ, ‖F w‖ ^ 2 * Real.exp (-(k * χ w)) :=
    setIntegral_mono_set
      ((h0.integrableOn_compact (isCompact_closedBall z ρ)).mono_set ball_subset_closedBall)
      (.of_forall fun w ↦ by positivity) (ball_subset_ball (min_le_left _ _)).eventuallySubset
  have h3 : (J k)⁻¹ ≤ (maDensity χ z / n.factorial + δ) * (k : ℝ) ^ n := by
    rw [mul_inv, inv_mul_le_iff₀ (by positivity)] at h1
    exact h1.trans_eq (mul_comm _ _)
  refine h.trans (mul_le_mul h3 h2 (integral_nonneg fun w ↦ by positivity) ?_)
  exact (inv_pos.2 (hJ0 k)).le.trans h3

end Pluripotential
