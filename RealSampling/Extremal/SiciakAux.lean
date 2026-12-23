/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Equilibrium
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Two lemmas for Siciak's theorem

The truncation of the Taylor series of an entire function of several variables, and the divergence
of the integrals of `(‖w‖² + κ)^{-m}` as `κ → 0`. Both are used for (2.3) of M. Berman and
J. Ortega-Cerdà (MR3805019). See `blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff Real

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ}

/-- The homogeneous part of degree `j` of the Taylor series of `f` at `0`, as a polynomial. -/
private def taylorPart (f : Cn m → ℂ) (j : ℕ) : MvPolynomial (Fin m) ℂ :=
  ∑ r : Fin j → Fin m, MvPolynomial.C ((j.factorial : ℂ)⁻¹ *
    iteratedFDeriv ℂ j f 0 fun i ↦ EuclideanSpace.single (r i) 1) * ∏ i, MvPolynomial.X (r i)

private theorem totalDegree_taylorPart_le (f : Cn m → ℂ) (j : ℕ) :
    (taylorPart f j).totalDegree ≤ j := by
  refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

private theorem eval_taylorPart (f : Cn m → ℂ) (j : ℕ) (z : Cn m) :
    MvPolynomial.eval (fun i ↦ z i) (taylorPart f j) =
      (j.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ j f 0 fun _ ↦ z := by
  have hz : (∑ i, z i • EuclideanSpace.single i (1 : ℂ)) = z := by
    simpa using (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr z
  have h : (iteratedFDeriv ℂ j f 0 fun _ ↦ z) =
      ∑ r : Fin j → Fin m, (∏ i, z (r i)) *
        iteratedFDeriv ℂ j f 0 fun i ↦ EuclideanSpace.single (r i) 1 := by
    conv_lhs => rw [← hz]
    rw [← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  rw [h, taylorPart, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  ring

/-- The Taylor series of an entire function, truncated: the error is geometrically small inside a
sphere on which the function is bounded. -/
theorem exists_mvPolynomial_approx {f : Cn m → ℂ} (hf : Differentiable ℂ f) {R S : ℝ}
    (hR : 0 < R) (hS0 : 0 ≤ S) (hS : ∀ x : Cn m, ‖x‖ = R → ‖f x‖ ≤ S) (N : ℕ) :
    ∃ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ N ∧ ∀ (z : Cn m) (q : ℝ), ‖z‖ ≤ q * R →
      0 < q → q ≤ 1 / 2 → ‖f z - MvPolynomial.eval (fun i ↦ z i) p‖ ≤ 2 * q ^ (N + 1) * S := by
  refine ⟨∑ j ∈ Finset.range (N + 1), taylorPart f j, ?_, fun z q hz hq0 hq ↦ ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
    exact (totalDegree_taylorPart_le f j).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  -- the restriction of `f` to the line through `z`
  set L : ℂ →L[ℂ] Cn m := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  set g : ℂ → ℂ := fun t ↦ f (t • z)
  have hg : Differentiable ℂ g := hf.comp L.differentiable
  have hfs : ContDiff ℂ ∞ f := by
    have : AnalyticOnNhd ℂ f univ :=
      (hf.differentiableOn).analyticOnNhd_of_finiteDimensional isOpen_univ
    exact contDiffOn_univ.1 (this.contDiffOn uniqueDiffOn_univ)
  have hder : ∀ j, iteratedDeriv j g 0 = iteratedFDeriv ℂ j f 0 fun _ ↦ z := by
    intro j
    have h := L.iteratedFDeriv_comp_right hfs 0 (i := j) (by exact_mod_cast le_top)
    rw [iteratedDeriv_eq_iteratedFDeriv, show g = f ∘ L from rfl, h, map_zero,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun _ ↦ one_smul ℂ z)
  set a : ℕ → ℂ := fun j ↦ (j.factorial : ℂ)⁻¹ * iteratedDeriv j g 0 with ha
  have hsum : HasSum a (f z) := by
    have h := Complex.hasSum_taylorSeries_of_entire hg 0 1
    have hg1 : g 1 = f z := congrArg f (one_smul ℂ z)
    rw [hg1] at h
    refine h.congr_fun fun j ↦ ?_
    simp [ha]
  have heval : MvPolynomial.eval (fun i ↦ z i) (∑ j ∈ Finset.range (N + 1), taylorPart f j) =
      ∑ j ∈ Finset.range (N + 1), a j := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_taylorPart, ← hder]
  -- Cauchy's estimates
  have hcoef : ∀ j, 1 ≤ j → ‖a j‖ ≤ q ^ j * S := by
    intro j hj
    rcases eq_or_ne z 0 with h | h
    · have : a j = 0 := by
        have : NeZero j := ⟨by omega⟩
        rw [ha]
        simp only [hder, h]
        rw [(iteratedFDeriv ℂ j f 0).map_coord_zero 0 rfl, mul_zero]
      rw [this, norm_zero]
      exact mul_nonneg (pow_nonneg hq0.le _) hS0
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h
    have hr : 0 < R / ‖z‖ := div_pos hR hz0
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
      (hg.diffContOnCl) (C := S) (c := 0) fun t ht ↦ by
        refine hS _ ?_
        rw [mem_sphere_zero_iff_norm] at ht
        rw [norm_smul, ht, div_mul_cancel₀ _ hz0.ne']
    have h2 : (‖z‖ / R) ^ j ≤ q ^ j :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hR).2 hz) j
    have hj0 : (0 : ℝ) < j.factorial := by positivity
    rw [ha]
    simp only [norm_mul, norm_inv, RCLike.norm_natCast]
    rw [inv_mul_le_iff₀ hj0]
    refine h1.trans ?_
    rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (pow_pos hR j)]
    rw [div_pow, div_le_iff₀ (pow_pos hR j)] at h2
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hj0.le hS0)
    nlinarith
  have htail : HasSum (fun j ↦ a (j + (N + 1))) (f z - ∑ j ∈ Finset.range (N + 1), a j) :=
    (hasSum_nat_add_iff' (N + 1)).2 hsum
  have hgeo : HasSum (fun j ↦ q ^ (j + (N + 1)) * S) (q ^ (N + 1) * (1 - q)⁻¹ * S) := by
    have := ((hasSum_geometric_of_lt_one hq0.le (by linarith)).mul_left (q ^ (N + 1))).mul_right S
    refine this.congr_fun fun j ↦ ?_
    rw [pow_add, mul_comm (q ^ j)]
  rw [heval, ← htail.tsum_eq]
  refine (tsum_of_norm_bounded hgeo fun j ↦ hcoef _ (by omega)).trans ?_
  have h1 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0.le (N + 1))
  have := mul_le_mul_of_nonneg_right this hS0
  linarith

/-- The integrals of `(‖w‖² + κ)^{-m}` on a ball of `ℂᵐ` tend to infinity as `κ → 0`. -/
theorem exists_le_integral_inv_pow (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ A ≤ ∫ w in ball (0 : Cn m) r, ((‖w‖ ^ 2 + κ) ^ m)⁻¹ := by
  have : NeZero m := ⟨by omega⟩
  have hfr : Module.finrank ℝ (Cn m) = 2 * m := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Cn m), Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  set V : ℝ := volume.real (ball (0 : Cn m) 1) with hV
  have hV0 : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hvol : ∀ s : ℝ, 0 < s → volume.real (ball (0 : Cn m) s) = s ^ (2 * m) * V := by
    intro s hs
    rw [hV, measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume _ hs,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le _), hfr]
  -- the sum over `N` dyadic annuli
  set c : ℝ := V * (1 - (2 ^ (2 * m))⁻¹) / 2 ^ m with hc
  have hc0 : 0 < c := by
    have : (1 : ℝ) < 2 ^ (2 * m) := one_lt_pow₀ one_lt_two (by omega)
    have := inv_lt_one_of_one_lt₀ this
    have : 0 < 1 - ((2 : ℝ) ^ (2 * m))⁻¹ := by linarith
    positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, A ≤ N * c ∧ (r / 2 ^ N) ^ 2 < 1 := by
    have h1 : ∀ᶠ N : ℕ in atTop, A ≤ N * c :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hc0).eventually_ge_atTop A
    have h2 : Tendsto (fun N : ℕ ↦ (r / 2 ^ N) ^ 2) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num)
        (by norm_num)).const_mul r).pow 2
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      refine this.congr fun N ↦ ?_
      rw [div_pow, one_pow, mul_one_div]
    exact (h1.and (h2.eventually_lt_const one_pos)).exists
  set κ : ℝ := (r / 2 ^ N) ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ, hκ0, hN.2, hN.1.trans ?_⟩
  set F : Cn m → ℝ := fun w ↦ ((‖w‖ ^ 2 + κ) ^ m)⁻¹
  have hFc : Continuous F :=
    (((continuous_norm.pow 2).add continuous_const).pow m).inv₀ fun w ↦
      (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hκ0) m).ne'
  have hFi : ∀ s : ℝ, IntegrableOn F (ball 0 s) := fun s ↦
    (hFc.continuousOn.integrableOn_compact (isCompact_closedBall 0 s)).mono_set
      ball_subset_closedBall
  have hF0 : ∀ w, 0 ≤ F w := fun w ↦
    inv_nonneg.2 (pow_nonneg (add_nonneg (sq_nonneg _) hκ0.le) _)
  have key : ∀ n ≤ N, n * c ≤ (∫ w in ball (0 : Cn m) r, F w) -
      ∫ w in ball (0 : Cn m) (r / 2 ^ n), F w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      set s := r / 2 ^ n with hs
      have hs0 : 0 < s := by positivity
      have hs2 : r / 2 ^ (n + 1) = s / 2 := by rw [hs, pow_succ, div_div]
      have hsub : ball (0 : Cn m) (s / 2) ⊆ ball 0 s := ball_subset_ball (by linarith)
      have hann : c ≤ ∫ w in ball (0 : Cn m) s \ ball 0 (s / 2), F w := by
        have hle : ∀ w ∈ ball (0 : Cn m) s \ ball 0 (s / 2), ((2 * s ^ 2) ^ m)⁻¹ ≤ F w := by
          intro w hw
          have hws := mem_ball_zero_iff.1 hw.1
          have hκs : κ ≤ s ^ 2 := by
            rw [hκ, hs]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            exact div_le_div_of_nonneg_left hr.le (by positivity)
              (pow_le_pow_right₀ one_le_two (by omega))
          refine inv_anti₀ (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hκ0) m)
            (pow_le_pow_left₀ (by positivity) ?_ m)
          have := pow_le_pow_left₀ (norm_nonneg w) hws.le 2
          linarith
        have h1 := setIntegral_ge_of_const_le_real (measurableSet_ball.diff measurableSet_ball)
          ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne hle
          ((hFi s).mono_set sdiff_subset)
        rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne, hvol s hs0,
          hvol (s / 2) (half_pos hs0)] at h1
        refine le_trans (le_of_eq ?_) h1
        have h2 : s ^ (2 * m) = (s ^ 2) ^ m := pow_mul _ _ _
        rw [hc, div_pow s 2, mul_pow, h2]
        field_simp
      rw [setIntegral_sdiff measurableSet_ball (hFi s) hsub] at hann
      have := ih (by omega)
      rw [hs2, Nat.cast_succ]
      linarith
  have h1 := key N le_rfl
  have h2 : 0 ≤ ∫ w in ball (0 : Cn m) (r / 2 ^ N), F w := integral_nonneg hF0
  linarith

end RealSampling
