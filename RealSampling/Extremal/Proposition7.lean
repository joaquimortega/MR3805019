/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Tube.Complexification
public import RealSampling.Extremal.LowerBound
public import RealSampling.Extremal.HalfDisc
public import RealSampling.Extremal.Siciak

/-!
# Proposition 7: the extremal function near `M`

The estimates (2.3) of Proposition 7 of M. Berman and J. Ortega-Cerdà (MR3805019): the extremal
function of `M` is comparable to `|Im z|` in a tube around `M` in its complexification
(`proposition7`). The lower bound is `exists_isLelong_ge`. For the upper bound, the functions of
the Lelong class are uniformly bounded near `M` by Siciak's theorem and the Bernstein–Walsh
inequality in the charts, and the maximum principle in one variable, on complex lines in the
charts, gives the linear bound. See `blueprint/M13_Extremal.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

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
def coeffPart (f : ℂ →+ ℝ) (p : MvPolynomial (Fin m) ℂ) : MvPolynomial (Fin m) ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (f (p.coeff d))

/-- The coefficients of `coeffPart f p` are the images of those of `p`. -/
theorem coeff_coeffPart (f : ℂ →+ ℝ) (p : MvPolynomial (Fin m) ℂ) (d : Fin m →₀ ℕ) :
    (coeffPart f p).coeff d = f (p.coeff d) := by
  classical
  rw [coeffPart, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

/-- Applying `f` to the coefficients does not increase the degree. -/
theorem totalDegree_coeffPart_le (f : ℂ →+ ℝ) (p : MvPolynomial (Fin m) ℂ) :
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

/-- At a real point the value of `coeffPart f p` is the image by `f` of that of `p`. -/
theorem eval_coeffPart (f : ℂ →L[ℝ] ℝ) (p : MvPolynomial (Fin m) ℂ) (x : Rn m) :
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
  refine ⟨θ, hθ0, hθ1, fun ρ hρ _ ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := H ρ hρ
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

/-- The points of the complex line `ζ ↦ x + i ζ τ y` with `‖ζ‖ ≤ 1` are in the polydisc. -/
private theorem norm_apply_line_le {x y : Rn n} {τ r : ℝ} (hτ : 0 ≤ τ) (hx : ∀ i, |x i| ≤ r / 4)
    (hy : ∀ i, τ * |y i| ≤ r / 2) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (i : Fin n) :
    ‖(toCn x + (ζ * τ) • toCn y) i‖ ≤ 3 / 4 * r := by
  have h1 : ‖(x i : ℂ)‖ ≤ r / 4 := by
    rw [Complex.norm_real]
    exact hx i
  have h2 : ‖ζ * τ * (y i : ℂ)‖ ≤ r / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hτ,
      Real.norm_eq_abs, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hτ (abs_nonneg _)) hζ).trans (hy i)
  change ‖(x i : ℂ) + ζ * τ * (y i : ℂ)‖ ≤ _
  exact (norm_add_le _ _).trans (by linarith)

/-- A function of the Lelong class composed with a holomorphic chart has the sub-mean value
property on the discs of a complex line. -/
private theorem IsLelong.submean_comp_line {u : Cn m → ℝ} (hu : IsLelong u) {G : Cn n → Cn m}
    {ρ : ℝ} (hG : AnalyticOnNhd ℂ G (polydisc n ρ)) {a b : Cn n}
    (hmem : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ i, ‖(a + ζ • b) i‖ < ρ) :
    ∀ c ∈ ball (0 : ℂ) 1, ∀ r > (0 : ℝ), closedBall c r ⊆ ball 0 1 →
      u (G (a + c • b)) ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, u (G (a + (c + r * Complex.exp (θ * Complex.I)) • b)) := by
  intro c _ r hr hcr
  set O : Set (Cn n) := ⋂ i, {q | ‖q i‖ < ρ}
  have hO : IsOpen O := isOpen_iInter_of_finite fun i ↦
    isOpen_lt (PiLp.continuous_apply 2 _ i).norm continuous_const
  have hOG : ∀ q ∈ O, AnalyticAt ℂ G q := fun q hq ↦ hG q fun i ↦ (mem_iInter.1 hq i).le
  have hline : ∀ t : ℂ, a + c • b + t • (r : ℂ) • b = a + (c + r * t) • b := by
    intro t
    rw [add_assoc, smul_smul, ← add_smul, mul_comm t]
  have h1 := hu.submean_comp hO hOG (c := a + c • b) (v := (r : ℂ) • b) fun t ht ↦ by
    rw [hline]
    refine mem_iInter.2 fun i ↦ hmem _ ?_ i
    have h2 : c + r * t ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le ht
    exact (mem_ball_zero_iff.1 (hcr h2)).le
  simpa only [hline] using h1

/-- The bound of Proposition 7 at a point of a chart with nonzero imaginary part, on the complex
line through the point in the direction of the imaginary part. -/
private theorem IsLelong.le_mul_norm_im {u : Cn m → ℝ} (hu : IsLelong u)
    (h0 : ∀ x ∈ M, u (toCn x) ≤ 0) {a : Rn m} {ρ θ : ℝ} (hρ0 : 0 < ρ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} {G : Cn n → Cn m}
    (hchart : IsComplexChart M a ρ P g G) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hbound : ∀ q ∈ polydisc n (θ * ρ), u (G q) ≤ B₀) {C₀ : ℝ}
    (Hsub : ∀ (v : ℂ → ℝ) (B : ℝ), 0 ≤ B → UpperSemicontinuousOn v (closedBall 0 1) →
      BddBelow (v '' closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ r > (0 : ℝ), closedBall z r ⊆ ball 0 1 →
        v z ≤ (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, v (z + r * Complex.exp (θ * Complex.I))) →
      (∀ z ∈ closedBall (0 : ℂ) 1, v z ≤ B) → (∀ t : ℝ, |t| ≤ 1 → v t ≤ 0) →
      ∀ z ∈ closedBall (0 : ℂ) (1 / 2), v z ≤ C₀ * B * |z.im|)
    {x y : Rn n} (hx4 : ∀ i, |x i| ≤ θ * ρ / 4) (hy4 : ∀ i, |y i| ≤ θ * ρ / 4)
    (hY0 : 0 < ‖fun i ↦ y i‖) :
    u (G (toCn x + Complex.I • toCn y)) ≤ 2 * C₀ * B₀ / (θ * ρ) * ‖fun i ↦ y i‖ := by
  have hθρ : 0 < θ * ρ := mul_pos hθ0 hρ0
  have hθρρ : θ * ρ < ρ := mul_lt_of_lt_one_left hρ0 hθ1
  set Y : ℝ := ‖fun i ↦ y i‖
  have hyY : ∀ i, |y i| ≤ Y := fun i ↦ norm_le_pi_norm (fun i ↦ y i) i
  have hY4 : Y ≤ θ * ρ / 4 := (pi_norm_le_iff_of_nonneg (by positivity)).2 hy4
  -- real parameters give points of `M`
  have hreal : ∀ v : Rn n, (∀ i, |v i| ≤ ρ) → u (G (toCn v)) ≤ 0 := by
    intro v hv
    rw [hchart.real v hv]
    exact h0 _ (hchart.mem v hv)
  set τ : ℝ := θ * ρ / 2 / Y with hτ
  have hτ0 : 0 < τ := div_pos (half_pos hθρ) hY0
  set H : ℂ → Cn n := fun ζ ↦ toCn x + (ζ * τ) • toCn y
  have hτy : ∀ i, τ * |y i| ≤ θ * ρ / 2 := fun i ↦ by
    refine (mul_le_mul_of_nonneg_left (hyY i) hτ0.le).trans_eq ?_
    rw [hτ]
    exact div_mul_cancel₀ _ hY0.ne'
  have hHi : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ i, ‖H ζ i‖ ≤ 3 / 4 * (θ * ρ) := fun ζ hζ i ↦
    norm_apply_line_le hτ0.le hx4 hτy hζ i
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
  have hHτ : ∀ ζ : ℂ, H ζ = toCn x + ζ • (τ : ℂ) • toCn y := fun ζ ↦ by
    simp only [H, smul_smul]
  have hmean : ∀ c ∈ ball (0 : ℂ) 1, ∀ r' > (0 : ℝ), closedBall c r' ⊆ ball 0 1 →
      v c ≤ (2 * Real.pi)⁻¹ *
        ∫ θ' in (0 : ℝ)..2 * Real.pi, v (c + r' * Complex.exp (θ' * Complex.I)) := by
    simp only [v, hHτ]
    refine hu.submean_comp_line hchart.analyticOnNhd fun ζ hζ i ↦ ?_
    rw [← hHτ]
    exact (hHi ζ hζ i).trans_lt (by linarith)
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
  have hHζ₀ : H ζ₀ = toCn x + Complex.I • toCn y := by
    have : ζ₀ * τ = Complex.I := by
      simp only [ζ₀, Complex.ofReal_inv]
      rw [inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.2 hτ0.ne')]
    simp only [H, this]
  have key := Hsub v B₀ hB₀ husc hbdd hmean hvB hvr ζ₀ hζ₀
  have him : |ζ₀.im| = τ⁻¹ := by
    simp only [ζ₀, Complex.I_mul_im, Complex.ofReal_re]
    exact abs_of_nonneg (inv_nonneg.2 hτ0.le)
  rw [him, hτinv] at key
  change u (G (H ζ₀)) ≤ _ at key
  rw [hHζ₀] at key
  exact key.trans_eq (by ring)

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
  set Y : ℝ := ‖fun i ↦ y i‖
  have hyY : ∀ i, |y i| ≤ Y := fun i ↦ norm_le_pi_norm (fun i ↦ y i) i
  have hYle : Y ≤ ‖imPart (G w)‖ :=
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ PiLp.norm_apply_le y i).trans hyim
  rcases (show 0 ≤ Y from norm_nonneg _).eq_or_lt with hY0 | hY0
  · have hy0 : y = 0 := by
      ext i
      exact abs_nonpos_iff.1 (hY0 ▸ hyY i)
    have hwx : w = toCn x := by
      rw [← hwxy, hy0, show toCn (0 : Rn n) = 0 by ext; simp [toCn], smul_zero, add_zero]
    have hx : ∀ i, |x i| ≤ ρ := fun i ↦ (hx4 i).trans (by linarith)
    rw [hwx, hchart.real x hx]
    refine (h0 _ (hchart.mem x hx)).trans ?_
    have := hC₀.le
    positivity
  have key := hu.le_mul_norm_im h0 hρ0 hθ0 hθ1 hchart hB₀ hbound Hsub hx4 hy4 hY0
  rw [hwxy] at key
  refine key.trans (mul_le_mul_of_nonneg_left hYle ?_)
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
    have h1 := norm_toCn x
    have h2 := norm_le_norm_add_norm_sub' z (toCn x)
    rw [← dist_eq_norm] at h2
    have h3 : r ≤ 1 := min_le_left _ _
    have h4 := hR x hx
    linarith
  refine le_trans ?_ (le_csSup hbdd ⟨u₀, hmem, rfl⟩)
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hlow z hzR)
  exact inv_le_of_inv_le₀ hc (le_max_left _ _)

end RealSampling
