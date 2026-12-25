/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Cover
import Pluripotential.Envelope
import Pluripotential.Gram
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# The inequality of Bernstein and Walsh on a branched covering

A smooth plurisubharmonic function on `ℂᵐ` of logarithmic growth that is bounded on the part of the
good set over a ball of `ℂⁿ` is controlled on the whole good set. See `blueprint/M18_Varieties.md`,
section 3.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- The Levi form of a smooth plurisubharmonic function is nonnegative. -/
private lemma IsSmoothPsh.re_leviForm_nonneg {v : Cn n → ℝ} (hv : IsSmoothPsh v) (z w : Cn n) :
    0 ≤ (TauCeti.leviForm v z w w).re := by
  have h := (posSemidef_complexHessian_iff
    (hv.contDiff.contDiffAt.of_le (by norm_cast))).1 (hv.posSemidef z) w
  rw [TauCeti.re_leviForm_apply]
  linarith

/-- The Levi form of `logWeight` is positive definite. -/
private lemma re_leviForm_logWeight_pos (z : Cn n) {w : Cn n} (hw : w ≠ 0) :
    0 < (TauCeti.leviForm logWeight z w w).re := by
  obtain ⟨c, hc, h⟩ := exists_smul_one_le_complexHessian_logWeight (n := n) ‖z‖
  have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (h z le_rfl)).2 (star w.ofLp)
  have h2 := sum_mul_complexHessian (u := logWeight) (z := z)
    (contDiff_logWeight.contDiffAt.of_le (by norm_cast)) w
  have h3 : star (star w.ofLp) ⬝ᵥ (complexHessian logWeight z).mulVec (star w.ofLp) =
      ∑ i, ∑ j, w i * starRingEnd ℂ (w j) * complexHessian logWeight z i j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
      RCLike.star_def, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h4 : star (star w.ofLp) ⬝ᵥ star w.ofLp = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, star_star, dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.mul_conj']
  rw [Matrix.sub_mulVec, dotProduct_sub, h3, h2, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, h4, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.zero_le_real] at h1
  rw [TauCeti.re_leviForm_apply]
  have : 0 < c * ‖w‖ ^ 2 := by positivity
  linarith

/-- The function `logWeight` is strictly subharmonic on the complex lines through the origin. -/
private lemma re_leviForm_logWeight_smul_pos {w : Cn n} (hw : w ≠ 0) :
    ContDiffAt ℝ 2 (logWeight ∘ fun ζ : ℂ ↦ ζ • w) 1 ∧
      0 < (TauCeti.leviForm (logWeight ∘ fun ζ : ℂ ↦ ζ • w) 1 1 1).re := by
  have h1 : ContDiffAt ℂ 2 (fun ζ : ℂ ↦ ζ • w) 1 := by fun_prop
  have h2 : ContDiffAt ℝ 2 (logWeight : Cn n → ℝ) ((1 : ℂ) • w) :=
    contDiff_logWeight.contDiffAt.of_le (by norm_cast)
  have hd : fderiv ℂ (fun ζ : ℂ ↦ ζ • w) 1 1 = w := by
    have := ((hasDerivAt_id (1 : ℂ)).smul_const w).hasFDerivAt.fderiv
    simp only [id] at this
    rw [this]
    simp
  refine ⟨h2.comp 1 (h1.restrict_scalars ℝ), ?_⟩
  rw [TauCeti.leviForm_comp_apply (g := fun ζ : ℂ ↦ ζ • w) h2 h1, hd]
  exact re_leviForm_logWeight_pos _ hw

/-- The growth of a polynomial at infinity. -/
private lemma exists_sq_norm_polyEval_le (p : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z, ‖polyEval p z‖ ^ 2 ≤ C * (1 + ‖z‖ ^ 2) ^ p.totalDegree := by
  set S : ℝ := ∑ s ∈ p.support, ‖p.coeff s‖ with hS
  refine ⟨S ^ 2 + 1, by nlinarith [sq_nonneg S], fun z ↦ ?_⟩
  set t : ℝ := √(1 + ‖z‖ ^ 2)
  have ht2 : t ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ht1 : 1 ≤ t := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖z‖])
  have hzt : ‖z‖ ≤ t := Real.le_sqrt_of_sq_le (by linarith)
  have h1 : ‖polyEval p z‖ ≤ S * t ^ p.totalDegree := by
    rw [polyEval, MvPolynomial.eval_eq', hS, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ i, ‖z i ^ s i‖ ≤ ∏ i, t ^ s i := by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le z i).trans hzt) _
      _ = t ^ ∑ i, s i := Finset.prod_pow_eq_pow_sum ..
      _ ≤ t ^ p.totalDegree := by
          refine pow_le_pow_right₀ ht1 ?_
          have := MvPolynomial.le_totalDegree hs
          rwa [Finsupp.sum_fintype _ _ fun _ ↦ rfl] at this
  calc ‖polyEval p z‖ ^ 2 ≤ (S * t ^ p.totalDegree) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = S ^ 2 * (1 + ‖z‖ ^ 2) ^ p.totalDegree := by rw [← ht2]; ring
    _ ≤ _ := by gcongr; linarith


/-- The function of the maximum argument has no local maximum along the lift of a complex line. -/
private lemma not_isLocalMax_lift {v : Cn m → ℝ} (hv : IsSmoothPsh v) {a z : Cn n} {ρ r κ η : ℝ}
    {s : Cn n → Cn m} (hs : DifferentiableOn ℂ s (ball z ρ)) (hρ : 0 < ρ) (hr : 0 < r)
    (hz : z ≠ a) (hD : polyEval D z ≠ 0) (hη : 0 < η) :
    ¬ IsLocalMax (fun ζ : ℂ ↦ v (s (a + ζ • (z - a))) +
      (-κ * Real.log (‖ζ * (‖z - a‖ / r : ℝ)‖ ^ 2) +
        (η * Real.log (‖polyEval D (a + ζ • (z - a))‖ ^ 2) + η * logWeight (ζ • (z - a))))) 1 := by
  set w := z - a with hw
  have hw0 : w ≠ 0 := sub_ne_zero.2 hz
  have hγ1 : a + (1 : ℂ) • w = z := by simp [hw]
  have hγ : Differentiable ℂ fun ζ : ℂ ↦ a + ζ • w := by fun_prop
  -- the four terms
  have hsγ : ContDiffAt ℂ 2 (fun ζ : ℂ ↦ s (a + ζ • w)) 1 := by
    have h1 : AnalyticAt ℂ s (a + (1 : ℂ) • w) := by
      rw [hγ1]
      exact hs.analyticAt_of_finiteDimensional (ball_mem_nhds z hρ)
    exact h1.contDiffAt.comp 1 hγ.contDiff.contDiffAt
  have hv2 : ∀ y, ContDiffAt ℝ 2 v y := fun y ↦ hv.contDiff.contDiffAt.of_le (by norm_cast)
  have c1 : ContDiffAt ℝ 2 (v ∘ fun ζ : ℂ ↦ s (a + ζ • w)) 1 :=
    (hv2 _).comp 1 (hsγ.restrict_scalars ℝ)
  have l1 : 0 ≤ (TauCeti.leviForm (v ∘ fun ζ : ℂ ↦ s (a + ζ • w)) 1 1 1).re := by
    rw [TauCeti.leviForm_comp_apply (hv2 _) hsγ]
    exact hv.re_leviForm_nonneg _ _
  have g2 : ContDiffAt ℂ 2 (fun ζ : ℂ ↦ ζ * (‖w‖ / r : ℝ)) 1 := by fun_prop
  have n2 : (1 : ℂ) * (‖w‖ / r : ℝ) ≠ 0 := by
    rw [one_mul, Complex.ofReal_ne_zero]
    exact (div_pos (norm_pos_iff.2 hw0) hr).ne'
  have g3 : ContDiffAt ℂ 2 (fun ζ : ℂ ↦ polyEval D (a + ζ • w)) 1 := by
    obtain ⟨q, -, hq⟩ := exists_polynomial_line (le_refl D.totalDegree) a w
    simp only [← hq]
    exact q.differentiable.contDiff.contDiffAt
  have n3 : polyEval D (a + (1 : ℂ) • w) ≠ 0 := by rwa [hγ1]
  have c2 := ((g2.restrict_scalars ℝ).norm_sq ℂ).log (by positivity)
  have c3 := ((g3.restrict_scalars ℝ).norm_sq ℂ).log (by positivity)
  obtain ⟨c4, l4⟩ := re_leviForm_logWeight_smul_pos hw0
  intro hmax
  set F₁ : ℂ → ℝ := v ∘ fun ζ : ℂ ↦ s (a + ζ • w)
  set F₂ : ℂ → ℝ := fun ζ ↦ Real.log (‖ζ * (‖w‖ / r : ℝ)‖ ^ 2)
  set F₃ : ℂ → ℝ := fun ζ ↦ Real.log (‖polyEval D (a + ζ • w)‖ ^ 2)
  set F₄ : ℂ → ℝ := logWeight ∘ fun ζ : ℂ ↦ ζ • w
  have e2 : ContDiffAt ℝ 2 (-κ • F₂) 1 := c2.const_smul (-κ)
  have e3 : ContDiffAt ℝ 2 (η • F₃) 1 := c3.const_smul η
  have e4 : ContDiffAt ℝ 2 (η • F₄) 1 := c4.const_smul η
  have e34 : ContDiffAt ℝ 2 (η • F₃ + η • F₄) 1 := e3.add e4
  have e234 : ContDiffAt ℝ 2 (-κ • F₂ + (η • F₃ + η • F₄)) 1 := e2.add e34
  have h : (TauCeti.leviForm (F₁ + (-κ • F₂ + (η • F₃ + η • F₄))) 1 1 1).re ≤ 0 :=
    TauCeti.re_leviForm_nonpos_of_isLocalMax (c1.add e234) hmax 1
  rw [TauCeti.leviForm_add c1 e234, TauCeti.leviForm_add e2 e34,
    TauCeti.leviForm_add e3 e4, TauCeti.leviForm_smul, TauCeti.leviForm_smul,
    TauCeti.leviForm_smul, TauCeti.leviForm_log_norm_sq_eq_zero g2 n2,
    TauCeti.leviForm_log_norm_sq_eq_zero g3 n3] at h
  simp only [smul_zero, zero_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul] at h
  have := mul_pos hη l4
  linarith

/-- On the covering, outside a ball of `ℂⁿ`, the size of `y` and of `D (π y)` is controlled by the
distance of `π y` to the centre of the ball. -/
private lemma IsCover.exists_growth (hX : IsCover X π D d) (a : Cn n) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, ∀ y ∈ goodPart X π D, r ≤ ‖π y - a‖ →
      0 ≤ Real.log ((‖π y - a‖ / r) ^ 2) ∧
      logWeight y ≤ Real.log ((‖π y - a‖ / r) ^ 2) + K ∧
      Real.log (‖polyEval D (π y)‖ ^ 2) ≤
        D.totalDegree * Real.log ((‖π y - a‖ / r) ^ 2) + K ∧
      logWeight (π y - a) ≤ Real.log ((‖π y - a‖ / r) ^ 2) + K := by
  obtain ⟨C, hC⟩ := hX.exists_norm_le
  obtain ⟨C', hC'1, hC'⟩ := exists_sq_norm_polyEval_le D
  set N := D.totalDegree
  set K₁ : ℝ := 1 + 2 * r ^ 2 + 2 * ‖a‖ ^ 2 with hK₁
  have h1 : 1 ≤ K₁ := by rw [hK₁]; nlinarith [sq_nonneg r, sq_nonneg ‖a‖]
  have h2 : 1 ≤ (1 + 2 * C ^ 2) * K₁ := one_le_mul_of_one_le_of_one_le
    (by nlinarith [sq_nonneg C]) h1
  have h3 : 1 ≤ C' * K₁ ^ N := one_le_mul_of_one_le_of_one_le hC'1 (one_le_pow₀ h1)
  have h4 : 1 ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg r]
  have l2 := Real.log_nonneg h2
  have l3 := Real.log_nonneg h3
  have l4 := Real.log_nonneg h4
  refine ⟨Real.log ((1 + 2 * C ^ 2) * K₁) + Real.log (C' * K₁ ^ N) + Real.log (1 + r ^ 2),
    fun y hy hry ↦ ?_⟩
  set q : ℝ := (‖π y - a‖ / r) ^ 2 with hq
  have hq1 : 1 ≤ q := one_le_pow₀ ((one_le_div hr).2 hry)
  have hq0 : 0 < q := one_pos.trans_le hq1
  have hrq : ‖π y - a‖ ^ 2 = r ^ 2 * q := by rw [hq]; field_simp
  have hx : 1 + ‖π y‖ ^ 2 ≤ K₁ * q := by
    have h5 : ‖π y‖ ≤ ‖π y - a‖ + ‖a‖ := by simpa using norm_add_le (π y - a) a
    have h6 : ‖π y‖ ^ 2 ≤ 2 * ‖π y - a‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
      nlinarith [norm_nonneg (π y), sq_nonneg (‖π y - a‖ - ‖a‖)]
    rw [hK₁]
    nlinarith [mul_nonneg (sq_nonneg ‖a‖) (sub_nonneg.2 hq1)]
  have hy2 : 1 + ‖y‖ ^ 2 ≤ (1 + 2 * C ^ 2) * K₁ * q := by
    have h5 : ‖y‖ ^ 2 ≤ (C * (1 + ‖π y‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC y hy.1) 2
    have h6 : (1 + ‖π y‖) ^ 2 ≤ 2 * (1 + ‖π y‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖π y‖)]
    calc 1 + ‖y‖ ^ 2 ≤ 1 + C ^ 2 * (2 * (1 + ‖π y‖ ^ 2)) := by
          rw [mul_pow] at h5
          have := mul_le_mul_of_nonneg_left h6 (sq_nonneg C)
          linarith
      _ ≤ (1 + 2 * C ^ 2) * (1 + ‖π y‖ ^ 2) := by nlinarith [sq_nonneg ‖π y‖]
      _ ≤ (1 + 2 * C ^ 2) * (K₁ * q) := by gcongr
      _ = _ := by ring
  have hDy : ‖polyEval D (π y)‖ ^ 2 ≤ C' * K₁ ^ N * q ^ N := by
    refine (hC' _).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
  have hD0 : 0 < ‖polyEval D (π y)‖ ^ 2 := by have := norm_pos_iff.2 hy.2; positivity
  refine ⟨Real.log_nonneg hq1, ?_, ?_, ?_⟩
  · have := Real.log_le_log (by positivity) hy2
    rw [Real.log_mul (by positivity) hq0.ne'] at this
    rw [logWeight]
    linarith
  · have := Real.log_le_log hD0 hDy
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow q] at this
    linarith
  · have h5 : 1 + ‖π y - a‖ ^ 2 ≤ (1 + r ^ 2) * q := by nlinarith
    have := Real.log_le_log (by positivity) h5
    rw [Real.log_mul (by positivity) hq0.ne'] at this
    rw [logWeight]
    linarith

/-- The function of the maximum argument. -/
private noncomputable def barrier (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) (v : Cn m → ℝ)
    (a : Cn n) (r η : ℝ) (y : Cn m) : ℝ :=
  v y + (-(1 + (D.totalDegree + 3) * η) * Real.log ((‖π y - a‖ / r) ^ 2) +
    (η * Real.log (‖polyEval D (π y)‖ ^ 2) + η * logWeight (π y - a)))

/-- The sets where the function of the maximum argument is large are bounded. -/
private lemma IsCover.exists_norm_le_of_lt_barrier (hX : IsCover X π D d) {v : Cn m → ℝ}
    (hg : HasLogGrowth 1 v) (a : Cn n) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (c : ℝ) :
    ∃ R : ℝ, ∀ y ∈ goodPart X π D, r ≤ ‖π y - a‖ → c < barrier π D v a r η y → ‖y‖ ≤ R := by
  obtain ⟨Cv, hCv⟩ := hg
  obtain ⟨K, hK⟩ := hX.exists_growth a hr
  set R : ℝ := (Cv + K + 2 * η * K - c) / (2 * η) + K with hR
  refine ⟨Real.exp R + 1, fun y hy hry hlt ↦ ?_⟩
  obtain ⟨-, k2, k3, k4⟩ := hK y hy hry
  have k1 := hCv y
  have k5 : barrier π D v a r η y ≤ Cv + K + 2 * η * K -
      Real.log ((‖π y - a‖ / r) ^ 2) * (2 * η) := by
    have := mul_le_mul_of_nonneg_left k3 hη.le
    have := mul_le_mul_of_nonneg_left k4 hη.le
    rw [barrier]
    nlinarith
  have k6 : Real.log ((‖π y - a‖ / r) ^ 2) ≤ R - K := by
    rw [hR, add_sub_cancel_right, le_div_iff₀ (by positivity)]
    linarith
  have k7 : Real.log (1 + ‖y‖ ^ 2) ≤ R := by
    rw [logWeight] at k2
    linarith
  have k8 := (Real.log_le_iff_le_exp (by positivity)).1 k7
  nlinarith [Real.exp_pos R, sq_nonneg (‖y‖ - 1)]

/-- The function of the maximum argument has a maximum. -/
private lemma IsCover.exists_max_barrier (hX : IsCover X π D d) {v : Cn m → ℝ}
    (hv : Continuous v) (hg : HasLogGrowth 1 v) {a : Cn n} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    {y₁ : Cn m} (hy₁ : y₁ ∈ goodPart X π D) (hr₁ : r ≤ ‖π y₁ - a‖) :
    ∃ y₂ ∈ goodPart X π D, r ≤ ‖π y₂ - a‖ ∧ ∀ y ∈ goodPart X π D, r ≤ ‖π y - a‖ →
      barrier π D v a r η y ≤ barrier π D v a r η y₂ := by
  set G : Cn m → ℝ := fun y ↦ Real.exp (v y +
    (-(1 + (D.totalDegree + 3) * η) * Real.log ((‖π y - a‖ / r) ^ 2) +
      η * logWeight (π y - a))) * (‖polyEval D (π y)‖ ^ 2) ^ η with hG
  have hGe : ∀ y ∈ goodPart X π D, G y = Real.exp (barrier π D v a r η y) := fun y hy ↦ by
    have hD0 : 0 < ‖polyEval D (π y)‖ ^ 2 := by have := norm_pos_iff.2 hy.2; positivity
    rw [hG, barrier]
    dsimp only
    rw [Real.rpow_def_of_pos hD0, ← Real.exp_add]
    congr 1
    ring
  have hG0 : ∀ y ∈ X, y ∉ goodPart X π D → G y = 0 := fun y hy h ↦ by
    have : polyEval D (π y) = 0 := by
      by_contra h0
      exact h ⟨hy, h0⟩
    simp [hG, this, Real.zero_rpow hη.ne']
  have hcl : IsClosed (X ∩ {y | r ≤ ‖π y - a‖}) :=
    hX.isClosed.inter (isClosed_le continuous_const (by fun_prop))
  have hGc : ContinuousOn G (X ∩ {y | r ≤ ‖π y - a‖}) := by
    have c1 : ContinuousOn (fun y ↦ Real.log ((‖π y - a‖ / r) ^ 2))
        (X ∩ {y | r ≤ ‖π y - a‖}) := by
      refine ContinuousOn.log (by fun_prop) fun y hy ↦ ?_
      have : 0 < ‖π y - a‖ := hr.trans_le hy.2
      positivity
    have c2 : Continuous fun y ↦ logWeight (π y - a) :=
      contDiff_logWeight.continuous.comp (by fun_prop)
    have c3 : Continuous fun y ↦ (‖polyEval D (π y)‖ ^ 2) ^ η :=
      (((continuous_polyEval D).comp π.continuous).norm.pow 2).rpow_const fun _ ↦ .inr hη.le
    exact (hv.continuousOn.add ((continuousOn_const.mul c1).add
      (continuous_const.mul c2).continuousOn)).rexp.mul c3.continuousOn
  have hbd : ∀ᶠ y in cocompact (Cn m) ⊓ 𝓟 (X ∩ {y | r ≤ ‖π y - a‖}), G y ≤ G y₁ := by
    obtain ⟨R, hR⟩ := hX.exists_norm_le_of_lt_barrier hg a hr hη (barrier π D v a r η y₁)
    rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with y hy hyX
    by_cases hyg : y ∈ goodPart X π D
    · by_contra! hlt
      rw [hGe y hyg, hGe y₁ hy₁, Real.exp_lt_exp] at hlt
      exact absurd (hR y hyg hyX.2 hlt) (not_le.2 hy)
    · rw [hG0 y hyX.1 hyg, hGe y₁ hy₁]
      positivity
  obtain ⟨y₂, hy₂, hmax⟩ := hGc.exists_isMaxOn' hcl ⟨hy₁.1, hr₁⟩ hbd
  have hy₂g : y₂ ∈ goodPart X π D := by
    by_contra h
    have := hmax ⟨hy₁.1, hr₁⟩
    rw [mem_ofPred_eq, hG0 y₂ hy₂.1 h, hGe y₁ hy₁] at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  refine ⟨y₂, hy₂g, hy₂.2, fun y hy hry ↦ ?_⟩
  have := hmax ⟨hy.1, hry⟩
  rwa [mem_ofPred_eq, hGe y hy, hGe y₂ hy₂g, Real.exp_le_exp] at this

/-- A maximum of the function of the maximum argument is over the sphere. -/
private lemma IsCover.not_lt_of_max_barrier (hX : IsCover X π D d) {v : Cn m → ℝ}
    (hv : IsSmoothPsh v) {a : Cn n} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    {y₂ : Cn m} (hy₂ : y₂ ∈ goodPart X π D)
    (hmax : ∀ y ∈ goodPart X π D, r ≤ ‖π y - a‖ →
      barrier π D v a r η y ≤ barrier π D v a r η y₂) : ¬ r < ‖π y₂ - a‖ := by
  intro hlt
  obtain ⟨ρ, σ, i, hσ, hb, hi⟩ := hX.exists_sheet hy₂
  have hne : π y₂ ≠ a := fun h ↦ by
    rw [h, sub_self, norm_zero] at hlt
    exact lt_asymm hr hlt
  refine not_isLocalMax_lift (κ := 1 + (D.totalDegree + 3) * η) hv (hσ.differentiableOn i) hσ.pos
    hr hne hy₂.2 hη ?_
  have hγ : Continuous fun ζ : ℂ ↦ a + ζ • (π y₂ - a) := by fun_prop
  have hγ1 : a + (1 : ℂ) • (π y₂ - a) = π y₂ := by simp
  have e1 : ∀ᶠ ζ : ℂ in 𝓝 1, a + ζ • (π y₂ - a) ∈ ball (π y₂) ρ :=
    hγ.continuousAt.eventually_mem (by rw [hγ1]; exact ball_mem_nhds _ hσ.pos)
  have e2 : ∀ᶠ ζ : ℂ in 𝓝 1, r < ‖ζ • (π y₂ - a)‖ :=
    (continuousAt_const).eventually_lt (by fun_prop) (by simpa using hlt)
  have key : ∀ ζ : ℂ, a + ζ • (π y₂ - a) ∈ ball (π y₂) ρ →
      v (σ i (a + ζ • (π y₂ - a))) + (-(1 + (D.totalDegree + 3) * η) *
        Real.log (‖ζ * (‖π y₂ - a‖ / r : ℝ)‖ ^ 2) +
        (η * Real.log (‖polyEval D (a + ζ • (π y₂ - a))‖ ^ 2) + η * logWeight (ζ • (π y₂ - a)))) =
        barrier π D v a r η (σ i (a + ζ • (π y₂ - a))) := fun ζ hζ ↦ by
    rw [barrier, hσ.proj i _ hζ, add_sub_cancel_left, norm_smul, norm_mul,
      Complex.norm_of_nonneg (by positivity), mul_div_assoc]
  filter_upwards [e1, e2] with ζ h1 h2
  rw [key ζ h1, key 1 (by rwa [hγ1]), hγ1, hi]
  refine hmax _ (hσ.mem_goodPart i h1) ?_
  rw [hσ.proj i _ h1, add_sub_cancel_left]
  exact h2.le

/-- **Bernstein–Walsh** for smooth plurisubharmonic functions. -/
theorem IsCover.le_add_log (hX : IsCover X π D d) {v : Cn m → ℝ} (hv : IsSmoothPsh v)
    (hg : HasLogGrowth 1 v) {a : Cn n} {r B : ℝ} (hr : 0 < r)
    (hB : ∀ y ∈ goodPart X π D, π y ∈ closedBall a r → v y ≤ B) {y : Cn m}
    (hy : y ∈ goodPart X π D) : v y ≤ B + 2 * Real.log (max 1 (‖π y - a‖ / r)) := by
  by_contra! hlt
  have hry : r < ‖π y - a‖ := by
    by_contra! h
    rw [max_eq_left ((div_le_one hr).2 h), Real.log_one, mul_zero, add_zero] at hlt
    exact absurd (hB y hy (mem_closedBall_iff_norm.2 h)) (not_le.2 hlt)
  rw [max_eq_right ((one_le_div hr).2 hry.le)] at hlt
  obtain ⟨K, hK⟩ := hX.exists_growth a hr
  set L := Real.log ((‖π y - a‖ / r) ^ 2) with hL
  have hL2 : 2 * Real.log (‖π y - a‖ / r) = L := by rw [hL, Real.log_pow]; norm_cast
  rw [hL2] at hlt
  set T := Real.log (‖polyEval D (π y)‖ ^ 2) + logWeight (π y - a) - (D.totalDegree + 3) * L
    with hT
  set η := (v y - (B + L)) / (|2 * K - T| + 1)
  have : 0 < v y - (B + L) := sub_pos.2 hlt
  have hη : 0 < η := by positivity
  have hη1 : η * (2 * K - T) < v y - (B + L) := by
    have h1 : η * (|2 * K - T| + 1) = v y - (B + L) := div_mul_cancel₀ _ (by positivity)
    nlinarith [le_abs_self (2 * K - T)]
  obtain ⟨y₂, hy₂, hr₂, hmax⟩ :=
    hX.exists_max_barrier hv.contDiff.continuous hg hr hη hy hry.le
  have h2 := hX.not_lt_of_max_barrier hv hr hη hy₂ hmax
  have h3 : ‖π y₂ - a‖ = r := le_antisymm (not_lt.1 h2) hr₂
  have h4 := hmax y hy hry.le
  obtain ⟨-, -, k3, k4⟩ := hK y₂ hy₂ hr₂
  have h5 := hB y₂ hy₂ (mem_closedBall_iff_norm.2 h3.le)
  rw [h3, div_self hr.ne', one_pow, Real.log_one] at k3 k4
  have k3' := mul_le_mul_of_nonneg_left k3 hη.le
  have k4' := mul_le_mul_of_nonneg_left k4 hη.le
  rw [barrier, barrier, h3, div_self hr.ne', one_pow, Real.log_one, ← hL] at h4
  rw [hT] at hη1
  nlinarith

/-- There are points of the good part over every ball. -/
theorem IsCover.exists_mem_goodPart (hX : IsCover X π D d) (a : Cn n) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ goodPart X π D, π y ∈ closedBall a r := by
  obtain ⟨z, hz, h0⟩ : ∃ z ∈ ball a r, polyEval D z ≠ 0 := by
    by_contra! h
    have hs : ball a r ⊆ {w | polyEval D w = 0} := fun z hz ↦ h z hz
    exact (measure_ball_pos volume a hr).ne'
      (measure_mono_null hs (volume_polyEval_eq_zero hX.ne_zero))
  obtain ⟨ρ, σ, hσ⟩ := hX.exists_isSheets z h0
  have hb := mem_ball_self (x := z) hσ.pos
  have hp := hσ.proj ⟨0, hX.one_le⟩ z hb
  refine ⟨σ ⟨0, hX.one_le⟩ z, hσ.mem_goodPart _ hb, ?_⟩
  rw [hp]
  exact ball_subset_closedBall hz

/-- The logarithm of a polynomial, regularized, has logarithmic growth. -/
private lemma hasLogGrowth_log_sq_norm_add {p : MvPolynomial (Fin n) ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hp : p.totalDegree ≤ k) {τ : ℝ} (hτ : 0 < τ) :
    HasLogGrowth 1 fun z ↦ (k : ℝ)⁻¹ * Real.log (‖polyEval p z‖ ^ 2 + τ) := by
  obtain ⟨C, hC1, hC⟩ := exists_sq_norm_polyEval_le p
  refine ⟨(k : ℝ)⁻¹ * Real.log (C + τ), fun z ↦ ?_⟩
  have h1 : 1 ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
  have h2 : ‖polyEval p z‖ ^ 2 + τ ≤ (C + τ) * (1 + ‖z‖ ^ 2) ^ k := by
    have h3 := (hC z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hp) (by positivity))
    nlinarith [one_le_pow₀ h1 (n := k)]
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h3
  calc (k : ℝ)⁻¹ * Real.log (‖polyEval p z‖ ^ 2 + τ) ≤
        (k : ℝ)⁻¹ * (Real.log (C + τ) + k * Real.log (1 + ‖z‖ ^ 2)) := by gcongr
    _ = _ := by rw [logWeight]; field_simp; ring

private lemma sq_max_norm_le (π : Cn m →L[ℂ] Cn n) (a : Cn n) {r : ℝ} (hr : 0 < r) (y : Cn m) :
    max 1 (‖π y - a‖ / r) ^ 2 ≤ (1 + 2 * (‖π‖ ^ 2 + ‖a‖ ^ 2) / r ^ 2) * (1 + ‖y‖ ^ 2) := by
  have h1 : ‖π y - a‖ ^ 2 ≤ 2 * (‖π‖ ^ 2 + ‖a‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
    have h2 : ‖π y - a‖ ≤ ‖π‖ * ‖y‖ + ‖a‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact π.le_opNorm y)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖π‖ * ‖y‖ - ‖a‖), sq_nonneg ‖π‖, mul_nonneg (sq_nonneg ‖a‖)
      (sq_nonneg ‖y‖)]
  have h2 : (‖π y - a‖ / r) ^ 2 ≤ 2 * (‖π‖ ^ 2 + ‖a‖ ^ 2) / r ^ 2 * (1 + ‖y‖ ^ 2) := by
    rw [div_pow, div_mul_eq_mul_div]
    gcongr
  rcases max_choice 1 (‖π y - a‖ / r) with h | h <;> rw [h]
  · nlinarith [sq_nonneg ‖y‖, h2.trans' (sq_nonneg _)]
  · nlinarith [sq_nonneg ‖y‖]

/-- **Bernstein–Walsh** for polynomials. The constant does not depend on the degree. -/
theorem IsCover.exists_sq_norm_polyEval_le (hX : IsCover X π D d) (a : Cn n) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) (p : MvPolynomial (Fin m) ℂ), p.totalDegree ≤ k → ∀ M : ℝ,
      (∀ y ∈ goodPart X π D, π y ∈ closedBall a r → ‖polyEval p y‖ ^ 2 ≤ M) →
        ∀ y ∈ goodPart X π D, ‖polyEval p y‖ ^ 2 ≤ M * C ^ k * (1 + ‖y‖ ^ 2) ^ k := by
  refine ⟨1 + 2 * (‖π‖ ^ 2 + ‖a‖ ^ 2) / r ^ 2, le_add_of_nonneg_right (by positivity),
    fun k p hp M hM y hy ↦ ?_⟩
  obtain ⟨y₀, hy₀, hb₀⟩ := hX.exists_mem_goodPart a hr
  have hM0 : 0 ≤ M := (sq_nonneg _).trans (hM y₀ hy₀ hb₀)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hp)
    have h1 : polyEval p y = polyEval p y₀ := by
      rw [h]
      simp [polyEval]
    rw [h1, pow_zero, pow_zero, mul_one, mul_one]
    exact hM y₀ hy₀ hb₀
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set s := max 1 (‖π y - a‖ / r) with hs
  have hs2 : s ^ 2 ≤ (1 + 2 * (‖π‖ ^ 2 + ‖a‖ ^ 2) / r ^ 2) * (1 + ‖y‖ ^ 2) :=
    sq_max_norm_le π a hr y
  have key : ∀ τ : ℝ, 0 < τ → ‖polyEval p y‖ ^ 2 ≤ (M + τ) * s ^ (2 * k) := fun τ hτ ↦ by
    have hv : IsSmoothPsh fun z ↦ (k : ℝ)⁻¹ * Real.log (‖polyEval p z‖ ^ 2 + τ) := by
      have := (isSmoothPsh_log_sq_norm_add p hτ).combo (isSmoothPsh_log_sq_norm_add p hτ)
        (inv_nonneg.2 hk0.le) le_rfl
      simpa using this
    have h1 := hX.le_add_log hv (hasLogGrowth_log_sq_norm_add hk hp hτ) (a := a) hr
      (B := (k : ℝ)⁻¹ * Real.log (M + τ)) (fun z hz hzb ↦ by
        have := hM z hz hzb
        gcongr) hy
    rw [← hs, inv_mul_le_iff₀ hk0, mul_add, mul_inv_cancel_left₀ hk0.ne'] at h1
    have h2 : (k : ℝ) * (2 * Real.log s) = Real.log (s ^ (2 * k)) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [h2, ← Real.log_mul (by positivity) (by positivity),
      Real.log_le_log_iff (by positivity) (by positivity)] at h1
    linarith
  have h1 : ‖polyEval p y‖ ^ 2 ≤ M * s ^ (2 * k) := by
    have ht : Tendsto (fun τ : ℝ ↦ (M + τ) * s ^ (2 * k)) (𝓝[>] 0) (𝓝 ((M + 0) * s ^ (2 * k))) :=
      ((continuous_const.add continuous_id).mul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [add_zero] at ht
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun τ hτ ↦ key τ hτ)
  refine h1.trans ?_
  rw [mul_assoc, ← mul_pow, pow_mul]
  gcongr

end Pluripotential
