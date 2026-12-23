/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.OneVariable.Jackson

/-!
# The Christoffel function of an interval

Upper and lower bounds for the kernel of the polynomials of degree `k` on `[-1, 1]` with Lebesgue
measure, which the paper (Berman and Ortega-Cerdà, proof of Theorem 4) quotes from Nevai. The upper
bound `exists_sq_eval_le_interval` uses Parseval's identity on the circle, the peak functions of
`exists_jackson` and Bernstein's inequality; the lower bound `exists_peak_interval` uses a
symmetrised peak function. See `blueprint/M12_Convex.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

open Polynomial

/-- A complex polynomial bounded on the circle by its `L²` norm (Cauchy–Schwarz and Parseval). -/
private lemma norm_sq_eval_le_integral (q : ℂ[X]) {N : ℕ} (hq : q.natDegree ≤ N) (θ : ℝ) :
    ‖q.eval (Complex.exp (θ * Complex.I))‖ ^ 2 ≤
      (N + 1) * ((2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..2 * Real.pi, ‖q.eval (Complex.exp (t * Complex.I))‖ ^ 2) := by
  have hpars : ∑ i ∈ Finset.range (N + 1), ‖q.coeff i‖ ^ 2 =
      (2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..2 * Real.pi, ‖q.eval (Complex.exp (t * Complex.I))‖ ^ 2 := by
    have h1 : ∑ i ∈ Finset.range (N + 1), ‖q.coeff i‖ ^ 2 = ∑ i ∈ q.support, ‖q.coeff i‖ ^ 2 := by
      refine (Finset.sum_subset (fun i hi ↦ ?_) fun i _ hi ↦ ?_).symm
      · exact Finset.mem_range.2 (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp i hi).trans hq))
      · simp [notMem_support_iff.1 hi]
    rw [h1, sum_sq_norm_coeff_eq_circleAverage, Real.circleAverage_def, smul_eq_mul]
    simp [circleMap]
  rw [← hpars, eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  have h2 : ‖∑ i ∈ Finset.range (N + 1), q.coeff i * Complex.exp (θ * Complex.I) ^ i‖ ≤
      ∑ i ∈ Finset.range (N + 1), ‖q.coeff i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    simp [Complex.norm_exp_ofReal_mul_I]
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range (N + 1)) (f := fun i ↦ ‖q.coeff i‖)
  simpa using h3

/-- The algebraic polynomial `z ^ k p ((z + z⁻¹) / 2)`. -/
private def circlePoly (p : ℝ[X]) (k : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (k + 1),
    C (p.coeff j : ℂ) * (C (1 / 2) * (X ^ 2 + 1)) ^ j * X ^ (k - j)

private lemma natDegree_circlePoly_le (p : ℝ[X]) (k : ℕ) : (circlePoly p k).natDegree ≤ 2 * k := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h1 : (C (1 / 2 : ℂ) * (X ^ 2 + 1)).natDegree ≤ 2 := by
    refine natDegree_C_mul_le _ _ |>.trans ?_
    exact (natDegree_add_le _ _).trans (by simp)
  have h2 := natDegree_pow_le_of_le j h1
  refine natDegree_mul_le.trans ?_
  have h3 : (C (p.coeff j : ℂ) * (C (1 / 2) * (X ^ 2 + 1)) ^ j).natDegree ≤ j * 2 :=
    (natDegree_C_mul_le _ _).trans h2
  have h4 := natDegree_X_pow_le (R := ℂ) (k - j)
  omega

private lemma eval_circlePoly {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) (θ : ℝ) :
    (circlePoly p k).eval (Complex.exp (θ * Complex.I)) =
      Complex.exp (θ * Complex.I) ^ k * ((p.eval (Real.cos θ) : ℝ) : ℂ) := by
  set z := Complex.exp (θ * Complex.I) with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hcos : 1 / 2 * (z ^ 2 + 1) = z * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg, ← hz]
    field_simp
  rw [circlePoly, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  rw [hcos, mul_pow]
  conv_rhs => rw [← Nat.add_sub_cancel' hjk, pow_add]
  push_cast
  ring

private lemma norm_eval_circlePoly {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) (θ : ℝ) :
    ‖(circlePoly p k).eval (Complex.exp (θ * Complex.I))‖ = |p.eval (Real.cos θ)| := by
  rw [eval_circlePoly hp, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- The `L²` bound for the trigonometric polynomial `sin θ p(cos θ) Q(cos (θ - θ₀))`. -/
private lemma sq_sin_mul_le {p Q : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) (hQ : Q.natDegree ≤ k)
    (θ₀ θ : ℝ) :
    (Real.sin θ * p.eval (Real.cos θ) * Q.eval (Real.cos (θ - θ₀))) ^ 2 ≤
      (4 * k + 3) * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        (Real.sin t * p.eval (Real.cos t) * Q.eval (Real.cos (t - θ₀))) ^ 2) := by
  set w : ℂ := Complex.exp (-θ₀ * Complex.I) with hw
  set q : ℂ[X] := C (1 / (2 * Complex.I)) * (X ^ 2 - 1) * circlePoly p k *
    (circlePoly Q k).comp (C w * X) with hqdef
  have hqd : q.natDegree ≤ 4 * k + 2 := by
    have h1 : (C (1 / (2 * Complex.I)) * (X ^ 2 - 1 : ℂ[X])).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
    have h2 := natDegree_circlePoly_le p k
    have h3 : ((circlePoly Q k).comp (C w * X)).natDegree ≤ 2 * k := by
      refine natDegree_comp_le.trans ?_
      have : (C w * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      exact (Nat.mul_le_mul (natDegree_circlePoly_le Q k) this).trans (by omega)
    refine natDegree_mul_le.trans ?_
    have h4 := natDegree_mul_le (p := C (1 / (2 * Complex.I)) * (X ^ 2 - 1 : ℂ[X]))
      (q := circlePoly p k)
    omega
  have hval : ∀ t : ℝ, ‖q.eval (Complex.exp (t * Complex.I))‖ ^ 2 =
      (Real.sin t * p.eval (Real.cos t) * Q.eval (Real.cos (t - θ₀))) ^ 2 := by
    intro t
    have hsin : ‖(C (1 / (2 * Complex.I)) * (X ^ 2 - 1 : ℂ[X])).eval
        (Complex.exp (t * Complex.I))‖ = |Real.sin t| := by
      have : (C (1 / (2 * Complex.I)) * (X ^ 2 - 1 : ℂ[X])).eval (Complex.exp (t * Complex.I)) =
          Complex.exp (t * Complex.I) * (Real.sin t : ℂ) := by
        rw [Complex.ofReal_sin, Complex.sin, neg_mul, Complex.exp_neg]
        have := Complex.exp_ne_zero (t * Complex.I)
        simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
        field_simp
        rw [Complex.I_sq]
        ring
      rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hwz : w * Complex.exp (t * Complex.I) = Complex.exp ((t - θ₀ : ℝ) * Complex.I) := by
      rw [hw, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [hqdef, eval_mul, eval_mul, eval_comp, norm_mul, norm_mul, hsin, norm_eval_circlePoly hp]
    simp only [eval_mul, eval_C, eval_X]
    rw [hwz, norm_eval_circlePoly hQ, ← abs_mul, ← abs_mul, sq_abs]
  have h := norm_sq_eval_le_integral q hqd θ
  simp only [hval] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

/-- `∫_{-π}^π p(cos θ)² |sin θ| dθ = 2 ∫_{-1}^1 p²`. -/
private lemma integral_sq_cos_mul_abs_sin (p : ℝ[X]) :
    ∫ θ in -Real.pi..Real.pi, p.eval (Real.cos θ) ^ 2 * |Real.sin θ| =
      2 * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 := by
  set f : ℝ → ℝ := fun θ ↦ p.eval (Real.cos θ) ^ 2 * |Real.sin θ| with hf
  have hfc : Continuous f := by fun_prop
  have h0 : ∫ θ in (0 : ℝ)..Real.pi, f θ = ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 := by
    have h1 : ∫ θ in (0 : ℝ)..Real.pi, f θ =
        ∫ θ in (0 : ℝ)..Real.pi, -(((fun s ↦ p.eval s ^ 2) ∘ Real.cos) θ * (-Real.sin θ)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      simp [hf, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)]
    rw [h1, intervalIntegral.integral_neg, intervalIntegral.integral_comp_mul_deriv
      (fun θ _ ↦ Real.hasDerivAt_cos θ) (by fun_prop) (by fun_prop),
      Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm, neg_neg]
  have h2 : ∫ θ in -Real.pi..0, f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) f
    rw [neg_zero] at this
    rw [← this]
    simp [hf]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _), h2, h0, two_mul]

private lemma abs_sin_add_le {θ₀ : ℝ} (h₀ : 0 ≤ Real.sin θ₀) (s : ℝ) :
    |Real.sin (θ₀ + s)| ≤ Real.sin θ₀ + |s| := by
  rw [Real.sin_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg h₀]
    exact mul_le_of_le_one_right h₀ (Real.abs_cos_le_one _)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      Real.abs_sin_le_abs

/-- The supremum of `|sin θ| J(θ - θ₀)²` for the peak function `J(θ) = Q(cos θ)`. -/
private lemma abs_sin_mul_sq_eval_sub_le {Q : ℝ[X]} {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hQb : ∀ θ : ℝ, 0 ≤ Q.eval (Real.cos θ) ∧ Q.eval (Real.cos θ) ≤ 1 ∧
      (|θ| ≤ Real.pi → Q.eval (Real.cos θ) ≤ c * ((1 + k * |θ|) ^ 2)⁻¹))
    {θ₀ : ℝ} (h₀ : 0 ≤ Real.sin θ₀) (θ : ℝ) :
    |Real.sin θ| * Q.eval (Real.cos (θ - θ₀)) ^ 2 ≤ Real.sin θ₀ + c / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set S := Real.sin θ₀ + c / k
  set s := toIocMod Real.two_pi_pos (-Real.pi) (θ - θ₀) with hs
  have hsmem := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (θ - θ₀)
  rw [← hs] at hsmem
  have hsabs : |s| ≤ Real.pi := abs_le.2 ⟨hsmem.1.le, by linarith [hsmem.2]⟩
  have hθ : θ = (θ₀ + s) +
      (toIocDiv Real.two_pi_pos (-Real.pi) (θ - θ₀) : ℤ) * (2 * Real.pi) := by
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (θ - θ₀)
    rw [zsmul_eq_mul, ← hs] at this
    linarith
  have hsin : Real.sin θ = Real.sin (θ₀ + s) := by
    conv_lhs => rw [hθ]
    rw [Real.sin_add_int_mul_two_pi]
  have hcos : Real.cos (θ - θ₀) = Real.cos s := by
    have : θ - θ₀ = s +
        (toIocDiv Real.two_pi_pos (-Real.pi) (θ - θ₀) : ℤ) * (2 * Real.pi) := by linarith
    conv_lhs => rw [this]
    rw [Real.cos_add_int_mul_two_pi]
  rw [hsin, hcos]
  obtain ⟨hJ0, hJ1, hJ⟩ := hQb s
  set J := Q.eval (Real.cos s)
  have hsJ : |s| * J ^ 2 ≤ c / k := by
    have h1 : J * (1 + k * |s|) ^ 2 ≤ c := by
      have := hJ hsabs
      rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ hk0]
    have h2 : k * |s| ≤ (1 + k * |s|) ^ 2 := by
      have : (0 : ℝ) ≤ k * |s| := by positivity
      nlinarith
    calc |s| * J ^ 2 * k = J * J * (k * |s|) := by ring
      _ ≤ J * 1 * (1 + k * |s|) ^ 2 := by gcongr
      _ ≤ c := by rwa [mul_one]
  calc |Real.sin (θ₀ + s)| * J ^ 2 ≤ (Real.sin θ₀ + |s|) * J ^ 2 := by
        gcongr
        exact abs_sin_add_le h₀ s
    _ = Real.sin θ₀ * J ^ 2 + |s| * J ^ 2 := by ring
    _ ≤ S := add_le_add (mul_le_of_le_one_right h₀ (pow_le_one₀ hJ0 hJ1)) hsJ

/-- The key inequality for the upper bound. -/
private lemma sq_sin_mul_sq_eval_le {p Q : ℝ[X]} {k : ℕ} (hk : 1 ≤ k) (hp : p.natDegree ≤ k)
    (hQ : Q.natDegree ≤ k) (hQ1 : Q.eval 1 = 1) {c : ℝ} (hc : 1 ≤ c)
    (hQb : ∀ θ : ℝ, 0 ≤ Q.eval (Real.cos θ) ∧ Q.eval (Real.cos θ) ≤ 1 ∧
      (|θ| ≤ Real.pi → Q.eval (Real.cos θ) ≤ c * ((1 + k * |θ|) ^ 2)⁻¹))
    {θ₀ : ℝ} (h₀ : 0 ≤ Real.sin θ₀) :
    Real.sin θ₀ ^ 2 * p.eval (Real.cos θ₀) ^ 2 ≤
      3 * c * k * (Real.sin θ₀ + 1 / k) * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 := by
  set A := ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set S := Real.sin θ₀ + c / k with hS
  have : 0 ≤ S := by positivity
  have hsup : ∀ θ : ℝ, |Real.sin θ| * Q.eval (Real.cos (θ - θ₀)) ^ 2 ≤ S :=
    abs_sin_mul_sq_eval_sub_le hk hQb h₀
  set g : ℝ → ℝ := fun t ↦
    (Real.sin t * p.eval (Real.cos t) * Q.eval (Real.cos (t - θ₀))) ^ 2 with hg
  have hgc : Continuous g := by fun_prop
  have hgper : Function.Periodic g (2 * Real.pi) := by
    intro t
    have : t + 2 * Real.pi - θ₀ = (t - θ₀) + 2 * Real.pi := by ring
    simp [hg, this, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hint : ∫ t in (0 : ℝ)..2 * Real.pi, g t ≤ S * (2 * A) := by
    have h1 := hgper.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    rw [h1, hA, ← integral_sq_cos_mul_abs_sin p, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hgc.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ ↦ ?_
    have h2 : g t = p.eval (Real.cos t) ^ 2 * |Real.sin t| *
        (|Real.sin t| * Q.eval (Real.cos (t - θ₀)) ^ 2) := by
      simp only [hg]
      rw [show (Real.sin t * p.eval (Real.cos t) * Q.eval (Real.cos (t - θ₀))) ^ 2 =
        p.eval (Real.cos t) ^ 2 * Real.sin t ^ 2 * Q.eval (Real.cos (t - θ₀)) ^ 2 by ring,
        ← sq_abs (Real.sin t)]
      ring
    rw [h2, mul_comm S]
    exact mul_le_mul_of_nonneg_left (hsup t) (by positivity)
  have h := sq_sin_mul_le hp hQ θ₀ θ₀
  rw [sub_self, Real.cos_zero, hQ1, mul_one, mul_pow] at h
  refine h.trans ?_
  have h3 : (4 * (k : ℝ) + 3) * (2 * Real.pi)⁻¹ * 2 ≤ 3 * k := by
    have hpi := Real.pi_gt_three
    rw [show (4 * (k : ℝ) + 3) * (2 * Real.pi)⁻¹ * 2 = (4 * k + 3) / Real.pi by
      field_simp, div_le_iff₀ Real.pi_pos]
    nlinarith
  have h4 : S ≤ c * (Real.sin θ₀ + 1 / k) := by
    rw [hS, mul_add, mul_one_div]
    exact add_le_add (le_mul_of_one_le_left h₀ hc) le_rfl
  calc (4 * (k : ℝ) + 3) * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, g t)
      ≤ (4 * k + 3) * ((2 * Real.pi)⁻¹ * (S * (2 * A))) := by gcongr
    _ = ((4 * k + 3) * (2 * Real.pi)⁻¹ * 2) * S * A := by ring
    _ ≤ (3 * k) * (c * (Real.sin θ₀ + 1 / k)) * A := by gcongr
    _ = 3 * c * k * (Real.sin θ₀ + 1 / k) * A := by ring

/-- Bernstein's inequality for `p (cos θ)`, with the constant `3 k`. -/
private lemma abs_sub_eval_cos_le {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) {M : ℝ}
    (hM : ∀ θ : ℝ, |p.eval (Real.cos θ)| ≤ M) (a b : ℝ) :
    |p.eval (Real.cos b) - p.eval (Real.cos a)| ≤ 3 * k * M * |b - a| := by
  set q := circlePoly p k with hq
  have hqM : ∀ z : Circle, ‖q.eval (z : ℂ)‖ ≤ M := by
    intro z
    have : (z : ℂ) = Complex.exp ((Complex.arg z : ℝ) * Complex.I) := by
      rw [← Circle.coe_exp, Circle.exp_arg]
    rw [this, hq, norm_eval_circlePoly hp]
    exact hM _
  have hder : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ ((p.eval (Real.cos t) : ℝ) : ℂ))
      (q.derivative.eval (Complex.exp (θ * Complex.I)) *
          (Complex.exp (θ * Complex.I) * Complex.I) *
          Complex.exp (θ * ((-k : ℂ) * Complex.I)) +
        q.eval (Complex.exp (θ * Complex.I)) *
          (Complex.exp (θ * ((-k : ℂ) * Complex.I)) * ((-k : ℂ) * Complex.I))) θ := by
    intro θ
    have he : ∀ c : ℂ, HasDerivAt (fun t : ℝ ↦ Complex.exp (t * c))
        (Complex.exp (θ * c) * c) θ := by
      intro c
      have := ((hasDerivAt_id θ).ofReal_comp.mul_const c).cexp
      simpa using this
    have h1 := ((q.hasDerivAt (Complex.exp (θ * Complex.I))).comp θ (he Complex.I)).mul
      (he ((-k : ℂ) * Complex.I))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [hq, eval_circlePoly hp, ← Complex.exp_natCast_mul, mul_right_comm, ← Complex.exp_add,
      show (k : ℂ) * (t * Complex.I) + t * (-k * Complex.I) = 0 by ring, Complex.exp_zero, one_mul]
  have hbound : ∀ θ : ℝ, ‖q.derivative.eval (Complex.exp (θ * Complex.I)) *
          (Complex.exp (θ * Complex.I) * Complex.I) *
          Complex.exp (θ * ((-k : ℂ) * Complex.I)) +
        q.eval (Complex.exp (θ * Complex.I)) *
          (Complex.exp (θ * ((-k : ℂ) * Complex.I)) * ((-k : ℂ) * Complex.I))‖ ≤ 3 * k * M := by
    intro θ
    have h1 := AnalysisToolkit.norm_eval_derivative_le_of_forall_circle
      (natDegree_circlePoly_le p k) hqM (Circle.exp θ)
    rw [Circle.coe_exp, ← hq] at h1
    have h2 := hqM (Circle.exp θ)
    rw [Circle.coe_exp] at h2
    have h3 : ‖Complex.exp (θ * ((-k : ℂ) * Complex.I))‖ = 1 := by
      rw [show (θ : ℂ) * ((-k : ℂ) * Complex.I) = ((-(k * θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_I,
      Complex.norm_exp_ofReal_mul_I, h3, mul_one, one_mul]
    push_cast at h1
    have := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ _ ↦ (hder θ).hasDerivWithinAt) (fun θ _ ↦ hbound θ) (mem_univ a) (mem_univ b)
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h

/-- The upper bound at the points `cos θ` where `sin θ` is not small. -/
private lemma sq_eval_cos_le_of_le_sin {p Q : ℝ[X]} {k : ℕ} (hk : 1 ≤ k) (hp : p.natDegree ≤ k)
    (hQ : Q.natDegree ≤ k) (hQ1 : Q.eval 1 = 1) {c : ℝ} (hc : 1 ≤ c)
    (hQb : ∀ θ : ℝ, 0 ≤ Q.eval (Real.cos θ) ∧ Q.eval (Real.cos θ) ≤ 1 ∧
      (|θ| ≤ Real.pi → Q.eval (Real.cos θ) ≤ c * ((1 + k * |θ|) ^ 2)⁻¹))
    {θ : ℝ} (hθ : 1 / (10 * k) ≤ Real.sin θ) :
    Real.sin θ * p.eval (Real.cos θ) ^ 2 ≤ 33 * c * k * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 ∧
      p.eval (Real.cos θ) ^ 2 ≤ 330 * c * k ^ 2 * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 := by
  set A := ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < c := lt_of_lt_of_le one_pos hc
  have hs : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hθ
  have h := sq_sin_mul_sq_eval_le hk hp hQ hQ1 hc hQb hs.le
  rw [← hA] at h
  have h10 : 1 / (k : ℝ) ≤ 10 * Real.sin θ := by
    have := mul_le_mul_of_nonneg_left hθ (by norm_num : (0 : ℝ) ≤ 10)
    calc 1 / (k : ℝ) = 10 * (1 / (10 * k)) := by ring
      _ ≤ 10 * Real.sin θ := this
  have h1 : Real.sin θ * p.eval (Real.cos θ) ^ 2 ≤ 33 * c * k * A := by
    refine le_of_mul_le_mul_left ?_ hs
    calc Real.sin θ * (Real.sin θ * p.eval (Real.cos θ) ^ 2)
        = Real.sin θ ^ 2 * p.eval (Real.cos θ) ^ 2 := by ring
      _ ≤ 3 * c * k * (Real.sin θ + 1 / k) * A := h
      _ ≤ 3 * c * k * (11 * Real.sin θ) * A := by
          gcongr
          linarith
      _ = Real.sin θ * (33 * c * k * A) := by ring
  refine ⟨h1, ?_⟩
  have h2 : 1 ≤ 10 * k * Real.sin θ := by
    rw [div_le_iff₀ (by positivity)] at hθ
    linarith
  calc p.eval (Real.cos θ) ^ 2 ≤ (10 * k * Real.sin θ) * p.eval (Real.cos θ) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) h2
    _ = 10 * k * (Real.sin θ * p.eval (Real.cos θ) ^ 2) := by ring
    _ ≤ 10 * k * (33 * c * k * A) := by gcongr
    _ = 330 * c * k ^ 2 * A := by ring

/-- Bernstein's inequality transfers a bound at the points `cos θ` with `sin θ` not small to the
maximum of `|p|` on `[-1, 1]`. -/
private lemma sq_max_le_of_forall_sin {p : ℝ[X]} {k : ℕ} (hk : 1 ≤ k) (hp : p.natDegree ≤ k)
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hmax : IsMaxOn (fun s ↦ |p.eval s|) (Icc (-1) 1) u)
    {B : ℝ} (big : ∀ θ : ℝ, 1 / (10 * k) ≤ Real.sin θ → p.eval (Real.cos θ) ^ 2 ≤ B) :
    |p.eval u| ^ 2 ≤ 4 * B := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set M := |p.eval u|
  have hM : ∀ θ : ℝ, |p.eval (Real.cos θ)| ≤ M := fun θ ↦ hmax (Real.cos_mem_Icc θ)
  set θ₁ := Real.arccos u
  set δ : ℝ := 1 / (6 * k) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ6 : δ ≤ 1 / 6 := by
    rw [hδ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpi := Real.pi_gt_three
  obtain ⟨θ, hθ1, hθlo, hθhi⟩ : ∃ θ : ℝ, |θ - θ₁| = δ ∧ δ ≤ θ ∧ θ ≤ Real.pi - δ := by
    have h0 : 0 ≤ θ₁ := Real.arccos_nonneg _
    have h1 : θ₁ ≤ Real.pi := Real.arccos_le_pi _
    by_cases h : θ₁ ≤ Real.pi / 2
    · refine ⟨θ₁ + δ, ?_, by linarith, by linarith⟩
      rw [add_sub_cancel_left, abs_of_pos hδ0]
    · refine ⟨θ₁ - δ, ?_, by linarith, by linarith⟩
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]
  have hsinθ : 1 / (10 * k) ≤ Real.sin θ := by
    have h1 : 2 / Real.pi * δ ≤ Real.sin δ :=
      Real.mul_le_sin hδ0.le (by linarith)
    have h2 : Real.sin δ ≤ Real.sin θ := by
      by_cases h : θ ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hθlo
      · rw [← Real.sin_pi_sub θ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    refine le_trans ?_ (h1.trans h2)
    have h3 := Real.pi_lt_d2
    rw [hδ, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hhalf : M / 2 ≤ |p.eval (Real.cos θ)| := by
    have h := abs_sub_eval_cos_le hp hM θ θ₁
    rw [abs_sub_comm θ₁, hθ1, Real.cos_arccos hu.1 hu.2] at h
    have h1 : 3 * (k : ℝ) * M * δ = M / 2 := by
      rw [hδ]
      field_simp
      ring
    rw [h1] at h
    have := abs_sub_abs_le_abs_sub (p.eval u) (p.eval (Real.cos θ))
    linarith
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ M / 2) hhalf 2
  rw [sq_abs] at h1
  have h2 := big θ hsinθ
  linarith

/-- Upper bound. Both `k / √(1 - t²)` and `k²` bound the kernel. -/
theorem exists_sq_eval_le_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : Polynomial ℝ, p.natDegree ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1,
      √(1 - t ^ 2) * p.eval t ^ 2 ≤ C * k * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 ∧
        p.eval t ^ 2 ≤ C * (k : ℝ) ^ 2 * ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 := by
  obtain ⟨c, hc, hJ⟩ := exists_jackson 1
  refine ⟨1320 * c, by positivity, fun k hk p hp t ht ↦ ?_⟩
  obtain ⟨Q, hQ, hQ1, hQb⟩ := hJ k hk
  simp only [mul_one] at hQb
  set A := ∫ s in (-1 : ℝ)..1, p.eval s ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < c := lt_of_lt_of_le one_pos hc
  have big : ∀ θ : ℝ, 1 / (10 * k) ≤ Real.sin θ →
      Real.sin θ * p.eval (Real.cos θ) ^ 2 ≤ 33 * c * k * A ∧
        p.eval (Real.cos θ) ^ 2 ≤ 330 * c * k ^ 2 * A :=
    fun θ hθ ↦ sq_eval_cos_le_of_le_sin hk hp hQ hQ1 hc hQb hθ
  have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos ht.1 ht.2
  have hsin : Real.sin (Real.arccos t) = √(1 - t ^ 2) := Real.sin_arccos t
  have : 0 ≤ √(1 - t ^ 2) := Real.sqrt_nonneg _
  have hcka : 0 ≤ c * k * A := by positivity
  have hck2a : 0 ≤ c * k ^ 2 * A := by positivity
  by_cases hcase : 1 / (10 * k) ≤ √(1 - t ^ 2)
  · have h := big (Real.arccos t) (hsin ▸ hcase)
    rw [hcos, hsin] at h
    constructor <;> nlinarith [h.1, h.2]
  -- the case where `sin θ` is small: use Bernstein's inequality
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    (f := fun s ↦ |p.eval s|) (by fun_prop)
  set M := |p.eval u|
  have hM2 : M ^ 2 ≤ 1320 * c * k ^ 2 * A :=
    (sq_max_le_of_forall_sin hk hp hu hmax fun θ hθ ↦ (big θ hθ).2).trans_eq (by ring)
  have htM : p.eval t ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmax ht) 2
  refine ⟨?_, htM.trans hM2⟩
  calc √(1 - t ^ 2) * p.eval t ^ 2 ≤ 1 / (10 * k) * (1320 * c * k ^ 2 * A) :=
        mul_le_mul (le_of_not_ge hcase) (htM.trans hM2) (sq_nonneg _) (by positivity)
    _ = 132 * c * k * A := by
        field_simp
        ring
    _ ≤ 1320 * c * k * A := by nlinarith

/-- `(c₀ X + y)ⁿ + (c₀ X - y)ⁿ` as a polynomial in `X`, where `y² = s² (1 - X²)` and
`c₀² + s² = 1`. -/
private def symPow (c₀ s : ℝ) : ℕ → ℝ[X]
  | 0 => 2
  | 1 => C (2 * c₀) * X
  | n + 2 => C (2 * c₀) * X * symPow c₀ s (n + 1) - (X ^ 2 - C (s ^ 2)) * symPow c₀ s n

private lemma natDegree_symPow_le (c₀ s : ℝ) (n : ℕ) : (symPow c₀ s n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symPow]
  | one => exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  | more n h0 h1 =>
    rw [symPow]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have : (C (2 * c₀) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      omega
    · refine natDegree_mul_le.trans ?_
      have : (X ^ 2 - C (s ^ 2) : ℝ[X]).natDegree ≤ 2 := by
        exact (natDegree_sub_le _ _).trans (by simp)
      omega

private lemma eval_symPow {c₀ s x y : ℝ} (h1 : c₀ ^ 2 + s ^ 2 = 1)
    (h2 : y ^ 2 = s ^ 2 * (1 - x ^ 2))
    (n : ℕ) : (symPow c₀ s n).eval x = (x * c₀ + y) ^ n + (x * c₀ - y) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [symPow, eval_ofNat, pow_zero]
    norm_num
  | one =>
    simp only [symPow, eval_mul, eval_C, eval_X, pow_one]
    ring
  | more n h0 h1' =>
    have h3 : x ^ 2 - s ^ 2 = (x * c₀ + y) * (x * c₀ - y) := by
      linear_combination (-(x ^ 2)) * h1 + h2
    simp only [symPow, eval_sub, eval_mul, eval_C, eval_X, eval_pow, h0, h1']
    rw [h3]
    ring

/-- `Q (cos (θ - θ₀)) + Q (cos (θ + θ₀))` is a polynomial in `cos θ`. -/
private lemma exists_eval_cos_add (Q : ℝ[X]) (θ₀ : ℝ) :
    ∃ R : ℝ[X], R.natDegree ≤ Q.natDegree ∧ ∀ θ : ℝ,
      R.eval (Real.cos θ) = Q.eval (Real.cos (θ - θ₀)) + Q.eval (Real.cos (θ + θ₀)) := by
  refine ⟨∑ j ∈ Finset.range (Q.natDegree + 1),
    C (Q.coeff j) * symPow (Real.cos θ₀) (Real.sin θ₀) j, ?_, fun θ ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_symPow_le _ _ j).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  have h2 : (Real.sin θ * Real.sin θ₀) ^ 2 = Real.sin θ₀ ^ 2 * (1 - Real.cos θ ^ 2) := by
    rw [mul_pow, Real.sin_sq θ, mul_comm]
  rw [eval_finsetSum, eval_eq_sum_range (p := Q), eval_eq_sum_range (p := Q),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C, eval_symPow (Real.cos_sq_add_sin_sq θ₀) h2, Real.cos_sub, Real.cos_add]
  ring

/-- The integrals of `(1 + k s)⁻⁴` and `s (1 + k s)⁻⁴`. -/
private lemma integral_weight_le {k s₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s₀) {b : ℝ} (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..b, (s₀ + s) * ((1 + k * s) ^ 4)⁻¹ ≤ s₀ / (3 * k) + 1 / (2 * k ^ 2) := by
  set F : ℝ → ℝ := fun s ↦
    -(s₀ / (3 * k)) * ((1 + k * s) ^ 3)⁻¹ - 1 / (2 * k ^ 2) * ((1 + k * s) ^ 2)⁻¹ with hF
  set G : ℝ → ℝ := fun s ↦ s₀ * ((1 + k * s) ^ 4)⁻¹ + 1 / k * ((1 + k * s) ^ 3)⁻¹ with hG
  have hpos : ∀ s ∈ uIcc (0 : ℝ) b, 0 < 1 + k * s := by
    intro s hs'
    rw [uIcc_of_le hb] at hs'
    have := mul_nonneg hk.le hs'.1
    linarith
  have hd : ∀ s ∈ uIcc (0 : ℝ) b, HasDerivAt F (G s) s := by
    intro s hs'
    have h0 := (hpos s hs').ne'
    have h1 : HasDerivAt (fun s ↦ 1 + k * s) k s := by
      simpa using ((hasDerivAt_id s).const_mul k).const_add 1
    have h3 := ((h1.pow 3).inv (pow_ne_zero 3 h0)).const_mul (-(s₀ / (3 * k)))
    have h2 := ((h1.pow 2).inv (pow_ne_zero 2 h0)).const_mul (1 / (2 * k ^ 2))
    refine (h3.sub h2).congr_deriv ?_
    simp only [hG, Pi.pow_apply]
    field_simp
    ring
  have hGc : ContinuousOn G (uIcc (0 : ℝ) b) := by
    refine ContinuousOn.add (continuousOn_const.mul ?_) (continuousOn_const.mul ?_) <;>
      exact ContinuousOn.inv₀ (by fun_prop) fun s hs' ↦ pow_ne_zero _ (hpos s hs').ne'
  have hfc : ContinuousOn (fun s ↦ (s₀ + s) * ((1 + k * s) ^ 4)⁻¹) (uIcc (0 : ℝ) b) :=
    ContinuousOn.mul (by fun_prop)
      (ContinuousOn.inv₀ (by fun_prop) fun s hs' ↦ pow_ne_zero _ (hpos s hs').ne')
  have hle : ∫ s in (0 : ℝ)..b, (s₀ + s) * ((1 + k * s) ^ 4)⁻¹ ≤ ∫ s in (0 : ℝ)..b, G s := by
    refine intervalIntegral.integral_mono_on hb hfc.intervalIntegrable hGc.intervalIntegrable
      fun s hs' ↦ ?_
    have h0 := hpos s (by rwa [uIcc_of_le hb])
    have h1 : s * ((1 + k * s) ^ 4)⁻¹ ≤ 1 / k * ((1 + k * s) ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      have : s * (k * (1 + k * s) ^ 3) = k * s * (1 + k * s) ^ 3 := by ring
      rw [this, one_mul, pow_succ' _ 3]
      gcongr
      linarith
    rw [add_mul]
    exact add_le_add le_rfl h1
  refine hle.trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hGc.intervalIntegrable]
  have := hpos b right_mem_uIcc
  have h3 : 0 ≤ s₀ / (3 * k) * ((1 + k * b) ^ 3)⁻¹ := by positivity
  have h2 : 0 ≤ 1 / (2 * k ^ 2) * ((1 + k * b) ^ 2)⁻¹ := by positivity
  simp only [hF, mul_zero, add_zero, one_pow, inv_one, mul_one]
  linarith

/-- The weighted `L²` norm of a translate of the peak function `J(θ) = Q(cos θ)`. -/
private lemma integral_sq_shift_mul_abs_sin_le {Q : ℝ[X]} {k : ℕ} (hk : 1 ≤ k) {c θ₀ : ℝ}
    (hs0 : 0 ≤ Real.sin θ₀) (hJ0 : ∀ θ : ℝ, 0 ≤ Q.eval (Real.cos θ))
    (hQb : ∀ θ : ℝ, |θ| ≤ Real.pi → Q.eval (Real.cos θ) ≤ c * ((1 + k * |θ|) ^ 2)⁻¹) :
    ∫ θ in -Real.pi..Real.pi, Q.eval (Real.cos (θ - θ₀)) ^ 2 * |Real.sin θ| ≤
      c ^ 2 * (Real.sin θ₀ / k + 1 / (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set J : ℝ → ℝ := fun θ ↦ Q.eval (Real.cos θ) with hJdef
  have hJc : Continuous J := by fun_prop
  set g : ℝ → ℝ := fun θ ↦ J (θ - θ₀) ^ 2 * |Real.sin θ| with hg
  change ∫ θ in -Real.pi..Real.pi, g θ ≤ _
  -- translation by `θ₀`
  set h : ℝ → ℝ := fun s ↦ J s ^ 2 * |Real.sin (θ₀ + s)| with hh
  have hhc : Continuous h := by fun_prop
  have h2 : ∫ θ in -Real.pi..Real.pi, g θ = ∫ s in -Real.pi..Real.pi, h s := by
    have hper : Function.Periodic h (2 * Real.pi) := by
      intro s
      simp [hh, hJdef, Real.cos_add_two_pi, ← add_assoc, Real.sin_add_two_pi]
    have h3 : ∫ θ in -Real.pi..Real.pi, g θ = ∫ s in (-Real.pi - θ₀)..(Real.pi - θ₀), h s := by
      rw [← intervalIntegral.integral_comp_sub_right h θ₀]
      simp [hg, hh]
    have h4 := hper.intervalIntegral_add_eq (-Real.pi - θ₀) (-Real.pi)
    rw [show -Real.pi - θ₀ + 2 * Real.pi = Real.pi - θ₀ by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at h4
    rw [h3, h4]
  set w : ℝ → ℝ := fun s ↦ J s ^ 2 * (Real.sin θ₀ + |s|) with hw
  have hwc : Continuous w := by fun_prop
  have h3 : ∫ s in -Real.pi..Real.pi, h s ≤ ∫ s in -Real.pi..Real.pi, w s :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hhc.intervalIntegrable _ _)
      (hwc.intervalIntegrable _ _) fun s _ ↦
      mul_le_mul_of_nonneg_left (abs_sin_add_le hs0 s) (sq_nonneg _)
  have h4 : ∫ s in -Real.pi..Real.pi, w s = 2 * ∫ s in (0 : ℝ)..Real.pi, w s := by
    have h5 : ∫ s in -Real.pi..0, w s = ∫ s in (0 : ℝ)..Real.pi, w s := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) w
      rw [neg_zero] at this
      rw [← this]
      simp [hw, hJdef]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hwc.intervalIntegrable _ _) (hwc.intervalIntegrable _ _), h5, two_mul]
  have h5 : ∫ s in (0 : ℝ)..Real.pi, w s ≤
      c ^ 2 * (Real.sin θ₀ / (3 * k) + 1 / (2 * (k : ℝ) ^ 2)) := by
    have h6 : ∫ s in (0 : ℝ)..Real.pi, w s ≤
        ∫ s in (0 : ℝ)..Real.pi, c ^ 2 * ((Real.sin θ₀ + s) * ((1 + k * s) ^ 4)⁻¹) := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le (hwc.intervalIntegrable _ _)
        ?_ fun s hs ↦ ?_
      · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
          (ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ ?_)))
        rw [uIcc_of_le Real.pi_pos.le] at hs
        have := mul_nonneg hk0.le hs.1
        exact pow_ne_zero _ (by linarith)
      have hs' : |s| = s := abs_of_nonneg hs.1
      have h7 := hQb s (hs'.le.trans hs.2)
      rw [hs'] at h7
      have h8 := pow_le_pow_left₀ (hJ0 s) h7 2
      rw [mul_pow, inv_pow, ← pow_mul] at h8
      simp only [hw, hs']
      refine (mul_le_mul_of_nonneg_right h8 (add_nonneg hs0 hs.1)).trans (le_of_eq ?_)
      ring
    refine h6.trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_weight_le hk0 hs0 Real.pi_pos.le) (sq_nonneg _)
  have h6 : 4 * (Real.sin θ₀ / (3 * k) + 1 / (2 * (k : ℝ) ^ 2)) ≤
      2 * (Real.sin θ₀ / k + 1 / (k : ℝ) ^ 2) := by
    have h7 : 0 ≤ Real.sin θ₀ / k := by positivity
    have h8 : 4 * (Real.sin θ₀ / (3 * k) + 1 / (2 * (k : ℝ) ^ 2)) =
        4 / 3 * (Real.sin θ₀ / k) + 2 * (1 / (k : ℝ) ^ 2) := by
      field_simp
      ring
    linarith
  calc ∫ θ in -Real.pi..Real.pi, g θ = ∫ s in -Real.pi..Real.pi, h s := h2
    _ ≤ ∫ s in -Real.pi..Real.pi, w s := h3
    _ = 2 * ∫ s in (0 : ℝ)..Real.pi, w s := h4
    _ ≤ c ^ 2 * (Real.sin θ₀ / k + 1 / (k : ℝ) ^ 2) := by
        have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg c)
        linarith

/-- Lower bound: for every `t` there is a polynomial with `p(t) = 1` and small norm. -/
theorem exists_peak_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (-1 : ℝ) 1, ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧
      p.eval t = 1 ∧
        ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 ≤ C * (√(1 - t ^ 2) / k + 1 / (k : ℝ) ^ 2) := by
  obtain ⟨c, hc, hJ⟩ := exists_jackson 1
  refine ⟨2 * c ^ 2, by positivity, fun k hk t ht ↦ ?_⟩
  obtain ⟨Q, hQ, hQ1, hQb⟩ := hJ k hk
  simp only [mul_one] at hQb
  set θ₀ := Real.arccos t
  have hcos : Real.cos θ₀ = t := Real.cos_arccos ht.1 ht.2
  have hsin : Real.sin θ₀ = √(1 - t ^ 2) := Real.sin_arccos t
  have hs0 : 0 ≤ Real.sin θ₀ := hsin ▸ Real.sqrt_nonneg _
  set J : ℝ → ℝ := fun θ ↦ Q.eval (Real.cos θ) with hJdef
  have hJ0 : ∀ θ, 0 ≤ J θ := fun θ ↦ (hQb θ).1
  have hJc : Continuous J := by fun_prop
  obtain ⟨R, hR, hRe⟩ := exists_eval_cos_add Q θ₀
  set D := 1 + J (2 * θ₀) with hD
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (hJ0 _)
  set p := C D⁻¹ * R with hp
  have hpe : ∀ θ, p.eval (Real.cos θ) = D⁻¹ * (J (θ - θ₀) + J (θ + θ₀)) := by
    intro θ
    rw [hp, eval_mul, eval_C, hRe]
  refine ⟨p, (natDegree_C_mul_le _ _).trans (hR.trans hQ), ?_, ?_⟩
  · have h1 : J 0 = 1 := by simp [hJdef, hQ1]
    rw [← hcos, hpe, sub_self, h1, ← two_mul, ← hD, inv_mul_cancel₀]
    exact (lt_of_lt_of_le one_pos hD1).ne'
  rw [← hsin]
  -- the square of `p (cos θ)`
  have hsq : ∀ θ, p.eval (Real.cos θ) ^ 2 ≤ 2 * (J (θ - θ₀) ^ 2 + J (θ + θ₀) ^ 2) := by
    intro θ
    rw [hpe, mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hD1))).trans add_sq_le
  set g : ℝ → ℝ := fun θ ↦ J (θ - θ₀) ^ 2 * |Real.sin θ| with hg
  have hgc : Continuous g := by fun_prop
  -- reduction to one integral over a period
  have h1 : ∫ s in (-1 : ℝ)..1, p.eval s ^ 2 ≤ 2 * ∫ θ in -Real.pi..Real.pi, g θ := by
    have hsum : ∫ θ in -Real.pi..Real.pi, p.eval (Real.cos θ) ^ 2 * |Real.sin θ| ≤
        ∫ θ in -Real.pi..Real.pi, 2 * (g θ + g (-θ)) := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ ↦ ?_
      have h2 : J (-θ - θ₀) = J (θ + θ₀) := by
        simp only [hJdef]
        rw [← Real.cos_neg, show -(-θ - θ₀) = θ + θ₀ by ring]
      have h3 : 2 * (g θ + g (-θ)) =
          2 * (J (θ - θ₀) ^ 2 + J (θ + θ₀) ^ 2) * |Real.sin θ| := by
        simp only [hg, h2, Real.sin_neg, abs_neg]
        ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right (hsq θ) (abs_nonneg _)
    have h4 : ∫ θ in -Real.pi..Real.pi, g (-θ) = ∫ θ in -Real.pi..Real.pi, g θ := by
      rw [intervalIntegral.integral_comp_neg, neg_neg]
    rw [integral_sq_cos_mul_abs_sin, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hgc.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), h4] at hsum
    linarith
  have h2 : ∫ θ in -Real.pi..Real.pi, g θ ≤
      c ^ 2 * (Real.sin θ₀ / k + 1 / (k : ℝ) ^ 2) :=
    integral_sq_shift_mul_abs_sin_le hk hs0 hJ0 fun θ hθ ↦ (hQb θ).2.2 hθ
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq ?_)
  ring

end RealSampling
