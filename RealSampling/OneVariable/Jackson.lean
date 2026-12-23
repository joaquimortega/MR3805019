/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit

/-!
# Jackson kernels

Powers of Fejér kernels, as polynomials in `cos θ` (`exists_jackson`), and the peak functions on
`[0, 1]` obtained from them with `t = (1 - cos θ) / 2` (`exists_peak`). They are the one-variable
peak polynomials of M. Berman and J. Ortega-Cerdà (MR3805019). See `blueprint/M06_OneVariable.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

private lemma abs_sin_nat_mul_le (M : ℕ) (x : ℝ) : |Real.sin (M * x)| ≤ M * |Real.sin x| := by
  induction M with
  | zero => simp
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℝ) * x = n * x + x := by push_cast; ring
    rw [h, Real.sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

/-- The Fejér kernel of order `M`, normalized to be `1` at `0`, as a polynomial in `cos θ`. -/
private lemma exists_fejer (M : ℕ) (hM : 1 ≤ M) :
    ∃ D : Polynomial ℝ, D.natDegree ≤ M - 1 ∧ D.eval 1 = 1 ∧
      ∀ θ : ℝ, Real.cos θ ≠ 1 →
        D.eval (Real.cos θ) = (Real.sin (M * (θ / 2)) / (M * Real.sin (θ / 2))) ^ 2 := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  set T : Polynomial ℝ := Polynomial.Chebyshev.T ℝ M with hT
  have hroot : (1 - T).IsRoot 1 := by simp [hT]
  obtain ⟨P, hP⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  have hP1 : P.eval 1 = -(M : ℝ) ^ 2 := by
    have h := congrArg (fun q ↦ (Polynomial.derivative q).eval 1) hP
    have hd : (Polynomial.derivative T).eval 1 = (M : ℝ) ^ 2 := by
      rw [hT, Polynomial.Chebyshev.derivative_T_eval_one]
      norm_num
    simp [Polynomial.derivative_mul, hd] at h
    linarith
  refine ⟨Polynomial.C (-((M : ℝ) ^ 2)⁻¹) * P, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    by_cases hP0 : P = 0
    · simp [hP0]
    have h1 : (1 - T).natDegree ≤ M := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [hT, Polynomial.Chebyshev.natDegree_T]
      simp
    rw [hP, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hP0,
      Polynomial.natDegree_X_sub_C] at h1
    omega
  · simp [hP1, hM0]
  · intro θ hθ
    have h := congrArg (Polynomial.eval (Real.cos θ)) hP
    simp only [hT, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos] at h
    push_cast at h
    have hc : ∀ y : ℝ, Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
      intro y
      have := Real.cos_two_mul' (y / 2)
      rw [mul_div_cancel₀ y two_ne_zero] at this
      rw [this, Real.cos_sq']
      ring
    have hs : Real.sin (θ / 2) ≠ 0 := by
      intro h0
      apply hθ
      rw [hc θ, h0]
      ring
    have h2 : (M : ℝ) * θ / 2 = M * (θ / 2) := by ring
    rw [hc (M * θ), hc θ, h2] at h
    have h3 : Real.sin (M * (θ / 2)) ^ 2 = -(Real.sin (θ / 2) ^ 2 * P.eval (Real.cos θ)) := by
      rw [hc θ]
      linear_combination (1 / 2 : ℝ) * h
    rw [Polynomial.eval_mul, Polynomial.eval_C, div_pow, mul_pow, h3]
    field_simp

/-- The decay of the Fejér kernel `D` of order `M`, with `M` comparable to `k / N`. -/
private lemma fejer_mul_sq_le {N M k : ℕ} {D : Polynomial ℝ}
    (hD : ∀ θ : ℝ, Real.cos θ ≠ 1 →
      D.eval (Real.cos θ) = (Real.sin (M * (θ / 2)) / (M * Real.sin (θ / 2))) ^ 2)
    (hM1 : 1 ≤ M) (hkNM : (k : ℝ) ≤ N * M) {θ : ℝ} (hθπ : |θ| ≤ Real.pi)
    (h01 : D.eval (Real.cos θ) ≤ 1) :
    D.eval (Real.cos θ) * (1 + k * |θ|) ^ 2 ≤ max 2 (2 * Real.pi * N) ^ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM1
  rcases le_or_gt ((k : ℝ) * |θ|) 1 with h | h
  · calc D.eval (Real.cos θ) * (1 + k * |θ|) ^ 2 ≤ 1 * 2 ^ 2 := by
          gcongr
          · linarith
      _ ≤ _ := by rw [one_mul]; gcongr; exact le_max_left _ _
  have hθ0 : 0 < |θ| := by
    rcases (abs_nonneg θ).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, mul_zero] at h; linarith
  have hsin : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have h1 := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
    have h2 : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
    have h3 : |θ| / 2 = |θ / 2| := by rw [abs_div, abs_two]
    rw [h2, h3] at h1
    refine h1.trans ?_
    rcases abs_cases (θ / 2) with ⟨h4, _⟩ | ⟨h4, _⟩
    · rw [h4]; exact le_abs_self _
    · rw [h4, Real.sin_neg]; exact neg_le_abs _
  have hs0 : 0 < |Real.sin (θ / 2)| := lt_of_lt_of_le (by positivity) hsin
  have hcos : Real.cos θ ≠ 1 := by
    intro h1
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero, h1, Real.cos_sq'] at h2
    have : Real.sin (θ / 2) = 0 := by
      have : Real.sin (θ / 2) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [this, abs_zero] at hs0
    exact lt_irrefl _ hs0
  have hDle : D.eval (Real.cos θ) ≤ (Real.pi / (M * |θ|)) ^ 2 := by
    rw [hD θ hcos, ← sq_abs, abs_div, abs_mul, Nat.abs_cast]
    gcongr ?_ ^ 2
    calc |Real.sin (M * (θ / 2))| / (M * |Real.sin (θ / 2)|)
        ≤ 1 / (M * (|θ| / Real.pi)) := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = Real.pi / (M * |θ|) := by field_simp
  calc D.eval (Real.cos θ) * (1 + k * |θ|) ^ 2
      ≤ (Real.pi / (M * |θ|)) ^ 2 * (2 * (k * |θ|)) ^ 2 := by
        gcongr
        linarith
    _ = (2 * Real.pi * (k / M)) ^ 2 := by field_simp
    _ ≤ (2 * Real.pi * N) ^ 2 := by
        gcongr
        rw [div_le_iff₀ hMr]
        exact hkNM
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The Fejér kernel of order `M` is close to `1` near `0`. -/
private lemma one_sub_le_fejer {M : ℕ} {D : Polynomial ℝ} (hD1 : D.eval 1 = 1)
    (hD : ∀ θ : ℝ, Real.cos θ ≠ 1 →
      D.eval (Real.cos θ) = (Real.sin (M * (θ / 2)) / (M * Real.sin (θ / 2))) ^ 2)
    (hM1 : 1 ≤ M) {θ : ℝ} (hu1 : (M : ℝ) * |θ| / 2 ≤ 1) :
    1 - ((M : ℝ) * |θ| / 2) ^ 2 / 3 ≤ D.eval (Real.cos θ) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM1
  set u : ℝ := M * |θ| / 2 with hudef
  have hu0 : 0 ≤ u := by positivity
  by_cases hθ : Real.cos θ = 1
  · rw [hθ, hD1]
    linarith [sq_nonneg u]
  have hs : Real.sin (θ / 2) ≠ 0 := by
    intro h0
    apply hθ
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero, Real.cos_sq', h0] at h2
    simpa using h2
  have hθ0 : 0 < |θ| := abs_pos.2 fun h ↦ hs (by simp [h])
  have hupos : 0 < u := by positivity
  have h6 : u - u ^ 3 / 6 ≤ Real.sin u := (Real.sin_gt_sub_cube hupos).le
  have h7 : 0 ≤ 1 - u ^ 2 / 6 := by nlinarith
  have h8 : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_div, abs_two]
  have h9 : |Real.sin (M * (θ / 2))| = |Real.sin u| := by
    rcases abs_cases θ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hudef, h, mul_div_assoc]
    · rw [hudef, h, mul_neg, neg_div, Real.sin_neg, abs_neg, mul_div_assoc]
  have h10 : 1 - u ^ 2 / 6 ≤ |Real.sin (M * (θ / 2))| / (M * |Real.sin (θ / 2)|) := by
    rw [le_div_iff₀ (mul_pos hMr (abs_pos.2 hs)), h9]
    calc (1 - u ^ 2 / 6) * (M * |Real.sin (θ / 2)|)
        ≤ (1 - u ^ 2 / 6) * (M * (|θ| / 2)) := by gcongr
      _ = u - u ^ 3 / 6 := by rw [hudef]; ring
      _ ≤ |Real.sin u| := h6.trans (le_abs_self _)
  have h11 := pow_le_pow_left₀ h7 h10 2
  rw [hD θ hθ, ← sq_abs (Real.sin _ / _), abs_div, abs_mul, Nat.abs_cast]
  refine le_trans ?_ h11
  nlinarith [sq_nonneg (u ^ 2)]

/-- The Jackson kernels with all the bounds that are used below. -/
private lemma exists_jackson_aux (N k : ℕ) (hk : 1 ≤ k) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ k ∧ Q.eval 1 = 1 ∧
      ∀ θ : ℝ, 0 ≤ Q.eval (Real.cos θ) ∧ Q.eval (Real.cos θ) ≤ 1 ∧
        (|θ| ≤ Real.pi →
          Q.eval (Real.cos θ) ≤ max 2 (2 * Real.pi * N) ^ (2 * N) * ((1 + k * |θ|) ^ (2 * N))⁻¹) ∧
        (k * |θ| ≤ (N + 1 : ℝ)⁻¹ → 1 / 2 ≤ Q.eval (Real.cos θ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, by simp, by simp, fun θ ↦ ?_⟩
    norm_num
  set M : ℕ := k / N + 1 with hMdef
  have hM1 : 1 ≤ M := Nat.le_add_left _ _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM1
  have hkNM : (k : ℝ) ≤ N * M := by
    exact_mod_cast (Nat.lt_mul_div_succ k hN).le
  have hM2k : (M : ℝ) ≤ 2 * k := by
    have h1 : k / N ≤ k := Nat.div_le_self _ _
    exact_mod_cast (show M ≤ 2 * k by rw [hMdef]; omega)
  obtain ⟨D, hDdeg, hD1, hD⟩ := exists_fejer M hM1
  refine ⟨D ^ N, ?_, by simp [hD1], fun θ ↦ ?_⟩
  · refine Polynomial.natDegree_pow_le.trans ?_
    calc N * D.natDegree ≤ N * (k / N) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ k := Nat.mul_div_le _ _
  have h01 : 0 ≤ D.eval (Real.cos θ) ∧ D.eval (Real.cos θ) ≤ 1 := by
    by_cases hθ : Real.cos θ = 1
    · rw [hθ, hD1]; norm_num
    rw [hD θ hθ]
    refine ⟨sq_nonneg _, ?_⟩
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_mul, Nat.abs_cast]
    exact div_le_one_of_le₀ (abs_sin_nat_mul_le _ _) (by positivity)
  rw [Polynomial.eval_pow]
  refine ⟨pow_nonneg h01.1 _, pow_le_one₀ h01.1 h01.2, fun hθπ ↦ ?_, fun hsmall ↦ ?_⟩
  · have key := fejer_mul_sq_le hD hM1 hkNM hθπ h01.2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_mul (1 + (k : ℝ) * |θ|),
      ← mul_pow, pow_mul (max (2 : ℝ) _)]
    exact pow_le_pow_left₀ (mul_nonneg h01.1 (sq_nonneg _)) key N
  · have hN1 : (0 : ℝ) < N + 1 := by positivity
    have hu : (M : ℝ) * |θ| ≤ 2 * (N + 1 : ℝ)⁻¹ := by
      calc (M : ℝ) * |θ| ≤ 2 * k * |θ| := by gcongr
        _ ≤ 2 * (N + 1 : ℝ)⁻¹ := by rw [mul_assoc]; gcongr
    set u : ℝ := M * |θ| / 2 with hudef
    have hu0 : 0 ≤ u := by positivity
    have huN : u ≤ (N + 1 : ℝ)⁻¹ := by rw [hudef]; linarith
    have hu1 : u ≤ 1 := huN.trans (inv_le_one_of_one_le₀ (by simp))
    have hlow : 1 - u ^ 2 / 3 ≤ D.eval (Real.cos θ) := one_sub_le_fejer hD1 hD hM1 hu1
    have hb : 1 + (N : ℝ) * (-(u ^ 2 / 3)) ≤ (1 + -(u ^ 2 / 3)) ^ N :=
      one_add_mul_le_pow (by nlinarith) N
    have hNu : (N : ℝ) * u ^ 2 ≤ 1 := by
      have h1 : (N : ℝ) * u ≤ 1 := by
        calc (N : ℝ) * u ≤ (N + 1) * (N + 1 : ℝ)⁻¹ := by gcongr; linarith
          _ = 1 := mul_inv_cancel₀ hN1.ne'
      calc (N : ℝ) * u ^ 2 = (N * u) * u := by ring
        _ ≤ 1 * 1 := mul_le_mul h1 hu1 hu0 zero_le_one
        _ = 1 := one_mul 1
    calc (1 : ℝ) / 2 ≤ 1 + (N : ℝ) * (-(u ^ 2 / 3)) := by linarith
      _ ≤ (1 + -(u ^ 2 / 3)) ^ N := hb
      _ ≤ D.eval (Real.cos θ) ^ N := by
          refine pow_le_pow_left₀ (by nlinarith) ?_ N
          linarith

/-- For every `N` there are trigonometric polynomials `J` of degree at most `k`, even, with `J(0)
= 1` and `0 ≤ J(θ) ≤ C (1 + k |θ|)^{-2N}` for `|θ| ≤ π`. They are polynomials in `cos θ`. -/
theorem exists_jackson (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ Q : Polynomial ℝ, Q.natDegree ≤ k ∧ Q.eval 1 = 1 ∧
      ∀ θ : ℝ, 0 ≤ Q.eval (Real.cos θ) ∧ Q.eval (Real.cos θ) ≤ 1 ∧
        (|θ| ≤ Real.pi → Q.eval (Real.cos θ) ≤ C * ((1 + k * |θ|) ^ (2 * N))⁻¹) := by
  refine ⟨max 2 (2 * Real.pi * N) ^ (2 * N),
    one_le_pow₀ (one_le_two.trans (le_max_left _ _)), fun k hk ↦ ?_⟩
  obtain ⟨Q, hdeg, h1, h⟩ := exists_jackson_aux N k hk
  exact ⟨Q, hdeg, h1, fun θ ↦ ⟨(h θ).1, (h θ).2.1, (h θ).2.2.1⟩⟩

/-- Polynomial peak functions on `[0, 1]`: `Q(0) = 1`, `0 ≤ Q(t) ≤ C (1 + k √t)^{-2N}`, and `Q(t)
≥ 1/2` for `√t ≤ c / k`. -/
theorem exists_peak (N : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∃ Q : Polynomial ℝ, Q.natDegree ≤ k ∧ Q.eval 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Q.eval t ∧ Q.eval t ≤ C * ((1 + k * √t) ^ (2 * N))⁻¹ ∧
        (√t ≤ c / k → 1 / 2 ≤ Q.eval t) := by
  have hπ := Real.pi_pos
  refine ⟨max 2 (2 * Real.pi * N) ^ (2 * N), (Real.pi * (N + 1))⁻¹,
    one_le_pow₀ (one_le_two.trans (le_max_left _ _)), by positivity, fun k hk ↦ ?_⟩
  obtain ⟨Q, hdeg, h1, h⟩ := exists_jackson_aux N k hk
  refine ⟨Q.comp (1 - 2 * Polynomial.X), ?_, by simp [h1], fun t ht ↦ ?_⟩
  · refine Polynomial.natDegree_comp_le.trans ?_
    have h2 : (1 - 2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by compute_degree
    exact (Nat.mul_le_mul hdeg h2).trans (mul_one k).le
  set θ : ℝ := Real.arccos (1 - 2 * t)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have habs : |θ| = θ := abs_of_nonneg hθ0
  have hcos : Real.cos θ = 1 - 2 * t :=
    Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])
  have hs0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsqrt : √t = Real.sin (θ / 2) := by
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero, hcos, Real.cos_sq'] at h2
    have h3 : t = Real.sin (θ / 2) ^ 2 := by linarith
    rw [h3, Real.sqrt_sq hs0]
  have hle : √t ≤ θ := by
    rw [hsqrt]
    exact (Real.sin_le (by linarith)).trans (by linarith)
  have hge : θ ≤ Real.pi * √t := by
    have h2 := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    have h3 : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
    rw [h3, ← hsqrt, div_le_iff₀ hπ] at h2
    linarith
  have heval : (Q.comp (1 - 2 * Polynomial.X)).eval t = Q.eval (Real.cos θ) := by
    simp [hcos]
  rw [heval]
  obtain ⟨h0, -, hup, hlow⟩ := h θ
  refine ⟨h0, ?_, fun hsmall ↦ hlow ?_⟩
  · refine (hup (habs.trans_le hθπ)).trans ?_
    rw [habs]
    gcongr
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [habs]
    calc (k : ℝ) * θ ≤ k * (Real.pi * ((Real.pi * (N + 1))⁻¹ / k)) := by
          gcongr
          exact hge.trans (by gcongr)
      _ = (N + 1 : ℝ)⁻¹ := by field_simp [hk0.ne']

end RealSampling
