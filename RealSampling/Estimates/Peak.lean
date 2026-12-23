/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.OneVariable.Jackson
public import RealSampling.Geometry.Volume

/-!
# The lower bound of the kernel

The lower bound in (1.4), with explicit peak polynomials instead of `∂̄`-estimates. It does not
need that `M` is algebraic. See `blueprint/M09_Estimates.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- A dyadic bound for `(1 + s) ^ (-p)` on `[0, 2 ^ J]`. -/
private lemma inv_one_add_pow_le {s : ℝ} (hs : 0 ≤ s) (p J : ℕ) (hsJ : s ≤ 2 ^ J) :
    ((1 + s) ^ p)⁻¹ ≤ (if s ≤ 1 then 1 else 0) +
      ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (p * j))⁻¹ * (if s ≤ 2 ^ (j + 1) then 1 else 0) := by
  have hnonneg : ∀ j ∈ Finset.range (J + 1),
      (0 : ℝ) ≤ ((2 : ℝ) ^ (p * j))⁻¹ * (if s ≤ 2 ^ (j + 1) then 1 else 0) := fun j _ ↦
    mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  by_cases h1 : s ≤ 1
  · rw [ite_eq_left h1]
    refine le_add_of_le_of_nonneg (inv_le_one_of_one_le₀ ?_) (Finset.sum_nonneg hnonneg)
    exact one_le_pow₀ (by linarith)
  rw [ite_eq_right h1, zero_add]
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, (2 : ℝ) ^ j ≤ s ∧ s < 2 ^ (j + 1) :=
    exists_nat_pow_near (le_of_lt (not_le.1 h1)) one_lt_two
  have hjJ : j < J + 1 := by
    have : (2 : ℝ) ^ j < 2 ^ (J + 1) :=
      (hj1.trans hsJ).trans_lt (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self J))
    exact (pow_lt_pow_iff_right₀ one_lt_two).1 this
  refine le_trans ?_ (Finset.single_le_sum hnonneg (Finset.mem_range.2 hjJ))
  rw [ite_eq_left hj2.le, mul_one, mul_comm p j, pow_mul]
  gcongr
  linarith

/-- The integral of `(1 + κ |y - x|) ^ (-4 (n + 1))` is at most `C κ⁻ⁿ`. -/
private lemma integral_inv_one_add_le [IsFiniteMeasure (vol n M)] {C : ℝ} (hC : 0 < C)
    (hball : ∀ (x : M) (r : ℝ), 0 < r → (vol n M).real (closedBall x r) ≤ C * r ^ n)
    (x : M) {κ : ℝ} (hκ : 0 < κ) (J : ℕ) (hJ : ∀ y : M, κ * dist y x ≤ 2 ^ J) :
    ∫ y, ((1 + κ * dist y x) ^ (4 * (n + 1)))⁻¹ ∂vol n M ≤ C * (1 + 2 ^ (n + 1)) * (κ⁻¹) ^ n := by
  set p := 4 * (n + 1)
  have hind : ∀ r : ℝ, 0 ≤ r → ∀ y : M,
      (if κ * dist y x ≤ r then (1 : ℝ) else 0) = (closedBall x (r / κ)).indicator 1 y := by
    intro r _ y
    by_cases h : κ * dist y x ≤ r
    · rw [ite_eq_left h, indicator_of_mem, Pi.one_apply]
      rw [mem_closedBall, le_div_iff₀ hκ, mul_comm]; exact h
    · rw [ite_eq_right h, indicator_of_notMem]
      rw [mem_closedBall, le_div_iff₀ hκ, mul_comm]; exact h
  have hint : ∀ r : ℝ, Integrable ((closedBall x r).indicator (1 : M → ℝ)) (vol n M) := fun r ↦
    (integrable_const (1 : ℝ)).indicator measurableSet_closedBall
  set g : M → ℝ := fun y ↦ (closedBall x (1 / κ)).indicator 1 y +
    ∑ j ∈ Finset.range (J + 1),
      ((2 : ℝ) ^ (p * j))⁻¹ * (closedBall x (2 ^ (j + 1) / κ)).indicator 1 y with hg
  have hgint : Integrable g (vol n M) :=
    (hint _).add (integrable_finsetSum _ fun j _ ↦ (hint _).const_mul _)
  have hle : ∫ y, ((1 + κ * dist y x) ^ p)⁻¹ ∂vol n M ≤ ∫ y, g y ∂vol n M := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ ?_) hgint
      (Eventually.of_forall fun y ↦ ?_)
    · have : (0 : ℝ) ≤ κ * dist y x := by positivity
      positivity
    · have h := inv_one_add_pow_le (s := κ * dist y x) (by positivity) p J (hJ y)
      rw [hind 1 zero_le_one y] at h
      refine h.trans (le_of_eq ?_)
      simp only [hg]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hind (2 ^ (j + 1)) (by positivity) y]
  refine hle.trans ?_
  have hval : ∫ y, g y ∂vol n M = (vol n M).real (closedBall x (1 / κ)) +
      ∑ j ∈ Finset.range (J + 1),
        ((2 : ℝ) ^ (p * j))⁻¹ * (vol n M).real (closedBall x (2 ^ (j + 1) / κ)) := by
    rw [hg, integral_add (hint _) (integrable_finsetSum _ fun j _ ↦ (hint _).const_mul _),
      integral_indicator_one measurableSet_closedBall,
      integral_finsetSum _ fun j _ ↦ (hint _).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_indicator_one measurableSet_closedBall]
  rw [hval]
  have hterm : ∀ j : ℕ, ((2 : ℝ) ^ (p * j))⁻¹ * (vol n M).real (closedBall x (2 ^ (j + 1) / κ)) ≤
      C * (κ⁻¹) ^ n * 2 ^ n * (1 / 2) ^ j := by
    intro j
    have h1 := hball x (2 ^ (j + 1) / κ) (by positivity)
    have h2 : ((2 : ℝ) ^ (p * j))⁻¹ * (2 ^ (j + 1)) ^ n ≤ 2 ^ n * (1 / 2) ^ j := by
      rw [one_div, inv_pow, ← pow_mul, inv_mul_le_iff₀ (by positivity), ← mul_assoc,
        le_mul_inv_iff₀ (by positivity), ← pow_add, ← pow_add]
      refine pow_le_pow_right₀ one_le_two ?_
      have : (n + 1) * j ≤ p * j := Nat.mul_le_mul_right j (by omega)
      linarith
    calc ((2 : ℝ) ^ (p * j))⁻¹ * (vol n M).real (closedBall x (2 ^ (j + 1) / κ))
        ≤ ((2 : ℝ) ^ (p * j))⁻¹ * (C * (2 ^ (j + 1) / κ) ^ n) := by gcongr
      _ = C * (κ⁻¹) ^ n * (((2 : ℝ) ^ (p * j))⁻¹ * (2 ^ (j + 1)) ^ n) := by
          rw [div_eq_mul_inv, mul_pow]; ring
      _ ≤ C * (κ⁻¹) ^ n * (2 ^ n * (1 / 2) ^ j) := by gcongr
      _ = C * (κ⁻¹) ^ n * 2 ^ n * (1 / 2) ^ j := by ring
  have h0 := hball x (1 / κ) (by positivity)
  rw [one_div κ] at h0 ⊢
  have hsum := (Finset.sum_le_sum fun j (_ : j ∈ Finset.range (J + 1)) ↦ hterm j)
  rw [← Finset.mul_sum] at hsum
  have h2 : ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j ≤ 2 := sum_geometric_two_le _
  have h3 : C * (κ⁻¹) ^ n * 2 ^ n * ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j ≤
      C * (κ⁻¹) ^ n * 2 ^ n * 2 := by gcongr
  refine (add_le_add h0 (hsum.trans h3)).trans (le_of_eq ?_)
  rw [pow_succ]; ring

/-- The square integral of a function with the decay of a peak polynomial. -/
private lemma integral_sq_le_of_decay [CompactSpace M] [IsFiniteMeasure (vol n M)] {C : ℝ}
    (hC : 0 < C)
    (hball : ∀ (x : M) (r : ℝ), 0 < r → (vol n M).real (closedBall x r) ≤ C * r ^ n)
    (x : M) {κ : ℝ} (hκ : 0 < κ) (J : ℕ) (hJ : ∀ y : M, κ * dist y x ≤ 2 ^ J) {CQ : ℝ}
    {f : M → ℝ} (hf : ∀ y, f y ^ 2 ≤ CQ ^ 2 * ((1 + κ * dist y x) ^ (4 * (n + 1)))⁻¹) :
    ∫ y, f y ^ 2 ∂vol n M ≤ CQ ^ 2 * (C * (1 + 2 ^ (n + 1)) * (κ⁻¹) ^ n) := by
  have hint : Integrable (fun y : M ↦ ((1 + κ * dist y x) ^ (4 * (n + 1)))⁻¹) (vol n M) := by
    have hc : Continuous fun y : M ↦ ((1 + κ * dist y x) ^ (4 * (n + 1)))⁻¹ := by
      refine Continuous.inv₀ (by fun_prop) fun y ↦ ?_
      have : 0 < 1 + κ * dist y x := by positivity
      positivity
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y ↦ sq_nonneg _)
    (hint.const_mul (CQ ^ 2)) (Eventually.of_forall hf)).trans ?_
  rw [integral_const_mul]
  gcongr
  exact integral_inv_one_add_le hC hball x hκ J hJ

/-- A polynomial `Q` of degree `d` evaluated at `(dist y x / R) ^ 2` is a polynomial of degree
`2 d` in `y`. -/
private lemma exists_polyFun_eq_eval_sq_dist (x : M) (R : ℝ) {Q : Polynomial ℝ} {k : ℕ}
    (hQk : 2 * Q.natDegree ≤ k) :
    ∃ P : MvPolynomial (Fin m) ℝ, P.totalDegree ≤ k ∧
      ∀ y : M, polyFun M P y = Q.eval ((dist y x / R) ^ 2) := by
  set S : MvPolynomial (Fin m) ℝ := MvPolynomial.C (R ^ 2)⁻¹ *
    ∑ i, (MvPolynomial.X i - MvPolynomial.C ((x : Rn m) i)) ^ 2 with hS
  have hSdeg : S.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      (MvPolynomial.totalDegree_pow _ _).trans ?_
    have := (MvPolynomial.totalDegree_sub_C_le (MvPolynomial.X (R := ℝ) i) ((x : Rn m) i)).trans
      (MvPolynomial.totalDegree_X i).le
    omega
  refine ⟨Polynomial.aeval S Q, ?_, fun y ↦ ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    have hj' : j ≤ Q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    calc j * S.totalDegree ≤ Q.natDegree * 2 := Nat.mul_le_mul hj' hSdeg
      _ ≤ k := by omega
  · have hSeval : MvPolynomial.eval (fun i ↦ (y : Rn m) i) S = (dist y x / R) ^ 2 := by
      simp only [hS, map_mul, MvPolynomial.eval_C, map_sum, map_pow, map_sub,
        MvPolynomial.eval_X]
      rw [div_pow, Subtype.dist_eq, EuclideanSpace.dist_sq_eq, div_eq_inv_mul]
      simp [Real.dist_eq, sq_abs]
    have : MvPolynomial.eval (fun i ↦ (y : Rn m) i) (Polynomial.aeval S Q) =
        Q.eval (MvPolynomial.eval (fun i ↦ (y : Rn m) i) S) := by
      rw [← MvPolynomial.coe_aeval_eq_eval]
      exact (Polynomial.aeval_algHom_apply (MvPolynomial.aeval fun i ↦ (y : Rn m) i) S Q).symm
    rw [hSeval] at this
    exact this

/-- Peak polynomials on a compact submanifold. -/
theorem exists_peak_polySpace (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : M, ∃ f ∈ polySpace M k, f x = 1 ∧
      (∀ y, dist y x ≤ c / k → 1 / 2 ≤ f y) ∧ ∫ y, f y ^ 2 ∂vol n M ≤ C * ((k : ℝ) ^ n)⁻¹ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  obtain ⟨CB, hCB, hball⟩ := exists_vol_ball_le hM hs
  obtain ⟨CQ, cQ, hCQ, hcQ, hpeak⟩ := exists_peak (n + 1)
  set R : ℝ := diam M + 1
  have hR0 : 0 < R := by have := diam_nonneg (s := M); linarith
  have hdist : ∀ x y : M, dist y x < R := fun x y ↦ by
    have := dist_le_diam_of_mem hM.isBounded y.property x.property
    rw [Subtype.dist_eq]; linarith
  set V := (vol n M).real univ with hV
  set C₁ := CQ ^ 2 * (CB * (1 + 2 ^ (n + 1))) * (3 * R) ^ n with hC₁
  have hC₁0 : 0 < C₁ := by
    have : 0 < CQ := by linarith
    positivity
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨C₁ + V + 1, cQ * R, by positivity, by positivity, fun k hk x ↦ ?_⟩
  rcases hk.lt_or_eq with hk2 | hk1
  swap
  · -- `k = 1`: the constant function.
    subst hk1
    refine ⟨polyFun M 1, Submodule.mem_map_of_mem ?_, by simp [polyFun], fun y _ ↦ ?_, ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree]; simp
    · norm_num [polyFun]
    · simp only [polyFun, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_pow, integral_const,
        smul_eq_mul, mul_one, Nat.cast_one, inv_one]
      rw [← hV]; linarith
  set k' := k / 2
  have hk'1 : 1 ≤ k' := by omega
  have hk'0 : (0 : ℝ) < k' := by exact_mod_cast hk'1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h3k : (k : ℝ) ≤ 3 * k' := by exact_mod_cast (by omega : k ≤ 3 * k')
  have hk'k : (k' : ℝ) ≤ k := by exact_mod_cast (by omega : k' ≤ k)
  obtain ⟨Q, hQdeg, hQ0, hQ⟩ := hpeak k' hk'1
  set t : M → ℝ := fun y ↦ (dist y x / R) ^ 2 with ht
  obtain ⟨P, hPdeg, hP⟩ := exists_polyFun_eq_eval_sq_dist x R (Q := Q) (k := k) (by omega)
  have hf : ∀ y : M, polyFun M P y = Q.eval (t y) := hP
  have htI : ∀ y : M, t y ∈ Icc (0 : ℝ) 1 := fun y ↦ by
    refine ⟨sq_nonneg _, pow_le_one₀ (by positivity) ?_⟩
    rw [div_le_one hR0]; exact (hdist x y).le
  have hsqrt : ∀ y : M, √(t y) = dist y x / R := fun y ↦ Real.sqrt_sq (by positivity)
  refine ⟨polyFun M P, Submodule.mem_map_of_mem ((MvPolynomial.mem_restrictTotalDegree _ _ _).2
    hPdeg), ?_, fun y hy ↦ ?_, ?_⟩
  · rw [hf]
    have : t x = 0 := by simp [ht]
    rw [this, hQ0]
  · rw [hf]
    refine (hQ _ (htI y)).2.2 ?_
    rw [hsqrt, div_le_iff₀ hR0, div_mul_eq_mul_div]
    refine hy.trans ?_
    gcongr
  · set κ : ℝ := k' / R with hκ
    have hκ0 : 0 < κ := by positivity
    have hJ : ∀ y : M, κ * dist y x ≤ 2 ^ k' := fun y ↦ by
      have h1 : κ * dist y x ≤ k' := by
        rw [hκ, div_mul_eq_mul_div, div_le_iff₀ hR0]
        exact mul_le_mul_of_nonneg_left (hdist x y).le hk'0.le
      exact h1.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    have hpt : ∀ y : M, polyFun M P y ^ 2 ≤ CQ ^ 2 * ((1 + κ * dist y x) ^ (4 * (n + 1)))⁻¹ := by
      intro y
      have h := hQ _ (htI y)
      have e : (k' : ℝ) * √(t y) = κ * dist y x := by rw [hsqrt, hκ]; ring
      rw [hf, show 4 * (n + 1) = 2 * (n + 1) * 2 by ring, pow_mul, ← inv_pow, ← mul_pow, ← e]
      exact pow_le_pow_left₀ h.1 h.2.1 2
    have h1 := integral_sq_le_of_decay hCB hball x hκ0 k' hJ (CQ := CQ) (f := polyFun M P) hpt
    have h2 : κ⁻¹ ≤ 3 * R * (k : ℝ)⁻¹ := by
      rw [hκ, inv_div, ← div_eq_mul_inv, div_le_div_iff₀ hk'0 hk0]
      nlinarith
    have h3 : ∫ y, polyFun M P y ^ 2 ∂vol n M ≤ C₁ * ((k : ℝ) ^ n)⁻¹ := by
      refine h1.trans ?_
      have : (κ⁻¹) ^ n ≤ (3 * R) ^ n * ((k : ℝ) ^ n)⁻¹ := by
        rw [← inv_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h2 n
      calc CQ ^ 2 * (CB * (1 + 2 ^ (n + 1)) * (κ⁻¹) ^ n)
          ≤ CQ ^ 2 * (CB * (1 + 2 ^ (n + 1)) * ((3 * R) ^ n * ((k : ℝ) ^ n)⁻¹)) := by gcongr
        _ = C₁ * ((k : ℝ) ^ n)⁻¹ := by rw [hC₁]; ring
    refine h3.trans ?_
    gcongr
    linarith

end RealSampling
