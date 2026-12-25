/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.BernsteinWalsh
public import Pluripotential.Variety.Gram

/-!
# The Bergman measures on a variety do not lose mass at the ends of the good part

The mass of the Bergman measures where the exhaustion function is greater than `A` is `O(A^{-1/2})`,
with a constant that depends only on a few bounds of the measure and of the weight. By the
inequality of Bernstein and Walsh the multiples of a power of the polynomial `D` are exponentially
small, pointwise, where the exhaustion function is large; these multiples are almost all the space.
See `blueprint/M18_Varieties.md`, section 5 (there the first step is done with Jensen's inequality).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- A lower bound of a polynomial without zeros on a ball. -/
private lemma exists_le_sq_norm_polyEval {a : Cn n} {r : ℝ} (hr : 0 < r)
    (hD : ∀ w ∈ closedBall a r, polyEval D w ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ w ∈ closedBall a r, c ≤ ‖polyEval D w‖ ^ 2 := by
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_closedBall a r).exists_isMinOn
    (nonempty_closedBall.2 hr.le) ((continuous_polyEval D).norm.pow 2).continuousOn
  have := norm_pos_iff.2 (hD w₀ hw₀)
  exact ⟨min 1 (‖polyEval D w₀‖ ^ 2), by positivity, min_le_left _ _,
    fun w hw ↦ (min_le_right _ _).trans (hmin hw)⟩

/-- The bound of `p` over the ball gives a bound of the quotient `q` of `p` by `(D ∘ π) ^ j` on the
good part, by the inequality of Bernstein and Walsh. -/
private lemma sq_norm_quotient_le {a : Cn n} {r C c B : ℝ} {j k k' : ℕ} (hC1 : 1 ≤ C)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hc : ∀ w ∈ closedBall a r, c ≤ ‖polyEval D w‖ ^ 2) (hjk : j ≤ k)
    (hk' : k' ≤ k) {p q : MvPolynomial (Fin m) ℂ} (hB : 0 ≤ B)
    (hC : ∀ M : ℝ, (∀ y ∈ goodPart X π D, π y ∈ closedBall a r → ‖polyEval q y‖ ^ 2 ≤ M) →
      ∀ y ∈ goodPart X π D, ‖polyEval q y‖ ^ 2 ≤ M * C ^ k' * (1 + ‖y‖ ^ 2) ^ k')
    (hpq : ∀ x ∈ X, polyEval p x = polyEval D (π x) ^ j * polyEval q x)
    (hp : ∀ y ∈ goodPart X π D, π y ∈ closedBall a r → ‖polyEval p y‖ ^ 2 ≤ B) {y : Cn m}
    (hy : y ∈ goodPart X π D) :
    ‖polyEval q y‖ ^ 2 ≤ B * Real.exp (k * -Real.log c) * Real.exp (k * Real.log C) *
      Real.exp (k' * logWeight y) := by
  refine (hC (B * Real.exp (k * -Real.log c)) (fun x hx hxb ↦ ?_) y hy).trans ?_
  · have h1 := hp x hx hxb
    rw [hpq x hx.1, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm j 2, pow_mul] at h1
    have h2 : Real.exp (k * Real.log c) ≤ (‖polyEval D (π x)‖ ^ 2) ^ j := by
      rw [Real.exp_natCast_mul, Real.exp_log hc0]
      exact (pow_le_pow_of_le_one hc0.le hc1 hjk).trans (pow_le_pow_left₀ hc0.le (hc _ hxb) j)
    rw [mul_neg, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans h1
  · rw [Real.exp_natCast_mul k' (logWeight y), Real.exp_natCast_mul k (Real.log C), logWeight,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
    gcongr

/-- The multiples of `(D ∘ π) ^ j` are small where the exhaustion function is large. The number `P`
is the square of the norm of `p`. -/
private lemma IsCover.exists_sq_norm_mul_exp_le (hX : IsCover X π D d) {a : Cn n} {r : ℝ}
    (hr : 0 < r) (hD : ∀ w ∈ closedBall a r, polyEval D w ≠ 0) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ j k : ℕ, 1 ≤ j → j * (D.totalDegree + 1) ≤ k → ∀ ψ : Cn m → ℝ,
      (∀ y, logWeight y - C₁ ≤ ψ y) → ∀ (p : MvPolynomial (Fin m) ℂ) (P A : ℝ), 0 ≤ P →
        evalOn X p ∈ multiples X π D j (k - j * (D.totalDegree + 1)) →
        (∀ y ∈ goodPart X π D, π y ∈ closedBall a r →
          ‖polyEval p y‖ ^ 2 ≤ Real.exp (C₁ * k) * P) →
        ∀ y ∈ X, y ∈ {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}ᶜ →
          ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ≤ Real.exp (C₂ * k - j * A) * P := by
  obtain ⟨C, hC1, hC⟩ := hX.exists_sq_norm_polyEval_le a hr
  obtain ⟨c, hc0, hc1, hc⟩ := exists_le_sq_norm_polyEval hr hD
  have lC := Real.log_nonneg hC1
  have lc := Real.log_nonpos hc0.le hc1
  refine ⟨2 * C₁ + Real.log C - Real.log c, by linarith,
    fun j k hj hjk ψ hψ p P A hP hp hpP y hyX hyA ↦ ?_⟩
  obtain ⟨g, hg, hgp⟩ := Submodule.mem_map.1 hp
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hg
  have hpq : ∀ x ∈ X, polyEval p x = polyEval D (π x) ^ j * polyEval q x := fun x hx ↦
    (congrFun hgp ⟨x, hx⟩).symm
  by_cases hy : y ∈ goodPart X π D
  swap
  · have h0 : polyEval D (π y) = 0 := by
      by_contra h0
      exact hy ⟨hyX, h0⟩
    rw [hpq y hyX, h0, zero_pow (by omega), zero_mul, norm_zero, zero_pow two_ne_zero, zero_mul]
    positivity
  have hs : A < exhaustion π D y := not_le.1 fun h ↦ hyA ⟨hy, h⟩
  have hδ : 0 < ‖polyEval D (π y)‖ ^ 2 := by have := norm_pos_iff.2 hy.2; positivity
  set k' := k - j * (D.totalDegree + 1) with hk'
  have hkk : (k' : ℝ) + j * (D.totalDegree + 1) = k := by
    rw [hk', Nat.cast_sub hjk]
    push_cast
    ring
  have hq2 := sq_norm_quotient_le hC1 hc0 hc1 hc (k := k) (k' := k') (by nlinarith)
    (Nat.sub_le _ _) (by positivity) (hC k' q ((MvPolynomial.mem_restrictTotalDegree ..).1 hq))
    hpq hpP hy
  have hD1 : (‖polyEval D (π y)‖ ^ 2) ^ j ≤
      Real.exp (j * ((D.totalDegree + 1) * logWeight y - A)) := by
    rw [Real.exp_natCast_mul]
    refine pow_le_pow_left₀ hδ.le ((Real.log_le_iff_le_exp hδ).1 ?_) j
    rw [exhaustion] at hs
    linarith
  have hψ1 : Real.exp (-(k * ψ y)) ≤ Real.exp (-(k * (logWeight y - C₁))) := by
    have := hψ y
    gcongr
  calc ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y))
      = (‖polyEval D (π y)‖ ^ 2) ^ j * ‖polyEval q y‖ ^ 2 * Real.exp (-(k * ψ y)) := by
        rw [hpq y hyX, norm_mul, norm_pow]
        ring
    _ ≤ Real.exp (j * ((D.totalDegree + 1) * logWeight y - A)) *
          (Real.exp (C₁ * k) * P * Real.exp (k * -Real.log c) * Real.exp (k * Real.log C) *
            Real.exp (k' * logWeight y)) * Real.exp (-(k * (logWeight y - C₁))) := by gcongr
    _ = Real.exp (j * ((D.totalDegree + 1) * logWeight y - A) + C₁ * k + k * -Real.log c +
          k * Real.log C + k' * logWeight y + -(k * (logWeight y - C₁))) * P := by
        simp only [Real.exp_add]
        ring
    _ = _ := by
        congr 2
        rw [← hkk]
        ring

/-- The codimension of the multiples of `(D ∘ π) ^ j` is a small part of the dimension. -/
private lemma IsCover.exists_codim_le (hX : IsCover X π D d) :
    ∃ (C : ℝ) (k₁ : ℕ), 0 ≤ C ∧ 1 ≤ k₁ ∧ ∀ j k : ℕ, k₁ ≤ k → j * (D.totalDegree + 1) ≤ k →
      0 < (polyDim X k : ℝ) ∧ (polyDim X k : ℝ) -
        Module.finrank ℂ (multiples X π D j (k - j * (D.totalDegree + 1))) ≤
          C * ((j + 1) / k) * polyDim X k := by
  obtain ⟨C, hC⟩ := hX.abs_polyDim_sub_le
  obtain ⟨C', hC'⟩ := hX.polyDim_le_add
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  refine ⟨|C'| * (2 * n.factorial), ⌈2 * n.factorial * |C|⌉₊ + 1, by positivity, by omega,
    fun j k hk hjk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkC : 2 * n.factorial * |C| ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hk)
  have hdim : (k : ℝ) ^ n ≤ 2 * n.factorial * polyDim X k := by
    have h1 := (abs_le.1 (hC k hk1)).1
    have h2 : (k : ℝ) ^ n / n.factorial ≤ d * (k : ℝ) ^ n / n.factorial := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hX.one_le
      gcongr
      exact le_mul_of_one_le_left (by positivity) this
    have h3 : C * (k : ℝ) ^ n / k ≤ (k : ℝ) ^ n / n.factorial / 2 := by
      rw [div_le_iff₀ hk0, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h4 : C * (n.factorial * 2) ≤ k := by nlinarith [le_abs_self C]
      calc C * (k : ℝ) ^ n * (n.factorial * 2) = C * (n.factorial * 2) * (k : ℝ) ^ n := by ring
        _ ≤ k * (k : ℝ) ^ n := by gcongr
        _ = _ := mul_comm _ _
    have h5 : (k : ℝ) ^ n / n.factorial / 2 ≤ polyDim X k := by linarith
    rw [div_div, div_le_iff₀ (by positivity)] at h5
    linarith
  refine ⟨?_, ?_⟩
  · have : 0 < 2 * n.factorial * (polyDim X k : ℝ) := (pow_pos hk0 n).trans_le hdim
    exact pos_of_mul_pos_right this (by positivity)
  · calc _ ≤ C' * (j + 1) * (k : ℝ) ^ n / k := by linarith [hC' j k hk1 hjk]
      _ ≤ |C'| * (j + 1) * (2 * n.factorial * polyDim X k) / k := by
          gcongr
          exact le_abs_self _
      _ = _ := by ring

/-- The bound of the mass of the Bergman measure for a fixed power of `D`. -/
private lemma IsCover.exists_mass_le (hX : IsCover X π D d) {a : Cn n} {r : ℝ} (hr : 0 < r)
    (hD : ∀ w ∈ closedBall a r, polyEval D w ≠ 0) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ (C₂ C₃ : ℝ) (k₁ : ℕ), 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∀ j k : ℕ, k₁ ≤ k → 1 ≤ j →
      j * (D.totalDegree + 1) ≤ k → ∀ (ρ : Measure (Cn m)) (ψ : Cn m → ℝ) (A : ℝ),
        IsFiniteMeasure ρ → ρ.real univ ≤ C₁ → (∀ y, logWeight y - C₁ ≤ ψ y) →
        IsAdmissibleOn X ρ ψ k →
        (∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → ∀ y ∈ goodPart X π D,
          π y ∈ closedBall a r → ‖polyEval p y‖ ^ 2 ≤
            Real.exp (C₁ * k) * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂ρ) →
        ∀ e, IsONBOn X ρ ψ k e →
          (polyDim X k : ℝ)⁻¹ * ∫ y in {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}ᶜ,
            bergmanOn ψ k e y ∂ρ ≤
              C₃ * ((j + 1) / k) + C₁ * Real.exp (C₂ * k - j * A) := by
  obtain ⟨C₂, hC₂, h2⟩ := hX.exists_sq_norm_mul_exp_le hr hD hC₁
  obtain ⟨C₃, k₁, hC₃, -, h3⟩ := hX.exists_codim_le
  refine ⟨C₂, C₃, k₁, hC₂, hC₃, fun j k hk hj hjk ρ ψ A hρ hρ1 hψ had hE e he ↦ ?_⟩
  obtain ⟨hpos, hcodim⟩ := h3 j k hk hjk
  set E := {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}ᶜ
  have hEm : MeasurableSet E := (hX.isCompact_exhaustion_le A).measurableSet.compl
  set τ := C₁ * Real.exp (C₂ * k - j * A)
  have hV := hX.multiples_le j k hjk
  have hXae : ∀ᵐ y ∂ρ, y ∈ X := mem_ae_iff.2 had.compl_eq_zero
  have key := he.setIntegral_bergmanOn_le had hV (E := E) (τ := τ) fun p hp hpV ↦ by
    set P := ∫ y, ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ∂ρ
    have hP : 0 ≤ P := integral_nonneg fun y ↦ by positivity
    have h4 : ∀ᵐ y ∂ρ, y ∈ E → ‖polyEval p y‖ ^ 2 * Real.exp (-(k * ψ y)) ≤
        Real.exp (C₂ * k - j * A) * P :=
      hXae.mono fun y hy hyE ↦ h2 j k hj hjk ψ hψ p P A hP hpV (hE p hp) y hy hyE
    refine (setIntegral_mono_on_ae (had.integrable p hp).integrableOn
      (integrable_const _).integrableOn hEm h4).trans ?_
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc]
    have h5 : ρ.real E ≤ C₁ := (measureReal_mono (subset_univ E)).trans hρ1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le) hP
  have hfr : (Module.finrank ℂ (multiples X π D j (k - j * (D.totalDegree + 1))) : ℝ) ≤
      polyDim X k := by
    have : Module.Finite ℂ (polySpaceOn X k) :=
      Module.finite_of_finrank_pos (by exact_mod_cast hpos)
    exact_mod_cast Submodule.finrank_mono hV
  rw [inv_mul_le_iff₀ hpos]
  have : 0 ≤ τ := by positivity
  calc _ ≤ _ := key
    _ ≤ C₃ * ((j + 1) / k) * polyDim X k + τ * polyDim X k := by gcongr
    _ = _ := by ring

/-- The choice of the power of `D`. -/
private lemma exists_power {N t C₂ L k : ℝ} (hN1 : 1 ≤ N) (ht1 : 1 ≤ t) (hk0 : 0 < k)
    (hk : N * t ≤ k) (hC₂ : N * (C₂ + 1) ≤ t) (hL : t ^ 2 + L ≤ k) :
    ∃ j : ℕ, 1 ≤ j ∧ j * N ≤ k ∧ ((j : ℝ) + 1) / k ≤ 2 / t ∧ C₂ * k - j * t ^ 2 ≤ -L := by
  have hNt : 0 < N * t := by positivity
  have hj2 : (⌊k / (N * t)⌋₊ : ℝ) ≤ k / (N * t) := Nat.floor_le (by positivity)
  have hj3 : k / (N * t) < ⌊k / (N * t)⌋₊ + 1 := Nat.lt_floor_add_one _
  have hj1 : 1 ≤ ⌊k / (N * t)⌋₊ := Nat.le_floor (by rwa [Nat.cast_one, one_le_div hNt])
  set j := ⌊k / (N * t)⌋₊
  rw [le_div_iff₀ hNt] at hj2
  rw [div_lt_iff₀ hNt] at hj3
  have h0 : (0 : ℝ) ≤ j * N := by positivity
  refine ⟨j, hj1, by nlinarith, ?_, ?_⟩
  · rw [div_le_div_iff₀ hk0 (by positivity)]
    have h1 : (0 : ℝ) ≤ j * (N - 1) * t :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.2 hN1)) (zero_le_one.trans ht1)
    nlinarith
  · have h1 : k * (C₂ + 1) ≤ (j + 1) * t ^ 2 := by
      have h2 : N * (k * (C₂ + 1)) ≤ N * ((j + 1) * t ^ 2) := by
        calc N * (k * (C₂ + 1)) = k * (N * (C₂ + 1)) := by ring
          _ ≤ k * t := by gcongr
          _ ≤ (j + 1) * (N * t) * t := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 (by positivity)
    nlinarith

/-- **Tightness.** -/
theorem IsCover.exists_tightness (hX : IsCover X π D d) {a : Cn n} {r : ℝ} (hr : 0 < r)
    (hD : ∀ w ∈ closedBall a r, polyEval D w ≠ 0) (C₁ : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ A : ℝ, 1 ≤ A → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ρ : Measure (Cn m)) (ψ : Cn m → ℝ), Measurable ψ → IsFiniteMeasure ρ → ρ.real univ ≤ C₁ →
        (∀ y, logWeight y - C₁ ≤ ψ y) → IsAdmissibleOn X ρ ψ k →
        (∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ k → ∀ y ∈ goodPart X π D,
          π y ∈ closedBall a r → ‖polyEval p y‖ ^ 2 ≤
            Real.exp (C₁ * k) * ∫ x, ‖polyEval p x‖ ^ 2 * Real.exp (-(k * ψ x)) ∂ρ) →
        ∀ e, IsONBOn X ρ ψ k e →
          (polyDim X k : ℝ)⁻¹ * ∫ y in {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}ᶜ,
            bergmanOn ψ k e y ∂ρ ≤ C' / √A := by
  rcases lt_or_ge C₁ 0 with hneg | hC₁
  · exact ⟨0, le_rfl, fun A _ ↦ ⟨0, fun k _ ρ ψ _ _ hρ ↦
      absurd (measureReal_nonneg.trans hρ) (not_le.2 hneg)⟩⟩
  obtain ⟨C₂, C₃, k₁, hC₂, hC₃, h⟩ := hX.exists_mass_le hr hD hC₁
  set N : ℝ := D.totalDegree + 1 with hN
  have hN1 : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨N * (C₂ + 1) + 2 * C₃ + 1, by positivity, fun A hA ↦ ?_⟩
  set t := √A
  have ht1 : 1 ≤ t := Real.one_le_sqrt.2 hA
  have ht2 : t ^ 2 = A := Real.sq_sqrt (by linarith)
  have hl : 0 ≤ Real.log (C₁ * t + 1) := Real.log_nonneg (by nlinarith)
  refine ⟨k₁ + ⌈N * t + A + Real.log (C₁ * t + 1)⌉₊, fun k hk ρ ψ _ hρ hρ1 hψ had hE e he ↦ ?_⟩
  have hk2 : N * t + A + Real.log (C₁ * t + 1) ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _).trans hk)
  have hNt : 1 ≤ N * t := one_le_mul_of_one_le_of_one_le hN1 ht1
  have hk0 : (0 : ℝ) < k := by linarith
  rcases lt_or_ge t (N * (C₂ + 1)) with hAs | hAl
  · -- for small `A` the bound is trivial
    have h1 : (polyDim X k : ℝ)⁻¹ * ∫ y in {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}ᶜ,
        bergmanOn ψ k e y ∂ρ ≤ 1 := by
      obtain ⟨hi, hd⟩ := he.integral_bergmanOn had
      refine inv_mul_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      rw [← hd]
      exact setIntegral_le_integral hi (Eventually.of_forall fun y ↦
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_pos _).le)
    refine h1.trans ((one_le_div (by positivity)).2 ?_)
    linarith
  obtain ⟨j, hj1, hjN, e1, e2⟩ := exists_power hN1 ht1 hk0 (by linarith) hAl
    (L := Real.log (C₁ * t + 1)) (by rw [ht2]; linarith)
  rw [ht2] at e2
  have hjN : j * (D.totalDegree + 1) ≤ k := by
    rw [hN] at hjN
    exact_mod_cast hjN
  refine (h j k ((Nat.le_add_right _ _).trans hk) hj1 hjN ρ ψ A hρ hρ1 hψ had hE e he).trans ?_
  have e3 : C₁ * Real.exp (C₂ * k - j * A) ≤ 1 / t := by
    rw [le_div_iff₀ (by positivity)]
    calc C₁ * Real.exp (C₂ * k - j * A) * t
        ≤ C₁ * Real.exp (-Real.log (C₁ * t + 1)) * t := by gcongr
      _ = C₁ * t / (C₁ * t + 1) := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          ring
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  calc C₃ * ((j + 1) / k) + C₁ * Real.exp (C₂ * k - j * A) ≤ C₃ * (2 / t) + 1 / t := by gcongr
    _ = (2 * C₃ + 1) / t := by ring
    _ ≤ _ := by
        gcongr
        nlinarith [mul_nonneg (zero_le_one.trans hN1) (by linarith : 0 ≤ C₂ + 1)]

end Pluripotential
