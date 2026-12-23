/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Estimates.Carleson
public import RealSampling.Estimates.Converse

/-!
# Fine nets are sampling

Proposition 16 of the paper (Berman and Ortega-Cerdà, MR3805019) and the last step of the proof of
Theorem 3. The values on a fine net control the `L^q` norm by the Bernstein inequality in the form
of a majorant. See `blueprint/M11_Discrete.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- There are `ε`-nets for all small `ε`, with a constant that depends only on `M`. -/
theorem exists_isNet (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ Λ : ℕ → Finset M, IsNet ε C Λ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨C, -, hpack⟩ := exists_card_le_of_separated hM hs
  refine ⟨⌈C * 3 ^ n⌉₊, fun ε hε hε1 ↦ ?_⟩
  have hex : ∀ k : ℕ, ∃ t : Finset M, 1 ≤ k →
      (∀ a ∈ t, ∀ b ∈ t, a ≠ b → ε / (2 * k) ≤ dist a b) ∧
        ∀ y : M, ∃ a ∈ t, dist y a < ε / (2 * k) := fun k ↦ by
    by_cases hk : 1 ≤ k
    swap
    · exact ⟨∅, fun h ↦ absurd h hk⟩
    have : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨t, -, htsep, htcov⟩ := exists_finset_separated_cover (univ : Set M)
      (δ := ε / (2 * k)) (by positivity)
    exact ⟨t, fun _ ↦ ⟨htsep, fun y ↦ htcov y (mem_univ y)⟩⟩
  choose Λ hΛ using hex
  refine ⟨Λ, ⟨ε / 2, half_pos hε, fun k hk a ha b hb hab ↦ ?_⟩, fun k hk x ↦ ?_⟩
  · rw [div_div]
    exact (hΛ k hk).1 a ha b hb hab
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · obtain ⟨a, ha, hd⟩ := (hΛ k hk).2 x
    refine ⟨a, ha, hd.trans_le ?_⟩
    gcongr
    linarith
  · have hn : {a | a ∈ Λ k ∧ dist x a < ε / k}
        = ((Λ k).filter fun a ↦ dist x a < ε / k : Set M) := by
      rw [Finset.coe_filter]
    rw [hn, Set.ncard_coe_finset]
    have h1 := hpack ((Λ k).filter fun a ↦ dist x a < ε / k) x (ε / (2 * k)) (ε / k)
      (by positivity) ((div_le_self hε.le (by linarith)).trans hε1) (by positivity)
      (fun a ha b hb hab ↦
        (hΛ k hk).1 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab)
      (fun a ha ↦ by rw [dist_comm]; exact (Finset.mem_filter.1 ha).2.le)
    have h2 : (ε / k + ε / (2 * k)) / (ε / (2 * k)) = 3 := by field_simp; ring
    rw [h2] at h1
    exact_mod_cast h1.trans (Nat.le_ceil _)

/-- The number of points of a uniformly separated sequence is `O(kⁿ)`. -/
theorem UniformlySeparated.exists_card_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    {Λ : ℕ → Finset M} (hΛ : UniformlySeparated Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ((Λ k).card : ℝ) ≤ C * (k : ℝ) ^ n := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  rcases isEmpty_or_nonempty M with h | ⟨⟨x⟩⟩
  · exact ⟨0, fun k _ ↦ by simp [Finset.eq_empty_of_isEmpty (Λ k)]⟩
  obtain ⟨ε, hε, hsep⟩ := hΛ
  obtain ⟨C, hC, hpack⟩ := exists_card_le_of_separated hM hs
  obtain ⟨R, hR⟩ := (isCompact_univ (X := M)).isBounded.subset_closedBall x
  have hR0 : 0 ≤ R := by simpa using mem_closedBall.1 (hR (mem_univ x))
  set e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  refine ⟨C * (1 + R / e) ^ n, fun k hk ↦ ?_⟩
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := hpack (Λ k) x (e / k) R (by positivity)
    ((div_le_self he.le hk1).trans (min_le_right _ _)) hR0
    (fun a ha b hb hab ↦ le_trans (by gcongr; exact min_le_left _ _) (hsep k hk a ha b hb hab))
    (fun a _ ↦ mem_closedBall.1 (hR (mem_univ a)))
  refine h1.trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  have h2 : (1 + R / e) * k * (e / k) = e + R := by field_simp
  rw [h2]
  have h3 : e / k ≤ e := div_le_self he.le hk1
  linarith

/-- The upper Marcinkiewicz-Zygmund inequality: the balls of radius `1 / k` contain at most `N`
points, so that `k⁻ⁿ ∑ |f a| ^ q ≤ A ^ q N ∫ |f| ^ q` with the constant of the Carleson
estimate. -/
private lemma sum_rpow_le_of_card_le [IsFiniteMeasure (vol n M)] [CompactSpace M] {k N : ℕ}
    (hk : 1 ≤ k) {Λ : Finset M} (hN : ∀ x, (Λ.filter fun a ↦ dist a x < 1 / k).card ≤ N)
    {A : ℝ≥0}
    (hA : ∀ (ν : Measure M) (B : ℝ≥0), (∀ x, ν (ball x (1 / k)) ≤ B * ((k : ℝ≥0∞) ^ n)⁻¹) →
      ∀ q : ℝ, 1 ≤ q → ∀ f ∈ polySpace M k, ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂ν ≤
        A ^ q * B * ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂vol n M)
    {q : ℝ} (hq : 1 ≤ q) {f : M → ℝ} (hf : f ∈ polySpace M k) :
    ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ, |f a| ^ q ≤ (A : ℝ) ^ q * N * ∫ x, |f x| ^ q ∂vol n M := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk0 n
  have hfi : Integrable (fun x ↦ |f x| ^ q) (vol n M) :=
    ((continuous_of_mem_polySpace hf).abs.rpow_const fun _ ↦
      Or.inr hq0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∀ x, countingMeasure (k ^ n) Λ (ball x (1 / k))
      ≤ (N : ℝ≥0) * ((k : ℝ≥0∞) ^ n)⁻¹ := fun x ↦ by
    rw [countingMeasure_apply_eq_ncard_div, ENNReal.div_eq_inv_mul, Nat.cast_pow, mul_comm]
    gcongr
    rw [show (Λ : Set M) ∩ ball x (1 / k) = (Λ.filter fun a ↦ dist a x < 1 / k : Set M) by
      rw [Finset.coe_filter]; rfl, Set.ncard_coe_finset]
    exact_mod_cast hN x
  have h2 := hA _ _ h1 q hq f hf
  rw [lintegral_countingMeasure, ← ofReal_integral_eq_lintegral_ofReal hfi
    (ae_of_all _ fun x ↦ by positivity), ← ENNReal.ofReal_sum_of_nonneg
    (fun a _ ↦ by positivity), Nat.cast_pow, ← ENNReal.ofReal_natCast k,
    ← ENNReal.ofReal_pow hk0.le, ← ENNReal.ofReal_inv_of_pos hkn,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg A.coe_nonneg hq0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rwa [NNReal.coe_natCast] at h2

/-- The integral of `|f| ^ q` on a ball of radius `ε / k` in terms of the value at the centre and
of the majorant. -/
private lemma setIntegral_rpow_ball_le [IsFiniteMeasure (vol n M)] [CompactSpace M] {k : ℕ}
    (hk : 1 ≤ k) {ε CM Cv q : ℝ} (hε : 0 < ε)
    (hvol : ∀ (x : M) (r : ℝ), 0 < r → (vol n M).real (closedBall x r) ≤ Cv * r ^ n)
    (hq : 1 ≤ q) {f S : M → ℝ} (hf : f ∈ polySpace M k) (hS : IsMajorant n M k q CM f S)
    (hε1 : ε ≤ 1) (a : M) :
    ∫ x in ball a (ε / k), |f x| ^ q ∂vol n M ≤ 2 ^ (q - 1) *
      (Cv * (ε / k) ^ n * |f a| ^ q + ε ^ q * ∫ x in ball a (ε / k), S x ∂vol n M) := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfi : Integrable (fun x ↦ |f x| ^ q) (vol n M) :=
    ((continuous_of_mem_polySpace hf).abs.rpow_const fun _ ↦
      Or.inr hq0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set r : ℝ := ε / k with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / k := by rw [hr]; gcongr
  have h1 : ∀ x ∈ ball a r, |f x| ^ q ≤ 2 ^ (q - 1) * (|f a| ^ q + ε ^ q * S x) := by
    intro x hx
    have hxa := mem_ball.1 hx
    have h2 := hS.diff x a x (by rw [dist_self]; positivity) (by
      rw [dist_comm]; exact hxa.le.trans hr1)
    have h3 : (k * dist x a) ^ q ≤ ε ^ q := by
      refine Real.rpow_le_rpow (by positivity) ?_ hq0.le
      rw [hr, lt_div_iff₀ hk0] at hxa
      linarith
    have h4 : |f x - f a| ^ q ≤ ε ^ q * S x :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (hS.nonneg x))
    have h5 : |f x| ≤ |f a| + |f x - f a| := by
      have := abs_add_le (f a) (f x - f a)
      rwa [add_sub_cancel] at this
    have h6 := NNReal.rpow_add_le_mul_rpow_add_rpow (|f a|).toNNReal (|f x - f a|).toNNReal hq
    rw [← NNReal.coe_le_coe] at h6
    push_cast [Real.coe_toNNReal _ (abs_nonneg _)] at h6
    refine (Real.rpow_le_rpow (abs_nonneg _) h5 hq0.le).trans (h6.trans ?_)
    gcongr
  have h7 : Integrable (fun x ↦ 2 ^ (q - 1) * (|f a| ^ q + ε ^ q * S x)) (vol n M) :=
    ((integrable_const _).add (hS.integrable.const_mul _)).const_mul _
  refine (setIntegral_mono_on hfi.integrableOn h7.integrableOn measurableSet_ball h1).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _).integrableOn
    (hS.integrable.const_mul _).integrableOn, setIntegral_const, integral_const_mul,
    smul_eq_mul]
  gcongr
  exact (measureReal_mono ball_subset_closedBall).trans (hvol a r hr0)

/-- The lower Marcinkiewicz-Zygmund inequality for a fine net: `∫ |f| ^ q` is bounded by the
values of `f` on the net, by the Bernstein inequality in the form of a majorant. -/
private lemma integral_rpow_le_of_isNet [IsFiniteMeasure (vol n M)] [CompactSpace M] {C k : ℕ}
    (hk : 1 ≤ k) {ε CM Cv q : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hCM : 1 ≤ CM)
    (hεC : ε * (4 * CM * (C + 1)) ≤ 1) (hCv : 0 ≤ Cv)
    (hvol : ∀ (x : M) (r : ℝ), 0 < r → (vol n M).real (closedBall x r) ≤ Cv * r ^ n)
    (hq : 1 ≤ q) {Λ : Finset M} (hcov : ∀ x, ∃ a ∈ Λ, dist x a < ε / k)
    (hcard : ∀ x, {a | a ∈ Λ ∧ dist x a < ε / k}.ncard ≤ C)
    {f S : M → ℝ} (hf : f ∈ polySpace M k) (hS : IsMajorant n M k q CM f S) :
    ∫ x, |f x| ^ q ∂vol n M ≤ 2 ^ q * Cv * ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ, |f a| ^ q := by
  have hCM0 : 0 < CM := one_pos.trans_le hCM
  have hq0 : 0 < q := one_pos.trans_le hq
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfi : Integrable (fun x ↦ |f x| ^ q) (vol n M) :=
    ((continuous_of_mem_polySpace hf).abs.rpow_const fun _ ↦
      Or.inr hq0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set I := ∫ x, |f x| ^ q ∂vol n M
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ by positivity
  set T := ∑ a ∈ Λ, |f a| ^ q
  have : 0 ≤ T := Finset.sum_nonneg fun a _ ↦ by positivity
  set r : ℝ := ε / k with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / k := by rw [hr]; gcongr
  have h2q : (2 : ℝ) ^ q = 2 ^ (q - 1) * 2 := by
    rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]
  have hlocal : ∀ a ∈ Λ, ∫ x in ball a r, |f x| ^ q ∂vol n M ≤
      2 ^ (q - 1) * (Cv * r ^ n * |f a| ^ q + ε ^ q * ∫ x in ball a r, S x ∂vol n M) :=
    fun a _ ↦ setIntegral_rpow_ball_le hk hε hvol hq hf hS hε1 a
  have hcover : I ≤ ∑ a ∈ Λ, ∫ x in ball a r, |f x| ^ q ∂vol n M := by
    have hi : ∀ a ∈ Λ, Integrable ((ball a r).indicator fun x ↦ |f x| ^ q) (vol n M) :=
      fun a _ ↦ hfi.indicator measurableSet_ball
    simp only [← integral_indicator measurableSet_ball]
    rw [← integral_finsetSum _ hi]
    refine integral_mono hfi (integrable_finsetSum _ hi) fun x ↦ ?_
    obtain ⟨a, ha, hxa⟩ := hcov x
    refine le_trans ?_ (Finset.single_le_sum
      (fun b _ ↦ indicator_nonneg (fun y _ ↦ by positivity) x) ha)
    rw [indicator_of_mem (mem_ball.2 hxa)]
  have hsumS : ∑ a ∈ Λ, ∫ x in ball a r, S x ∂vol n M ≤ C * (CM ^ q * I) := by
    refine (sum_setIntegral_ball_le hS.integrable hS.nonneg Λ r C fun y ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hS.integral_le (Nat.cast_nonneg C))
    refine le_of_eq_of_le ?_ (hcard y)
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp only [dist_comm y]
  have hmain : I ≤ 2 ^ (q - 1) * (Cv * r ^ n * T) + 2 ^ (q - 1) * ε ^ q * (C * (CM ^ q * I)) := by
    refine hcover.trans ((Finset.sum_le_sum hlocal).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
      mul_assoc (2 ^ (q - 1)) (ε ^ q)]
    gcongr
  have hsmall : 2 ^ (q - 1) * ε ^ q * (C * (CM ^ q * I)) ≤ I / 2 := by
    have h1 : 2 * CM * ε ≤ 1 := by
      have : 0 ≤ ε * CM * C := by positivity
      nlinarith
    have h2 : (2 * CM * ε) ^ q ≤ 2 * CM * ε := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) h1 hq
    have h3 : 2 ^ (q - 1) * ε ^ q * CM ^ q = (2 * CM * ε) ^ q / 2 := by
      rw [Real.mul_rpow (by positivity) hε.le, Real.mul_rpow zero_le_two hCM0.le, h2q]
      ring
    have h4 : C * (CM * ε) ≤ 1 / 4 := by
      have : 0 ≤ ε * CM := by positivity
      nlinarith
    have h5 : C * (2 ^ (q - 1) * ε ^ q * CM ^ q) ≤ 1 / 2 := by
      rw [h3]
      have h6 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) C)
      linarith
    calc 2 ^ (q - 1) * ε ^ q * (C * (CM ^ q * I))
        = C * (2 ^ (q - 1) * ε ^ q * CM ^ q) * I := by ring
      _ ≤ 1 / 2 * I := mul_le_mul_of_nonneg_right h5 hI0
      _ = I / 2 := by ring
  have hrn : r ^ n ≤ ((k : ℝ) ^ n)⁻¹ := by
    rw [← inv_pow, ← one_div]
    exact pow_le_pow_left₀ hr0.le hr1 n
  have h1 : I ≤ 2 ^ q * Cv * ((k : ℝ) ^ n)⁻¹ * T := by
    have h2 : 2 ^ (q - 1) * (Cv * r ^ n * T) ≤
        2 ^ (q - 1) * (Cv * ((k : ℝ) ^ n)⁻¹ * T) := by gcongr
    have h3 : 2 ^ q * Cv * ((k : ℝ) ^ n)⁻¹ * T
        = 2 * (2 ^ (q - 1) * (Cv * ((k : ℝ) ^ n)⁻¹ * T)) := by
      rw [h2q]; ring
    linarith
  exact h1

/-- **Proposition 16**: for every constant `C` there is `ε₀` such that all the `ε`-nets with
constant `C` and `ε < ε₀` satisfy the Marcinkiewicz–Zygmund inequalities in all the `L^q`, `1 ≤ q
< ∞`. -/
theorem proposition16 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (C : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Λ : ℕ → Finset M, IsNet ε C Λ →
      ∀ q : ℝ, 1 ≤ q → IsMZ n M q Λ := by
  have := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨CM, hCM, hmaj⟩ := exists_isMajorant hM hs ha
  obtain ⟨Cv, hCv, hvol⟩ := exists_vol_ball_le hM hs
  obtain ⟨A, hA⟩ := exists_lintegral_rpow_le hM hs ha
  refine ⟨min 1 (1 / (4 * CM * (C + 1))), lt_min one_pos (by positivity),
    fun ε hε hεlt Λ hΛ q hq ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεlt.le.trans (min_le_left _ _)
  have hεC : ε * (4 * CM * (C + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hεlt.le.trans (min_le_right _ _))
  obtain ⟨N, hN⟩ := hΛ.1.exists_card_ball_le hM hs
  set F : ℝ := max (max (2 ^ q * Cv) ((A : ℝ) ^ q * N)) 1
  have hF0 : 0 < F := one_pos.trans_le (le_max_right _ _)
  refine ⟨F, hF0, fun k hk f hf ↦ ?_⟩
  have hI0 : 0 ≤ ∫ x, |f x| ^ q ∂vol n M := integral_nonneg fun x ↦ by positivity
  obtain ⟨S, hS⟩ := hmaj k hk q hq f hf
  constructor
  · refine (integral_rpow_le_of_isNet hk hε hε1 hCM hεC hCv.le hvol hq
      (fun x ↦ (hΛ.2 k hk x).1) (fun x ↦ (hΛ.2 k hk x).2) hf hS).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_left _ _)
  · refine (sum_rpow_le_of_card_le hk (hN k hk) (hA k hk) hq hf).trans
      (mul_le_mul_of_nonneg_right ?_ hI0)
    exact (le_max_right _ _).trans (le_max_left _ _)

/-- **Proposition 16**, `q = ∞`. -/
theorem proposition16_sup (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ ε₀ A : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (C : ℕ) (Λ : ℕ → Finset M), IsNet ε C Λ →
      ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k, ∀ B : ℝ, (∀ a ∈ Λ k, |f a| ≤ B) →
        ∀ x, |f x| ≤ A * B := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨C, hC, hlip⟩ := exists_abs_sub_le_sup hM hs ha
  refine ⟨min (1 / 2) (1 / (2 * C)), 2, lt_min (by norm_num) (by positivity),
    fun ε _ hεlt N Λ hΛ k hk f hf B hB x ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hε2 : ε ≤ 1 / 2 := hεlt.le.trans (min_le_left _ _)
  have hCε : ε * (2 * C) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hεlt.le.trans (min_le_right _ _))
  have : Nonempty M := ⟨x⟩
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_of_mem_polySpace hf).abs.continuousOn
  have hsup : ∀ y, |f y| ≤ |f z| := fun y ↦ hz (mem_univ y)
  obtain ⟨a, haΛ, hd⟩ := (hΛ.2 k hk z).1
  have hdk : k * dist z a ≤ ε := by
    rw [lt_div_iff₀ hk0] at hd
    linarith
  have h1 := hlip k hk f hf |f z| hsup z a (hd.le.trans (by
    rw [div_le_div_iff₀ hk0 (by positivity)]
    nlinarith))
  have h2 : C * |f z| * (k * dist z a) ≤ |f z| / 2 := by
    refine (mul_le_mul_of_nonneg_left hdk (by positivity)).trans ?_
    have := mul_le_mul_of_nonneg_left hCε (abs_nonneg (f z))
    linarith
  have h3 : |f z| ≤ |f a| + |f z - f a| := by
    have := abs_add_le (f a) (f z - f a)
    rwa [add_sub_cancel] at this
  have h4 := hB a haΛ
  have h5 := hsup x
  linarith

/-- The last step in the proof of Theorem 3: a submanifold with a uniformly separated sequence
that satisfies the Marcinkiewicz–Zygmund inequalities is algebraic. -/
theorem IsMZ.hasAlgebraicDimLE (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) {q : ℝ}
    (hq : 1 ≤ q) {Λ : ℕ → Finset M} (hΛ : UniformlySeparated Λ) (h : IsMZ n M q Λ) :
    HasAlgebraicDimLE n M := by
  have := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have hq0 : 0 < q := one_pos.trans_le hq
  obtain ⟨C, hC⟩ := hΛ.exists_card_le hM hs
  obtain ⟨E, -, hmz⟩ := h
  refine hasAlgebraicDimLE_iff.2 ⟨C, fun k hk ↦ le_trans ?_ (hC k hk)⟩
  let T : polySpace M k →ₗ[ℝ] (Λ k → ℝ) :=
    { toFun := fun f a ↦ (f : M → ℝ) a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun f hf ↦ Subtype.ext ?_
    have h0 : ∀ a ∈ Λ k, (f : M → ℝ) a = 0 := fun a ha ↦ congrFun hf ⟨a, ha⟩
    have h1 := (hmz k hk f f.property).1
    rw [Finset.sum_eq_zero fun a ha ↦ by rw [h0 a ha, abs_zero, Real.zero_rpow hq0.ne'],
      mul_zero] at h1
    have hfi : Integrable (fun x ↦ |(f : M → ℝ) x| ^ q) (vol n M) :=
      ((continuous_of_mem_polySpace f.property).abs.rpow_const fun _ ↦
        Or.inr hq0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnn : ∀ x, 0 ≤ |(f : M → ℝ) x| ^ q := fun x ↦ by positivity
    have h2 := (integral_eq_zero_iff_of_nonneg hnn hfi).1 (h1.antisymm (integral_nonneg hnn))
    refine (isL2Space_vol hM hs k).eq_zero f f.property ?_
    filter_upwards [h2] with x hx
    exact abs_eq_zero.1 (((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _)).1 hx).1)
  have h3 := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
  exact_mod_cast h3

end RealSampling
