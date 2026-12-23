/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Estimates.Carleson

/-!
# Separation of sampling and interpolating sequences

Propositions 14 and 15 of the paper (Berman and Ortega-Cerdà, MR3805019). The kernel estimates
(1.4) replace the two discrete norms by each other, and the majorants bound the change of a
polynomial between nearby points. See `blueprint/M11_Discrete.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)} {μ : Measure M} {K : ℕ → M → M → ℝ} {Λ : ℕ → Finset M}

/-- A sampling sequence for a volume form in terms of the volume and of the normalization
`k⁻ⁿ`. -/
private theorem exists_sampling_vol (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ) (hK : IsPolyKernel M μ (fun _ ↦ 0) K) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
      (∫ x, f x ^ 2 ∂μ ≤ D * ∫ x, f x ^ 2 ∂vol n M) ∧
      (∫ x, f x ^ 2 ∂vol n M ≤ D * ∫ x, f x ^ 2 ∂μ) ∧
      ∀ S : Finset M, (∑ a ∈ S, f a ^ 2 / K k a a ≤
          D * (((k : ℝ) ^ n)⁻¹ * ∑ a ∈ S, f a ^ 2)) ∧
        ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ S, f a ^ 2 ≤ D * ∑ a ∈ S, f a ^ 2 / K k a a := by
  obtain ⟨C, hC, hker⟩ := hμ.exists_kernel_bounds hM hs ha hK
  obtain ⟨B, hB, hint⟩ := hμ.exists_integral_le hM hs
  have hB0 : 0 < B := one_pos.trans_le hB
  refine ⟨max B C, lt_max_of_lt_left hB0, fun k hk f hf ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk0 n
  have h := hint (fun x ↦ f x ^ 2) ((continuous_of_mem_polySpace hf).pow 2)
    fun x ↦ sq_nonneg _
  have hv : 0 ≤ ∫ x, f x ^ 2 ∂vol n M := integral_nonneg fun _ ↦ sq_nonneg _
  have hm : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv),
    h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm), fun S ↦ ?_⟩
  have hpos : ∀ a, 0 < K k a a := fun a ↦
    (mul_pos (inv_pos.2 hC) hkn).trans_le (hker k hk a).1
  have : 0 ≤ ∑ a ∈ S, f a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum' : 0 ≤ ∑ a ∈ S, f a ^ 2 / K k a a :=
    Finset.sum_nonneg fun a _ ↦ div_nonneg (sq_nonneg _) (hpos a).le
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right B C) (by positivity))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [div_le_iff₀ (hpos a)]
    have h1 := mul_le_mul_of_nonneg_left (hker k hk a).1
      (show 0 ≤ C * (((k : ℝ) ^ n)⁻¹ * f a ^ 2) by positivity)
    refine le_of_eq_of_le ?_ h1
    field_simp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right B C) hsum')
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← mul_div_assoc, le_div_iff₀ (hpos a), inv_mul_eq_div, div_mul_eq_mul_div,
      div_le_iff₀ hkn]
    have h1 := mul_le_mul_of_nonneg_left (hker k hk a).2 (sq_nonneg (f a))
    refine h1.trans_eq ?_
    ring

/-- The difference of the values at two points at distance less than `ε / k`, in terms of the
integral of a majorant over a ball. -/
private theorem sq_sub_le_of_dist_lt [IsFiniteMeasure (vol n M)] {k : ℕ} (hk : 1 ≤ k) {C c ε : ℝ}
    (hc : 0 < c)
    (hvol : ∀ (x : M) (r : ℝ), 0 < r → r ≤ 1 → c * r ^ n ≤ (vol n M).real (ball x r))
    {f S : M → ℝ} (hmaj : IsMajorant n M k 2 C f S) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {a b : M} (hd : dist a b < ε / k) :
    (f a - f b) ^ 2 ≤
      ε ^ 2 * ((2 ^ n / c) * (k : ℝ) ^ n) * ∫ y in ball a (1 / (2 * k)), S y ∂vol n M := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set r : ℝ := 1 / (2 * k) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hrr : r + r = 1 / k := by rw [hr]; field_simp; ring
  have hεr : ε / k ≤ r := by
    rw [hr, div_le_div_iff₀ hk0 (by positivity)]
    nlinarith
  have hkd : k * dist a b ≤ ε := by
    rw [lt_div_iff₀ hk0] at hd
    linarith
  have h3 : ∀ y ∈ ball a r, (f a - f b) ^ 2 ≤ ε ^ 2 * S y := fun y hy ↦ by
    have hy' := mem_ball'.1 hy
    have h4 := hmaj.diff a b y (by linarith) (by
      have := dist_triangle_left b y a
      linarith)
    rw [Real.rpow_two, Real.rpow_two, sq_abs] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (hmaj.nonneg y))
    exact pow_le_pow_left₀ (by positivity) hkd 2
  have h5 : (f a - f b) ^ 2 * (vol n M).real (ball a r) ≤
      ε ^ 2 * ∫ y in ball a r, S y ∂vol n M := by
    rw [← integral_const_mul, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _).integrableOn
      (hmaj.integrable.const_mul _).integrableOn measurableSet_ball h3
  have h6 : c * r ^ n ≤ (vol n M).real (ball a r) := hvol a r hr0 hr1
  have h7 := (mul_le_mul_of_nonneg_left h6 (sq_nonneg (f a - f b))).trans h5
  have h8 : (2 ^ n / c) * (k : ℝ) ^ n * (c * r ^ n) = 1 := by
    rw [hr, div_pow, one_pow, mul_pow]
    field_simp
  calc (f a - f b) ^ 2
      = (f a - f b) ^ 2 * (c * r ^ n) * ((2 ^ n / c) * (k : ℝ) ^ n) := by
        rw [mul_assoc, mul_comm (c * r ^ n), h8, mul_one]
    _ ≤ (ε ^ 2 * ∫ y in ball a r, S y ∂vol n M) * ((2 ^ n / c) * (k : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = _ := by ring

/-- The error made when the points of `T` are replaced by nearby points of `T'`. -/
private theorem sum_sq_le_of_cover (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) {k N : ℕ}
    (hk : 1 ≤ k) {C c ε : ℝ} (hc : 0 < c)
    (hvol : ∀ (x : M) (r : ℝ), 0 < r → r ≤ 1 → c * r ^ n ≤ (vol n M).real (ball x r))
    {f S : M → ℝ} (hmaj : IsMajorant n M k 2 C f S) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {T T' : Finset M} (hN : ∀ x, (T.filter fun a ↦ dist a x < 1 / k).card ≤ N)
    (hcov : ∀ y ∈ T, ∃ a ∈ T', dist y a < ε / k) :
    ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ T, f a ^ 2 ≤
      2 * N * (((k : ℝ) ^ n)⁻¹ * ∑ a ∈ T', f a ^ 2) +
        2 * ((N : ℝ) * (2 ^ n / c) * C ^ 2) * ε ^ 2 * ∫ x, f x ^ 2 ∂vol n M := by
  have := isFiniteMeasure_vol hM hs
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk0 n
  have h2 : ∀ a : M, ∃ b : M, a ∈ T → b ∈ T' ∧ dist a b < ε / k := fun a ↦ by
    by_cases h : a ∈ T
    · obtain ⟨b, hb, hd⟩ := hcov a h
      exact ⟨b, fun _ ↦ ⟨hb, hd⟩⟩
    · exact ⟨a, fun h' ↦ absurd h' h⟩
  choose p hp using h2
  set r : ℝ := 1 / (2 * k) with hr
  have hr0 : 0 < r := by positivity
  have hrr : r + r = 1 / k := by rw [hr]; field_simp; ring
  have hεr : ε / k ≤ r := by
    rw [hr, div_le_div_iff₀ hk0 (by positivity)]
    nlinarith
  have hdiff : ∀ a ∈ T, (f a - f (p a)) ^ 2 ≤
      ε ^ 2 * ((2 ^ n / c) * (k : ℝ) ^ n) * ∫ y in ball a r, S y ∂vol n M := fun a haΛ ↦
    sq_sub_le_of_dist_lt hk hc hvol hmaj hε0 hε2 (hp a haΛ).2
  have hsumS : ∑ a ∈ T, ∫ y in ball a r, S y ∂vol n M ≤
      N * (C ^ 2 * ∫ x, f x ^ 2 ∂vol n M) := by
    refine (sum_setIntegral_ball_le hmaj.integrable hmaj.nonneg (T) r N fun y ↦ ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    · refine (Finset.card_le_card fun a haf ↦ ?_).trans (hN y)
      rw [Finset.mem_filter] at haf ⊢
      exact ⟨haf.1, haf.2.trans_le (by linarith)⟩
    · simpa only [Real.rpow_two, sq_abs] using hmaj.integral_le
  have hfib : ∑ a ∈ T, f (p a) ^ 2 ≤ N * ∑ b ∈ T', f b ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to' (fun a haΛ ↦ (hp a haΛ).1) fun b ↦ f b ^ 2,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine Nat.cast_le.2 ((Finset.card_le_card fun a haf ↦ ?_).trans (hN b))
    rw [Finset.mem_filter] at haf ⊢
    obtain ⟨haΛ, hpa⟩ := haf
    refine ⟨haΛ, ?_⟩
    have := (hp a haΛ).2
    rw [hpa] at this
    linarith
  have hmain : ∑ a ∈ T, f a ^ 2 ≤
      2 * N * ∑ b ∈ T', f b ^ 2 +
        2 * ((N : ℝ) * (2 ^ n / c) * C ^ 2) * ε ^ 2 * (k : ℝ) ^ n * ∫ x, f x ^ 2 ∂vol n M := by
    have h9 : ∀ a ∈ T, f a ^ 2 ≤ 2 * f (p a) ^ 2 + 2 * (f a - f (p a)) ^ 2 := fun a _ ↦ by
      nlinarith [sq_nonneg (f a - 2 * f (p a))]
    refine (Finset.sum_le_sum h9).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h10 := Finset.sum_le_sum hdiff
    rw [← Finset.mul_sum] at h10
    have h11 := h10.trans (mul_le_mul_of_nonneg_left hsumS (by positivity))
    have : 2 * (ε ^ 2 * ((2 ^ n / c) * (k : ℝ) ^ n) *
          (N * (C ^ 2 * ∫ x, f x ^ 2 ∂vol n M)))
        = 2 * ((N : ℝ) * (2 ^ n / c) * C ^ 2) * ε ^ 2 * (k : ℝ) ^ n * ∫ x, f x ^ 2 ∂vol n M := by
      ring
    linarith
  refine (mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hkn.le)).trans_eq ?_
  field_simp

/-- A sequence contains a uniformly `ε / k`-separated subsequence that covers it at distance
`ε / k`. -/
private theorem exists_separated_subsequence [CompactSpace M] (Λ : ℕ → Finset M) {ε : ℝ}
    (hε : 0 < ε) : ∃ Λ' : ℕ → Finset M, (∀ k, Λ' k ⊆ Λ k) ∧ UniformlySeparated Λ' ∧
      ∀ k : ℕ, 1 ≤ k → ∀ y ∈ Λ k, ∃ a ∈ Λ' k, dist y a < ε / k := by
  have hex : ∀ k : ℕ, ∃ t : Finset M, t ⊆ Λ k ∧ (1 ≤ k →
      (∀ a ∈ t, ∀ b ∈ t, a ≠ b → ε / k ≤ dist a b) ∧
        ∀ y ∈ Λ k, ∃ a ∈ t, dist y a < ε / k) := fun k ↦ by
    by_cases hk : 1 ≤ k
    swap
    · exact ⟨∅, Finset.empty_subset _, fun h ↦ absurd h hk⟩
    have : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨t, ht, htsep, htcov⟩ := exists_finset_separated_cover (Λ k : Set M)
      (δ := ε / k) (by positivity)
    exact ⟨t, Finset.coe_subset.1 ht, fun _ ↦ ⟨htsep, htcov⟩⟩
  choose Λ' hsub hΛ' using hex
  exact ⟨Λ', hsub, ⟨ε, hε, fun k hk ↦ (hΛ' k hk).1⟩, fun k hk ↦ (hΛ' k hk).2⟩

/-- The bookkeeping of constants at the end of the proof of Proposition 14: `I` and `J` are the
norms for `μ` and for the volume, `T` and `U` the two discrete norms. -/
private lemma sampling_bounds {A D N I J T U : ℝ} (hD : 0 < D) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hI : 0 ≤ I) (hT : 0 ≤ T) (hIJ : I ≤ D * J) (hJI : J ≤ D * I) (hTU : T ≤ D * U)
    (hUT : U ≤ D * T) (hJT : J ≤ 4 * A * N * T) (hTJ : T ≤ A * J) :
    ((D + 4 * A * N * D + A * D * D + 1) * (D + 1))⁻¹ * I ≤ U ∧
      U ≤ (D + 4 * A * N * D + A * D * D + 1) * (D + 1) * I := by
  set F := D + 4 * A * N * D + A * D * D + 1 with hF
  have hF0 : 0 < F := by positivity
  have hU : 0 ≤ U := nonneg_of_mul_nonneg_right (hT.trans hTU) hD
  have hFD : F ≤ F * (D + 1) := le_mul_of_one_le_right hF0.le (by linarith)
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    have h4 : I ≤ D * (4 * A * N * (D * U)) :=
      hIJ.trans (by
        gcongr
        exact hJT.trans (by gcongr))
    have h5 : D * (4 * A * N * D) ≤ F * (D + 1) := by
      have h6 : 4 * A * N * D ≤ F := by
        have : 0 ≤ A * D * D := by positivity
        rw [hF]; linarith
      rw [mul_comm F]
      exact mul_le_mul (by linarith) h6 (by positivity) (by positivity)
    calc I ≤ D * (4 * A * N * (D * U)) := h4
      _ = D * (4 * A * N * D) * U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 hU
  · have h4 : U ≤ D * (A * (D * I)) :=
      hUT.trans (by
        gcongr
        exact hTJ.trans (by gcongr))
    have h5 : D * (A * D) ≤ F * (D + 1) := by
      have h6 : A * D * D ≤ F := by
        have : 0 ≤ 4 * A * N * D := by positivity
        rw [hF]; linarith
      exact le_trans (by ring_nf; exact le_rfl) (h6.trans hFD)
    calc U ≤ D * (A * (D * I)) := h4
      _ = D * (A * D) * I := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 hI

/-- **Proposition 14**: a sampling sequence contains a uniformly separated sampling sequence. -/
theorem proposition14 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ) (hK : IsPolyKernel M μ (fun _ ↦ 0) K)
    (hΛ : IsSampling M μ (fun _ ↦ 0) K Λ) :
    ∃ Λ' : ℕ → Finset M, (∀ k, Λ' k ⊆ Λ k) ∧ UniformlySeparated Λ' ∧
      IsSampling M μ (fun _ ↦ 0) K Λ' := by
  have := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨D, hD, hcmp⟩ := exists_sampling_vol hM hs ha hμ hK
  obtain ⟨E, hE, hsamp⟩ := hΛ
  simp only [weightedMeasure_zero] at hsamp
  -- sampling with the volume
  set A := D * E * D with hA
  have hA0 : 0 < A := by positivity
  have hlow : ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
      ∫ x, f x ^ 2 ∂vol n M ≤ A * (((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, f a ^ 2) := fun k hk f hf ↦ by
    obtain ⟨-, h2, h3⟩ := hcmp k hk f hf
    have h4 := (hsamp k hk f hf).1
    rw [inv_mul_le_iff₀ hE] at h4
    calc ∫ x, f x ^ 2 ∂vol n M ≤ D * ∫ x, f x ^ 2 ∂μ := h2
      _ ≤ D * (E * (D * (((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, f a ^ 2))) := by
          gcongr
          exact h4.trans (mul_le_mul_of_nonneg_left (h3 _).1 hE.le)
      _ = _ := by rw [hA]; ring
  have hupp : ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
      ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, f a ^ 2 ≤ A * ∫ x, f x ^ 2 ∂vol n M := fun k hk f hf ↦ by
    obtain ⟨h1, -, h3⟩ := hcmp k hk f hf
    refine (h3 _).2.trans ?_
    calc D * ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ D * (E * (D * ∫ x, f x ^ 2 ∂vol n M)) := by
          gcongr
          exact (hsamp k hk f hf).2.trans (mul_le_mul_of_nonneg_left h1 hE.le)
      _ = _ := by rw [hA]; ring
  -- bounded number of points in the balls
  have hsep := (corollary13 hM hs ha Λ).2 ⟨A, hupp⟩
  obtain ⟨N, hN⟩ := (exists_union_iff hM hs Λ).1 hsep
  have hN' : ∀ k : ℕ, 1 ≤ k → ∀ x, ((Λ k).filter fun a ↦ dist a x < 1 / k).card ≤ N :=
    fun k hk x ↦ by
      refine le_of_eq_of_le ?_ (hN k hk x)
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
  obtain ⟨C, hC, hmaj⟩ := exists_isMajorant hM hs ha
  obtain ⟨c, hc, hvol⟩ := exists_le_vol_ball hM hs
  have : 0 < C := one_pos.trans_le hC
  set G := 2 * ((N : ℝ) * (2 ^ n / c) * C ^ 2)
  have : 0 ≤ G := by positivity
  set ε := min (1 / 2) (1 / (2 * A * (G + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hGε : A * (G * ε ^ 2) ≤ 1 / 2 := by
    have h1 : ε * (2 * A * (G + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : ε ^ 2 ≤ ε := by nlinarith
    have h3 : A * (G * ε ^ 2) ≤ A * ((G + 1) * ε) := by
      gcongr
      linarith
    nlinarith
  obtain ⟨Λ', hsub, hsep', hcov⟩ := exists_separated_subsequence Λ hε0
  refine ⟨Λ', hsub, hsep', ?_⟩
  -- the key inequality
  have hkey : ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
      ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, f a ^ 2 ≤
        2 * N * (((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ' k, f a ^ 2) + G * ε ^ 2 * ∫ x, f x ^ 2 ∂vol n M := by
    intro k hk f hf
    obtain ⟨S, hS⟩ := hmaj k hk 2 one_le_two f hf
    exact sum_sq_le_of_cover hM hs hk hc hvol hS hε0 hε2 (hN' k hk) (hcov k hk)
  -- conclusion
  refine ⟨(D + 4 * A * N * D + A * D * D + 1) * (D + 1), by positivity, fun k hk f hf ↦ ?_⟩
  simp only [weightedMeasure_zero]
  have : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h1, h2, h3⟩ := hcmp k hk f hf
  set I := ∫ x, f x ^ 2 ∂μ
  set J := ∫ x, f x ^ 2 ∂vol n M
  set T := ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ' k, f a ^ 2
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  have hJT : J ≤ 4 * A * N * T := by
    have h4 := (hlow k hk f hf).trans (mul_le_mul_of_nonneg_left (hkey k hk f hf) hA0.le)
    have h5 : A * (G * ε ^ 2) * J ≤ 1 / 2 * J := mul_le_mul_of_nonneg_right hGε hJ0
    linarith
  have hTJ : T ≤ A * J := by
    refine le_trans ?_ (hupp k hk f hf)
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub k) fun _ _ _ ↦ sq_nonneg _) (by positivity)
  exact sampling_bounds hD hA0.le (Nat.cast_nonneg N) (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) h1 h2 (h3 _).2
    (h3 _).1 hJT hTJ

/-- For an interpolating set `T` and two points `a ≠ b` of `T` there is `g` of bounded norm with
`g a = √(L a a)` and `g b = 0`. -/
private theorem exists_separating_function {X : Type*} [MeasurableSpace X]
    {V : Submodule ℝ (X → ℝ)} {ν : Measure X} {L : X → X → ℝ} (hV : IsL2Space V ν)
    (hL : IsKernel V ν L) (T : Finset X) (hpos : ∀ x, 0 < L x x) {E : ℝ} (hE : 0 < E)
    (hint : ∀ d : X → ℝ, E⁻¹ * ∑ a ∈ T, d a ^ 2 ≤
      ∫ x, (∑ a ∈ T, d a * (L a x / √(L a a))) ^ 2 ∂ν) {a b : X} (haT : a ∈ T) (hbT : b ∈ T)
    (hab : a ≠ b) :
    ∃ g ∈ V, ∫ x, g x ^ 2 ∂ν ≤ E ∧ g a = √(L a a) ∧ g b = 0 := by
  classical
  set v : X → X → ℝ := fun a x ↦ L a x / √(L a a) with hv
  have hvmem : ∀ a ∈ T, v a ∈ V := fun a _ ↦ by
    have : v a = (√(L a a))⁻¹ • L a := by
      funext x
      simp only [hv, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [this]
    exact V.smul_mem _ (hL.mem a)
  obtain ⟨g, hg⟩ := hV.exists_dual_basis T hvmem (inv_pos.2 hE) hint
  obtain ⟨hgspan, hgnorm, horth⟩ := hg a haT
  rw [inv_inv] at hgnorm
  have hgmem : g a ∈ V :=
    Submodule.span_le.2 (by rintro _ ⟨d, hd, rfl⟩; exact hvmem d hd) hgspan
  have hval : ∀ d, ∫ x, v d x * g a x ∂ν = g a d / √(L d d) := fun d ↦ by
    simp only [hv, div_mul_eq_mul_div]
    rw [integral_div, hL.reproducing _ hgmem]
  refine ⟨g a, hgmem, hgnorm, ?_, ?_⟩
  · have h := horth a haT
    rwa [hval, ite_eq_left rfl, div_eq_one_iff_eq (Real.sqrt_pos.2 (hpos a)).ne'] at h
  · have h := horth b hbT
    rw [hval, ite_eq_right hab.symm, div_eq_zero_iff] at h
    exact h.resolve_right (Real.sqrt_pos.2 (hpos b)).ne'

/-- **Proposition 15**: an interpolating sequence is uniformly separated. -/
theorem proposition15 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ) (hK : IsPolyKernel M μ (fun _ ↦ 0) K)
    (hΛ : IsInterpolating M μ (fun _ ↦ 0) K Λ) : UniformlySeparated Λ := by
  have := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨E, hE, hint⟩ := hΛ
  obtain ⟨CK, hCK, hker⟩ := hμ.exists_kernel_bounds hM hs ha hK
  obtain ⟨D, hD, hcmp⟩ := exists_sampling_vol hM hs ha hμ hK
  obtain ⟨C, hC, hmaj⟩ := exists_isMajorant hM hs ha
  obtain ⟨c, hc, hvol⟩ := exists_le_vol_ball hM hs
  set Z := CK * ((2 : ℝ) ^ n / c) * (C ^ 2 * (D * E)) with hZ
  have : 0 < C := one_pos.trans_le hC
  have hZ0 : 0 < Z := by positivity
  refine ⟨min (1 / 2) (1 / (Z + 1)), lt_min (by norm_num) (by positivity),
    fun k hk a haΛ b hbΛ hab ↦ ?_⟩
  set ε := min (1 / 2) (1 / (Z + 1))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk0 n
  by_contra! hlt
  have hkd : k * dist a b < ε := by
    rw [lt_div_iff₀ hk0] at hlt
    linarith
  have hKpos : ∀ x, 0 < K k x x := fun x ↦
    (mul_pos (inv_pos.2 hCK) hkn).trans_le (hker k hk x).1
  have hV : IsL2Space (polySpace M k) μ := by
    have := (hμ.isWeightedMeasure hM hs).isL2Space k 0
    rwa [weightedMeasure_zero] at this
  have hKk : IsKernel (polySpace M k) μ (K k) := by
    have := hK k
    rwa [weightedMeasure_zero] at this
  obtain ⟨g, hgmem, hgnorm, hga, hgb⟩ := exists_separating_function hV hKk (Λ k) hKpos hE
    (fun d ↦ by
      have := (hint k hk d).1
      rwa [weightedMeasure_zero] at this) haΛ hbΛ hab
  obtain ⟨S, hS⟩ := hmaj k hk 2 one_le_two g hgmem
  set r : ℝ := 1 / (2 * k) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hrr : r + r = 1 / k := by rw [hr]; field_simp; ring
  have hdr : dist a b ≤ r := by
    refine hlt.le.trans ?_
    rw [hr, div_le_div_iff₀ hk0 (by positivity)]
    have : ε ≤ 1 / 2 := min_le_left _ _
    nlinarith
  have h3 : ∀ y ∈ ball a r, K k a a ≤ (k * dist a b) ^ 2 * S y := fun y hy ↦ by
    have hy' := mem_ball'.1 hy
    have h4 := hS.diff a b y (by linarith) (by
      have := dist_triangle_left b y a
      linarith)
    rwa [Real.rpow_two, Real.rpow_two, sq_abs, hga, hgb, sub_zero,
      Real.sq_sqrt (hKpos a).le] at h4
  have h5 : K k a a * (vol n M).real (ball a r) ≤
      (k * dist a b) ^ 2 * ∫ y in ball a r, S y ∂vol n M := by
    rw [← integral_const_mul, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _).integrableOn
      (hS.integrable.const_mul _).integrableOn measurableSet_ball h3
  have h6 : ∫ y in ball a r, S y ∂vol n M ≤ C ^ 2 * (D * E) := by
    refine (setIntegral_le_integral hS.integrable (ae_of_all _ hS.nonneg)).trans ?_
    have h7 := hS.integral_le
    simp only [Real.rpow_two, sq_abs] at h7
    refine h7.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact (hcmp k hk _ hgmem).2.1.trans (mul_le_mul_of_nonneg_left hgnorm hD.le)
  have h8 : CK⁻¹ * (k : ℝ) ^ n * (c * r ^ n) ≤ (k * dist a b) ^ 2 * (C ^ 2 * (D * E)) :=
    (mul_le_mul (hker k hk a).1 (hvol a r hr0 hr1) (by positivity) (hKpos a).le).trans
      (h5.trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)))
  have h9 : CK⁻¹ * (k : ℝ) ^ n * (c * r ^ n) = CK⁻¹ * (c / 2 ^ n) := by
    rw [hr, div_pow, one_pow, mul_pow]
    field_simp
  have h10 : 1 ≤ (k * dist a b) ^ 2 * Z := by
    rw [h9] at h8
    have h11 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ CK * ((2 : ℝ) ^ n / c) by positivity)
    have h12 : CK * ((2 : ℝ) ^ n / c) * (CK⁻¹ * (c / 2 ^ n)) = 1 := by field_simp
    rw [h12] at h11
    refine h11.trans_eq ?_
    rw [hZ]; ring
  have h13 : ε * (Z + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h14 : (k * dist a b) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hkd.le 2
  have h15 : ε ≤ 1 / 2 := min_le_left _ _
  have h16 : ε ^ 2 * Z ≤ ε * (ε * (Z + 1)) := by nlinarith
  have h17 : ε * (ε * (Z + 1)) ≤ ε * 1 := mul_le_mul_of_nonneg_left h13 hε0.le
  have h18 := mul_le_mul_of_nonneg_right h14 hZ0.le
  linarith

/-- The Plancherel–Pólya inequality in degree `k + 1` for an interpolating sequence, which is used
in the proof of Theorem 5. -/
theorem IsInterpolating.exists_sum_le_succ (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (hμ : IsVolumeForm n M μ) (hK : IsPolyKernel M μ (fun _ ↦ 0) K)
    (hΛ : IsInterpolating M μ (fun _ ↦ 0) K Λ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M (k + 1),
      ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ C * ∫ x, f x ^ 2 ∂weightedMeasure μ (fun _ ↦ 0) k := by
  obtain ⟨ε, hε, hsep⟩ := proposition15 hM hs ha hμ hK hΛ
  set Λ' : ℕ → Finset M := fun j ↦ if 2 ≤ j then Λ (j - 1) else ∅ with hΛ'
  have hsep' : UniformlySeparated Λ' := by
    refine ⟨ε, hε, fun j _ a haΛ b hbΛ hab ↦ ?_⟩
    by_cases hj : 2 ≤ j
    swap
    · simp [hΛ', hj] at haΛ
    simp only [hΛ', ite_eq_left hj] at haΛ hbΛ
    have hj1 : 1 ≤ j - 1 := by omega
    refine le_trans ?_ (hsep (j - 1) hj1 a haΛ b hbΛ hab)
    gcongr
    exact Nat.sub_le _ _
  obtain ⟨B, hB⟩ := (corollary13 hM hs ha Λ').1
    ⟨1, fun _ ↦ Λ', fun _ ↦ hsep', fun j _ ↦ (iUnion_const _).symm⟩
  obtain ⟨D, hD, hcmp⟩ := exists_sampling_vol hM hs ha hμ hK
  obtain ⟨CK, hCK, hker⟩ := hμ.exists_kernel_bounds hM hs ha hK
  refine ⟨CK * 2 ^ n * (max B 0 * D), fun k hk f hf ↦ ?_⟩
  rw [weightedMeasure_zero]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk0 n
  have h1 := hB (k + 1) (by omega) f hf
  have h2 : Λ' (k + 1) = Λ k := by
    simp only [hΛ', ite_eq_left (show 2 ≤ k + 1 by omega), Nat.add_sub_cancel]
  rw [h2] at h1
  have h3 := (hcmp (k + 1) (by omega) f hf).2.1
  have hv : 0 ≤ ∫ x, f x ^ 2 ∂vol n M := integral_nonneg fun _ ↦ sq_nonneg _
  have h4 : ((((k + 1 : ℕ)) : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, f a ^ 2 ≤
      max B 0 * (D * ∫ x, f x ^ 2 ∂μ) :=
    h1.trans (mul_le_mul (le_max_left _ _) h3 hv (le_max_right _ _))
  have hk2 : ((((k + 1 : ℕ)) : ℝ) ^ n) ≤ 2 ^ n * (k : ℝ) ^ n := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    push_cast
    linarith
  rw [inv_mul_le_iff₀ (by positivity)] at h4
  set I := ∫ x, f x ^ 2 ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have h5 : ∑ a ∈ Λ k, f a ^ 2 ≤ 2 ^ n * (k : ℝ) ^ n * (max B 0 * D * I) :=
    h4.trans (by
      rw [← mul_assoc (max B 0)]
      exact mul_le_mul_of_nonneg_right hk2
        (mul_nonneg (mul_nonneg (le_max_right _ _) hD.le) hI0))
  have h6 : ∀ a ∈ Λ k, f a ^ 2 / K k a a ≤ CK * ((k : ℝ) ^ n)⁻¹ * f a ^ 2 := fun a _ ↦ by
    have h7 : CK⁻¹ * (k : ℝ) ^ n ≤ K k a a := (hker k hk a).1
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (inv_pos.2 hCK) hkn) h7).trans_eq ?_
    field_simp
  refine (Finset.sum_le_sum h6).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
  field_simp

end RealSampling
