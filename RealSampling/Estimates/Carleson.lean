/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Estimates.Kernel

/-!
# Carleson measures and the Plancherel–Pólya inequality

Proposition 12 and Corollary 13 of the paper (Berman and Ortega-Cerdà, MR3805019). Sufficiency
follows from the majorants of the polynomials and Tonelli, necessity from the peak polynomials;
the counting arguments use one packing bound for separated sets. See `blueprint/M11_Discrete.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-! ### Separated sets in a compact submanifold -/

/-- A subset of a compact space contains a finite maximal `δ`-separated set, which covers it. -/
theorem exists_finset_separated_cover {X : Type*} [MetricSpace X] [CompactSpace X] (s : Set X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset X, ↑t ⊆ s ∧ (∀ a ∈ t, ∀ b ∈ t, a ≠ b → δ ≤ dist a b) ∧
      ∀ y ∈ s, ∃ a ∈ t, dist y a < δ := by
  classical
  obtain ⟨u, -, hu, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hδ)
  let P : ℕ → Prop := fun j ↦ ∃ t : Finset X, ↑t ⊆ s ∧
    (∀ a ∈ t, ∀ b ∈ t, a ≠ b → δ ≤ dist a b) ∧ t.card = j
  have hbound : ∀ j, P j → j ≤ hu.toFinset.card := by
    rintro j ⟨t, -, ht, rfl⟩
    have h : ∀ a : X, ∃ c ∈ hu.toFinset, a ∈ ball c (δ / 2) := fun a ↦ by
      have := hcov (mem_univ a)
      simpa only [mem_iUnion, exists_prop, Finite.mem_toFinset] using this
    choose c hc hac using h
    refine Finset.card_le_card_of_injOn c (fun a _ ↦ hc a) fun a ha b hb hab ↦ ?_
    by_contra hne
    have h1 := hac b
    rw [← hab, mem_ball] at h1
    have h2 := dist_triangle_right a b (c a)
    have h3 := mem_ball.1 (hac a)
    exact (ht a ha b hb hne).not_gt (by linarith)
  have h0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨t, hts, ht, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le hu.toFinset.card) h0
  refine ⟨t, hts, ht, fun y hy ↦ ?_⟩
  by_contra! hfar
  have hyt : y ∉ t := fun h ↦ hδ.not_ge (by simpa using hfar y h)
  have hP : P (t.card + 1) := by
    refine ⟨insert y t, ?_, fun a ha b hb hab ↦ ?_, Finset.card_insert_of_notMem hyt⟩
    · rw [Finset.coe_insert]
      exact insert_subset hy hts
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact hfar b hb'
      · rw [dist_comm]; exact hfar a ha'
      · exact ht a ha' b hb' hab
  have := Nat.le_findGreatest (hbound _ hP) hP
  omega

/-- The packing bound: the number of `δ`-separated points of `M` within distance `R` of a point. -/
theorem exists_card_le_of_separated (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset M) (x : M) (δ R : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ R →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ dist a b) → (∀ a ∈ S, dist a x ≤ R) →
        (S.card : ℝ) ≤ C * ((R + δ) / δ) ^ n := by
  have := isFiniteMeasure_vol hM hs
  obtain ⟨c, hc, hlow⟩ := exists_le_vol_ball hM hs
  obtain ⟨C, hC, hup⟩ := exists_vol_ball_le hM hs
  refine ⟨C * 2 ^ n / c, by positivity, fun S x δ R hδ hδ1 hR hsep hx ↦ ?_⟩
  have hdisj : (S : Set M).PairwiseDisjoint fun a ↦ ball a (δ / 2) := fun a ha b hb hab ↦
    ball_disjoint_ball (by rw [add_halves]; exact hsep a ha b hb hab)
  have h1 : (S.card : ℝ) * (c * (δ / 2) ^ n) ≤ C * (R + δ) ^ n :=
    calc (S.card : ℝ) * (c * (δ / 2) ^ n) = ∑ _a ∈ S, c * (δ / 2) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, (vol n M).real (ball a (δ / 2)) :=
          Finset.sum_le_sum fun a _ ↦ hlow a _ (half_pos hδ) (by linarith)
      _ = (vol n M).real (⋃ a ∈ S, ball a (δ / 2)) :=
          (measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
      _ ≤ (vol n M).real (closedBall x (R + δ)) := by
          refine measureReal_mono (iUnion₂_subset fun a ha y hy ↦ ?_)
          have h2 := dist_triangle y a x
          have h3 := mem_ball.1 hy
          have h4 := hx a ha
          exact mem_closedBall.2 (by linarith)
      _ ≤ C * (R + δ) ^ n := hup x _ (by linarith)
  have h5 : C * 2 ^ n / c * ((R + δ) / δ) ^ n = C * (R + δ) ^ n / (c * (δ / 2) ^ n) := by
    rw [div_pow, div_pow]
    field_simp
  rw [h5, le_div_iff₀ (by positivity)]
  exact h1

/-- A uniformly separated sequence has a bounded number of points in the balls of radius
`1 / k`. -/
theorem UniformlySeparated.exists_card_ball_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    {Λ : ℕ → Finset M} (hΛ : UniformlySeparated Λ) :
    ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ x, ((Λ k).filter fun a ↦ dist a x < 1 / k).card ≤ N := by
  obtain ⟨ε, hε, hsep⟩ := hΛ
  obtain ⟨C, -, h⟩ := exists_card_le_of_separated hM hs
  set e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  refine ⟨⌈C * ((1 + e) / e) ^ n⌉₊, fun k hk x ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := h ((Λ k).filter fun a ↦ dist a x < 1 / k) x (e / k) (1 / k) (by positivity)
    ((div_le_self he.le hk1).trans (min_le_right _ _)) (by positivity)
    (fun a ha b hb hab ↦ le_trans (by gcongr; exact min_le_left _ _)
      (hsep k hk a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab))
    (fun a ha ↦ (Finset.mem_filter.1 ha).2.le)
  have h2 : (1 / (k : ℝ) + e / k) / (e / k) = (1 + e) / e := by field_simp
  rw [h2] at h1
  exact_mod_cast h1.trans (Nat.le_ceil _)

/-- If each point is in at most `N` of the balls `B(a, r)`, `a ∈ T`, then the sum of the integrals
of a nonnegative function on these balls is at most `N` times its integral. -/
theorem sum_setIntegral_ball_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {S : X → ℝ} (hS : Integrable S ν) (h0 : ∀ y, 0 ≤ S y) (T : Finset X) (r : ℝ)
    (N : ℕ) (hN : ∀ y, (T.filter fun a ↦ dist a y < r).card ≤ N) :
    ∑ a ∈ T, ∫ y in ball a r, S y ∂ν ≤ N * ∫ y, S y ∂ν := by
  have hi : ∀ a ∈ T, Integrable ((ball a r).indicator S) ν :=
    fun a _ ↦ hS.indicator measurableSet_ball
  rw [Finset.sum_congr rfl fun a (_ : a ∈ T) ↦
    (integral_indicator (μ := ν) (f := S) (measurableSet_ball (x := a) (ε := r))).symm]
  rw [← integral_finsetSum T hi, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum T hi) (hS.const_mul _) fun y ↦ ?_
  have h1 : ∑ a ∈ T, (ball a r).indicator S y
      = (T.filter fun a ↦ dist a y < r).card * S y := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : dist a y < r
    · rw [ite_eq_left h, indicator_of_mem (mem_ball'.2 h), Nat.cast_one, one_mul]
    · rw [ite_eq_right h, indicator_of_notMem fun h' ↦ h (mem_ball'.1 h'), Nat.cast_zero, zero_mul]
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN y) (h0 y)

/-- The integral for the measure `N⁻¹ ∑_{a ∈ S} δ_a`. -/
theorem lintegral_countingMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (N : ℕ) (S : Finset X) (g : X → ℝ≥0∞) :
    ∫⁻ x, g x ∂countingMeasure N S = (N : ℝ≥0∞)⁻¹ * ∑ a ∈ S, g a := by
  rw [countingMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp only [lintegral_dirac]

/-- The measure of a set for `N⁻¹ ∑_{a ∈ S} δ_a`. -/
theorem countingMeasure_apply_eq_ncard_div {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (N : ℕ) (S : Finset X) (s : Set X) :
    countingMeasure N S s = (((S : Set X) ∩ s).ncard : ℝ≥0∞) / N := by
  classical
  have h : (S : Set X) ∩ s = (S.filter (· ∈ s) : Set X) := by
    ext x
    simp
  rw [h, Set.ncard_coe_finset, countingMeasure, ENNReal.div_eq_inv_mul]
  simp [Measure.dirac_apply, indicator_apply, Finset.sum_boole]

-- Copied from `BeurlingLandau/PlancherelPolya.lean` of the project MR2956935 (Apache-2.0).
/-- A symmetric relation on `Fin n` in which every vertex has at most `N` neighbours (itself
included) can be coloured with `N + 1` colours. -/
private theorem exists_colouring {N : ℕ} : ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r],
    (∀ i j, r i j → r j i) → (∀ j, (Finset.univ.filter fun i ↦ r i j).card ≤ N) →
    ∃ col : Fin n → Fin (N + 1), ∀ i j, i ≠ j → r i j → col i ≠ col j := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro r _ hsymm hcard
    obtain ⟨col, hcol⟩ := ih (fun i j ↦ r i.castSucc j.castSucc) (fun i j ↦ hsymm _ _)
      (fun j ↦ by
        refine le_trans ?_ (hcard j.castSucc)
        refine Finset.card_le_card_of_injOn Fin.castSucc (fun i hi ↦ ?_)
          (Fin.castSucc_injective n).injOn
        simpa using hi)
    set used := (Finset.univ.filter fun i : Fin n ↦ r i.castSucc (Fin.last n)).image col
    have hlt : used.card < (Finset.univ : Finset (Fin (N + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin, Nat.lt_succ_iff]
      refine Finset.card_image_le.trans (le_trans ?_ (hcard (Fin.last n)))
      refine Finset.card_le_card_of_injOn Fin.castSucc (fun i hi ↦ ?_)
        (Fin.castSucc_injective n).injOn
      simpa using hi
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hfree : ∀ i : Fin n, r i.castSucc (Fin.last n) → col i ≠ c := by
      intro i hi heq
      exact hc (Finset.mem_image.2 ⟨i, by simpa using hi, heq⟩)
    refine ⟨Fin.snoc col c, fun i j ↦ ?_⟩
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact fun h ↦ absurd rfl h
      | cast j =>
        intro _ hr
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hfree j (hsymm _ _ hr)).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        intro _ hr
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact hfree i hr
      | cast j =>
        intro hne hr
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hcol i j (fun h ↦ hne (by rw [h])) hr

/-! ### Carleson measures -/

/-- Tonelli: integrating the integrals of `T` over the balls `B(x, r)` against a measure `ν` with
`ν (B(y, r)) ≤ b`. -/
private lemma lintegral_lintegral_ball_le [CompactSpace M] [IsFiniteMeasure (vol n M)]
    (ν : Measure M) [IsFiniteMeasure ν] {r : ℝ} {b : ℝ≥0∞} (hν : ∀ x, ν (ball x r) ≤ b)
    {T : M → ℝ≥0∞} (hTm : Measurable T) :
    ∫⁻ x, ∫⁻ y, (ball x r).indicator T y ∂vol n M ∂ν ≤ b * ∫⁻ y, T y ∂vol n M := by
  have hmeas : Measurable (Function.uncurry fun x y : M ↦ (ball x r).indicator T y) := by
    have h1 : (Function.uncurry fun x y : M ↦ (ball x r).indicator T y)
        = {p : M × M | dist p.2 p.1 < r}.indicator fun p ↦ T p.2 := by
      ext ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, indicator_apply, mem_ofPred_eq]
      rfl
    rw [h1]
    exact (hTm.comp measurable_snd).indicator
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  rw [lintegral_lintegral_swap hmeas.aemeasurable, ← lintegral_const_mul _ hTm]
  refine lintegral_mono fun y ↦ ?_
  have h1 : (fun x ↦ (ball x r).indicator T y)
      = (ball y r).indicator fun _ ↦ T y := by
    ext x
    by_cases h : dist x y < r
    · rw [indicator_of_mem (mem_ball'.2 h), indicator_of_mem (mem_ball.2 h)]
    · rw [indicator_of_notMem fun h' ↦ h (mem_ball'.1 h'),
        indicator_of_notMem fun h' ↦ h (mem_ball.1 h')]
  rw [h1, lintegral_indicator_const measurableSet_ball, mul_comm]
  exact mul_le_mul' (hν y) le_rfl

/-- The sufficiency in Proposition 12, for all the exponents `1 ≤ q < ∞`. -/
theorem exists_lintegral_rpow_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ A : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ (ν : Measure M) (B : ℝ≥0),
      (∀ x, ν (ball x (1 / k)) ≤ B * ((k : ℝ≥0∞) ^ n)⁻¹) → ∀ q : ℝ, 1 ≤ q → ∀ f ∈ polySpace M k,
        ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂ν ≤
          A ^ q * B * ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂vol n M := by
  have := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨c, hc, hlow⟩ := exists_le_vol_ball hM hs
  obtain ⟨C, hC, hmaj⟩ := exists_isMajorant hM hs ha
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set D := max 1 c⁻¹
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨(C * D).toNNReal, fun k hk ν B hν q hq f hf ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨S, hS⟩ := hmaj k hk q hq f hf
  have hfin : IsFiniteMeasure ν := by
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := M))
      (e := 1 / k) (by positivity)
    refine ⟨(measure_mono hcov).trans_lt (measure_biUnion_lt_top ht fun x _ ↦
      (hν x).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))⟩
    exact ENNReal.inv_lt_top.2 (ENNReal.pow_pos (by exact_mod_cast hk) n)
  set T : M → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (S y) with hT
  have hTm : Measurable T := hS.measurable.ennreal_ofReal
  set κ : ℝ≥0∞ := ENNReal.ofReal (c⁻¹ * (k : ℝ) ^ n) with hκ
  have hpt : ∀ x, ENNReal.ofReal (|f x| ^ q) ≤
      κ * ∫⁻ y, (ball x (1 / k)).indicator T y ∂vol n M := fun x ↦ by
    have h1 : ENNReal.ofReal (|f x| ^ q) * vol n M (ball x (1 / k)) ≤
        ∫⁻ y in ball x (1 / k), T y ∂vol n M := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono hTm fun y hy ↦ ENNReal.ofReal_le_ofReal (hS.value x y ?_)
      exact (mem_ball'.1 hy).le
    have h2 : ENNReal.ofReal (c * (1 / k) ^ n) ≤ vol n M (ball x (1 / k)) := by
      refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 ?_
      exact hlow x _ (by positivity) ((div_le_one hk0).2 hk1)
    have h3 : κ * ENNReal.ofReal (c * (1 / k) ^ n) = 1 := by
      rw [hκ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      congr 1
      rw [div_pow, one_pow]
      field_simp
    rw [lintegral_indicator measurableSet_ball]
    calc ENNReal.ofReal (|f x| ^ q)
        = κ * (ENNReal.ofReal (|f x| ^ q) * ENNReal.ofReal (c * (1 / k) ^ n)) := by
          rw [mul_left_comm, h3, mul_one]
      _ ≤ κ * ∫⁻ y in ball x (1 / k), T y ∂vol n M := by
          gcongr
          exact (mul_le_mul' le_rfl h2).trans h1
  have hswap : ∫⁻ x, ∫⁻ y, (ball x (1 / k)).indicator T y ∂vol n M ∂ν
      ≤ (B * ((k : ℝ≥0∞) ^ n)⁻¹) * ∫⁻ y, T y ∂vol n M :=
    lintegral_lintegral_ball_le ν hν hTm
  have hint : ∫⁻ y, T y ∂vol n M
      ≤ ENNReal.ofReal (C ^ q) * ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂vol n M := by
    have hfi : Integrable (fun x ↦ |f x| ^ q) (vol n M) :=
      (((continuous_of_mem_polySpace hf).abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hq))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hT, ← ofReal_integral_eq_lintegral_ofReal hS.integrable (ae_of_all _ hS.nonneg),
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun x ↦ by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hS.integral_le
  have hκk : κ * ((k : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal c⁻¹ := by
    rw [hκ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hk0.le,
      ENNReal.ofReal_natCast, mul_assoc, ENNReal.mul_inv_cancel, mul_one]
    · exact pow_ne_zero _ (by exact_mod_cast (show k ≠ 0 by omega))
    · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
  have hA : ENNReal.ofReal c⁻¹ * ENNReal.ofReal (C ^ q) ≤ ((C * D).toNNReal : ℝ≥0∞) ^ q := by
    have h0 : D ≤ D ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1 hq
    have h1 : c⁻¹ ≤ D ^ q := (le_max_right _ _).trans h0
    rw [show ((C * D).toNNReal : ℝ≥0∞) = ENNReal.ofReal (C * D) from rfl,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (zero_le_one.trans hq),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hC0 (by positivity), mul_comm (C ^ q)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (by positivity))
  calc ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂ν
      ≤ ∫⁻ x, κ * ∫⁻ y, (ball x (1 / k)).indicator T y ∂vol n M ∂ν := lintegral_mono hpt
    _ = κ * ∫⁻ x, ∫⁻ y, (ball x (1 / k)).indicator T y ∂vol n M ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ κ * ((B * ((k : ℝ≥0∞) ^ n)⁻¹) *
          (ENNReal.ofReal (C ^ q) * ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂vol n M)) := by
        gcongr
        exact hswap.trans (mul_le_mul' le_rfl hint)
    _ = (κ * ((k : ℝ≥0∞) ^ n)⁻¹ * ENNReal.ofReal (C ^ q)) * B *
          ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂vol n M := by ring
    _ ≤ _ := by
        rw [hκk]
        gcongr

/-- The necessity in Proposition 12: test the Carleson condition with the peak polynomials. -/
private lemma exists_measure_ball_le_of_isCarlesonSeq (hM : IsCompact M)
    (hs : IsSmoothSubmanifold n M) {ν : ℕ → Measure M} (hν : IsCarlesonSeq n M ν) :
    ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x, ν k (ball x (1 / k)) ≤ C * ((k : ℝ≥0∞) ^ n)⁻¹ := by
  have := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨D, hD⟩ := hν
  obtain ⟨Cp, c, hCp, hc, hpeak⟩ := exists_peak_polySpace hM hs
  obtain ⟨Cn, -, hpack⟩ := exists_card_le_of_separated hM hs
  set c' := min c 1
  have hc'0 : 0 < c' := lt_min hc one_pos
  set N := ⌈Cn * ((1 + c') / c') ^ n⌉₊
  refine ⟨N * (D * (4 * Cp).toNNReal), fun k hk x ↦ ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall : ∀ a : M, ν k (ball a (c' / k)) ≤
      (D * (4 * Cp).toNNReal : ℝ≥0) * ((k : ℝ≥0∞) ^ n)⁻¹ := fun a ↦ by
    obtain ⟨f, hf, -, hhalf, hint⟩ := hpeak k hk a
    have h1 : ν k (ball a (c' / k)) * ENNReal.ofReal (1 / 4) ≤
        ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν k := by
      rw [mul_comm, ← setLIntegral_const]
      refine (setLIntegral_mono ((continuous_of_mem_polySpace hf).measurable.pow_const
        2).ennreal_ofReal fun y hy ↦ ENNReal.ofReal_le_ofReal ?_).trans
          (setLIntegral_le_lintegral _ _)
      have h2 : 1 / 2 ≤ f y := hhalf y ((mem_ball.1 hy).le.trans (by
        gcongr; exact min_le_left _ _))
      nlinarith
    have hfi : Integrable (fun y ↦ f y ^ 2) (vol n M) :=
      ((continuous_of_mem_polySpace hf).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h3 : ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂vol n M ≤
        ENNReal.ofReal Cp * ((k : ℝ≥0∞) ^ n)⁻¹ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun y ↦ sq_nonneg _),
        ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_pow hk0.le,
        ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul hCp.le]
      exact ENNReal.ofReal_le_ofReal hint
    have h4 := h1.trans ((hD k hk f hf).trans (mul_le_mul' le_rfl h3))
    have h5 : ENNReal.ofReal (1 / 4) * ENNReal.ofReal 4 = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    calc ν k (ball a (c' / k))
        = ν k (ball a (c' / k)) * ENNReal.ofReal (1 / 4) * ENNReal.ofReal 4 := by
          rw [mul_assoc, h5, mul_one]
      _ ≤ D * (ENNReal.ofReal Cp * ((k : ℝ≥0∞) ^ n)⁻¹) * ENNReal.ofReal 4 :=
          mul_le_mul' h4 le_rfl
      _ = _ := by
          rw [show ((4 * Cp).toNNReal : ℝ≥0) = 4 * Cp.toNNReal by
            rw [Real.toNNReal_mul (by norm_num)]; norm_num]
          rw [show ENNReal.ofReal 4 = 4 by norm_num,
            show ENNReal.ofReal Cp = (Cp.toNNReal : ℝ≥0∞) from rfl]
          push_cast
          ring
  obtain ⟨t, hts, htsep, htcov⟩ := exists_finset_separated_cover (ball x (1 / k))
    (δ := c' / k) (by positivity)
  have hcard : t.card ≤ N := by
    have h1 := hpack t x (c' / k) (1 / k) (by positivity)
      ((div_le_self hc'0.le hk1).trans (min_le_right _ _)) (by positivity) htsep
      (fun a ha ↦ (mem_ball.1 (hts ha)).le)
    have h2 : (1 / (k : ℝ) + c' / k) / (c' / k) = (1 + c') / c' := by field_simp
    rw [h2] at h1
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hsub : ball x (1 / k) ⊆ ⋃ a ∈ t, ball a (c' / k) := fun y hy ↦ by
    obtain ⟨a, ha, h⟩ := htcov y hy
    exact mem_iUnion₂.2 ⟨a, ha, h⟩
  calc ν k (ball x (1 / k)) ≤ ∑ a ∈ t, ν k (ball a (c' / k)) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _a ∈ t, ((D * (4 * Cp).toNNReal : ℝ≥0) : ℝ≥0∞) * ((k : ℝ≥0∞) ^ n)⁻¹ :=
        Finset.sum_le_sum fun a _ ↦ hsmall a
    _ ≤ N * (((D * (4 * Cp).toNNReal : ℝ≥0) : ℝ≥0∞) * ((k : ℝ≥0∞) ^ n)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
    _ = _ := by
        push_cast
        ring

/-- **Proposition 12**: the characterization of the sequences of Carleson measures. -/
theorem proposition12 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (ν : ℕ → Measure M) :
    IsCarlesonSeq n M ν ↔
      ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x, ν k (ball x (1 / k)) ≤ C * ((k : ℝ≥0∞) ^ n)⁻¹ := by
  refine ⟨exists_measure_ball_le_of_isCarlesonSeq hM hs, fun ⟨C, hC⟩ ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_lintegral_rpow_le hM hs ha
  refine ⟨A ^ 2 * C, fun k hk f hf ↦ ?_⟩
  have h := hA k hk (ν k) C (hC k hk) 2 one_le_two f hf
  simpa only [Real.rpow_two, sq_abs, ENNReal.rpow_two, ENNReal.coe_mul, ENNReal.coe_pow] using h

/-- A sequence of finite sets is a finite union of uniformly separated sequences if and only if
the number of points in the balls of radius `1 / k` is bounded. -/
theorem exists_union_iff (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) (Λ : ℕ → Finset M) :
    (∃ (N : ℕ) (L : Fin N → ℕ → Finset M), (∀ i, UniformlySeparated (L i)) ∧
        ∀ k : ℕ, 1 ≤ k → (Λ k : Set M) = ⋃ i, (L i k : Set M)) ↔
      ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ x, {a | a ∈ Λ k ∧ dist a x < 1 / k}.ncard ≤ C := by
  have hn : ∀ (k : ℕ) (x : M), {a | a ∈ Λ k ∧ dist a x < 1 / k}.ncard
      = ((Λ k).filter fun a ↦ dist a x < 1 / k).card := fun k x ↦ by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simp only [hn]
  constructor
  · rintro ⟨N, L, hL, hΛ⟩
    choose C hC using fun i ↦ (hL i).exists_card_ball_le hM hs
    refine ⟨∑ i, C i, fun k hk x ↦ ?_⟩
    have hsub : ((Λ k).filter fun a ↦ dist a x < 1 / k)
        ⊆ Finset.univ.biUnion fun i ↦ (L i k).filter fun a ↦ dist a x < 1 / k := fun a ha ↦ by
      obtain ⟨haΛ, had⟩ := Finset.mem_filter.1 ha
      have h1 : a ∈ (Λ k : Set M) := haΛ
      rw [hΛ k hk, mem_iUnion] at h1
      obtain ⟨i, hi⟩ := h1
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hi, had⟩⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ hC i k hk x))
  · rintro ⟨C, hC⟩
    have hcol : ∀ k : ℕ, ∃ col : M → Fin (C + 1), 1 ≤ k → ∀ a ∈ Λ k, ∀ b ∈ Λ k, a ≠ b →
        dist a b < 1 / k → col a ≠ col b := fun k ↦ by
      by_cases hk : 1 ≤ k
      swap
      · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hk⟩
      set e := (Λ k).equivFin
      obtain ⟨col, hcol⟩ := exists_colouring (N := C) (Λ k).card
        (fun i j ↦ dist (e.symm i : M) (e.symm j) < 1 / k)
        (fun i j h ↦ by rwa [dist_comm]) (fun j ↦ by
          refine le_trans ?_ (hC k hk (e.symm j))
          refine Finset.card_le_card_of_injOn (fun i ↦ (e.symm i : M)) (fun i hi ↦ ?_)
            fun i _ i' _ h ↦ e.symm.injective (Subtype.ext h)
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
          exact ⟨(e.symm i).property, hi⟩)
      refine ⟨fun a ↦ if h : a ∈ Λ k then col (e ⟨a, h⟩) else 0, fun _ a ha b hb hab hd ↦ ?_⟩
      simp only [dite_eq_left ha, dite_eq_left hb]
      refine hcol _ _ (fun h ↦ hab ?_) (by simpa only [Equiv.symm_apply_apply] using hd)
      exact congrArg Subtype.val (e.injective h)
    choose col hcol using hcol
    refine ⟨C + 1, fun i k ↦ (Λ k).filter fun a ↦ col k a = i, fun i ↦ ?_, fun k _ ↦ ?_⟩
    · refine ⟨1, one_pos, fun k hk a ha b hb hab ↦ not_lt.1 fun hlt ↦ ?_⟩
      obtain ⟨haΛ, hai⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbΛ, hbi⟩ := Finset.mem_filter.1 hb
      exact hcol k hk a haΛ b hbΛ hab hlt (hai.trans hbi.symm)
    · ext a
      simp

/-- **Corollary 13**, the Plancherel–Pólya inequality. -/
theorem corollary13 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) (Λ : ℕ → Finset M) :
    (∃ (N : ℕ) (L : Fin N → ℕ → Finset M), (∀ i, UniformlySeparated (L i)) ∧
        ∀ k : ℕ, 1 ≤ k → (Λ k : Set M) = ⋃ i, (L i k : Set M)) ↔
      ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
        ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, f a ^ 2 ≤ C * ∫ x, f x ^ 2 ∂vol n M := by
  have := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  set ν : ℕ → Measure M := fun k ↦ countingMeasure (k ^ n) (Λ k) with hν
  have hinv : ∀ k : ℕ, 1 ≤ k → (((k ^ n : ℕ) : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((k : ℝ) ^ n)⁻¹ :=
    fun k hk ↦ by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast]
  have hL : ∀ k : ℕ, 1 ≤ k → ∀ f : M → ℝ, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν k
      = ENNReal.ofReal (((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, f a ^ 2) := fun k hk f ↦ by
    rw [hν, lintegral_countingMeasure, hinv k hk, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun a _ ↦ sq_nonneg _]
  have hR : ∀ k : ℕ, ∀ f ∈ polySpace M k, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂vol n M
      = ENNReal.ofReal (∫ x, f x ^ 2 ∂vol n M) := fun k f hf ↦
    (ofReal_integral_eq_lintegral_ofReal
      (((continuous_of_mem_polySpace hf).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun y ↦ sq_nonneg _)).symm
  have h1 : IsCarlesonSeq n M ν ↔ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
      ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, f a ^ 2 ≤ C * ∫ x, f x ^ 2 ∂vol n M := by
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨C, fun k hk f hf ↦ ?_⟩
      have h := hC k hk f hf
      rw [hL k hk, hR k f hf, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C.coe_nonneg] at h
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg
        (integral_nonneg fun _ ↦ sq_nonneg _))).1 h
    · rintro ⟨C, hC⟩
      refine ⟨C.toNNReal, fun k hk f hf ↦ ?_⟩
      rw [hL k hk, hR k f hf, show (C.toNNReal : ℝ≥0∞) = ENNReal.ofReal C from rfl,
        ← ENNReal.ofReal_mul' (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hC k hk f hf)
  have hball : ∀ k : ℕ, 1 ≤ k → ∀ (x : M) (C : ℝ≥0),
      ν k (ball x (1 / k)) ≤ C * ((k : ℝ≥0∞) ^ n)⁻¹ ↔
        (({a | a ∈ Λ k ∧ dist a x < 1 / k}.ncard : ℕ) : ℝ≥0) ≤ C := fun k hk x C ↦ by
    have hn : {a | a ∈ Λ k ∧ dist a x < 1 / k}.ncard
        = ((Λ k : Set M) ∩ ball x (1 / k)).ncard := rfl
    have hk0 : ((k : ℝ≥0∞) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show k ≠ 0 by omega))
    have hkt : ((k : ℝ≥0∞) ^ n) ≠ (⊤ : ℝ≥0∞) := ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
    rw [hν, countingMeasure_apply_eq_ncard_div, ENNReal.div_eq_inv_mul, Nat.cast_pow,
      mul_comm (C : ℝ≥0∞), hn, ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2 hkt)
        (ENNReal.inv_ne_top.2 hk0),
      ← ENNReal.coe_natCast, ENNReal.coe_le_coe]
  rw [exists_union_iff hM hs, ← h1, proposition12 hM hs ha]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun k hk x ↦ (hball k hk x C).2 (by exact_mod_cast hC k hk x)⟩
  · rintro ⟨C, hC⟩
    refine ⟨⌈C⌉₊, fun k hk x ↦ ?_⟩
    have h := ((hball k hk x C).1 (hC k hk x)).trans (Nat.le_ceil C)
    exact_mod_cast h

end RealSampling
