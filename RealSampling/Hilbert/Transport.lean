/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs

/-!
# Transport plans and weak limits

The estimate of a transport plan of the form `∑ δ_a × v_a g_a ν`: the integrals of a Lipschitz
function against its two marginals differ by at most `Lip(f)` times a Cauchy–Schwarz product of
second moments (Section 3 of Berman and Ortega-Cerdà, *Sampling of real multivariate polynomials
and pluripotential theory*). Then the passage from Lipschitz test functions to `LiminfGE` and
`LimsupLE`, by inf- and sup-convolution, and to sets with negligible boundary. See
`blueprint/M02_Kernel.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

section Plan

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
  {ν : Measure X}

/-- The Cauchy–Schwarz inequality for a finite family of pairs of functions of `L²`. -/
theorem abs_sum_integral_mul_le {X ι : Type*} [MeasurableSpace X] {ν : Measure X} (s : Finset ι)
    {u g : ι → X → ℝ} (hu : ∀ a ∈ s, MemLp (u a) 2 ν) (hg : ∀ a ∈ s, MemLp (g a) 2 ν) {A B : ℝ}
    (hA : ∑ a ∈ s, ∫ x, u a x ^ 2 ∂ν ≤ A) (hB : ∑ a ∈ s, ∫ x, g a x ^ 2 ∂ν ≤ B) :
    |∑ a ∈ s, ∫ x, u a x * g a x ∂ν| ≤ √(A * B) := by
  have hu0 : ∀ a, 0 ≤ ∫ x, u a x ^ 2 ∂ν := fun a ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hg0 : ∀ a, 0 ≤ ∫ x, g a x ^ 2 ∂ν := fun a ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hbound : ∀ a ∈ s, |∫ x, u a x * g a x ∂ν| ≤
      √(∫ x, u a x ^ 2 ∂ν) * √(∫ x, g a x ^ 2 ∂ν) := fun a ha ↦ by
    have h2 : ENNReal.ofReal 2 = 2 := by norm_num
    have hp : MemLp (fun x ↦ |u a x|) (ENNReal.ofReal 2) ν := h2 ▸ (hu a ha).abs
    have hq : MemLp (fun x ↦ |g a x|) (ENNReal.ofReal 2) ν := h2 ▸ (hg a ha).abs
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun x ↦ abs_nonneg _) (ae_of_all _ fun x ↦ abs_nonneg _) hp hq
    simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, ← abs_mul] at hcs
    exact abs_integral_le_integral_abs.trans hcs
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbound).trans ?_)
  rw [Real.sqrt_mul ((Finset.sum_nonneg fun a _ ↦ hu0 a).trans hA)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun a ↦ √(∫ x, u a x ^ 2 ∂ν)) (fun a ↦ √(∫ x, g a x ^ 2 ∂ν))
  simp only [Real.sq_sqrt, hu0, hg0] at hcs
  exact hcs.trans (by gcongr)

/-- The integral for the measure `N⁻¹ ∑_{a ∈ S} δ_a`. -/
theorem lintegral_countingMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (N : ℕ) (S : Finset X) (g : X → ℝ≥0∞) :
    ∫⁻ x, g x ∂countingMeasure N S = (N : ℝ≥0∞)⁻¹ * ∑ a ∈ S, g a := by
  rw [countingMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp only [lintegral_dirac]

/-- The measure of a set for `N⁻¹ ∑_{a ∈ S} δ_a`. -/
theorem countingMeasure_apply {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (N : ℕ) (S : Finset X) (s : Set X) :
    countingMeasure N S s = (((S : Set X) ∩ s).ncard : ℝ≥0∞) / N := by
  classical
  have h : (S : Set X) ∩ s = (S.filter (· ∈ s) : Set X) := by
    ext x
    simp
  rw [h, Set.ncard_coe_finset, countingMeasure, ENNReal.div_eq_inv_mul]
  simp [Measure.dirac_apply, indicator_apply, Finset.sum_boole]

/-- The integral of `f` with respect to the normalized counting measure `N⁻¹ ∑_{a ∈ S} δ_a`. -/
theorem lintegral_countingMeasure_ofReal {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {N : ℕ} (hN : 0 < N) (S : Finset X) (f : X → ℝ≥0) :
    ∫⁻ x, f x ∂countingMeasure N S = ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ a ∈ S, (f a : ℝ)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [lintegral_countingMeasure, ENNReal.ofReal_mul (inv_nonneg.2 hN'.le),
    ENNReal.ofReal_inv_of_pos hN', ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (f a).coe_nonneg]
  simp only [ENNReal.ofReal_coe_nnreal]

/-- The transport plan `∑ δ_a × v_a g_a ν`: the integral of a Lipschitz function with respect to
the difference of its marginals. -/
theorem abs_sum_sub_integral_le (s : Finset X) {v g : X → X → ℝ} {f : X → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hv : ∀ a ∈ s, MemLp (v a) 2 ν) (hg : ∀ a ∈ s, MemLp (g a) 2 ν)
    (hdv : ∀ a ∈ s, MemLp (fun x ↦ dist a x * v a x) 2 ν) {A B : ℝ}
    (hA : ∑ a ∈ s, ∫ x, dist a x ^ 2 * v a x ^ 2 ∂ν ≤ A) (hB : ∑ a ∈ s, ∫ x, g a x ^ 2 ∂ν ≤ B) :
    |∑ a ∈ s, (∫ x, v a x * g a x ∂ν) * f a - ∫ x, f x * ∑ a ∈ s, v a x * g a x ∂ν| ≤
      L * √(A * B) := by
  have hfm : AEStronglyMeasurable f ν := hf.continuous.aestronglyMeasurable
  have hu : ∀ a ∈ s, MemLp (fun x ↦ (f a - f x) * v a x) 2 ν := fun a ha ↦ by
    refine (hdv a ha).of_le_mul (c := L)
      ((aestronglyMeasurable_const.sub hfm).mul (hv a ha).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, norm_mul, ← mul_assoc, Real.norm_of_nonneg (dist_nonneg (x := a) (y := x))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← dist_eq_norm]
    exact hf.dist_le_mul a x
  have hvg : ∀ a ∈ s, Integrable (fun x ↦ v a x * g a x) ν :=
    fun a ha ↦ (hv a ha).integrable_mul (hg a ha)
  have hug : ∀ a ∈ s, Integrable (fun x ↦ (f a - f x) * v a x * g a x) ν :=
    fun a ha ↦ (hu a ha).integrable_mul (hg a ha)
  have hfvg : ∀ a ∈ s, Integrable (fun x ↦ f x * (v a x * g a x)) ν := fun a ha ↦ by
    refine (((hvg a ha).const_mul (f a)).sub (hug a ha)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have heq : ∑ a ∈ s, (∫ x, v a x * g a x ∂ν) * f a - ∫ x, f x * ∑ a ∈ s, v a x * g a x ∂ν =
      ∑ a ∈ s, ∫ x, (f a - f x) * v a x * g a x ∂ν := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum s hfvg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [mul_comm, ← integral_const_mul, ← integral_sub ((hvg a ha).const_mul _) (hfvg a ha)]
    congr 1 with x
    ring
  have hsq : ∑ a ∈ s, ∫ x, ((f a - f x) * v a x) ^ 2 ∂ν ≤ (L : ℝ) ^ 2 * A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hi : Integrable (fun x ↦ dist a x ^ 2 * v a x ^ 2) ν := by
      simpa only [mul_pow] using (hdv a ha).integrable_sq
    rw [← integral_const_mul]
    refine integral_mono (hu a ha).integrable_sq (hi.const_mul _) fun x ↦ ?_
    rw [mul_pow, ← mul_assoc, ← mul_pow (L : ℝ)]
    refine mul_le_mul_of_nonneg_right (sq_le_sq.2 ?_) (sq_nonneg _)
    rw [abs_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg), ← Real.dist_eq]
    exact hf.dist_le_mul a x
  rw [heq]
  refine (abs_sum_integral_mul_le s hu hg hsq hB).trans_eq ?_
  rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq L.coe_nonneg]

end Plan

section Weak

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {σ : ℕ → Measure X} {σ₀ : Measure X}

/-- It is enough to test `LiminfGE` with nonnegative Lipschitz functions of compact support. -/
theorem liminfGE_of_lipschitz [ProperSpace X] [IsProbabilityMeasure σ₀]
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → HasCompactSupport f →
      ∫⁻ x, f x ∂σ₀ ≤ liminf (fun k ↦ ∫⁻ x, f x ∂σ k) atTop) : LiminfGE σ σ₀ := by
  intro f hf
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure σ₀
  have : Nonempty X := ⟨x₀⟩
  -- `g j` is the infimal convolution of `min f j`, and `F j` is its truncation to a ball
  let g : ℕ → X → ℝ≥0 := fun j x ↦ ⨅ y, (min (f y) j + j * nnDist x y)
  let c : ℕ → X → ℝ≥0 := fun j x ↦ ((j : ℝ) - dist x x₀).toNNReal
  let F : ℕ → X → ℝ≥0 := fun j x ↦ min (g j x) (c j x)
  have hg_le : ∀ j x, g j x ≤ min (f x) j := fun j x ↦
    (ciInf_le (OrderBot.bddBelow _) x).trans (by simp)
  have hg_lip : ∀ j : ℕ, LipschitzWith j (g j) := fun j ↦ by
    refine LipschitzWith.of_le_add_mul _ fun x x' ↦ ?_
    change g j x ≤ (g j x' : ℝ) + j * dist x x'
    have h : g j x ≤ g j x' + j * nnDist x x' := by
      rw [← tsub_le_iff_right]
      refine le_ciInf fun y ↦ tsub_le_iff_right.2 ?_
      refine (ciInf_le (OrderBot.bddBelow _) y).trans ?_
      rw [add_assoc, ← mul_add, add_comm (nnDist x' y)]
      gcongr
      exact nnDist_triangle x x' y
    exact_mod_cast h
  have hc_lip : ∀ j : ℕ, LipschitzWith 1 (c j) := fun j ↦ by
    have h : LipschitzWith 1 fun x ↦ (j : ℝ) - dist x x₀ :=
      LipschitzWith.of_le_add fun x x' ↦ by
        linarith [dist_triangle x' x x₀, dist_comm x x']
    have := Real.lipschitzWith_toNNReal.comp h
    rwa [one_mul] at this
  have hF_lip : ∀ j, ∃ L, LipschitzWith L (F j) := fun j ↦ ⟨_, (hg_lip j).min (hc_lip j)⟩
  have hF_supp : ∀ j, HasCompactSupport (F j) := fun j ↦ by
    refine HasCompactSupport.intro (isCompact_closedBall x₀ j) fun x hx ↦ ?_
    have h : c j x = 0 := by
      rw [mem_closedBall, not_le] at hx
      exact Real.toNNReal_of_nonpos (by linarith)
    simp [F, h]
  have hF_mono : Monotone F := fun i j hij x ↦ by
    refine min_le_min (ciInf_mono (OrderBot.bddBelow _) fun y ↦ ?_) ?_
    · gcongr
    · exact Real.toNNReal_le_toNNReal (by gcongr)
  have hF_le : ∀ j x, F j x ≤ f x := fun j x ↦
    (min_le_left _ _).trans ((hg_le j x).trans (min_le_left _ _))
  have hF_sup : ∀ x, ⨆ j, (F j x : ℝ≥0∞) = f x := fun x ↦ by
    refine le_antisymm (iSup_le fun j ↦ ENNReal.coe_le_coe.2 (hF_le j x)) ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf x ε hε
    obtain ⟨j, hj⟩ := exists_nat_ge (max (max (f x : ℝ) (f x / δ)) (f x + dist x x₀))
    simp only [max_le_iff] at hj
    obtain ⟨⟨hj1, hj2⟩, hj3⟩ := hj
    have hj1' : f x ≤ j := by exact_mod_cast hj1
    have hg_ge : f x - ε ≤ g j x := by
      refine le_ciInf fun y ↦ ?_
      rcases lt_or_ge (dist y x) δ with hy | hy
      · refine le_add_right (le_min ?_ (tsub_le_self.trans hj1'))
        have h := hball y hy
        rw [NNReal.dist_eq, abs_lt] at h
        rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add]
        linarith [h.1]
      · refine le_add_left (tsub_le_self.trans ?_)
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnDist, NNReal.coe_natCast, dist_comm]
        rw [div_le_iff₀ hδ] at hj2
        exact hj2.trans (by gcongr)
    have hc_ge : f x ≤ c j x := by
      rw [← NNReal.coe_le_coe]
      exact le_trans (by linarith) (Real.le_coe_toNNReal _)
    have h : f x ≤ F j x + ε := by
      rw [← tsub_le_iff_right]
      exact le_min hg_ge (tsub_le_self.trans hc_ge)
    calc (f x : ℝ≥0∞) ≤ F j x + ε := by exact_mod_cast h
      _ ≤ (⨆ j, (F j x : ℝ≥0∞)) + ε := by
        gcongr
        exact le_iSup (fun j ↦ (F j x : ℝ≥0∞)) j
  have hF_meas : ∀ j, Measurable fun x ↦ (F j x : ℝ≥0∞) := fun j ↦
    (hF_lip j).choose_spec.continuous.measurable.coe_nnreal_ennreal
  calc ∫⁻ x, f x ∂σ₀ = ∫⁻ x, ⨆ j, (F j x : ℝ≥0∞) ∂σ₀ := by simp only [hF_sup]
    _ = ⨆ j, ∫⁻ x, F j x ∂σ₀ :=
      lintegral_iSup hF_meas fun i j hij x ↦ ENNReal.coe_le_coe.2 (hF_mono hij x)
    _ ≤ liminf (fun k ↦ ∫⁻ x, f x ∂σ k) atTop := by
      refine iSup_le fun j ↦ (h (F j) (hF_lip j) (hF_supp j)).trans ?_
      exact liminf_le_liminf (Eventually.of_forall fun k ↦
        lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hF_le j x))

/-- `LiminfGE` on open sets. -/
theorem LiminfGE.measure_le (h : LiminfGE σ σ₀) {Ω : Set X} (hΩ : IsOpen Ω) :
    σ₀ Ω ≤ liminf (fun k ↦ σ k Ω) atTop := by
  let δ : ℕ → ℝ := fun j ↦ 1 / (j + 1)
  have hδ : ∀ j, 0 < δ j := fun j ↦ Nat.one_div_pos_of_nat
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let T : ℕ → X → ℝ≥0 := fun j ↦ thickenedIndicator (hδ j) Ωᶜ
  let F : ℕ → X → ℝ≥0 := fun j x ↦ 1 - T j x
  have hFc : ∀ j, Continuous (F j) := fun j ↦
    continuous_const.sub (thickenedIndicator (hδ j) Ωᶜ).continuous
  have hF_mono : Monotone F := fun i j hij x ↦ by
    refine tsub_le_tsub_left ?_ _
    exact thickenedIndicator_mono (hδ j) (hδ i) (Nat.one_div_le_one_div hij) Ωᶜ x
  have hF_le : ∀ j x, (F j x : ℝ≥0∞) ≤ Ω.indicator 1 x := fun j x ↦ by
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact ENNReal.coe_le_one_iff.2 tsub_le_self
    · have : T j x = 1 := thickenedIndicator_one (hδ j) _ (mem_compl hx)
      simp [F, this]
  have hF_sup : ∀ x, ⨆ j, (F j x : ℝ≥0∞) = Ω.indicator 1 x := fun x ↦ by
    refine le_antisymm (iSup_le fun j ↦ hF_le j x) ?_
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      have hT : Tendsto (fun j ↦ T j x) atTop (𝓝 ((closure Ωᶜ).indicator (fun _ ↦ 1) x)) :=
        tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ hδ0 Ωᶜ) x
      rw [hΩ.isClosed_compl.closure_eq, indicator_of_notMem (notMem_compl_iff.2 hx)] at hT
      have hF : Tendsto (fun j ↦ (F j x : ℝ≥0∞)) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ≥0))).sub hT
        rw [tsub_zero] at this
        exact ENNReal.tendsto_coe.2 this
      exact le_of_tendsto' hF fun j ↦ le_iSup (fun j ↦ (F j x : ℝ≥0∞)) j
    · simp [hx]
  calc σ₀ Ω = ∫⁻ x, ⨆ j, (F j x : ℝ≥0∞) ∂σ₀ := by
        simp only [hF_sup]
        rw [lintegral_indicator_one hΩ.measurableSet]
    _ = ⨆ j, ∫⁻ x, F j x ∂σ₀ :=
      lintegral_iSup (fun j ↦ (hFc j).measurable.coe_nnreal_ennreal)
        fun i j hij x ↦ ENNReal.coe_le_coe.2 (hF_mono hij x)
    _ ≤ liminf (fun k ↦ σ k Ω) atTop := by
      refine iSup_le fun j ↦ (h (F j) (hFc j)).trans ?_
      refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
      exact (lintegral_mono (hF_le j)).trans_eq (lintegral_indicator_one hΩ.measurableSet)

/-- `LiminfGE` on sets whose boundary has measure zero. -/
theorem LiminfGE.measure_le_of_frontier (h : LiminfGE σ σ₀) {Ω : Set X}
    (hΩ : σ₀ (frontier Ω) = 0) : σ₀ Ω ≤ liminf (fun k ↦ σ k Ω) atTop := by
  have hsub : Ω ⊆ interior Ω ∪ frontier Ω := by
    rw [← closure_eq_interior_union_frontier]
    exact subset_closure
  calc σ₀ Ω ≤ σ₀ (interior Ω) + σ₀ (frontier Ω) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = σ₀ (interior Ω) := by rw [hΩ, add_zero]
    _ ≤ liminf (fun k ↦ σ k (interior Ω)) atTop := h.measure_le isOpen_interior
    _ ≤ liminf (fun k ↦ σ k Ω) atTop :=
      liminf_le_liminf (Eventually.of_forall fun k ↦ measure_mono interior_subset)

/-- It is enough to test `LimsupLE` with nonnegative bounded Lipschitz functions. -/
theorem limsupLE_of_lipschitz [IsProbabilityMeasure σ₀]
    (h : ∀ f : X → ℝ≥0, (∃ L, LipschitzWith L f) → (∃ B, ∀ x, f x ≤ B) →
      limsup (fun k ↦ ∫⁻ x, f x ∂σ k) atTop ≤ ∫⁻ x, f x ∂σ₀) : LimsupLE σ σ₀ := by
  rintro f hf ⟨B, hB⟩
  -- `F j` is the supremal convolution of `f`
  let F : ℕ → X → ℝ≥0 := fun j x ↦ ⨆ y, (f y - j * nnDist x y)
  have hbdd : ∀ (j : ℕ) x, BddAbove (range fun y ↦ f y - j * nnDist x y) := fun j x ↦
    ⟨B, forall_mem_range.2 fun y ↦ tsub_le_self.trans (hB y)⟩
  have : Nonempty X := nonempty_of_isProbabilityMeasure σ₀
  have hF_B : ∀ j x, F j x ≤ B := fun j x ↦ ciSup_le fun y ↦ tsub_le_self.trans (hB y)
  have hf_le : ∀ j x, f x ≤ F j x := fun j x ↦ le_ciSup_of_le (hbdd j x) x (by simp)
  have hF_lip : ∀ j : ℕ, LipschitzWith j (F j) := fun j ↦ by
    refine LipschitzWith.of_le_add_mul _ fun x x' ↦ ?_
    change F j x ≤ (F j x' : ℝ) + j * dist x x'
    have h : F j x ≤ F j x' + j * nnDist x x' := by
      refine ciSup_le fun y ↦ tsub_le_iff_right.2 ?_
      have h1 : f y ≤ F j x' + j * nnDist x' y :=
        tsub_le_iff_right.1 (le_ciSup (hbdd j x') y)
      refine h1.trans ?_
      rw [add_assoc, ← mul_add]
      gcongr
      rw [nnDist_comm x x']
      exact nnDist_triangle x' x y
    exact_mod_cast h
  have hF_anti : Antitone F := fun i j hij x ↦
    ciSup_mono (hbdd i x) fun y ↦ tsub_le_tsub_left (by gcongr) _
  have hF_lim : ∀ x, Tendsto (fun j ↦ (F j x : ℝ≥0∞)) atTop (𝓝 (f x)) := fun x ↦ by
    have hanti : Antitone fun j ↦ (F j x : ℝ≥0∞) := fun i j hij ↦
      ENNReal.coe_le_coe.2 (hF_anti hij x)
    have h : ⨅ j, (F j x : ℝ≥0∞) = f x := by
      refine le_antisymm ?_ (le_iInf fun j ↦ ENNReal.coe_le_coe.2 (hf_le j x))
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf x ε hε
      obtain ⟨j, hj⟩ := exists_nat_ge ((B : ℝ) / δ)
      rw [div_le_iff₀ hδ] at hj
      refine iInf_le_of_le j ?_
      have h : F j x ≤ f x + ε := by
        refine ciSup_le fun y ↦ ?_
        rcases lt_or_ge (dist y x) δ with hy | hy
        · refine tsub_le_self.trans ?_
          have h := hball y hy
          rw [NNReal.dist_eq, abs_lt] at h
          rw [← NNReal.coe_le_coe, NNReal.coe_add]
          linarith [h.2]
        · refine (tsub_eq_zero_of_le ((hB y).trans ?_)).trans_le zero_le
          rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnDist, NNReal.coe_natCast, dist_comm]
          exact hj.trans (by gcongr)
      exact_mod_cast h
    rw [← h]
    exact tendsto_atTop_iInf hanti
  have hlim : Tendsto (fun j ↦ ∫⁻ x, F j x ∂σ₀) atTop (𝓝 (∫⁻ x, f x ∂σ₀)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun j ↦ (hF_lip j).continuous.measurable.coe_nnreal_ennreal.aemeasurable)
      (ae_of_all _ fun x i j hij ↦ ENNReal.coe_le_coe.2 (hF_anti hij x)) ?_
      (ae_of_all _ hF_lim)
    refine ne_top_of_le_ne_top (b := (B : ℝ≥0∞)) ENNReal.coe_ne_top ?_
    refine (lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hF_B 0 x)).trans_eq ?_
    simp
  refine ge_of_tendsto' hlim fun j ↦ ?_
  refine le_trans ?_ (h (F j) ⟨_, hF_lip j⟩ ⟨B, hF_B j⟩)
  exact limsup_le_limsup (Eventually.of_forall fun k ↦
    lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hf_le j x))

/-- `LimsupLE` on sets whose boundary has measure zero. -/
theorem LimsupLE.measure_le_of_frontier [IsProbabilityMeasure σ₀] (h : LimsupLE σ σ₀) {Ω : Set X}
    (hΩ : σ₀ (frontier Ω) = 0) : limsup (fun k ↦ σ k Ω) atTop ≤ σ₀ Ω := by
  let δ : ℕ → ℝ := fun j ↦ 1 / (j + 1)
  have hδ : ∀ j, 0 < δ j := fun j ↦ Nat.one_div_pos_of_nat
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F : ℕ → X → ℝ≥0 := fun j ↦ thickenedIndicator (hδ j) Ω
  have hFc : ∀ j, Continuous (F j) := fun j ↦ (thickenedIndicator (hδ j) Ω).continuous
  have hF1 : ∀ j x, F j x ≤ 1 := fun j x ↦ thickenedIndicator_le_one (hδ j) Ω x
  have hbound : ∀ j, limsup (fun k ↦ σ k Ω) atTop ≤ ∫⁻ x, F j x ∂σ₀ := fun j ↦ by
    refine le_trans ?_ (h (F j) (hFc j) ⟨1, hF1 j⟩)
    refine limsup_le_limsup (Eventually.of_forall fun k ↦ ?_)
    refine (measure_mono subset_closure).trans ?_
    rw [← lintegral_indicator_one isClosed_closure.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ closure Ω
    · have h1 : F j x = 1 := by
        refine le_antisymm (hF1 j x) ?_
        have h0 : infEDist x Ω = 0 := mem_closure_iff_infEDist_zero.1 hx
        simp [F, thickenedIndicator, thickenedIndicatorAux, h0]
      simp [hx, h1]
    · simp [hx]
  have hlim : Tendsto (fun j ↦ ∫⁻ x, F j x ∂σ₀) atTop (𝓝 (σ₀ (closure Ω))) := by
    rw [← lintegral_indicator_one isClosed_closure.measurableSet]
    refine lintegral_tendsto_of_tendsto_of_antitone
      (fun j ↦ (hFc j).measurable.coe_nnreal_ennreal.aemeasurable)
      (ae_of_all _ fun x i j hij ↦ ENNReal.coe_le_coe.2
        (thickenedIndicator_mono (hδ j) (hδ i) (Nat.one_div_le_one_div hij) Ω x)) ?_
      (ae_of_all _ fun x ↦ ?_)
    · refine ne_top_of_le_ne_top (b := (1 : ℝ≥0∞)) ENNReal.one_ne_top ?_
      refine (lintegral_mono fun x ↦ ENNReal.coe_le_one_iff.2 (hF1 0 x)).trans_eq ?_
      simp
    · have hT : Tendsto (fun j ↦ F j x) atTop (𝓝 ((closure Ω).indicator (fun _ ↦ 1) x)) :=
        tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ hδ0 Ω) x
      have := ENNReal.tendsto_coe.2 hT
      convert this using 2
      by_cases hx : x ∈ closure Ω <;> simp [hx]
  refine (ge_of_tendsto' hlim hbound).trans ?_
  have hsub : closure Ω ⊆ interior Ω ∪ frontier Ω := (closure_eq_interior_union_frontier Ω).subset
  calc σ₀ (closure Ω) ≤ σ₀ (interior Ω) + σ₀ (frontier Ω) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = σ₀ (interior Ω) := by rw [hΩ, add_zero]
    _ ≤ σ₀ Ω := measure_mono interior_subset

end Weak

end RealSampling
