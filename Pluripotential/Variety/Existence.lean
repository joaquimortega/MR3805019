/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Convergence
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.LeviForm.Basic

/-!
# Existence of the equilibrium measure on a variety

If there is a measure on `K` with the Bernstein–Markov property and the envelope is locally bounded,
the equilibrium measure exists and is unique (`exists_isEquilibriumOn`,
`IsEquilibriumOn.eq_of_hasBernsteinMarkov`). It is `d` times the weak limit of the Bergman
measures, and also the weak limit on `ℂᵐ` of the Monge–Ampère measures `liftDensity X π (v j)` of a
sequence of the class that increases to the envelope. These two limits are compared directly
(`eventually_abs_sub_le`): for every test function `g` on `ℂᵐ` there is a smooth plurisubharmonic
function `h ≥ g` of logarithmic growth, equal to `g` on the real compact set `K`. In a chart the
second limit is the one of the definition of `IsMongeAmpereOn`, by the change of variables
`map_withDensity_maDensity`. See `blueprint/M18_Varieties.md`, section 11.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ} {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}
  {K : Set (Cn m)} {φ : Cn m → ℝ} {μ lam ν : Measure (Cn m)}

/-! ### Plurisubharmonic functions above a test function -/

/-- The coordinates of the imaginary part. -/
private theorem imCn_apply (z : Cn n) (i : Fin n) : imCn z i = (z i).im := by
  conv_rhs => rw [← toCn_reCn_add_I_smul z]
  simp [toCn]

/-- The function `g + Λ ‖Im z‖²` is plurisubharmonic if `Λ` bounds the second derivative of the test
function `g`. -/
private theorem exists_isSmoothPsh_add {g : Cn n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ IsSmoothPsh fun z ↦ g z + Λ * ‖imCn z‖ ^ 2 := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_cast)
  obtain ⟨Λ, hΛ⟩ := (hg2.continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
    (hgc.iteratedFDeriv 2)
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0)
  have hq : ContDiff ℝ ∞ fun z : Cn n ↦ Λ * ‖imCn z‖ ^ 2 :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp imCn.contDiff)
  refine ⟨Λ, hΛ0, hg.add hq, fun z ↦ ?_⟩
  refine (posSemidef_complexHessian_iff ((hg.add hq).of_le (by norm_cast)).contDiffAt).2 fun v ↦ ?_
  have hD (a : Cn n) : -(Λ * ‖a‖ ^ 2) ≤ fderiv ℝ (fderiv ℝ g) z a a := by
    have h := (iteratedFDeriv ℝ 2 g z).le_opNorm ![a, a]
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← sq] at h
    exact (neg_le_neg (h.trans (mul_le_mul_of_nonneg_right (hΛ z) (sq_nonneg _)))).trans
      (neg_abs_le _)
  have hD2 (a : Cn n) : fderiv ℝ (fderiv ℝ fun z : Cn n ↦ Λ * ‖imCn z‖ ^ 2) z a a =
      2 * Λ * ‖imCn a‖ ^ 2 := by
    have hd : (fderiv ℝ fun z : Cn n ↦ Λ * ‖imCn z‖ ^ 2) =
        fun z ↦ (2 * Λ) • ((innerSL ℝ).bilinearComp imCn imCn z) := by
      funext y
      rw [((imCn (n := n)).hasFDerivAt (x := y)).norm_sq.const_mul Λ |>.fderiv]
      ext b
      change Λ * (2 • inner ℝ (imCn y) (imCn b)) = 2 * Λ * inner ℝ (imCn y) (imCn b)
      rw [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hd' : HasFDerivAt (fun z : Cn n ↦ (2 * Λ) • ((innerSL ℝ).bilinearComp imCn imCn z))
        ((2 * Λ) • (innerSL ℝ).bilinearComp imCn imCn) z :=
      (((innerSL ℝ).bilinearComp imCn imCn).hasFDerivAt).const_smul (2 * Λ)
    rw [hd, hd'.fderiv]
    simp
  have hn : ‖imCn v‖ ^ 2 + ‖imCn (Complex.I • v)‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [imCn_apply, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hI : ‖Complex.I • v‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := hD v
  have h2 := hD (Complex.I • v)
  rw [hI] at h2
  have hadd : fderiv ℝ (fderiv ℝ fun z : Cn n ↦ g z + Λ * ‖imCn z‖ ^ 2) z =
      fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ fun z : Cn n ↦ Λ * ‖imCn z‖ ^ 2) z :=
    TauCeti.fderiv_fderiv_add (𝕜 := ℝ) hg2.contDiffAt (hq.of_le (by norm_cast)).contDiffAt
  rw [hadd]
  simp only [add_apply, hD2]
  nlinarith [hn]

/-- For a test function `g` on `ℂᵐ` and a compact set `K` of real points there is a smooth
plurisubharmonic function `h ≥ g` of logarithmic growth, equal to `g` on `K`. -/
private theorem exists_isSmoothPsh_ge (hK : IsCompact K) (hKr : K ⊆ range toCn) {g : Cn m → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    ∃ (h : Cn m → ℝ) (B : ℝ), IsSmoothPsh h ∧ 0 ≤ B ∧ HasLogGrowth B h ∧ (∀ y, -M ≤ h y) ∧
      (∀ y ∈ K, h y = g y) ∧ ∀ y, g y ≤ h y := by
  obtain ⟨Λ, hΛ0, hw⟩ := exists_isSmoothPsh_add hg hgc
  obtain ⟨ρ, hρ, hKρ⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : Cn m)
  have hwg (y : Cn m) : g y ≤ g y + Λ * ‖imCn y‖ ^ 2 := le_add_of_nonneg_right (by positivity)
  obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : Cn m) (ρ + 1)).exists_bound_of_continuousOn
    hw.contDiff.continuous.continuousOn
  -- a multiple of `logWeight` that is small on the ball of radius `ρ` and large at `ρ + 1`
  set ℓ : ℝ → ℝ := fun t ↦ Real.log (1 + t ^ 2)
  have hγ : 0 < ℓ (ρ + 1) - ℓ ρ :=
    sub_pos.2 (Real.log_lt_log (by positivity) (by gcongr; linarith))
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ 2 * |M| + |M'| + 3 ≤ B * (ℓ (ρ + 1) - ℓ ρ) :=
    ⟨(2 * |M| + |M'| + 3) / (ℓ (ρ + 1) - ℓ ρ), by positivity, (div_mul_cancel₀ _ hγ.ne').ge⟩
  set A : ℝ := B * ℓ ρ + |M| + 1
  have hvs : IsSmoothPsh fun y : Cn m ↦ B * logWeight y - A := by
    simpa [sub_eq_add_neg] using (isSmoothPsh_logWeight.combo (isSmoothPsh_logWeight (n := m)) hB0
      le_rfl).add_const (-A)
  have hvout (y : Cn m) (hy : ρ + 1 ≤ ‖y‖) : |M| + |M'| + 2 ≤ B * logWeight y - A := by
    have h1 : ℓ (ρ + 1) ≤ logWeight y := Real.log_le_log (by positivity) (by gcongr)
    linarith [mul_le_mul_of_nonneg_left h1 hB0]
  obtain ⟨h, hhs, hin, hout, hmax⟩ := exists_glue hvs hw (lt_add_one ρ) (fun y hy ↦ by
    have h1 : logWeight y ≤ ℓ ρ := Real.log_le_log (by positivity) (by
      gcongr
      simpa using hy)
    linarith [mul_le_mul_of_nonneg_left h1 hB0, hwg y, (abs_le.1 (hM y)).1, le_abs_self M])
    fun y hy ↦ by
      have h1 := (Real.le_norm_self _).trans (hM' y (sphere_subset_closedBall hy))
      linarith [hvout y (by simpa using (mem_sphere_iff_norm.1 hy).ge), le_abs_self M',
        abs_nonneg M]
  refine ⟨h, B, hhs, hB0, ?_, fun y ↦ ?_, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Cn m) (ρ + 1)).exists_bound_of_continuousOn
      hhs.contDiff.continuous.continuousOn
    refine ⟨max C (-A), fun y ↦ ?_⟩
    rcases le_total ‖y‖ (ρ + 1) with hy | hy
    · have h3 := (Real.le_norm_self _).trans (hC y (by simpa using hy))
      linarith [le_max_left C (-A), mul_nonneg hB0 (logWeight_nonneg y)]
    · rw [hout y hy]
      linarith [le_max_right C (-A)]
  · rcases le_total ‖y‖ (ρ + 1) with hy | hy
    · linarith [(le_max_right _ _).trans (hmax y (by simpa using hy)), hwg y,
        (abs_le.1 (hM y)).1]
    · rw [hout y hy]
      linarith [hvout y hy, abs_nonneg M', abs_nonneg M, (abs_nonneg (g y)).trans (hM y)]
  · obtain ⟨x, rfl⟩ := hKr hy
    rw [hin _ (hKρ hy), imCn_toCn]
    simp
  · rcases le_total ‖y‖ (ρ + 1) with hy | hy
    · exact (hwg y).trans ((le_max_right _ _).trans (hmax y (by simpa using hy)))
    · rw [hout y hy]
      linarith [hvout y hy, abs_nonneg M', le_abs_self M, (abs_le.1 (hM y)).2]

/-! ### The Monge–Ampère measures in a chart -/

/-- The part of a chart `F` in a sheet `σ i`: there the Monge–Ampère mass on `X` is at most the mass
in the chart. -/
private theorem setLIntegral_liftDensity_le (hl : IsLift X π D d lam) {z : Cn n} {r : ℝ}
    {σ : Fin d → Cn n → Cn m} (hσ : IsSheets X π D z r σ) (i : Fin d) {W : Set (Cn n)}
    {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart X W F h) {u : Cn m → ℝ}
    (hu : ContDiff ℝ ∞ u) {V : Set (Cn n)} (hV : IsOpen V) (hVW : V ⊆ W)
    (hVσ : ∀ w ∈ V, π (F w) ∈ ball z r ∧ σ i (π (F w)) = F w) (hm : MeasurableSet (F '' V)) :
    ∫⁻ y in F '' V, ENNReal.ofReal (liftDensity X π u y) ∂lam ≤
      ∫⁻ w in V, ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w) := by
  set S : Cn n → Cn n := fun w ↦ π (F w) with hS
  have hT (w : Cn n) (hw : w ∈ V) : AnalyticAt ℂ S w :=
    (π.differentiable.comp_differentiableOn hF.differentiableOn).analyticAt_of_finiteDimensional
      (hF.isOpen.mem_nhds (hVW hw))
  have hsub : F '' V ⊆ π ⁻¹' ball z r := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hVσ w hw).1
  have hinj : InjOn S V := fun a ha b hb hab ↦ by
    rw [← hF.leftInvOn a (hVW ha), ← hF.leftInvOn b (hVW hb), ← (hVσ a ha).2, ← (hVσ b hb).2]
    exact congrArg (fun x ↦ h (σ i x)) hab
  have hdet (L : Cn n →L[ℂ] Cn n) :
      (L.restrictScalars ℝ).det = ‖LinearMap.det (L : Cn n →ₗ[ℂ] Cn n)‖ ^ 2 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
      LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  set f : Cn m → ℝ≥0∞ := (F '' V).indicator fun y ↦ ENNReal.ofReal (liftDensity X π u y)
  calc ∫⁻ y in F '' V, ENNReal.ofReal (liftDensity X π u y) ∂lam
      = ∫⁻ y, f y ∂(lam.restrict (π ⁻¹' ball z r)) := by
        rw [lintegral_indicator hm, Measure.restrict_restrict hm, inter_eq_left.2 hsub]
    _ ≤ ∑ k, ∫⁻ x in ball z r, f (σ k x) := by
        rw [hl.restrict_preimage_ball hσ, lintegral_finsetSum_measure]
        exact Finset.sum_le_sum fun k _ ↦ lintegral_map_le f (hσ.aemeasurable k Subset.rfl)
    _ = ∫⁻ x in ball z r, f (σ i x) := by
        refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk ↦ ?_
        have h0 : ∀ x ∈ ball z r, f (σ k x) = 0 := fun x hx ↦ by
          refine indicator_of_notMem ?_ _
          rintro ⟨w, hw, he⟩
          have h2 := (hVσ w hw).2
          rw [he, hσ.proj k x hx] at h2
          exact hk (hσ.injective x hx h2).symm
        rw [setLIntegral_congr_fun measurableSet_ball h0, lintegral_zero]
    _ ≤ ∫⁻ x in S '' V, ENNReal.ofReal (maDensity (fun x ↦ u (σ i x)) x) := by
        refine le_trans ?_ (lintegral_indicator_le _ _)
        refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_))
          (setLIntegral_le_lintegral (ball z r) _)
        by_cases hx' : x ∈ S '' V
        · have h1 : σ i x ∈ F '' V := by
            obtain ⟨w, hw, rfl⟩ := hx'
            exact ⟨w, hw, (hVσ w hw).2.symm⟩
          simp only [f, indicator_of_mem h1, indicator_of_mem hx', hσ.liftDensity_eq u i hx]
        · have h1 : σ i x ∉ F '' V := fun ⟨w, hw, he⟩ ↦
            hx' ⟨w, hw, by rw [hS]; beta_reduce; rw [he, hσ.proj i x hx]⟩
          simp only [f, indicator_of_notMem h1, indicator_of_notMem hx']
    _ = ∫⁻ w in V, ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w) := by
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hV.measurableSet
          (fun w hw ↦ ((hT w hw).differentiableAt.hasFDerivAt.restrictScalars
            ℝ).hasFDerivWithinAt) hinj]
        refine setLIntegral_congr_fun hV.measurableSet fun w hw ↦ ?_
        have hs : ContDiffAt ℝ 2 (fun x ↦ u (σ i x)) (S w) :=
          (hu.of_le (by norm_cast)).contDiffAt.comp _
            (((hσ.differentiableOn i).analyticAt_of_finiteDimensional
              (isOpen_ball.mem_nhds (hVσ w hw).1)).contDiffAt.restrict_scalars ℝ)
        have he : (fun x ↦ u (F x)) =ᶠ[𝓝 w] fun x ↦ u (σ i (S x)) := by
          filter_upwards [hV.mem_nhds hw] with x hx
          rw [(hVσ x hx).2]
        simp only [hdet, abs_of_nonneg (sq_nonneg ‖_‖)]
        rw [maDensity_congr he, maDensity_comp hs (hT w hw), ENNReal.ofReal_mul (sq_nonneg _)]

/-- The Monge–Ampère measure in a chart is at most the Monge–Ampère measure on `X`. -/
private theorem map_withDensity_maDensity_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart X W F h) {u : Cn m → ℝ}
    (hu : IsSmoothPsh u) :
    (∀ s, MeasurableSet s → ((volume.restrict W).withDensity fun w ↦
      ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w)).map F s =
        ∫⁻ w in W, s.indicator 1 (F w) * ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w)) ∧
    ((volume.restrict W).withDensity fun w ↦
      ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w)).map F ≤
        (lam.withDensity fun y ↦ ENNReal.ofReal (liftDensity X π u y)).restrict (F '' W) := by
  have hW := hF.isOpen.measurableSet
  have hFW := measurableSet_image_chart hF hX.isClosed
  have hma : AEMeasurable (fun w ↦ ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w))
      (volume.restrict W) := ((continuousOn_maDensity hF.isOpen
    ((hu.isSmoothPshOn univ).comp isOpen_univ hF.isOpen hF.differentiableOn
      (mapsTo_univ _ _)).contDiffOn).aemeasurable hW).ennreal_ofReal
  have hFm : AEMeasurable F (volume.restrict W) := hF.differentiableOn.continuousOn.aemeasurable hW
  have h1 (s : Set (Cn m)) (hs : MeasurableSet s) : ((volume.restrict W).withDensity fun w ↦
      ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w)).map F s =
      ∫⁻ w in W, s.indicator 1 (F w) * ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w) := by
    have hi : Measurable (s.indicator (1 : Cn m → ℝ≥0∞)) := measurable_one.indicator hs
    rw [← lintegral_indicator_one hs, lintegral_map' hi.aemeasurable
      (hFm.mono_ac (withDensity_absolutelyContinuous _ _)),
      lintegral_withDensity_eq_lintegral_mul₀ hma
        (g := fun w ↦ s.indicator 1 (F w)) (hi.comp_aemeasurable hFm)]
    exact lintegral_congr fun w ↦ mul_comm _ _
  refine ⟨h1, Measure.le_iff.2 fun s hs ↦ ?_⟩
  have h2 := hl.setLIntegral_maDensity_comp_le hX hF hu (g := (s ∩ F '' W).indicator 1)
    (measurable_one.indicator (hs.inter hFW))
  rw [h1 s hs, Measure.restrict_apply hs, withDensity_apply _ (hs.inter hFW),
    ← lintegral_indicator (hs.inter hFW)]
  refine le_trans (le_of_eq (setLIntegral_congr_fun hW fun w hw ↦ ?_)) (h2.trans (le_of_eq ?_))
  · by_cases hs' : F w ∈ s <;> simp [hs', mem_image_of_mem F hw]
  · refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s ∩ F '' W <;> simp [hy]

/-- **Change of variables in a chart**: the Monge–Ampère measure in a chart is the restriction of
the Monge–Ampère measure on `X`. -/
private theorem map_withDensity_maDensity (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart X W F h) {u : Cn m → ℝ}
    (hu : IsSmoothPsh u) (hug : HasLogGrowth 1 u) :
    ((volume.restrict W).withDensity fun w ↦
      ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w)).map F =
        (lam.withDensity fun y ↦ ENNReal.ofReal (liftDensity X π u y)).restrict (F '' W) := by
  obtain ⟨h1, hle⟩ := map_withDensity_maDensity_le hX hl hF hu
  set m₁ := lam.withDensity fun y ↦ ENNReal.ofReal (liftDensity X π u y)
  set m₂ := ((volume.restrict W).withDensity fun w ↦
    ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w)).map F
  have hFW := measurableSet_image_chart hF hX.isClosed
  have hfin : IsFiniteMeasure m₁ :=
    isFiniteMeasure_withDensity_ofReal (hX.integral_liftDensity_le hl hu zero_le_one hug).1.2
  have hfin₂ : IsFiniteMeasure m₂ := isFiniteMeasure_of_le _ hle
  suffices h0 : m₁.restrict (F '' W) - m₂ = 0 by
    rw [← Measure.sub_add_cancel_of_le hle, h0, zero_add]
  have hgood : m₁ (goodPart X π D)ᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ hl.compl_eq_zero
  have hloc : (m₁.restrict (F '' W) - m₂) (F '' W ∩ goodPart X π D) = 0 := by
    refine measure_null_of_locally_null _ ?_
    rintro _ ⟨⟨w₀, hw₀, rfl⟩, hy₀⟩
    obtain ⟨r, σ, i, hσ, hb, hi⟩ := hX.exists_sheet hy₀
    obtain ⟨U₁, hU₁, he₁⟩ := (hσ.isHolChart i).exists_isOpen
    have hVo : IsOpen (W ∩ F ⁻¹' U₁) := hF.differentiableOn.continuousOn.isOpen_inter_preimage
      hF.isOpen hU₁
    obtain ⟨U, hU, he⟩ := exists_isOpen_image hF hVo inter_subset_left
    have hV₀ : w₀ ∈ W ∩ F ⁻¹' U₁ := ⟨hw₀, (he₁.subset ⟨_, hb, hi⟩).2⟩
    refine ⟨U, mem_nhdsWithin_of_mem_nhds
      (hU.mem_nhds (he.subset (mem_image_of_mem F hV₀)).2), ?_⟩
    rw [Measure.sub_apply hU.measurableSet hle, tsub_eq_zero_iff_le,
      Measure.restrict_apply hU.measurableSet]
    have hm : MeasurableSet (F '' (W ∩ F ⁻¹' U₁)) :=
      he ▸ hX.isClosed.measurableSet.inter hU.measurableSet
    have h3 := setLIntegral_liftDensity_le hl hσ i hF hu.contDiff hVo inter_subset_left
      (fun w hw ↦ by
        obtain ⟨x, hx, hxw⟩ := he₁.superset ⟨mem_of_chart hF hw.1, hw.2⟩
        rw [← hxw, hσ.proj i x hx]
        exact ⟨hx, rfl⟩) hm
    rw [← withDensity_apply _ hm] at h3
    refine (measure_mono ?_).trans (h3.trans ?_)
    · rintro _ ⟨hyU, w, hw, rfl⟩
      exact he.superset ⟨mem_of_chart hF hw, hyU⟩
    · rw [h1 U hU.measurableSet]
      refine le_trans (le_of_eq (setLIntegral_congr_fun hVo.measurableSet fun w hw ↦ ?_))
        (lintegral_mono_set inter_subset_left)
      have h4 : F w ∈ U := (he.subset (mem_image_of_mem F hw)).2
      simp [h4]
  refine Measure.measure_univ_eq_zero.1 ?_
  rw [← union_compl_self (F '' W ∩ goodPart X π D)]
  refine measure_union_null hloc (le_antisymm ((Measure.sub_le _).trans ?_) zero_le)
  rw [Measure.restrict_apply (hFW.inter hX.measurableSet_goodPart).compl]
  refine (measure_mono_null (t := (goodPart X π D)ᶜ) ?_ hgood).le
  exact fun y ⟨hy, hyW⟩ hyg ↦ hy ⟨hyW, hyg⟩

/-- The integral of a test function in a chart, for the Monge–Ampère measures. -/
private theorem setIntegral_comp_chart (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart X W F h) {u : Cn m → ℝ}
    (hu : IsSmoothPsh u) (hug : HasLogGrowth 1 u) {g : Cn m → ℝ} (hg : Continuous g)
    (hg0 : ∀ y ∈ X, y ∉ F '' W → g y = 0) :
    ∫ w in W, g (F w) * maDensity (fun x ↦ u (F x)) w = ∫ y, g y * liftDensity X π u y ∂lam := by
  have hW := hF.isOpen.measurableSet
  have hus := (hu.isSmoothPshOn univ).comp isOpen_univ hF.isOpen hF.differentiableOn
    (mapsTo_univ _ _)
  have hma : AEMeasurable (maDensity (fun x ↦ u (F x))) (volume.restrict W) :=
    (continuousOn_maDensity hF.isOpen hus.contDiffOn).aemeasurable hW
  have hm := map_withDensity_maDensity hX hl hF hu hug
  have hi := (hX.integral_liftDensity_le hl hu zero_le_one hug).1
  have h1 : ∫ y, g y * liftDensity X π u y ∂lam =
      ∫ y, g y ∂(lam.withDensity fun y ↦ ENNReal.ofReal (liftDensity X π u y)) := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hi.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hl.ae_mem_goodPart] with y hy
    rw [ENNReal.toReal_ofReal (hX.liftDensity_nonneg hu hy), smul_eq_mul, mul_comm]
  have h2 : ∫ y in F '' W, g y ∂(lam.withDensity fun y ↦ ENNReal.ofReal (liftDensity X π u y)) =
      ∫ y, g y ∂(lam.withDensity fun y ↦ ENNReal.ofReal (liftDensity X π u y)) := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hl.ae_mem_goodPart] with y hy hyW
      using hg0 y hy.1 hyW
  rw [h1, ← h2, ← hm, integral_map ((hF.differentiableOn.continuousOn.aemeasurable hW).mono_ac
    (withDensity_absolutelyContinuous _ _)) hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hma.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hW fun w hw ↦ ?_
  have h3 := (Complex.le_def.1 (hus.posSemidef w hw).det_nonneg).1
  have h4 : 0 ≤ maDensity (fun x ↦ u (F x)) w := mul_nonneg (by positivity) (by simpa using h3)
  simp only [ENNReal.toReal_ofReal h4, smul_eq_mul, mul_comm]

/-- A test function in a chart gives a function on `ℂᵐ` that vanishes on the rest of `X`. -/
private theorem exists_extension_chart {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) (hXc : IsClosed X) {f : Cn n → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ W) :
    ∃ g : Cn m → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ w ∈ W, g (F w) = f w) ∧
      ∀ y ∈ X, y ∉ F '' W → g y = 0 := by
  classical
  set T : Set (Cn m) := F '' tsupport f
  have hT : IsCompact T :=
    hfc.isCompact.image_of_continuousOn (hF.differentiableOn.continuousOn.mono hfs)
  obtain ⟨U, hU, hUe⟩ := hF.exists_isOpen
  set g₀ : Cn m → ℝ := (F '' W).indicator fun y ↦ f (h y)
  have h0 : ∀ y ∉ T, g₀ y = 0 := fun y hy ↦ by
    by_cases hyW : y ∈ F '' W
    · obtain ⟨w, hw, rfl⟩ := hyW
      rw [show g₀ (F w) = f (h (F w)) from indicator_of_mem (mem_image_of_mem F hw) _,
        hF.leftInvOn w hw]
      exact image_eq_zero_of_notMem_tsupport fun hs ↦ hy (mem_image_of_mem F hs)
    · exact indicator_of_notMem hyW _
  have hg₀ : ContinuousOn g₀ X := fun y _ ↦ by
    by_cases hyT : y ∈ T
    · have hyW : y ∈ F '' W := image_mono hfs hyT
      have h1 : ContinuousWithinAt g₀ (F '' W) y :=
        (hf.comp_continuousOn hF.continuousOn y hyW).congr (fun z hz ↦ indicator_of_mem hz _)
          (indicator_of_mem hyW _)
      rw [hUe] at h1
      exact h1.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin X (hU.mem_nhds (hUe.subset hyW).2))
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (h0 y hyT)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hT.isClosed.isOpen_compl.mem_nhds hyT)] with z hz
        using h0 z hz
  obtain ⟨g₁, hg₁⟩ := ContinuousMap.exists_restrict_eq hXc ⟨_, hg₀.domRestrict⟩
  have hg₁' : ∀ y ∈ X, g₁ y = g₀ y := fun y hy ↦ DFunLike.congr_fun hg₁ ⟨y, hy⟩
  obtain ⟨χ, hχ, hχc, -, -, hχ1⟩ := exists_contDiff_cutoff hT isOpen_univ (subset_univ _)
  have hmul : ∀ y ∈ X, χ y * g₁ y = g₀ y := fun y hy ↦ by
    by_cases hyT : y ∈ T
    · rw [hχ1 y hyT, one_mul, hg₁' y hy]
    · rw [hg₁' y hy, h0 y hyT, mul_zero]
  refine ⟨fun y ↦ χ y * g₁ y, hχ.continuous.mul g₁.continuous, hχc.mul_right, fun w hw ↦ ?_,
    fun y hy hyW ↦ (hmul y hy).trans (indicator_of_notMem hyW _)⟩
  exact (hmul _ (mem_of_chart hF hw)).trans ((indicator_of_mem (mem_image_of_mem F hw) _).trans
    (congrArg f (hF.leftInvOn w hw)))

/-! ### From smooth to continuous test functions -/

/-- Convergence on the smooth test functions of an open set gives convergence on the continuous
ones, for measures with nonnegative densities. -/
private theorem tendsto_integral_of_smooth {τ ρ : Measure (Cn n)} [IsFiniteMeasureOnCompacts ρ]
    {O : Set (Cn n)} (hO : IsOpen O) {a : ℕ → Cn n → ℝ}
    (hi : ∀ i, ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ O →
      Integrable (fun x ↦ f x * a i x) τ) (h0 : ∀ i, ∀ᵐ x ∂τ, x ∈ O → 0 ≤ a i x)
    (hs : ∀ f : Cn n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ O →
      Tendsto (fun i ↦ ∫ x, f x * a i x ∂τ) atTop (𝓝 (∫ x, f x ∂ρ))) {f : Cn n → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ O) :
    Tendsto (fun i ↦ ∫ x, f x * a i x ∂τ) atTop (𝓝 (∫ x, f x ∂ρ)) := by
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1⟩ := exists_contDiff_cutoff hfc.isCompact hO hfs
  have hχi := hs χ hχ hχc hχs
  set c : ℝ := ∫ x, χ x ∂ρ
  have hc : 0 ≤ c := integral_nonneg fun x ↦ (hχ01 x).1
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (4 * (c + 1))
  have hη : 0 < η := by positivity
  have hηc : η * (c + 1) = ε / 4 := by
    simp only [η]
    field_simp
  obtain ⟨g, hg, hgf, hgs⟩ := hf.exists_contDiff_approx ⊤ (ε := fun _ ↦ η) continuous_const
    fun _ ↦ hη
  have hgc : HasCompactSupport g := hfc.mono hgs
  have hgO : tsupport g ⊆ O := (closure_mono hgs).trans hfs
  have hd (x : Cn n) : ‖f x - g x‖ ≤ η * χ x := by
    by_cases hx : x ∈ tsupport f
    · rw [hχ1 x hx, mul_one, ← dist_eq_norm, dist_comm]
      exact (hgf x).le
    · rw [image_eq_zero_of_notMem_tsupport hx,
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (closure_mono hgs h), sub_zero, norm_zero]
      exact mul_nonneg hη.le (hχ01 x).1
  have h1 : ‖∫ x, f x ∂ρ - ∫ x, g x ∂ρ‖ ≤ η * c := by
    rw [← integral_sub (hf.integrable_of_hasCompactSupport hfc)
      (hg.continuous.integrable_of_hasCompactSupport hgc), ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hχ.continuous.integrable_of_hasCompactSupport
      hχc).const_mul η) (Eventually.of_forall hd)
  filter_upwards [Metric.tendsto_nhds.1 (hs g hg hgc hgO) (ε / 4) (by positivity),
    hχi.eventually_lt_const (lt_add_one c)] with i h2 h3
  have h4 : ‖∫ x, f x * a i x ∂τ - ∫ x, g x * a i x ∂τ‖ ≤ η * ∫ x, χ x * a i x ∂τ := by
    rw [← integral_sub (hi i f hf hfc hfs) (hi i g hg.continuous hgc hgO), ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hi i χ hχ.continuous hχc hχs).const_mul η) ?_
    filter_upwards [h0 i] with x hx
    rw [← sub_mul, norm_mul, ← mul_assoc]
    by_cases hxO : x ∈ O
    · rw [Real.norm_of_nonneg (hx hxO)]
      exact mul_le_mul_of_nonneg_right (hd x) (hx hxO)
    · have h5 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxO (hχs h)
      have h6 := hd x
      rw [h5, mul_zero] at h6 ⊢
      rw [zero_mul, le_antisymm h6 (norm_nonneg _), zero_mul]
  have h7 := mul_le_mul_of_nonneg_left h3.le hη.le
  have h8 : η * c ≤ η * (c + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
  rw [Real.dist_eq, abs_lt] at h2 ⊢
  rw [Real.norm_eq_abs, abs_le] at h1 h4
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

/-- Convergence is a local property: it is enough to have it for the smooth test functions with
support in small balls. -/
private theorem tendsto_integral_of_local {ρ : Measure (Cn n)} [IsFiniteMeasure ρ]
    {O : Set (Cn n)} (hO : IsOpen O) {a : ℕ → Cn n → ℝ} (ha : ∀ i, ContinuousOn (a i) O)
    (h0 : ∀ i, ∀ x ∈ O, 0 ≤ a i x)
    (hloc : ∀ x ∈ O, ∃ r > 0, ∀ f : Cn n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ ball x r → Tendsto (fun i ↦ ∫ x, f x * a i x) atTop (𝓝 (∫ x, f x ∂ρ)))
    {f : Cn n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ O) :
    Tendsto (fun i ↦ ∫ x, f x * a i x) atTop (𝓝 (∫ x, f x ∂ρ)) := by
  have hi (i : ℕ) (f : Cn n → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
      (hfs : tsupport f ⊆ O) : Integrable fun x ↦ f x * a i x := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hfc.mul_right
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : x ∈ O
    · exact hf.continuousAt.mul ((ha i).continuousAt (hO.mem_nhds hx))
    · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun hs ↦ hx (hfs hs)] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  refine tendsto_integral_of_smooth hO hi (fun i ↦ Eventually.of_forall (h0 i))
    (fun f hf hfc hfs ↦ ?_) hf hfc hfs
  choose! r hr hrt using hloc
  obtain ⟨t, htS, htc⟩ := hfc.isCompact.elim_nhds_subcover (fun x ↦ ball x (r x)) fun x hx ↦
    ball_mem_nhds x (hr x (hfs hx))
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (Cn n)) hfc.isCompact.isClosed (fun i : t ↦ ball (i : Cn n) (r i))
    (fun i ↦ isOpen_ball) fun y hy ↦ by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (htc hy)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  have hs (i : t) : ContDiff ℝ ∞ fun y ↦ χ i y * f y := (χ i).contMDiff.contDiff.mul hf
  have hc (i : t) : HasCompactSupport fun y ↦ χ i y * f y := hfc.mul_left
  have hsO (i : t) : tsupport (fun y ↦ χ i y * f y) ⊆ O := tsupport_mul_subset_right.trans hfs
  have hsum (y : Cn n) : f y = ∑ i, χ i y * f y := by
    by_cases hyf : y ∈ tsupport f
    · have h1 := χ.sum_eq_one hyf
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Finset.sum_mul, h1, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hyf]
  have h1 : ∫ y, f y ∂ρ = ∑ i, ∫ y, χ i y * f y ∂ρ := by
    rw [← integral_finsetSum _ fun i _ ↦
      (hs i).continuous.integrable_of_hasCompactSupport (hc i)]
    exact integral_congr_ae (Eventually.of_forall hsum)
  have h2 (j : ℕ) : ∫ y, f y * a j y = ∑ i, ∫ y, χ i y * f y * a j y := by
    rw [← integral_finsetSum _ fun i _ ↦ hi j _ (hs i).continuous (hc i) (hsO i)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    beta_reduce
    rw [← Finset.sum_mul, ← hsum y]
  simp only [h1, h2]
  exact tendsto_finsetSum _ fun i _ ↦ hrt i (hfs (htS i i.property)) _ (hs i) (hc i)
    ((tsupport_mul_subset_left (f := χ i) (g := f)).trans (hχ i))

/-! ### The equilibrium measure as a weak limit -/

/-- A covering with at least one sheet is not empty. -/
private theorem nonempty_of_isCover (hX : IsCover X π D d) : X.Nonempty := by
  obtain ⟨z, hz⟩ : ∃ z, polyEval D z ≠ 0 := by
    by_contra! h
    exact hX.ne_zero (MvPolynomial.funext fun x ↦ by simpa [polyEval] using h (WithLp.toLp 2 x))
  obtain ⟨r, σ, h⟩ := hX.exists_isSheets z hz
  exact ⟨_, h.mem ⟨0, hX.one_le⟩ z (mem_ball_self h.pos)⟩

/-- The Monge–Ampère measures of the functions of the class have mass `d`. -/
private theorem integral_liftDensity_eq (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ)
    {v : Cn m → ℝ} (hv : v ∈ smoothClass K φ) : ∫ y, liftDensity X π v y ∂lam = d := by
  obtain ⟨hi, hle⟩ := hX.integral_liftDensity_le hl hv.1 zero_le_one hv.2.1
  rw [one_pow, mul_one] at hle
  refine le_antisymm hle ?_
  obtain ⟨C', hC'⟩ := exists_cutoff_tail hX hl hμ hφ hb (v := fun _ ↦ v) (fun _ ↦ hv)
    fun _ ↦ monotone_const
  have ht : Tendsto (fun A : ℝ ↦ d * (1 - C' / √A)) atTop (𝓝 (d * (1 - 0))) :=
    ((tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).const_sub 1).const_mul _
  rw [sub_zero, mul_one] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  obtain ⟨χ, hχ, -, -, hχ01, hχA⟩ := hC' A hA
  refine (hχA 0).trans (integral_mono_ae (integrable_mul_liftDensity hX hl hv.1 zero_le_one
    hv.2.1 hχ.continuous (B := 1) fun y ↦ by
      rw [abs_of_nonneg (hχ01 y).1]; exact (hχ01 y).2) hi ?_)
  filter_upwards [hl.ae_mem_goodPart] with y hy
  exact mul_le_of_le_one_left (hX.liftDensity_nonneg hv.1 hy) (hχ01 y).2

/-- The Bergman measures of `(μ, φ)` and the normalized Monge–Ampère measures of an increasing
sequence with limit the envelope are close on the smooth test functions. -/
private theorem eventually_abs_sub_le (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    (hμ : IsNondegenerateOn X K μ) (hKr : K ⊆ range toCn) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ)
    {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, 1 ≤ k → IsONBOn X μ φ k (e k)) (hXn : X.Nonempty) {v : ℕ → Cn m → ℝ}
    (hv : ∀ j, v j ∈ smoothClass K φ) (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) {g : Cn m → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      |(d : ℝ)⁻¹ * ∫ y, g y * liftDensity X π (v j) y ∂lam -
        (polyDim X k : ℝ)⁻¹ * ∫ y, g y * bergmanOn φ k (e k) y ∂μ| ≤ δ := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hX.one_le
  obtain ⟨R, hR⟩ := hg.continuous.bounded_above_of_compact_support hgc
  -- the lower bound for `g` and `-g`
  have key {g : Cn m → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
      (hR : ∀ y, |g y| ≤ R) : ∀ᶠ j : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
        (d : ℝ)⁻¹ * ∫ y, g y * liftDensity X π (v j) y ∂lam - δ ≤
          (polyDim X k : ℝ)⁻¹ * ∫ y, g y * bergmanOn φ k (e k) y ∂μ := by
    obtain ⟨h, B, hh, hB, hhB, hhR, hhK, hgh⟩ := exists_isSmoothPsh_ge hμ.isCompact hKr hg hgc hR
    filter_upwards [hX.eventually_eventually_le_integral hl hμ hφ hb hBM he hXn hv hvm hlim hh hB
      hhB hhR (f := fun y ↦ g y + R) (hg.continuous.add continuous_const)
      (fun y ↦ by linarith [(abs_le.1 (hR y)).1]) (fun y ↦ by linarith [hgh y]) (F := R + R)
      (fun y ↦ by linarith [(abs_le.1 (hR y)).2]) hδ] with j hj
    have hi := (hX.integral_liftDensity_le hl (hv j).1 zero_le_one (hv j).2.1).1
    have h1 : ∫ y, (g y + R) * liftDensity X π (v j) y ∂lam =
        ∫ y, g y * liftDensity X π (v j) y ∂lam + R * d := by
      simp only [add_mul]
      rw [integral_add (integrable_mul_liftDensity hX hl (hv j).1 zero_le_one (hv j).2.1
        hg.continuous hR) (hi.const_mul R), integral_const_mul,
        integral_liftDensity_eq hX hl hμ hφ hb (hv j)]
    rw [h1, mul_add, mul_comm R, inv_mul_cancel_left₀ hd.ne', add_sub_cancel_right] at hj
    filter_upwards [hj] with k hk
    refine hk.trans_eq (congrArg _ (integral_congr_ae ?_))
    filter_upwards [(mem_ae_iff.2 hμ.compl_eq_zero : ∀ᵐ y ∂μ, y ∈ K)] with y hy
    rw [hhK y hy]
  filter_upwards [key hg hgc hR,
    key (g := -g) hg.neg (hgc.comp_left neg_zero) fun x ↦ by simpa using hR x] with j h1 h2
  filter_upwards [h1, h2] with k h1 h2
  simp only [Pi.neg_apply, neg_mul, integral_neg, mul_neg] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The normalized Bergman measures have a weak cluster point, which is a probability measure on
`K`. -/
private theorem exists_weak_limit (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    {e : (k : ℕ) → Fin (polyDim X k) → MvPolynomial (Fin m) ℂ}
    (he : ∀ k, IsONBOn X μ φ k (e k)) (hXn : X.Nonempty) :
    ∃ (β : Measure (Cn m)) (l : Filter ℕ), IsProbabilityMeasure β ∧ β Kᶜ = 0 ∧ l.NeBot ∧
      l ≤ atTop ∧ ∀ f : Cn m → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun k ↦ (polyDim X k : ℝ)⁻¹ * ∫ y, f y * bergmanOn φ k (e k) y ∂μ) l
          (𝓝 (∫ y, f y ∂β)) := by
  set b : ℕ → Cn m → ℝ := fun k y ↦ (polyDim X k : ℝ)⁻¹ * bergmanOn φ k (e k) y with hbdef
  have hb0 (k : ℕ) (y : Cn m) : 0 ≤ b k y :=
    mul_nonneg (by positivity) (bergmanOn_nonneg' φ (e k) y)
  have hbi (k : ℕ) : Integrable (b k) μ ∧ ∫ y, b k y ∂μ = 1 := by
    obtain ⟨h1, h2⟩ := (he k).integral_bergmanOn (hμ.isAdmissibleOn hφ k)
    refine ⟨h1.const_mul _, ?_⟩
    rw [integral_const_mul, h2, inv_mul_cancel₀ (Nat.cast_pos.2 (polyDim_pos hXn k)).ne']
  let ρ : ℕ → ProbabilityMeasure (Cn m) := fun k ↦
    ⟨μ.withDensity fun y ↦ ENNReal.ofReal (b k y), ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hbi k).1 (Eventually.of_forall (hb0 k)),
        (hbi k).2, ENNReal.ofReal_one]⟩⟩
  have hint (k : ℕ) (f : Cn m → ℝ) : ∫ y, f y ∂(ρ k : Measure (Cn m)) =
      (polyDim X k : ℝ)⁻¹ * ∫ y, f y * bergmanOn φ k (e k) y ∂μ := by
    change ∫ y, f y ∂(μ.withDensity fun y ↦ ENNReal.ofReal (b k y)) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hbi k).1.1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (hb0 k y), hbdef, smul_eq_mul]
    ring
  have hc := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (E := Cn m) (u := fun _ ↦ 0) (K := fun _ ↦ K) tendsto_const_nhds (fun _ ↦ hμ.isCompact)
    (Or.inr monotone_const)
  obtain ⟨β, hβ, hlim⟩ := hc.ultrafilter_le_nhds ((hyperfilter ℕ).map ρ) (by
    refine tendsto_principal.2 (Eventually.of_forall fun k _ ↦ ?_)
    rw [nonpos_iff_eq_zero, ProbabilityMeasure.null_iff_toMeasure_null]
    exact withDensity_absolutelyContinuous _ _ hμ.compl_eq_zero)
  refine ⟨β, hyperfilter ℕ, inferInstance, ?_, inferInstance, Nat.hyperfilter_le_atTop,
    fun f hf hfc ↦ ?_⟩
  · have h1 := hβ 0
    rwa [nonpos_iff_eq_zero, ProbabilityMeasure.null_iff_toMeasure_null] at h1
  · obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (show Tendsto ρ (hyperfilter ℕ) (𝓝 β) from hlim)
      (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)
    exact h1.congr fun k ↦ hint k f

/-- There is a measure of mass `d` on `K` that is the weak limit of the Monge–Ampère measures of an
increasing sequence in the class with limit the envelope. -/
private theorem exists_tendsto_integral_liftDensity (hX : IsCover X π D d)
    (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ) (hKr : K ⊆ range toCn)
    (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ)
    {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ) (hvm : ∀ y, Monotone fun j ↦ v j y)
    (hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y))) :
    ∃ ν : Measure (Cn m), IsFiniteMeasure ν ∧ ν Kᶜ = 0 ∧ ν.real univ = d ∧
      ∀ f : Cn m → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j ↦ ∫ y, f y * liftDensity X π (v j) y ∂lam) atTop (𝓝 (∫ y, f y ∂ν)) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hX.one_le
  have hXn := nonempty_of_isCover hX
  choose e he using fun k ↦ (hμ.isAdmissibleOn hφ k).exists_isONBOn
  obtain ⟨β, l, hβ, hβK, hl1, hl2, hβl⟩ := exists_weak_limit hμ hφ he hXn
  have hint (f : Cn m → ℝ) : ∫ y, f y ∂((d : ℝ≥0∞) • β) = d * ∫ y, f y ∂β := by
    rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  have hfin : IsFiniteMeasure ((d : ℝ≥0∞) • β) := β.smul_finite (ENNReal.natCast_ne_top d)
  refine ⟨(d : ℝ≥0∞) • β, hfin, by rw [_root_.smul_apply, hβK, smul_zero], by
    simp [measureReal_def], fun f hf hfc ↦ ?_⟩
  refine tendsto_integral_of_smooth isOpen_univ (fun j f hf hfc _ ↦ ?_)
    (fun j ↦ hl.ae_mem_goodPart.mono fun y hy _ ↦ hX.liftDensity_nonneg (hv j).1 hy)
    (fun g hg hgc _ ↦ ?_) hf hfc (subset_univ _)
  · obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
    exact integrable_mul_liftDensity hX hl (hv j).1 zero_le_one (hv j).2.1 hf hC
  rw [hint, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_abs_sub_le hX hl hμ hKr hφ hb hBM (fun k _ ↦ he k) hXn hv hvm hlim
    hg hgc (δ := ε / (2 * d)) (by positivity)] with j hj
  have h1 := le_of_tendsto (((hβl g hg.continuous hgc).const_sub _).abs) (hl2 hj)
  rw [Real.dist_eq]
  calc |∫ y, g y * liftDensity X π (v j) y ∂lam - d * ∫ y, g y ∂β|
      = d * |(d : ℝ)⁻¹ * ∫ y, g y * liftDensity X π (v j) y ∂lam - ∫ y, g y ∂β| := by
        rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, mul_sub, mul_inv_cancel_left₀ hd.ne']
    _ ≤ d * (ε / (2 * d)) := by gcongr
    _ < ε := by
        field_simp
        linarith

/-- The weak limit has no mass outside the good part. -/
private theorem measure_compl_goodPart_eq_zero [IsFiniteMeasure ν] (hX : IsCover X π D d)
    (hl : IsLift X π D d lam) (hμ : IsNondegenerateOn X K μ) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ)
    (hvm : ∀ y, Monotone fun j ↦ v j y) (hνK : ν Kᶜ = 0) (hνd : ν.real univ = d)
    (hνl : ∀ f : Cn m → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j ↦ ∫ y, f y * liftDensity X π (v j) y ∂lam) atTop (𝓝 (∫ y, f y ∂ν))) :
    ν (goodPart X π D)ᶜ = 0 := by
  obtain ⟨C', hC'⟩ := exists_cutoff_tail hX hl hμ hφ hb hv hvm
  have ht : Tendsto (fun A : ℝ ↦ d * (1 - C' / √A)) atTop (𝓝 (d * (1 - 0))) :=
    ((tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).const_sub 1).const_mul _
  rw [sub_zero, mul_one] at ht
  have h1 : (d : ℝ) ≤ ν.real (goodPart X π D) := by
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop 1] with A hA
    obtain ⟨χ, hχ, hχc, hχs, hχ01, hχA⟩ := hC' A hA
    refine (ge_of_tendsto' (hνl χ hχ.continuous hχc) hχA).trans ?_
    rw [← integral_indicator_one hX.measurableSet_goodPart]
    refine integral_mono_ae (hχ.continuous.integrable_of_hasCompactSupport hχc)
      ((integrable_const 1).indicator hX.measurableSet_goodPart) ?_
    filter_upwards [(mem_ae_iff.2 hνK : ∀ᵐ y ∂ν, y ∈ K)] with y hy
    by_cases hyg : y ∈ goodPart X π D
    · rw [indicator_of_mem hyg]
      exact (hχ01 y).2
    · rw [indicator_of_notMem hyg, image_eq_zero_of_notMem_tsupport fun hs ↦
        hyg ⟨hμ.subset hy, hχs y hs⟩]
  rw [← measureReal_eq_zero_iff]
  have h2 := measureReal_add_measureReal_compl (μ := ν) hX.measurableSet_goodPart
  linarith [measureReal_nonneg (μ := ν) (s := (goodPart X π D)ᶜ)]

/-- The weak limit in the charts. -/
private theorem tendsto_integral_chart (hX : IsCover X π D d) (hl : IsLift X π D d lam)
    {v : ℕ → Cn m → ℝ} (hv : ∀ j, v j ∈ smoothClass K φ) (hνX : ν Xᶜ = 0)
    (hνl : ∀ f : Cn m → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j ↦ ∫ y, f y * liftDensity X π (v j) y ∂lam) atTop (𝓝 (∫ y, f y ∂ν)))
    {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n} (hF : IsHolChart X W F h) {f : Cn n → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ W) :
    Tendsto (fun j ↦ ∫ w, f w * maDensity (fun x ↦ v j (F x)) w) atTop
      (𝓝 (∫ y in F '' W, f (h y) ∂ν)) := by
  obtain ⟨g, hg, hgc, hgF, hg0⟩ := exists_extension_chart hF hX.isClosed hf hfc hfs
  have h1 : ∫ y in F '' W, f (h y) ∂ν = ∫ y, g y ∂ν := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := F '' W) (f := g)]
    · refine setIntegral_congr_fun (measurableSet_image_chart hF hX.isClosed) ?_
      rintro _ ⟨w, hw, rfl⟩
      simp only [hF.leftInvOn w hw, hgF w hw]
    · filter_upwards [(mem_ae_iff.2 hνX : ∀ᵐ y ∂ν, y ∈ X)] with y hy using hg0 y hy
  rw [h1]
  refine (hνl g hg hgc).congr fun j ↦ ?_
  rw [← setIntegral_comp_chart hX hl hF (hv j).1 (hv j).2.1 hg hg0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
      (f := fun w ↦ f w * maDensity (fun x ↦ v j (F x)) w) fun w hw ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hs ↦ hw (hfs hs), zero_mul]]
  exact setIntegral_congr_fun hF.isOpen.measurableSet fun w hw ↦ by simp only [hgF w hw]

/-- **Existence of the equilibrium measure.** -/
theorem exists_isEquilibriumOn (hX : IsCover X π D d) (hμ : IsNondegenerateOn X K μ)
    (hKr : K ⊆ range toCn) (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ)
    (hBM : HasBernsteinMarkov μ K φ) :
    ∃ ν : Measure (Cn m), IsEquilibriumOn n X K φ ν ∧ ν Kᶜ = 0 ∧ ν.real univ = d := by
  obtain ⟨lam, hl⟩ := hX.exists_isLift
  obtain ⟨v, hv, hvm, hlim'⟩ := hb.exists_monotone_tendsto hμ.isCompact hφ
  have hlim : ∀ᵐ y ∂lam, Tendsto (fun j ↦ v j y) atTop (𝓝 (envelope K φ y)) :=
    hl.ae_mem_goodPart.mono fun y hy ↦ hlim' y hy.1
  obtain ⟨ν, hν, hνK, hνd, hνl⟩ :=
    exists_tendsto_integral_liftDensity hX hl hμ hKr hφ hb hBM hv hvm hlim
  have hνX : ν Xᶜ = 0 := measure_mono_null (compl_subset_compl.2 hμ.subset) hνK
  refine ⟨ν, ⟨hν, fun W F h hF Ω' w hΩ' hsub hw hwm hwl f hf hfc hfs ↦ ?_, ?_⟩, hνK, hνd⟩
  · have hFW := measurableSet_image_chart hF hX.isClosed
    have hh : AEMeasurable h (ν.restrict (F '' W)) := hF.continuousOn.aemeasurable hFW
    have hint {f : Cn n → ℝ} (hf : Continuous f) :
        ∫ x, f x ∂((ν.restrict (F '' W)).map h) = ∫ y in F '' W, f (h y) ∂ν :=
      integral_map hh hf.aestronglyMeasurable
    beta_reduce
    rw [← hint hf]
    refine tendsto_integral_of_local hΩ' (fun i ↦ continuousOn_maDensity hΩ' (hw i).contDiffOn)
      (fun i x hx ↦ ?_) (fun z hz ↦ ?_) hf hfc hfs
    · have h3 := (Complex.le_def.1 ((hw i).posSemidef x hx).det_nonneg).1
      exact mul_nonneg (by positivity) (by simpa using h3)
    obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ'.mem_nhds hz)
    obtain ⟨B, hB⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
      ((hw 0).contDiffOn.continuousOn.mono hrΩ)
    have hbΩ := ball_subset_closedBall.trans hrΩ
    refine ⟨r, hr, fun f hf hfc hfs ↦ ?_⟩
    obtain ⟨I, hI1, hI2⟩ := hl.exists_tendsto_chart_of_antitone hX hμ.isCompact hφ hb hv hvm hlim
      hF (hbΩ.trans hsub) (fun j ↦ ⟨(hw j).contDiffOn.mono hbΩ, fun x hx ↦
        (hw j).posSemidef x (hbΩ hx)⟩) (fun x hx ↦ hwm x (hbΩ hx)) (B := B)
      (fun j x hx ↦ (hwm x (hbΩ hx) (Nat.zero_le j)).trans
        ((Real.le_norm_self _).trans (hB x (ball_subset_closedBall hx))))
      (fun x hx ↦ hwl x (hbΩ hx)) hf hfc hfs
    have h1 := tendsto_integral_chart hX hl hv hνX hνl hF hf.continuous hfc
      (hfs.trans (hbΩ.trans hsub))
    rwa [hint hf.continuous, tendsto_nhds_unique h1 hI1]
  · refine measure_mono_null (t := (goodPart X π D)ᶜ) (fun y hy hyg ↦ hy ?_)
      (measure_compl_goodPart_eq_zero hX hl hμ hφ hb hv hvm hνK hνd hνl)
    obtain ⟨r, σ, i, hσ, hb, hi⟩ := hX.exists_sheet hyg
    exact ⟨_, _, _, hσ.isHolChart i, _, hb, hi⟩

/-- **Uniqueness of the equilibrium measure**: two equilibrium measures on the real points are
equal, in the presence of a measure on `K` with the Bernstein–Markov property. -/
theorem IsEquilibriumOn.eq_of_hasBernsteinMarkov (hX : IsCover X π D d)
    (hμ : IsNondegenerateOn X K μ) (hKr : K ⊆ range toCn) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) (hBM : HasBernsteinMarkov μ K φ) {ν' : Measure (Cn m)}
    (hν : IsEquilibriumOn n X K φ ν) (hνr : ν (range toCn)ᶜ = 0)
    (hν' : IsEquilibriumOn n X K φ ν') (hνr' : ν' (range toCn)ᶜ = 0) : ν = ν' := by
  have := hν.isFiniteMeasure
  have := hν'.isFiniteMeasure
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hX.one_le
  have hXn := nonempty_of_isCover hX
  choose e he using fun k ↦ (hμ.isAdmissibleOn hφ k).exists_isONBOn
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have h1 := (tendsto_bergmanOn hX hμ hKr hφ hb hBM (fun k _ ↦ he k) hν hνr).2 f f.continuous
    f.hasCompactSupport
  have h2 := (tendsto_bergmanOn hX hμ hKr hφ hb hBM (fun k _ ↦ he k) hν' hνr').2 f f.continuous
    f.hasCompactSupport
  rw [measureReal_univ_eq hν hX hμ hKr hφ hb hBM (fun k _ ↦ he k) hXn hνr] at h1
  rw [measureReal_univ_eq hν' hX hμ hKr hφ hb hBM (fun k _ ↦ he k) hXn hνr'] at h2
  exact mul_left_cancel₀ (inv_pos.2 hd).ne' (tendsto_nhds_unique h1 h2)

end Pluripotential
