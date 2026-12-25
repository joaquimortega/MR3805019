/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Local
public import Pluripotential.Smoothing
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Regularization of limits of plurisubharmonic functions

Let `V` be the locally bounded limit of an increasing sequence of smooth plurisubharmonic functions
on an open set `Ω ⊆ ℂⁿ`. Its upper semicontinuous regularization `z ↦ limsup V (𝓝 z)` is equal to
`V` almost everywhere (`ae_limsup_eq`), and near each point it is the limit of a decreasing sequence
of smooth plurisubharmonic functions (`exists_antitone_tendsto_limsup`).

The decreasing sequence is `mollify k δ V`, `δ → 0`, the mean of `V (z + δ ζ)` for a smooth
probability density `k` invariant under `ζ ↦ e^{iθ} ζ`. For the functions of the sequence, extended
to `ℂⁿ`, this mean increases with `δ` by the maximum principle in the complex parameter `δ`
(`IsCircledKernel.mollify_mono`); dominated convergence gives the same for `V`. At the Lebesgue
points of `V` the regularization is equal to `V`.
See `blueprint/M18_Varieties.md`, sections 4.3 and 4.4.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {n : ℕ}

/-! ## Circled kernels -/

/-- A continuous radial function on `ℂ` with the sub-mean value property increases with the modulus,
by the maximum principle. -/
private theorem le_of_radial_submean {Φ : ℂ → ℝ} (hc : Continuous Φ)
    (hr : ∀ c : ℂ, ‖c‖ = 1 → ∀ t, Φ (c * t) = Φ t)
    (hs : ∀ t s : ℂ, Φ t ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, Φ (t + Complex.exp (θ * Complex.I) * s))
    {r R : ℝ} (h0 : 0 ≤ r) (hrR : r ≤ R) : Φ r ≤ Φ R := by
  have hrad : ∀ t : ℂ, Φ t = Φ (‖t‖ : ℂ) := fun t ↦ by
    obtain ⟨c, hc1, hct⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * (‖t‖ : ℂ) = t :=
      ⟨Complex.exp (t.arg * Complex.I), Complex.norm_exp_ofReal_mul_I _, by
        rw [mul_comm, Complex.norm_mul_exp_arg_mul_I]⟩
    calc Φ t = Φ (c * (‖t‖ : ℂ)) := by rw [hct]
      _ = Φ (‖t‖ : ℂ) := hr c hc1 _
  have hφ : Continuous fun x : ℝ ↦ Φ (x : ℂ) := hc.comp Complex.continuous_ofReal
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (h0.trans hrR))
    hφ.continuousOn
  have hA : IsCompact (Icc 0 R ∩ {x : ℝ | Φ x = Φ m}) :=
    isCompact_Icc.inter_right (isClosed_eq hφ continuous_const)
  obtain ⟨a, ⟨ha, haM⟩, hgr⟩ := hA.exists_isGreatest ⟨m, hm, rfl⟩
  rcases ha.2.eq_or_lt with rfl | haR
  · exact (hmax ⟨h0, hrR⟩).trans_eq haM.symm
  exfalso
  have haM' : Φ a = Φ m := haM
  have hle : ∀ θ : ℝ, Φ (a + Complex.exp (θ * Complex.I) * (R - a : ℝ)) ≤ Φ m := fun θ ↦ by
    rw [hrad]
    refine hmax ⟨norm_nonneg _, (norm_add_le _ _).trans ?_⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha.1, Real.norm_of_nonneg (sub_nonneg.2 haR.le)]
    linarith
  have hlt : Φ (a + Complex.exp ((0 : ℝ) * Complex.I) * (R - a : ℝ)) < Φ m := by
    refine (hle 0).lt_of_ne fun h ↦ haR.not_ge (hgr ⟨⟨ha.1.trans haR.le, le_rfl⟩, ?_⟩)
    simpa using h
  have hcont : Continuous fun θ : ℝ ↦ Φ (a + Complex.exp (θ * Complex.I) * (R - a : ℝ)) :=
    hc.comp (by fun_prop)
  have h1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos hcont.continuousOn (continuousOn_const (c := Φ m)) (fun θ _ ↦ hle θ)
    ⟨0, left_mem_Icc.2 Real.two_pi_pos.le, hlt⟩
  have h2 := hs a (R - a : ℝ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  rw [haM', inv_mul_eq_div, le_div_iff₀ Real.two_pi_pos] at h2
  linarith

/-- A smooth probability density on the unit ball that is invariant under `ζ ↦ e^{iθ} ζ`. -/
structure IsCircledKernel (k : Cn n → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ k
  nonneg : ∀ ζ, 0 ≤ k ζ
  eq_zero : ∀ ζ, 1 < ‖ζ‖ → k ζ = 0
  circled : ∀ c : ℂ, ‖c‖ = 1 → ∀ ζ, k (c • ζ) = k ζ
  integral_eq_one : ∫ ζ, k ζ = 1

/-- There is a circled kernel in every dimension. -/
theorem exists_isCircledKernel (n : ℕ) : ∃ k : Cn n → ℝ, IsCircledKernel k := by
  set k : Cn n → ℝ := fun ζ ↦ Real.smoothTransition (1 - ‖ζ‖ ^ 2) with hk
  have hks : ContDiff ℝ ∞ k :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hk0 : ∀ ζ, 0 ≤ k ζ := fun ζ ↦ Real.smoothTransition.nonneg _
  have hk1 : ∀ ζ, 1 < ‖ζ‖ → k ζ = 0 := fun ζ hζ ↦
    Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hc : HasCompactSupport k :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) 1) fun ζ hζ ↦
      hk1 ζ (by simpa using hζ)
  have hI : 0 < ∫ ζ, k ζ :=
    hks.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc hk0 (x := 0)
      (Real.smoothTransition.pos_of_pos (by simp)).ne'
  refine ⟨fun ζ ↦ (∫ ζ, k ζ)⁻¹ * k ζ, contDiff_const.mul hks, fun ζ ↦
    mul_nonneg (inv_nonneg.2 hI.le) (hk0 ζ), fun ζ hζ ↦ by simp [hk1 ζ hζ], fun c hc ζ ↦ ?_, ?_⟩
  · simp [hk, norm_smul, hc]
  · rw [integral_const_mul, inv_mul_cancel₀ hI.ne']

/-- The mean of `P (z + δ ζ)` for the probability density `k`. -/
@[expose] noncomputable def mollify (k : Cn n → ℝ) (δ : ℝ) (P : Cn n → ℝ) (z : Cn n) : ℝ :=
  ∫ ζ, k ζ * P (z + δ • ζ)

namespace IsCircledKernel

variable {k : Cn n → ℝ}

/-- A circled kernel has compact support. -/
theorem hasCompactSupport (hk : IsCircledKernel k) : HasCompactSupport k :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) 1) fun ζ hζ ↦
    hk.eq_zero ζ (by simpa using hζ)

/-- A circled kernel is integrable. -/
theorem integrable (hk : IsCircledKernel k) : Integrable k :=
  hk.contDiff.continuous.integrable_of_hasCompactSupport hk.hasCompactSupport

/-- The mollification of a locally integrable function is smooth. -/
theorem contDiff_mollify (hk : IsCircledKernel k) {P : Cn n → ℝ} (hP : LocallyIntegrable P)
    {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (mollify k δ P) := by
  set k' : Cn n → ℝ := fun ζ ↦ k (δ⁻¹ • ζ) with hk'
  have hks : ContDiff ℝ ∞ k' := hk.contDiff.comp (contDiff_const_smul _)
  have hkc : HasCompactSupport k' := hk.hasCompactSupport.comp_smul (inv_ne_zero hδ.ne')
  have h : mollify k δ P = fun z ↦ |(δ ^ Module.finrank ℝ (Cn n))⁻¹| *
      convolution k' P (ContinuousLinearMap.lsmul ℝ ℝ) volume z := by
    funext z
    have h1 := Measure.integral_comp_smul volume (fun ζ ↦ k' ζ * P (z + ζ)) δ
    simp only [hk', inv_smul_smul₀ hδ.ne', smul_eq_mul] at h1
    rw [mollify, h1, convolution_def,
      ← integral_neg_eq_self (fun t ↦ (ContinuousLinearMap.lsmul ℝ ℝ (k' t)) (P (z - t)))]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    have h2 := hk.circled (-1) (by simp) (δ⁻¹ • ζ)
    rw [neg_one_smul] at h2
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hk', smul_neg, h2, sub_neg_eq_add]
  rw [h]
  exact contDiff_const.mul (hkc.contDiff_convolution_left _ hks hP)

/-- The products of the kernel with translates of a bounded function are integrable. -/
private theorem integrable_mul (hk : IsCircledKernel k) {P : Cn n → ℝ} (hP : Measurable P) {C : ℝ}
    (hC : ∀ x, |P x| ≤ C) (z : Cn n) (δ : ℝ) : Integrable fun ζ ↦ k ζ * P (z + δ • ζ) :=
  hk.integrable.mul_bdd (c := C) (hP.comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ hC _)

/-- An upper bound for the mollification of a bounded function. -/
theorem mollify_le (hk : IsCircledKernel k) {P : Cn n → ℝ} (hP : Measurable P) {C : ℝ}
    (hC : ∀ x, |P x| ≤ C) {δ A : ℝ} (hδ : 0 ≤ δ) {z : Cn n} (hA : ∀ x ∈ closedBall z δ, P x ≤ A) :
    mollify k δ P z ≤ A := by
  have h : mollify k δ P z ≤ ∫ ζ, k ζ * A := by
    refine integral_mono (hk.integrable_mul hP hC z δ) (hk.integrable.mul_const _) fun ζ ↦ ?_
    rcases lt_or_ge 1 ‖ζ‖ with h | h
    · simp [hk.eq_zero ζ h]
    · refine mul_le_mul_of_nonneg_left (hA _ ?_) (hk.nonneg ζ)
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ]
      exact mul_le_of_le_one_right hδ h
  rwa [integral_mul_const, hk.integral_eq_one, one_mul] at h

/-- The mean over circles of a continuous function with the sub-mean value property, averaged with
the kernel. -/
private theorem integral_mul_le (hk : IsCircledKernel k) {u : Cn n → ℝ} (hu : IsSubmean u)
    (huc : Continuous u) {p q : Cn n → Cn n} (hp : Continuous p) (hq : Continuous q) :
    ∫ ζ, k ζ * u (p ζ) ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ ζ, k ζ * u (p ζ + Complex.exp (θ * Complex.I) • q ζ) := by
  have hkc := hk.contDiff.continuous
  set G : ℝ → Cn n → ℝ := fun θ ζ ↦ k ζ * u (p ζ + Complex.exp (θ * Complex.I) • q ζ) with hG
  have hGc : Continuous fun q : ℝ × Cn n ↦ G q.1 q.2 := by fun_prop
  have hint : Integrable (Function.uncurry G)
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := uIcc 0 (2 * Real.pi) ×ˢ tsupport k)
      (hGc.continuousOn.integrableOn_compact (isCompact_uIcc.prod hk.hasCompactSupport))
      (measurableSet_uIoc.prod .univ) fun q hq ↦ ?_
    have : q.2 ∉ tsupport k := fun h ↦ hq.2 ⟨uIoc_subset_uIcc hq.1.1, h⟩
    simp [Function.uncurry, hG, image_eq_zero_of_notMem_tsupport this]
  have hleft : Integrable fun ζ ↦ k ζ * u (p ζ) :=
    (hkc.mul (huc.comp hp)).integrable_of_hasCompactSupport hk.hasCompactSupport.mul_right
  have hright : Integrable fun ζ ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, G θ ζ := by
    refine Integrable.const_mul ?_ _
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [uIoc_of_le Real.two_pi_pos.le] at hint
    exact hint.integral_prod_right
  rw [intervalIntegral_integral_swap hint, ← integral_const_mul]
  refine integral_mono hleft hright fun ζ ↦ ?_
  simp only [hG, intervalIntegral.integral_const_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu (p ζ) (q ζ)) (hk.nonneg ζ)

/-- The mollification of a continuous function keeps the sub-mean value property. -/
theorem isSubmean_mollify (hk : IsCircledKernel k) {u : Cn n → ℝ} (hu : IsSubmean u)
    (huc : Continuous u) (δ : ℝ) : IsSubmean (mollify k δ u) := fun z w ↦ by
  have h := hk.integral_mul_le hu huc (p := fun ζ ↦ z + δ • ζ) (q := fun _ ↦ w) (by fun_prop)
    continuous_const
  simpa only [mollify, add_right_comm z _ (δ • _)] using h

/-- The mollification of a continuous function is continuous in the complex parameter. -/
private theorem continuous_integral_mul (hk : IsCircledKernel k) {u : Cn n → ℝ}
    (huc : Continuous u) (z : Cn n) : Continuous fun t : ℂ ↦ ∫ ζ, k ζ * u (z + t • ζ) := by
  have hkc := hk.contDiff.continuous
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Cn n)))
    (f := fun (t : ℂ) (ζ : Cn n) ↦ k ζ * u (z + t • ζ)) (by fun_prop)
    (isCompact_closedBall (0 : Cn n) 1)
  refine h.congr fun t ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ ?_
  rw [hk.eq_zero ζ (by simpa using hζ), zero_mul]

/-- The mollification of a continuous function with the sub-mean value property increases with the
parameter. -/
theorem mollify_mono (hk : IsCircledKernel k) {u : Cn n → ℝ} (hu : IsSubmean u)
    (huc : Continuous u) (z : Cn n) {δ δ' : ℝ} (h0 : 0 ≤ δ) (h : δ ≤ δ') :
    mollify k δ u z ≤ mollify k δ' u z := by
  have h1 := le_of_radial_submean (hk.continuous_integral_mul huc z) (fun c hc t ↦ ?_)
    (fun t s ↦ ?_) h0 h
  · simpa only [mollify, Complex.coe_smul] using h1
  · rw [← integral_comp_smul_of_norm_eq_one hc fun ζ ↦ k ζ * u (z + t • ζ)]
    simp only [hk.circled c hc, smul_smul, mul_comm c]
  · have h2 := hk.integral_mul_le hu huc (p := fun ζ ↦ z + t • ζ) (q := fun ζ ↦ s • ζ)
      (by fun_prop) (by fun_prop)
    simpa only [add_assoc, smul_smul, ← add_smul] using h2

/-- A continuous function with the sub-mean value property is at most its mollifications. -/
theorem le_mollify (hk : IsCircledKernel k) {u : Cn n → ℝ} (hu : IsSubmean u)
    (huc : Continuous u) (z : Cn n) {δ : ℝ} (h0 : 0 ≤ δ) : u z ≤ mollify k δ u z := by
  have h := hk.mollify_mono hu huc z le_rfl h0
  simpa [mollify, integral_mul_const, hk.integral_eq_one] using h

/-- At almost every point the mollifications of a bounded function converge to it. -/
theorem ae_tendsto_mollify (hk : IsCircledKernel k) {P : Cn n → ℝ} (hP : Measurable P) {C : ℝ}
    (hC : ∀ x, |P x| ≤ C) {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ z, Tendsto (fun j ↦ mollify k (δ j) P z) atTop (𝓝 (P z)) := by
  obtain ⟨A, hA⟩ := hk.hasCompactSupport.exists_bound_of_continuous hk.contDiff.continuous
  have hPl : LocallyIntegrable P := (memLp_top_of_bound hP.aestronglyMeasurable C
    (Eventually.of_forall hC)).locallyIntegrable le_top
  have hδ' : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hδ0, Eventually.of_forall hδ⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hPl 1] with z hz
  have h := (hz (fun _ ↦ z) δ hδ' (Eventually.of_forall fun j ↦
    mem_closedBall_self (by have := (hδ j).le; linarith))).const_mul
      (A * volume.real (closedBall (0 : Cn n) 1))
  rw [mul_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) h)
  have h1 : mollify k (δ j) P z - P z =
      ∫ ζ in closedBall (0 : Cn n) 1, k ζ * (P (z + δ j • ζ) - P z) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ by
      rw [hk.eq_zero ζ (by simpa using hζ), zero_mul]]
    simp only [mul_sub]
    rw [integral_sub (hk.integrable_mul hP hC z _) (hk.integrable.mul_const _),
      integral_mul_const, hk.integral_eq_one, one_mul, mollify]
  have h2 : ∫ ζ in closedBall (0 : Cn n) 1, ‖P (z + δ j • ζ) - P z‖ =
      volume.real (closedBall (0 : Cn n) 1) * ⨍ y in closedBall z (δ j), ‖P y - P z‖ := by
    have hj := hδ j
    have hv : 0 < volume.real (closedBall (0 : Cn n) 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne' measure_closedBall_lt_top.ne
    have e1 := Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ ‖P (z + y) - P z‖)
      (closedBall (0 : Cn n) 1) hj
    have e2 := (measurePreserving_add_left (volume : Measure (Cn n)) z).setIntegral_preimage_emb
      (measurableEmbedding_addLeft z) (fun y ↦ ‖P y - P z‖) (closedBall z (δ j))
    rw [preimage_add_closedBall, sub_self] at e2
    rw [e1, smul_closedBall' hj.ne', smul_zero, Real.norm_of_nonneg hj.le, mul_one, e2,
      setAverage_eq, Measure.addHaar_real_closedBall' volume z hj.le, smul_eq_mul, smul_eq_mul]
    field_simp
  have hi : IntegrableOn (fun ζ ↦ ‖P (z + δ j • ζ) - P z‖) (closedBall (0 : Cn n) 1) := by
    refine (Measure.integrableOn_of_bounded (M := 2 * C) measure_closedBall_lt_top.ne
      (((hP.comp (by fun_prop)).sub_const _).aestronglyMeasurable)
      (Eventually.of_forall fun ζ ↦ ?_)).norm
    refine (norm_sub_le _ _).trans ?_
    have a1 := hC (z + δ j • ζ)
    have a2 := hC z
    simp only [Real.norm_eq_abs, Function.comp_apply]
    linarith
  rw [h1, mul_assoc, ← h2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul A) (Eventually.of_forall fun ζ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hA ζ) (norm_nonneg _)

end IsCircledKernel

/-! ## Smooth functions with the local sub-mean value property -/

/-- The sub-mean value property on the circles of a complex line on which the Levi form is
nonnegative in the direction of the line. -/
private theorem le_circle_integral_of_leviForm {g : Cn n → ℝ} (hg : ContDiff ℝ ∞ g) {z v : Cn n}
    {σ : ℝ} (h : ∀ y ∈ ball z σ, 0 ≤ (TauCeti.leviForm g y v v).re) {c : ℂ} (hc : ‖c • v‖ < σ) :
    g z ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, g (z + Complex.exp (θ * Complex.I) • c • v) := by
  set F : Cn 1 → Cn n := fun x ↦ z + x 0 • v with hF
  have hFc : ContDiff ℂ ∞ F := by fun_prop
  have hFd : ∀ x w, fderiv ℂ F x w = w 0 • v := fun x w ↦ by
    have h1 : HasFDerivAt F ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).smulRight v) x :=
      (((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).hasFDerivAt (x := x)).smul_const v).const_add z
    rw [h1.fderiv]
    simp
  have hgF : IsSmoothPshOn (g ∘ F) (F ⁻¹' ball z σ) := by
    have hgFc : ContDiff ℝ ∞ (g ∘ F) := hg.comp (hFc.restrict_scalars ℝ)
    refine ⟨hgFc.contDiffOn, fun x hx ↦ (posSemidef_complexHessian_iff
      (hgFc.of_le (by norm_cast)).contDiffAt).2 fun w ↦ ?_⟩
    have h1 := TauCeti.re_leviForm_apply (g ∘ F) x w w
    rw [TauCeti.leviForm_comp_apply (hg.of_le (by norm_cast)).contDiffAt
      (hFc.of_le (by norm_cast)).contDiffAt, hFd] at h1
    have h2 : (TauCeti.leviForm g (F x) (w 0 • v) (w 0 • v)).re =
        ‖w 0‖ ^ 2 * (TauCeti.leviForm g (F x) v v).re := by
      rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [h2] at h1
    have h4 := mul_nonneg (sq_nonneg ‖w 0‖) (h _ hx)
    linarith
  have hFt : ∀ t : ℂ, F (0 + t • EuclideanSpace.single 0 c) = z + t • c • v := by
    intro t
    simp [hF, mul_smul]
  have h1 := hgF.le_circle_integral (isOpen_ball.preimage hFc.continuous) (z := 0)
    (w := EuclideanSpace.single 0 c) fun t ht ↦ by
      rw [mem_preimage, hFt, mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hc
  simp only [Function.comp_apply, hFt] at h1
  simpa [hF] using h1

/-- The Levi form of `-u - ε ‖y - z‖²` on the diagonal. -/
private theorem re_leviForm_neg_sub {u : Cn n → ℝ} (hu : ContDiff ℝ 2 u) (z v y : Cn n) (ε : ℝ) :
    (TauCeti.leviForm (-u + (-ε) • fun y ↦ ‖y - z‖ ^ 2) y v v).re =
      -(TauCeti.leviForm u y v v).re - ε * ‖v‖ ^ 2 := by
  have hq : ContDiff ℝ 2 fun y : Cn n ↦ ‖y - z‖ ^ 2 :=
    (contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)
  have h2 : TauCeti.leviForm (fun y : Cn n ↦ ‖y - z‖ ^ 2) y v v = ‖v‖ ^ 2 := by
    rw [show (fun y : Cn n ↦ ‖y - z‖ ^ 2) = (fun y : Cn n ↦ ‖y‖ ^ 2) ∘ fun y ↦ y - z from rfl,
      TauCeti.leviForm_comp_apply (g := fun y : Cn n ↦ y - z) (b := y)
        (contDiff_norm_sq ℂ).contDiffAt (contDiffAt_id.sub contDiffAt_const),
      TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply]
    simp [inner_self_eq_norm_sq_to_K, fderiv_sub_const]
  have h3 : ContDiffAt ℝ 2 (-u) y := hu.neg.contDiffAt
  have h4 : ContDiffAt ℝ 2 ((-ε) • fun y : Cn n ↦ ‖y - z‖ ^ 2) y := (hq.const_smul (-ε)).contDiffAt
  rw [TauCeti.leviForm_add h3 h4, TauCeti.leviForm_neg, TauCeti.leviForm_smul]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, h2, smul_eq_mul]
  simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  ring

/-- A smooth function with the sub-mean value property on the small circles around a point has a
positive semidefinite complex Hessian there. -/
theorem posSemidef_complexHessian_of_submean {u : Cn n → ℝ} (hu : ContDiff ℝ ∞ u) {z : Cn n} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ∀ w : Cn n, ‖w‖ < ρ → u z ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, u (z + Complex.exp (θ * Complex.I) • w)) :
    (complexHessian u z).PosSemidef := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_cast)
  refine (posSemidef_complexHessian_iff hu2.contDiffAt).2 fun v ↦ ?_
  by_contra! hneg
  have hv : 0 < ‖v‖ := norm_pos_iff.2 fun h0 ↦ by simp [h0] at hneg
  -- the Levi form is negative near `z` in the direction `v`
  set L : Cn n → ℝ := fun y ↦ (TauCeti.leviForm u y v v).re with hL
  have hLc : Continuous L := by
    have hDD : ∀ w : Cn n, Continuous fun y ↦ fderiv ℝ (fderiv ℝ u) y w w := fun w ↦
      (((hu2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).clm_apply continuous_const
    simp only [hL, TauCeti.re_leviForm_apply]
    exact ((hDD v).add (hDD _)).div_const 4
  have hLz : L z < 0 := by
    simp only [hL, TauCeti.re_leviForm_apply]
    linarith
  set ε : ℝ := -L z / (2 * ‖v‖ ^ 2) with hε
  have hε0 : 0 < ε := div_pos (neg_pos.2 hLz) (mul_pos two_pos (pow_pos hv 2))
  have hεv : ε * ‖v‖ ^ 2 = -L z / 2 := by
    rw [hε]
    field_simp
  obtain ⟨σ, hσ, hσL⟩ := Metric.eventually_nhds_iff.1
    (hLc.continuousAt.eventually_lt_const (show L z < -(ε * ‖v‖ ^ 2) by linarith))
  -- a circle of small radius in the complex line of `v`
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r * ‖v‖ < min ρ σ := by
    refine ⟨min ρ σ / 2 / ‖v‖, div_pos (half_pos (lt_min hρ hσ)) hv, ?_⟩
    rw [div_mul_cancel₀ _ hv.ne']
    exact half_lt_self (lt_min hρ hσ)
  have hrn : ‖(r : ℂ) • v‖ = r * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hq : ContDiff ℝ ∞ fun y : Cn n ↦ ‖y - z‖ ^ 2 :=
    (contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)
  have h1 := le_circle_integral_of_leviForm (g := -u + (-ε) • fun y ↦ ‖y - z‖ ^ 2) (z := z) (v := v)
    (σ := σ) (c := r) (hu.neg.add (hq.const_smul (-ε))) (fun y hy ↦ by
      rw [re_leviForm_neg_sub hu2]
      have := hσL (mem_ball.1 hy)
      linarith) (hrn ▸ hr.trans_le (min_le_right _ _))
  have h2 := h ((r : ℂ) • v) (hrn ▸ hr.trans_le (min_le_left _ _))
  have hin : IntervalIntegrable (fun θ : ℝ ↦ -u (z + Complex.exp (θ * Complex.I) • (r : ℂ) • v))
      volume 0 (2 * Real.pi) := (hu.continuous.neg.comp (by fun_prop)).intervalIntegrable _ _
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, add_sub_cancel_left, sub_self, norm_zero,
    norm_smul (Complex.exp _), Complex.norm_exp_ofReal_mul_I, one_mul, hrn, smul_eq_mul] at h1
  rw [intervalIntegral.integral_add hin intervalIntegrable_const, intervalIntegral.integral_neg,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add,
    inv_mul_cancel_left₀ Real.two_pi_pos.ne', mul_neg] at h1
  have : 0 < ε * (r * ‖v‖) ^ 2 := mul_pos hε0 (pow_pos (mul_pos hr0 hv) 2)
  linarith

/-! ## Increasing sequences -/

/-- `P` is measurable, bounded by `C`, and equal on `B` to the limit of the increasing sequence of
smooth plurisubharmonic functions `u j`, which are bounded by `C` on `B`. -/
private structure IsLimitOn (u : ℕ → Cn n → ℝ) (P : Cn n → ℝ) (B : Set (Cn n)) (C : ℝ) : Prop where
  isSmoothPsh : ∀ j, IsSmoothPsh (u j)
  tendsto : ∀ x ∈ B, Tendsto (fun j ↦ u j x) atTop (𝓝 (P x))
  le : ∀ j, ∀ x ∈ B, u j x ≤ P x
  abs_le : ∀ j, ∀ x ∈ B, |u j x| ≤ C
  measurable : Measurable P
  bound : ∀ x, |P x| ≤ C

/-- A smooth plurisubharmonic function has the sub-mean value property. -/
theorem IsSmoothPsh.isSubmean {u : Cn n → ℝ} (hu : IsSmoothPsh u) : IsSubmean u := fun _ _ ↦
  (hu.isSmoothPshOn univ).le_circle_integral isOpen_univ fun _ _ ↦ mem_univ _

namespace IsLimitOn

variable {u : ℕ → Cn n → ℝ} {P : Cn n → ℝ} {B : Set (Cn n)} {C : ℝ} {k : Cn n → ℝ}

private theorem tendsto_mollify (h : IsLimitOn u P B C) (hk : IsCircledKernel k) {z : Cn n} {δ : ℝ}
    (hδ : 0 ≤ δ) (hz : closedBall z δ ⊆ B) :
    Tendsto (fun j ↦ mollify k δ (u j) z) atTop (𝓝 (mollify k δ P z)) := by
  have hmem : ∀ ζ : Cn n, ‖ζ‖ ≤ 1 → z + δ • ζ ∈ B := fun ζ hζ ↦ hz <| by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ]
    exact mul_le_of_le_one_right hδ hζ
  refine tendsto_integral_of_dominated_convergence (fun ζ ↦ k ζ * C) (fun j ↦ ?_)
    (hk.integrable.mul_const _) (fun j ↦ Eventually.of_forall fun ζ ↦ ?_)
    (Eventually.of_forall fun ζ ↦ ?_)
  · have := hk.contDiff.continuous
    have := (h.isSmoothPsh j).contDiff.continuous
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · rcases lt_or_ge 1 ‖ζ‖ with h1 | h1
    · simp [hk.eq_zero ζ h1]
    · rw [norm_mul, Real.norm_of_nonneg (hk.nonneg ζ), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h.abs_le j _ (hmem ζ h1)) (hk.nonneg ζ)
  · rcases lt_or_ge 1 ‖ζ‖ with h1 | h1
    · simp [hk.eq_zero ζ h1]
    · exact (h.tendsto _ (hmem ζ h1)).const_mul _

/-- The mollifications are above the function. -/
private theorem le_mollify (h : IsLimitOn u P B C) (hk : IsCircledKernel k) {z : Cn n} {δ : ℝ}
    (hδ : 0 ≤ δ) (hz : closedBall z δ ⊆ B) : P z ≤ mollify k δ P z :=
  le_of_tendsto_of_tendsto' (h.tendsto z (hz (mem_closedBall_self hδ))) (h.tendsto_mollify hk hδ hz)
    fun j ↦ hk.le_mollify (h.isSmoothPsh j).isSubmean (h.isSmoothPsh j).contDiff.continuous z hδ

/-- The mollifications increase with the parameter. -/
private theorem mollify_mono (h : IsLimitOn u P B C) (hk : IsCircledKernel k) {z : Cn n}
    {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδδ' : δ ≤ δ') (hz : closedBall z δ' ⊆ B) :
    mollify k δ P z ≤ mollify k δ' P z :=
  le_of_tendsto_of_tendsto' (h.tendsto_mollify hk hδ ((closedBall_subset_closedBall hδδ').trans hz))
    (h.tendsto_mollify hk (hδ.trans hδδ') hz) fun j ↦
      hk.mollify_mono (h.isSmoothPsh j).isSubmean (h.isSmoothPsh j).contDiff.continuous z hδ hδδ'

/-- The mollifications are smooth and plurisubharmonic on a smaller ball. -/
private theorem isSmoothPshOn_mollify (h : IsLimitOn u P B C) (hk : IsCircledKernel k) {z₀ : Cn n}
    {R δ : ℝ} (hR : ball z₀ (3 * R) ⊆ B) (hδ : 0 < δ) (hδR : δ ≤ R) :
    IsSmoothPshOn (mollify k δ P) (ball z₀ R) := by
  have hPl : LocallyIntegrable P := (memLp_top_of_bound h.measurable.aestronglyMeasurable C
    (Eventually.of_forall h.bound)).locallyIntegrable le_top
  have hs := hk.contDiff_mollify hPl hδ
  refine ⟨hs.contDiffOn, fun z hz ↦ posSemidef_complexHessian_of_submean hs (hδ.trans_le hδR)
    fun w hw ↦ ?_⟩
  rw [mem_ball_iff_norm] at hz
  have hmem : ∀ v : Cn n, ‖v‖ < R → closedBall (z + v) δ ⊆ B := fun v hv x hx ↦ hR <| by
    rw [mem_closedBall_iff_norm] at hx
    rw [mem_ball_iff_norm]
    calc ‖x - z₀‖ = ‖(x - (z + v)) + v + (z - z₀)‖ := by congr 1; abel
      _ ≤ ‖x - (z + v)‖ + ‖v‖ + ‖z - z₀‖ := norm_add₃_le
      _ < 3 * R := by linarith
  have hz' : closedBall z δ ⊆ B := by simpa using hmem 0 (by simpa using hδ.trans_le hδR)
  refine le_of_tendsto' (h.tendsto_mollify hk hδ.le hz') fun j ↦ ?_
  have hu := h.isSmoothPsh j
  have huc := hu.contDiff.continuous
  refine (hk.isSubmean_mollify hu.isSubmean huc δ z w).trans
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 Real.two_pi_pos.le))
  have hujc := (hk.contDiff_mollify huc.locallyIntegrable hδ).continuous
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((hujc.comp (by fun_prop)).intervalIntegrable _ _)
    ((hs.continuous.comp (by fun_prop)).intervalIntegrable _ _) fun θ _ ↦ ?_
  have hb := hmem (Complex.exp (θ * Complex.I) • w)
    (by rwa [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
  refine integral_mono ((hk.contDiff.continuous.mul (huc.comp (by fun_prop)))
    |>.integrable_of_hasCompactSupport hk.hasCompactSupport.mul_right)
    (hk.integrable_mul h.measurable h.bound _ δ) fun ζ ↦ ?_
  rcases lt_or_ge 1 ‖ζ‖ with h1 | h1
  · simp [hk.eq_zero ζ h1]
  · refine mul_le_mul_of_nonneg_left (h.le j _ (hb ?_)) (hk.nonneg ζ)
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le h1

/-- The mollifications converge to the upper semicontinuous regularization. -/
private theorem tendsto_limsup (h : IsLimitOn u P B C) (hk : IsCircledKernel k) (hB : IsOpen B)
    {z : Cn n} (hz : z ∈ B) {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun j ↦ mollify k (δ j) P z) atTop (𝓝 (limsup P (𝓝 z))) := by
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝 z) P :=
    isBoundedUnder_of ⟨C, fun x ↦ (_root_.abs_le.1 (h.bound x)).2⟩
  have hcb : IsCoboundedUnder (· ≤ ·) (𝓝 z) P :=
    (isBoundedUnder_of ⟨-C, fun x ↦ (_root_.abs_le.1 (h.bound x)).1⟩ :
      IsBoundedUnder (· ≥ ·) (𝓝 z) P).isCoboundedUnder_le
  have hPl : LocallyIntegrable P := (memLp_top_of_bound h.measurable.aestronglyMeasurable C
    (Eventually.of_forall h.bound)).locallyIntegrable le_top
  obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 hB z hz
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [hδ0.eventually_lt_const (half_pos hρ)] with j hj
    refine ha.trans_le ?_
    have hc : Tendsto (mollify k (δ j) P) (𝓝 z) (𝓝 (mollify k (δ j) P z)) :=
      (hk.contDiff_mollify hPl (hδ j)).continuous.continuousAt
    rw [← hc.limsup_eq]
    refine limsup_le_limsup ?_ hcb hc.isBoundedUnder_le
    filter_upwards [ball_mem_nhds z (half_pos hρ)] with x hx
    refine h.le_mollify hk (hδ j).le fun y hy ↦ hρB ?_
    rw [mem_ball] at hx ⊢
    rw [mem_closedBall] at hy
    linarith [dist_triangle y x z]
  · obtain ⟨A, hA, hAa⟩ := exists_between ha
    obtain ⟨σ, hσ, hσA⟩ := Metric.eventually_nhds_iff.1 (eventually_lt_of_limsup_lt hA hbd)
    filter_upwards [hδ0.eventually_lt_const hσ] with j hj
    exact (hk.mollify_le h.measurable h.bound (hδ j).le fun x hx ↦
      (hσA ((mem_closedBall.1 hx).trans_lt hj)).le).trans_lt hAa

end IsLimitOn

/-- On a ball inside `Ω` an increasing sequence of smooth plurisubharmonic functions with a locally
bounded limit satisfies `IsLimitOn`. -/
private theorem exists_isLimitOn {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {u : ℕ → Cn n → ℝ} {V : Cn n → ℝ}
    (hu : ∀ j, IsSmoothPshOn (u j) Ω) (hmono : ∀ z ∈ Ω, Monotone fun j ↦ u j z)
    (hlim : ∀ z ∈ Ω, Tendsto (fun j ↦ u j z) atTop (𝓝 (V z)))
    (hV : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ B : ℝ, ∀ x ∈ U, V x ≤ B) {z₀ : Cn n} (hz₀ : z₀ ∈ Ω) :
    ∃ (R : ℝ) (v : ℕ → Cn n → ℝ) (C : ℝ), 0 < R ∧ ball z₀ (3 * R) ⊆ Ω ∧
      IsLimitOn v ((ball z₀ (3 * R)).indicator V) (ball z₀ (3 * R)) C := by
  obtain ⟨U, hU, B, hB⟩ := hV z₀ hz₀
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hΩ.mem_nhds hz₀))
  have hR : 0 < ρ / 4 := by positivity
  have h34 : 3 * (ρ / 4) < ρ := by linarith
  have hsub : ball z₀ (3 * (ρ / 4)) ⊆ ball z₀ ρ := ball_subset_ball h34.le
  have hΩ' : ball z₀ ρ ⊆ Ω := fun x hx ↦ (hρU hx).2
  choose v hv hvu using fun j ↦ IsSmoothPshOn.exists_isSmoothPsh_eqOn h34
    ⟨(hu j).contDiffOn.mono hΩ', fun z hz ↦ (hu j).posSemidef z (hΩ' hz)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ (3 * (ρ / 4))).exists_bound_of_continuousOn
    ((hu 0).contDiffOn.continuousOn.mono ((closedBall_subset_ball h34).trans hΩ'))
  have hle : ∀ j, ∀ x ∈ Ω, u j x ≤ V x := fun j x hx ↦ (hmono x hx).ge_of_tendsto (hlim x hx) j
  have hup : ∀ x ∈ ball z₀ (3 * (ρ / 4)), V x ≤ max M B := fun x hx ↦
    (hB x (hρU (hsub hx)).1).trans (le_max_right _ _)
  have hlow : ∀ j, ∀ x ∈ ball z₀ (3 * (ρ / 4)), -max M B ≤ u j x := fun j x hx ↦ by
    have h1 := (abs_le.1 (hM x (ball_subset_closedBall hx))).1
    have h2 := hmono x (hΩ' (hsub hx)) (Nat.zero_le j)
    have h3 := le_max_left M B
    simp only at h2
    linarith
  have hM0 : 0 ≤ max M B :=
    ((norm_nonneg _).trans (hM z₀ (mem_closedBall_self (by positivity)))).trans (le_max_left _ _)
  have hlim' : ∀ x ∈ ball z₀ (3 * (ρ / 4)), Tendsto (fun j ↦ v j x) atTop (𝓝 (V x)) := fun x hx ↦
    (hlim x (hΩ' (hsub hx))).congr fun j ↦ (hvu j hx).symm
  refine ⟨ρ / 4, v, max M B, hR, hsub.trans hΩ', hv, fun x hx ↦ ?_, fun j x hx ↦ ?_,
    fun j x hx ↦ ?_, ?_, fun x ↦ ?_⟩
  · rw [indicator_of_mem hx]
    exact hlim' x hx
  · rw [indicator_of_mem hx, hvu j hx]
    exact hle j x (hΩ' (hsub hx))
  · rw [hvu j hx]
    exact abs_le.2 ⟨hlow j x hx, (hle j x (hΩ' (hsub hx))).trans (hup x hx)⟩
  · refine measurable_of_tendsto_metrizable (f := fun j ↦ (ball z₀ (3 * (ρ / 4))).indicator (v j))
      (fun j ↦ (hv j).contDiff.continuous.measurable.indicator measurableSet_ball)
      (tendsto_pi_nhds.2 fun x ↦ ?_)
    by_cases hx : x ∈ ball z₀ (3 * (ρ / 4))
    · simpa only [indicator_of_mem hx] using hlim' x hx
    · simp only [indicator_of_notMem hx, tendsto_const_nhds]
  · by_cases hx : x ∈ ball z₀ (3 * (ρ / 4))
    · rw [indicator_of_mem hx]
      exact abs_le.2 ⟨(hlow 0 x hx).trans (hle 0 x (hΩ' (hsub hx))), hup x hx⟩
    · rw [indicator_of_notMem hx, abs_zero]
      exact hM0

/-- **Regularization.** The upper semicontinuous regularization of the locally bounded limit `V` of
an increasing sequence of smooth plurisubharmonic functions is, near each point, the limit of a
decreasing sequence of smooth plurisubharmonic functions, and it is equal to `V` almost
everywhere. -/
theorem exists_antitone_tendsto_limsup {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {u : ℕ → Cn n → ℝ}
    {V : Cn n → ℝ} (hu : ∀ j, IsSmoothPshOn (u j) Ω) (hmono : ∀ z ∈ Ω, Monotone fun j ↦ u j z)
    (hlim : ∀ z ∈ Ω, Tendsto (fun j ↦ u j z) atTop (𝓝 (V z)))
    (hV : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ B : ℝ, ∀ x ∈ U, V x ≤ B) {z₀ : Cn n} (hz₀ : z₀ ∈ Ω) :
    ∃ (r : ℝ) (w : ℕ → Cn n → ℝ) (B : ℝ), 0 < r ∧ ball z₀ r ⊆ Ω ∧
      (∀ j, IsSmoothPshOn (w j) (ball z₀ r)) ∧ (∀ z ∈ ball z₀ r, Antitone fun j ↦ w j z) ∧
      (∀ j, ∀ z ∈ ball z₀ r, w j z ≤ B) ∧
      (∀ z ∈ ball z₀ r, Tendsto (fun j ↦ w j z) atTop (𝓝 (limsup V (𝓝 z)))) ∧
      ∀ᵐ z ∂volume.restrict (ball z₀ r), limsup V (𝓝 z) = V z := by
  obtain ⟨R, v, C, hR, hRΩ, h⟩ := exists_isLimitOn hΩ hu hmono hlim hV hz₀
  obtain ⟨k, hk⟩ := exists_isCircledKernel n
  set P := (ball z₀ (3 * R)).indicator V
  set δ : ℕ → ℝ := fun j ↦ R / (j + 1) with hδ
  have hδp : ∀ j, 0 < δ j := fun j ↦ by positivity
  have hδa : Antitone δ := fun i j hij ↦ by
    simp only [hδ]
    gcongr
  have hδR : ∀ j, δ j ≤ R := fun j ↦ by simpa [hδ] using hδa (Nat.zero_le j)
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat R |>.comp
    (tendsto_add_atTop_nat 1) |>.congr fun j ↦ by simp [hδ]
  have hsub : ball z₀ R ⊆ ball z₀ (3 * R) := ball_subset_ball (by linarith)
  have hcb : ∀ z ∈ ball z₀ R, ∀ j, closedBall z (δ j) ⊆ ball z₀ (3 * R) := fun z hz j ↦
    (closedBall_subset_closedBall (hδR j)).trans (closedBall_subset_ball' (by
      rw [mem_ball] at hz
      linarith))
  have hPV : ∀ z ∈ ball z₀ R, limsup P (𝓝 z) = limsup V (𝓝 z) := fun z hz ↦ by
    refine limsup_congr ?_
    filter_upwards [isOpen_ball.mem_nhds (hsub hz)] with x hx using indicator_of_mem hx V
  have ht : ∀ z ∈ ball z₀ R,
      Tendsto (fun j ↦ mollify k (δ j) P z) atTop (𝓝 (limsup V (𝓝 z))) := fun z hz ↦ by
    rw [← hPV z hz]
    exact h.tendsto_limsup hk isOpen_ball (hsub hz) hδp hδ0
  refine ⟨R, fun j ↦ mollify k (δ j) P, C, hR, hsub.trans hRΩ,
    fun j ↦ h.isSmoothPshOn_mollify hk le_rfl (hδp j) (hδR j),
    fun z hz i j hij ↦ h.mollify_mono hk (hδp j).le (hδa hij) (hcb z hz i),
    fun j z _ ↦ hk.mollify_le h.measurable h.bound (hδp j).le fun x _ ↦ (abs_le.1 (h.bound x)).2,
    ht, ?_⟩
  filter_upwards [ae_restrict_of_ae (hk.ae_tendsto_mollify h.measurable h.bound hδp hδ0),
    ae_restrict_mem measurableSet_ball] with z hz hzb
  rw [tendsto_nhds_unique (ht z hzb) hz]
  exact indicator_of_mem (hsub hzb) V

/-- The upper semicontinuous regularization of the locally bounded limit of an increasing sequence
of smooth plurisubharmonic functions is equal to that limit almost everywhere. -/
theorem ae_limsup_eq {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {u : ℕ → Cn n → ℝ}
    {V : Cn n → ℝ} (hu : ∀ j, IsSmoothPshOn (u j) Ω) (hmono : ∀ z ∈ Ω, Monotone fun j ↦ u j z)
    (hlim : ∀ z ∈ Ω, Tendsto (fun j ↦ u j z) atTop (𝓝 (V z)))
    (hV : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ B : ℝ, ∀ x ∈ U, V x ≤ B) :
    ∀ᵐ z ∂volume.restrict Ω, limsup V (𝓝 z) = V z := by
  rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun z₀ hz₀ ↦ ?_
  have hz₀' : z₀ ∈ Ω := by
    by_contra h
    exact hz₀ fun h' ↦ (h h').elim
  obtain ⟨r, w, B, hr, -, -, -, -, -, h⟩ :=
    exists_antitone_tendsto_limsup hΩ hu hmono hlim hV hz₀'
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds z₀ hr), ?_⟩
  rw [ae_restrict_iff' measurableSet_ball, ae_iff] at h
  refine measure_mono_null (fun z hz ↦ ?_) h
  simp only [mem_inter_iff, mem_ofPred_eq, Classical.not_imp] at hz ⊢
  exact ⟨hz.2, hz.1.2⟩

end Pluripotential
