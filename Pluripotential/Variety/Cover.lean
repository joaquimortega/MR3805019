/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Local

/-!
# Measures and sections on a branched covering

The lift of Lebesgue measure, the Monge–Ampère density in the sheets, the exhaustion function, and
charts. See `blueprint/M18_Varieties.md`, sections 1.5, 1.6 and 2.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- The lift of Lebesgue measure exists. -/
theorem IsCover.exists_isLift (hX : IsCover X π D d) : ∃ lam, IsLift X π D d lam := by
  sorry

/-- The sheets are regular charts. -/
theorem IsSheets.isHolChart {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (i : Fin d) : IsHolChart X (ball z r) (σ i) π where
  isOpen := isOpen_ball
  differentiableOn := h.differentiableOn i
  injective_fderiv w hw := by
    have hd := (h.differentiableOn i).differentiableAt (isOpen_ball.mem_nhds hw)
    have e : (fun x ↦ π (σ i x)) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx using h.proj i x hx
    have h2 : (π.comp (fderiv ℂ (σ i) w)) = ContinuousLinearMap.id ℂ (Cn n) := by
      have := (π.hasFDerivAt.comp w hd.hasFDerivAt).fderiv
      rw [← this, ← fderiv_id (𝕜 := ℂ) (x := w)]
      exact e.fderiv_eq
    intro a b hab
    have := congrArg π hab
    simpa using (congrFun (congrArg DFunLike.coe h2) a).symm.trans
      (this.trans (congrFun (congrArg DFunLike.coe h2) b))
  exists_isOpen := by
    have ho : IsOpen (π ⁻¹' ball z r) := isOpen_ball.preimage π.continuous
    have hc : ∀ j, ContinuousOn (fun y ↦ σ j (π y)) (π ⁻¹' ball z r) := fun j ↦
      (h.differentiableOn j).continuousOn.comp π.continuous.continuousOn fun y hy ↦ hy
    refine ⟨⋂ j, π ⁻¹' ball z r ∩ {y | j ≠ i → σ j (π y) ≠ y},
      isOpen_iInter_of_finite fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · simpa [hj] using ho
      · have := (hc j).prodMk continuousOn_id |>.isOpen_inter_preimage ho
          (isClosed_diagonal (X := Cn m)).isOpen_compl
        convert this using 1
        ext y; simp [hj]
    · ext y
      simp only [mem_image, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨h.mem i w hw, fun j ↦ ⟨by simpa [h.proj i w hw] using hw, fun hj he ↦ hj ?_⟩⟩
        rw [h.proj i w hw] at he
        exact h.injective w hw he
      · rintro ⟨hyX, hy⟩
        obtain ⟨j, hj⟩ := h.surjective y hyX (hy i).1
        by_cases hji : j = i
        · exact ⟨π y, (hy i).1, hji ▸ hj⟩
        · exact ((hy j).2 hji hj).elim
  continuousOn := π.continuous.continuousOn
  leftInvOn := h.proj i

/-- The density in a sheet. -/
theorem IsSheets.liftDensity_eq {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (u : Cn m → ℝ) (i : Fin d) {w : Cn n} (hw : w ∈ ball z r) :
    liftDensity X π u (σ i w) = maDensity (fun x ↦ u (σ i x)) w := by
  sorry

theorem IsCover.liftDensity_nonneg (hX : IsCover X π D d) {u : Cn m → ℝ} (hu : IsSmoothPsh u)
    {y : Cn m} (hy : y ∈ goodPart X π D) : 0 ≤ liftDensity X π u y := by
  sorry

theorem IsCover.continuousOn_liftDensity (hX : IsCover X π D d) {u : Cn m → ℝ}
    (hu : ContDiff ℝ ∞ u) : ContinuousOn (liftDensity X π u) (goodPart X π D) := by
  sorry

theorem IsCover.measurableSet_goodPart (hX : IsCover X π D d) :
    MeasurableSet (goodPart X π D) := by
  sorry

theorem IsCover.exists_le_exhaustion (hX : IsCover X π D d) :
    ∃ C : ℝ, ∀ y ∈ goodPart X π D, logWeight y - C ≤ exhaustion π D y := by
  sorry

theorem IsCover.isCompact_exhaustion_le (hX : IsCover X π D d) (A : ℝ) :
    IsCompact {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A} := by
  sorry

/-- Over a ball with sections the lift is the sum of the images of Lebesgue measure. -/
theorem IsLift.restrict_preimage_ball {lam : Measure (Cn m)} (hl : IsLift X π D d lam) {z : Cn n}
    {r : ℝ} {σ : Fin d → Cn n → Cn m} (h : IsSheets X π D z r σ) :
    lam.restrict (π ⁻¹' ball z r) = ∑ i, (volume.restrict (ball z r)).map (σ i) := by
  have hm : ∀ i, AEMeasurable (σ i) (volume.restrict (ball z r)) := fun i ↦
    (h.differentiableOn i).continuousOn.aemeasurable measurableSet_ball
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [hl.setLIntegral_eq z r σ h f hf, lintegral_finsetSum_measure]
  simp_rw [fun i ↦ lintegral_map' (μ := volume.restrict (ball z r)) hf.aemeasurable (hm i)]
  exact lintegral_finsetSum' _ fun i _ ↦ hf.comp_aemeasurable (hm i)

/-- A property that holds almost everywhere in all the sheets holds almost everywhere. -/
theorem IsLift.ae_of_ae_sheets {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {P : Cn m → Prop}
    (h : ∀ (z : Cn n) (r : ℝ) (σ : Fin d → Cn n → Cn m), IsSheets X π D z r σ →
      ∀ i, ∀ᵐ w ∂volume.restrict (ball z r), P (σ i w)) : ∀ᵐ y ∂lam, P y := by
  sorry

/-- The integral of a function of `π y`. -/
theorem IsLift.lintegral_comp_proj {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {f : Cn n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (π y) ∂lam = d * ∫⁻ w, f w := by
  sorry

/-- The density increases if a plurisubharmonic function is added. -/
theorem IsCover.liftDensity_le_add (hX : IsCover X π D d) {u v : Cn m → ℝ} (hu : IsSmoothPsh u)
    (hv : IsSmoothPsh v) {y : Cn m} (hy : y ∈ goodPart X π D) :
    liftDensity X π u y ≤ liftDensity X π (fun x ↦ u x + v x) y := by
  sorry

/-- A null set of the lift is a null set in every regular chart. -/
theorem IsLift.ae_comp_chart {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {P : Cn m → Prop} (hP : ∀ᵐ y ∂lam, P y) :
    ∀ᵐ w ∂volume.restrict W, P (F w) := by
  sorry

/-- The Monge–Ampère mass in a regular chart is at most the mass on the good part of the image. -/
theorem IsLift.setLIntegral_maDensity_comp_le {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {u : Cn m → ℝ} (hu : IsSmoothPsh u) {g : Cn m → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ w in W, g (F w) * ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w) ≤
      ∫⁻ y, g y * ENNReal.ofReal (liftDensity X π u y) ∂lam := by
  sorry

end Pluripotential
