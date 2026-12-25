/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Convergence

/-!
# Uniqueness of the equilibrium measure on a variety

The definition of the equilibrium measure determines it (`IsEquilibriumOn.unique`): near each point
of a chart the regularized envelope is the limit of a decreasing sequence of smooth plurisubharmonic
functions, which fixes the integrals of the test functions; countably many of these neighbourhoods
cover the regular part, and there is no mass outside. No measure with the Bernstein–Markov property
is needed. See `blueprint/M18_Varieties.md`, section 11.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ} {X K : Set (Cn m)} {φ : Cn m → ℝ} {ν ν' : Measure (Cn m)}

/-- Two finite measures with the same integrals of the test functions of a ball are equal on the
ball of half the radius. -/
private theorem restrict_eq_of_test {ρ ρ' : Measure (Cn n)} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ']
    {z : Cn n} {r : ℝ} (hr : 0 < r)
    (h : ∀ f : Cn n → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball z r →
      ∫ x, f x ∂ρ = ∫ x, f x ∂ρ') :
    ρ.restrict (ball z (r / 2)) = ρ'.restrict (ball z (r / 2)) := by
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1⟩ := exists_contDiff_cutoff (isCompact_closedBall z (r / 2))
    isOpen_ball (closedBall_subset_ball (half_lt_self hr))
  have hm : Measurable fun x ↦ ENNReal.ofReal (χ x) := hχ.continuous.measurable.ennreal_ofReal
  have hfin (τ : Measure (Cn n)) [IsFiniteMeasure τ] :
      IsFiniteMeasure (τ.withDensity fun x ↦ ENNReal.ofReal (χ x)) :=
    isFiniteMeasure_withDensity_ofReal (hχ.continuous.integrable_of_hasCompactSupport hχc).2
  have hint (τ : Measure (Cn n)) (f : Cn n → ℝ) :
      ∫ x, f x ∂(τ.withDensity fun x ↦ ENNReal.ofReal (χ x)) = ∫ x, χ x * f x ∂τ := by
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hχ01 x).1, smul_eq_mul]
  have key : ρ.withDensity (fun x ↦ ENNReal.ofReal (χ x)) =
      ρ'.withDensity fun x ↦ ENNReal.ofReal (χ x) := by
    have := hfin ρ
    have := hfin ρ'
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    rw [hint, hint]
    exact h _ (hχ.continuous.mul f.continuous) hχc.mul_right (tsupport_mul_subset_left.trans hχs)
  have hb (τ : Measure (Cn n)) : τ.restrict (ball z (r / 2)) =
      (τ.withDensity fun x ↦ ENNReal.ofReal (χ x)).restrict (ball z (r / 2)) := by
    rw [restrict_withDensity measurableSet_ball]
    refine Eq.symm ((withDensity_congr_ae (g := 1) ?_).trans withDensity_one)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp [hχ1 x (ball_subset_closedBall hx)]
  rw [hb, hb ρ', key]

/-- A measure on the image of a subset `b` of the domain of a chart, in terms of the chart. -/
private theorem restrict_image_eq_map (hXc : IsClosed X) {W b : Set (Cn n)} {F : Cn n → Cn m}
    {h : Cn m → Cn n} (hF : IsHolChart X W F h) (hbm : MeasurableSet b) (hbW : b ⊆ W)
    (τ : Measure (Cn m)) :
    τ.restrict (F '' b) = (((τ.restrict (F '' W)).map h).restrict b).map F := by
  have hFW := measurableSet_image_chart hF hXc
  have hh : AEMeasurable h (τ.restrict (F '' W)) := hF.continuousOn.aemeasurable hFW
  have hFb : ContinuousOn F b := hF.differentiableOn.continuousOn.mono hbW
  ext s hs
  have hbs : MeasurableSet (F ⁻¹' s ∩ b) := by
    have h3 : MeasurableSet (b.domRestrict F ⁻¹' s) :=
      (continuousOn_iff_continuous_domRestrict.1 hFb).measurable hs
    have h4 := hbm.subtype_image h3
    convert h4 using 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
      exists_eq_right, domRestrict_apply]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨b, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a⟩⟩
  rw [Measure.restrict_apply hs, Measure.map_apply_of_aemeasurable
    (hFb.aemeasurable hbm) hs, Measure.restrict_apply' hbm,
    Measure.map_apply_of_aemeasurable hh hbs, Measure.restrict_apply' hFW]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    refine ⟨?_, mem_image_of_mem F (hbW hx)⟩
    rw [mem_preimage, hF.leftInvOn x (hbW hx)]
    exact ⟨hy, hx⟩
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hF.leftInvOn x hx] at hy
    exact ⟨hy.1, mem_image_of_mem F hy.2⟩

/-- Two equilibrium measures are equal near each point of a chart. -/
private theorem IsEquilibriumOn.exists_restrict_eq (hXc : IsClosed X) (hK : IsCompact K)
    (hφ : Continuous φ) (hb : IsLocallyBoundedOn X K φ) (hν : IsEquilibriumOn n X K φ ν)
    (hν' : IsEquilibriumOn n X K φ ν') {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {w₀ : Cn n} (hw₀ : w₀ ∈ W) :
    ∃ U : Set (Cn m), IsOpen U ∧ F w₀ ∈ X ∩ U ∧ ν.restrict (X ∩ U) = ν'.restrict (X ∩ U) := by
  have := hν.isFiniteMeasure
  have := hν'.isFiniteMeasure
  obtain ⟨r, w, B, hr, hrW, hw, hwm, -, hwl⟩ := hF.exists_antitone_tendsto hK hφ hb hw₀
  have hFW := measurableSet_image_chart hF hXc
  have hh (τ : Measure (Cn m)) : AEMeasurable h (τ.restrict (F '' W)) :=
    hF.continuousOn.aemeasurable hFW
  have h1 := restrict_eq_of_test (ρ := (ν.restrict (F '' W)).map h)
    (ρ' := (ν'.restrict (F '' W)).map h) hr fun f hf hfc hfs ↦ by
      rw [integral_map (hh ν) hf.aestronglyMeasurable,
        integral_map (hh ν') hf.aestronglyMeasurable]
      exact tendsto_nhds_unique
        (hν.isMongeAmpere W F h hF _ w isOpen_ball hrW hw hwm hwl f hf hfc hfs)
        (hν'.isMongeAmpere W F h hF _ w isOpen_ball hrW hw hwm hwl f hf hfc hfs)
  have hbW : ball w₀ (r / 2) ⊆ W := (ball_subset_ball (half_le_self hr.le)).trans hrW
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_image hF (isOpen_ball (x := w₀) (ε := r / 2)) hbW
  refine ⟨U, hU, hUe.subset (mem_image_of_mem F (mem_ball_self (half_pos hr))), ?_⟩
  rw [← hUe, restrict_image_eq_map hXc hF measurableSet_ball hbW,
    restrict_image_eq_map hXc hF measurableSet_ball hbW, h1]

/-- **Uniqueness of the equilibrium measure.** -/
theorem IsEquilibriumOn.unique (hXc : IsClosed X) (hK : IsCompact K) (hφ : Continuous φ)
    (hb : IsLocallyBoundedOn X K φ) (hν : IsEquilibriumOn n X K φ ν)
    (hν' : IsEquilibriumOn n X K φ ν') : ν = ν' := by
  set T : Set (Cn m) := {y | ∃ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n),
    IsHolChart X W F h ∧ y ∈ F '' W}
  have hloc (y : T) : ∃ U : Set (Cn m), IsOpen U ∧ (y : Cn m) ∈ X ∩ U ∧
      ν.restrict (X ∩ U) = ν'.restrict (X ∩ U) := by
    obtain ⟨_, W, F, h, hF, w₀, hw₀, rfl⟩ := y
    exact hν.exists_restrict_eq hXc hK hφ hb hν' hF hw₀
  choose U hU hyU hUe using hloc
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have h1 : ν.restrict (⋃ y ∈ S, X ∩ U y) = ν'.restrict (⋃ y ∈ S, X ∩ U y) :=
    (Measure.restrict_biUnion_congr hS).2 fun y _ ↦ hUe y
  have hT : T ⊆ ⋃ y ∈ S, X ∩ U y := fun y hy ↦ by
    have h2 : y ∈ ⋃ y ∈ S, U y := hSU ▸ mem_iUnion.2 ⟨⟨y, hy⟩, (hyU ⟨y, hy⟩).2⟩
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 h2
    exact mem_iUnion₂.2 ⟨x, hx, (hyU ⟨y, hy⟩).1, hxy⟩
  have h3 (τ : Measure (Cn m)) (hτ : IsEquilibriumOn n X K φ τ) :
      τ.restrict (⋃ y ∈ S, X ∩ U y) = τ :=
    Measure.restrict_eq_self_of_ae_mem (by
      have h4 : τ Tᶜ = 0 := hτ.singular
      exact mem_ae_iff.2 (measure_mono_null (compl_subset_compl.2 hT) h4))
  rw [← h3 ν hν, h1, h3 ν' hν']

end Pluripotential
