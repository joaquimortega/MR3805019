/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Existence
public import RealSampling.Convex.Equilibrium
public import RealSampling.Variety.Convergence

/-!
# Existence and uniqueness of the equilibrium measure

The equilibrium measure of the paper exists and is unique if there is a weighted measure with the
Bernstein–Markov property, the functions of the envelope are locally bounded on the
complexification `X`, and `X` has a regular chart of dimension `n`; in particular for the convex
domains of Theorem 4.
See `blueprint/M18_Varieties.md`, section 11.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)} {μ : Measure M} {φ : M → ℝ} {K : ℕ → M → M → ℝ}

/-- A measure whose image in `ℂᵐ` is the equilibrium measure on the complexification is the
equilibrium measure of the paper. -/
theorem isEquilibriumMeasure_of_map {S : Set M} (hS : IsCompact S) {Φ : Cn m → ℝ}
    (hΦ : Continuous Φ) (hΦφ : ∀ x ∈ S, Φ (toCn x) = φ x)
    (hb : ∀ z ∈ complexification M, ∃ U ∈ 𝓝 z, ∃ B : ℝ, ∀ w ∈ U ∩ complexification M,
      ∀ u ∈ lelongBelow S φ, u w ≤ B) {ν : Measure M} (hν0 : ν ≠ 0)
    (hν : Pluripotential.IsEquilibriumOn n (complexification M)
      ((fun x : M ↦ toCn (x : Rn m)) '' S) Φ (ν.map fun x : M ↦ toCn (x : Rn m))) :
    IsEquilibriumMeasure n M S φ ν := by
  have hto : Measurable fun x : M ↦ toCn (x : Rn m) := continuous_toCn_val.measurable
  have := hν.isFiniteMeasure
  refine ⟨Measure.isFiniteMeasure_of_map hto.aemeasurable, hν0, hb, fun W F h hF ↦ ?_, ?_⟩
  · intro Ω' w hΩ' hsub hw hanti hlim f hf hfc hfs
    have hF' := hF.isHolChart
    have h1 := hν.isMongeAmpere W F h hF' Ω' w hΩ' hsub
      (fun j ↦ ⟨(hw j).1, (hw j).2⟩) hanti (fun z hz ↦ by
        have h2 := hlim z hz
        rwa [Function.comp_apply, extremalReg_eq_envelopeReg hS hΦ hΦφ hb
          (Pluripotential.mem_of_chart hF' (hsub hz))] at h2) f hf hfc hfs
    beta_reduce at h1 ⊢
    rwa [setIntegral_map_chart hF' hf] at h1
  · have h1 := hν.singular
    rw [Measure.map_apply hto (measurableSet_not_chart (isClosed_complexification M))] at h1
    refine measure_mono_null ?_ h1
    intro x hx h'
    refine hx ?_
    obtain ⟨W, F, h, hF, hxF⟩ := h'
    exact ⟨W, F, h, isRegularChart_of_isHolChart hF, hxF⟩

/-- A measure on `ℂᵐ` that is carried by the image of a compact subset of `M` is the image of a
measure on `M`. -/
private theorem exists_map_toCn_eq {S : Set M} (hS : IsCompact S) {ν : Measure (Cn m)}
    (hν : ν ((fun x : M ↦ toCn (x : Rn m)) '' S)ᶜ = 0) :
    ∃ ν' : Measure M, ν'.map (fun x : M ↦ toCn (x : Rn m)) = ν := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hto : Measurable fun x : M ↦ toCn (x : Rn m) := continuous_toCn_val.measurable
  have hj : MeasurableEmbedding fun x : S ↦ toCn ((x : M) : Rn m) :=
    ((continuous_toCn_val.comp continuous_subtypeVal).isClosedEmbedding fun x y hxy ↦
      Subtype.ext (Subtype.ext ((Pluripotential.reCn_toCn _).symm.trans
        ((congrArg Pluripotential.reCn hxy).trans
          (Pluripotential.reCn_toCn _))))).measurableEmbedding
  refine ⟨(ν.comap fun x : S ↦ toCn ((x : M) : Rn m)).map Subtype.val, ?_⟩
  rw [Measure.map_map hto measurable_subtypeVal]
  refine (hj.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 ?_))
  rwa [show range (fun x : S ↦ toCn ((x : M) : Rn m)) = (fun x : M ↦ toCn (x : Rn m)) '' S by
    rw [image_eq_range]]

/-- The support of a weighted measure on a set that is not empty is not empty. -/
private theorem support_nonempty_of_isWeightedMeasure (hμ : IsWeightedMeasure M μ φ)
    (hM : M.Nonempty) : μ.support.Nonempty := by
  obtain ⟨x, hx⟩ := hM
  refine ne_empty_iff_nonempty.1 fun h ↦ ?_
  have h0 : μ = 0 := Measure.measure_univ_eq_zero.1 (by
    simpa [h] using Measure.measure_compl_support (μ := μ))
  have h1 := congrFun (hμ.nondegenerate 1 (by rw [h0]; exact ae_zero.symm ▸ eventually_bot)) ⟨x, hx⟩
  simp [polyFun_apply] at h1

/-- **Existence of the equilibrium measure** for a weighted measure with the Bernstein–Markov
property, if the functions of the envelope are locally uniformly bounded on the complexification and
this has a regular chart of dimension `n`. -/
theorem exists_isEquilibriumMeasure (ha : HasAlgebraicDimLE n M) (hμ : IsWeightedMeasure M μ φ)
    (hK : IsPolyKernel M μ φ K) (hBM : BernsteinMarkov μ φ K)
    (hb : ∀ z ∈ complexification M, ∃ U ∈ 𝓝 z, ∃ B : ℝ, ∀ w ∈ U ∩ complexification M,
      ∀ u ∈ lelongBelow μ.support φ, u w ≤ B)
    (hc : ∃ (W : Set (Cn n)) (F : Cn n → Cn m) (h : Cn m → Cn n),
      IsRegularChart (complexification M) W F h ∧ W.Nonempty) :
    ∃ ν : Measure M, IsEquilibriumMeasure n M μ.support φ ν := by
  obtain ⟨W, F, h, hF, hW⟩ := hc
  have hM : M.Nonempty := by
    obtain ⟨w, hw⟩ := hW
    have h1 := Pluripotential.mem_of_chart hF.isHolChart hw
    refine ne_empty_iff_nonempty.1 fun h0 ↦ ?_
    rw [complexification_eq_zariskiHull, h0, image_empty] at h1
    simpa [Pluripotential.polyEval] using h1 1 (by simp)
  have hS := hμ.isCompact_support
  obtain ⟨Φ, hΦ, -, hΦφ⟩ := exists_extension_toCn hS
    (support_nonempty_of_isWeightedMeasure hμ hM) hμ.continuous
  obtain ⟨π, D, d, hX⟩ := exists_isCover_of_chart ha hM hF hW
  obtain ⟨ν, hν, hνK, hνd⟩ := Pluripotential.exists_isEquilibriumOn hX (isNondegenerateOn_map hμ hS)
    (image_subset_iff.2 fun x _ ↦ mem_range_self _) hΦ (isLocallyBoundedOn_of_lelongBelow hΦφ hb)
    (hasBernsteinMarkov_map hBM hμ hK hΦ hΦφ)
  obtain ⟨ν', rfl⟩ := exists_map_toCn_eq hS hνK
  refine ⟨ν', isEquilibriumMeasure_of_map hS hΦ hΦφ hb (fun h0 ↦ ?_) hν⟩
  rw [h0, Measure.map_zero, measureReal_zero_apply] at hνd
  exact (Nat.cast_pos.2 hX.one_le).ne hνd

/-- **Uniqueness of the equilibrium measure**, in the presence of a weighted measure with the
Bernstein–Markov property. -/
theorem IsEquilibriumMeasure.eq_of_bernsteinMarkov (ha : HasAlgebraicDimLE n M)
    (hμ : IsWeightedMeasure M μ φ) (hK : IsPolyKernel M μ φ K) (hBM : BernsteinMarkov μ φ K)
    {ν ν' : Measure M} (hν : IsEquilibriumMeasure n M μ.support φ ν)
    (hν' : IsEquilibriumMeasure n M μ.support φ ν') : ν = ν' := by
  have hto : Measurable fun x : M ↦ toCn (x : Rn m) := continuous_toCn_val.measurable
  have hS := hμ.isCompact_support
  obtain ⟨Φ, hΦ, -, hΦφ⟩ := exists_extension_toCn hS (support_nonempty hν) hμ.continuous
  obtain ⟨π, D, d, hX⟩ := exists_isCover_complexification ha hν
  obtain ⟨hb, h1⟩ := hν.isEquilibriumOn_map hS hΦ hΦφ
  have h2 := h1.eq_of_hasBernsteinMarkov hX (isNondegenerateOn_map hμ hS)
    (image_subset_iff.2 fun x _ ↦ mem_range_self _) hΦ hb
    (hasBernsteinMarkov_map hBM hμ hK hΦ hΦφ) (map_toCn_compl_range ν)
    (hν'.isEquilibriumOn_map hS hΦ hΦφ).2 (map_toCn_compl_range ν')
  -- the Borel sets of `M` are the preimages of the Borel sets of `ℂᵐ`
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hs
  have h3 : (Subtype.val ⁻¹' t : Set M) =
      (fun x : M ↦ toCn (x : Rn m)) ⁻¹' (Pluripotential.reCn ⁻¹' t) := by
    ext x
    exact (congrArg (· ∈ t) (Pluripotential.reCn_toCn (x : Rn m))).symm.to_iff
  have ht' : MeasurableSet (Pluripotential.reCn ⁻¹' t : Set (Cn m)) :=
    Pluripotential.reCn.continuous.measurable ht
  rw [h3, ← Measure.map_apply hto ht', h2, Measure.map_apply hto ht']

/-- The functions of the Lelong class that are at most `0` on a compact set with interior points are
locally bounded. -/
private theorem exists_le_of_mem_lelongBelow {L : Set (Rn n)} (hL : IsCompact L)
    (hi : (interior L).Nonempty) (z : Cn n) :
    ∃ U ∈ 𝓝 z, ∃ B : ℝ, ∀ w ∈ U, ∀ u ∈ lelongBelow (M := univ) (Subtype.val ⁻¹' L) (fun _ ↦ 0),
      u w ≤ B := by
  have hgr : Pluripotential.HasGrowthBound (toCn '' L) fun _ ↦ 0 :=
    Pluripotential.hasGrowthBound_of_interior hi
  have h0 : BddBelow ((fun _ : Cn n ↦ (0 : ℝ)) '' (toCn '' L)) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  set V := Pluripotential.polyEnvelope (toCn '' L) fun _ ↦ 0
  obtain ⟨x₀, hx₀⟩ := hi.mono interior_subset
  have hV (w : Cn n) (u : Cn n → ℝ)
      (hu : u ∈ lelongBelow (M := univ) (Subtype.val ⁻¹' L) fun _ ↦ 0) : u w ≤ V w := by
    have hV0 : 0 ≤ V w := Pluripotential.le_polyEnvelope hgr (fun _ _ ↦ le_rfl) w
    have h := hu.1.le_of_bernsteinWalsh hL (Real.one_le_exp (by positivity : 0 ≤ V w / 2))
      (z := w) (fun k hk p hp B hB ↦ ?_) fun x hx ↦ hu.2 ⟨x, mem_univ x⟩ hx
    · rw [Real.log_exp] at h
      linarith
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₀ hx₀)
    have h := Pluripotential.sq_norm_le_mul_exp_polyEnvelope hgr hk hp (sq_nonneg B) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [mul_zero, Real.exp_zero, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB x hx) 2) w
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h.trans_eq ?_)
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_comm]
    congr 2
    push_cast
    ring
  obtain ⟨C, hC⟩ := hgr.hasLogGrowth h0
  have hc : Continuous fun w : Cn n ↦ 1 * Pluripotential.logWeight w + C :=
    (continuous_const.mul Pluripotential.contDiff_logWeight.continuous).add continuous_const
  refine ⟨_, hc.continuousAt.eventually_lt_const (lt_add_one _),
    1 * Pluripotential.logWeight z + C + 1, fun w hw u hu ↦ ?_⟩
  exact (hV w u hu).trans ((hC w).trans (le_of_lt hw))

/-- The equilibrium measure of a smoothly bounded convex domain exists. -/
theorem IsSmoothConvexDomain.exists_isEquilibriumMeasure (hn : 1 ≤ n) {Ω : Set (Rn n)}
    (hΩ : IsSmoothConvexDomain Ω) :
    ∃ ν : Measure (univ : Set (Rn n)),
      IsEquilibriumMeasure n univ (domainMeasure Ω).support (fun _ ↦ 0) ν := by
  have hμ := hΩ.isWeightedMeasure
  choose K hK using fun k ↦ exists_isKernel (hμ.isL2Space k k)
  have hdim : HasAlgebraicDimLE n (univ : Set (Rn n)) :=
    (ringKrullDim_quotient_le _).trans (by simp [ringKrullDim_eq_zero_of_field])
  have hchart : IsRegularChart (complexification (univ : Set (Rn n))) univ id id :=
    { isOpen := isOpen_univ
      differentiableOn := differentiableOn_id
      injective_fderiv := fun w _ ↦ by rw [fderiv_id]; exact Function.injective_id
      exists_isOpen := ⟨univ, isOpen_univ, by rw [complexification_univ, image_id, inter_univ]⟩
      continuousOn := continuousOn_id
      leftInvOn := fun _ _ ↦ rfl }
  refine RealSampling.exists_isEquilibriumMeasure hdim hμ hK (hΩ.bernsteinMarkov hn hK)
    (fun z _ ↦ ?_) ⟨univ, id, id, hchart, univ_nonempty⟩
  obtain ⟨U, hU, B, hB⟩ := exists_le_of_mem_lelongBelow hΩ.isBounded.isCompact_closure
    (hΩ.nonempty.mono (interior_maximal subset_closure hΩ.isOpen)) z
  rw [hΩ.support_domainMeasure]
  exact ⟨U, hU, B, fun w hw u hu ↦ hB w hw.1 u hu⟩

end RealSampling
