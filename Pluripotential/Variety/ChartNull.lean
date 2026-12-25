/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Defs
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Coordinates and null sets in an immersed piece

`IsImmersedIn X W F` says that `F` is a holomorphic immersion of an open set `W ⊆ ℂⁿ` with values
in `X`; a regular chart of `X` is one, but the image of an immersion need not be open in `X`, which
may be singular along it. Near each point of `W`, some `n` of the coordinates of `F` are holomorphic
coordinates of `W`. So these `n` coordinate functions are algebraically independent on `X`, and a
subset of `X` on which any `n` coordinates are algebraically dependent has a null preimage in `W`.
See `blueprint/M18_Varieties.md`, sections 1.1 and 1.6, and `blueprint/M19_CompactSmooth.md`,
section 1.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

/-- `F` is a holomorphic immersion of the open set `W ⊆ ℂⁿ` with values in `X`. -/
structure IsImmersedIn (X : Set (Cn m)) (W : Set (Cn n)) (F : Cn n → Cn m) : Prop where
  isOpen : IsOpen W
  differentiableOn : DifferentiableOn ℂ F W
  injective_fderiv : ∀ w ∈ W, Function.Injective (fderiv ℂ F w)
  mapsTo : MapsTo F W X

/-- A regular chart is an immersion. -/
theorem IsHolChart.isImmersedIn {X : Set (Cn m)} {W : Set (Cn n)} {F : Cn n → Cn m}
    {h : Cn m → Cn n} (hF : IsHolChart X W F h) : IsImmersedIn X W F :=
  ⟨hF.isOpen, hF.differentiableOn, hF.injective_fderiv, fun _ hw ↦ hF.mem hw⟩

/-- The map `y ↦ (y_{I 0}, …, y_{I (n - 1)})`. -/
@[expose] noncomputable def coordMap (I : Fin n → Fin m) : Cn m →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun y := WithLp.toLp 2 fun i ↦ y (I i)
      map_add' x y := by ext j; simp
      map_smul' c x := by ext j; simp }

/-- The coordinates of `coordMap I y` are the coordinates `I i` of `y`. -/
@[simp] lemma coordMap_apply (I : Fin n → Fin m) (y : Cn m) (i : Fin n) :
    coordMap I y i = y (I i) := rfl

/-- An injective linear map stays injective after the projection to suitable coordinates. -/
private lemma exists_injective_coordMap_comp {A : Cn n →L[ℂ] Cn m} (hA : Function.Injective A) :
    ∃ I : Fin n → Fin m, Function.Injective ((coordMap I).comp A) := by
  let φ (i : Fin m) : Module.Dual ℂ (Cn n) :=
    { toFun w := A w i
      map_add' x y := by simp
      map_smul' c x := by simp }
  have hker (w : Cn n) (hw : ∀ i, φ i w = 0) : w = 0 := by
    refine hA ?_
    ext i
    simpa [φ] using hw i
  have hspan : Submodule.span ℂ (Set.range φ) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range φ))]
    have : (Submodule.span ℂ (Set.range φ)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      rw [Submodule.mem_dualCoannihilator] at hw
      exact hker w fun i ↦ hw _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [this, Submodule.dualAnnihilator_bot]
  obtain ⟨f, hf, hfs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range φ)
  have hn : Module.finrank ℂ (Submodule.span ℂ (Set.range φ)) = n := by
    rw [hspan, finrank_top, Subspace.dual_finrank_eq, finrank_euclideanSpace_fin]
  choose J hJ using hf
  refine ⟨fun i ↦ J (Fin.cast hn.symm i), ?_⟩
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 (j) : f j w = 0 := by
    have h2 := congr_arg (fun v : Cn n ↦ v (Fin.cast hn j)) hw
    rw [← hJ j]
    simpa [φ] using h2
  have h2 : Submodule.span ℂ (Set.range f) ≤
      LinearMap.ker (Module.Dual.eval ℂ (Cn n) w) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h1 j
  rw [hfs] at h2
  exact hker w fun i ↦ h2 (Submodule.subset_span ⟨i, rfl⟩)

/-- The zero set of a polynomial is a null set. -/
private lemma volume_zeros {R : MvPolynomial (Fin n) ℂ} (hR : R ≠ 0) :
    volume {w : Cn n | polyEval R w = 0} = 0 :=
  (PiLp.volume_preserving_symm_measurableEquiv_toLp fun _ : Fin n ↦ ℂ).quasiMeasurePreserving
    |>.preimage_null (MvPolynomial.volume_setOfPred_eval_eq_zero R hR)

/-- Near a point of an immersed piece, the zeros of a polynomial in suitable `n` coordinates are a
null set. -/
private lemma IsImmersedIn.exists_coord {X : Set (Cn m)} {W : Set (Cn n)} {F : Cn n → Cn m}
    (hF : IsImmersedIn X W F) {w₀ : Cn n} (hw₀ : w₀ ∈ W) :
    ∃ I : Fin n → Fin m, ∃ U ∈ 𝓝 w₀, ∀ R : MvPolynomial (Fin n) ℂ, R ≠ 0 →
      volume {w | w ∈ U ∧ polyEval R (coordMap I (F w)) = 0} = 0 := by
  obtain ⟨I, hI⟩ := exists_injective_coordMap_comp (hF.injective_fderiv w₀ hw₀)
  let e : Cn n ≃L[ℂ] Cn n := (LinearEquiv.ofInjectiveEndo
    ((coordMap I).comp (fderiv ℂ F w₀) : Cn n →ₗ[ℂ] Cn n) hI).toContinuousLinearEquiv
  have hFw : ContDiffAt ℂ 1 F w₀ :=
    (hF.differentiableOn.contDiffOn_of_finiteDimensional hF.isOpen).contDiffAt
      (hF.isOpen.mem_nhds hw₀)
  let ψ : Cn n → Cn n := fun w ↦ coordMap I (F w)
  have hψ : ContDiffAt ℂ 1 ψ w₀ := (coordMap I).contDiff.contDiffAt.comp w₀ hFw
  have hder : HasFDerivAt ψ (e : Cn n →L[ℂ] Cn n) w₀ := by
    exact (coordMap I).hasFDerivAt.comp w₀ (hFw.differentiableAt one_ne_zero).hasFDerivAt
  let φ := hψ.localInverse hder one_ne_zero
  have hφ : ∀ᶠ z in 𝓝 (ψ w₀), ContDiffAt ℂ 1 φ z :=
    (hψ.to_localInverse hder one_ne_zero).eventually (by simp)
  have hleft : ∀ᶠ w in 𝓝 w₀, φ (ψ w) = w :=
    (hψ.hasStrictFDerivAt hder one_ne_zero).eventually_left_inverse
  refine ⟨I, {w | ContDiffAt ℂ 1 φ (ψ w) ∧ φ (ψ w) = w},
    (hψ.continuousAt.eventually hφ).and hleft, fun R hR ↦ ?_⟩
  refine measure_mono_null (t := φ '' {z | ContDiffAt ℂ 1 φ z ∧ polyEval R z = 0}) ?_ ?_
  · rintro w ⟨⟨h1, h2⟩, h3⟩
    exact ⟨ψ w, ⟨h1, h3⟩, h2⟩
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun z hz ↦ ?_)
      (measure_mono_null (fun z hz ↦ hz.2) (volume_zeros hR))
    exact ((hz.1.differentiableAt one_ne_zero).restrictScalars ℝ).differentiableWithinAt

/-- If `X` has an immersed piece of dimension `n`, then some `n` of the coordinates are
algebraically independent on `X`. -/
theorem IsImmersedIn.exists_independent {X : Set (Cn m)} {W : Set (Cn n)} {F : Cn n → Cn m}
    (hF : IsImmersedIn X W F) (hW : W.Nonempty) :
    ∃ I : Fin n → Fin m, ∀ R : MvPolynomial (Fin n) ℂ,
      (∀ y ∈ X, polyEval R (coordMap I y) = 0) → R = 0 := by
  obtain ⟨w₀, hw₀⟩ := hW
  obtain ⟨I, U, hU, hI⟩ := hF.exists_coord hw₀
  refine ⟨I, fun R hR ↦ ?_⟩
  by_contra h0
  refine (Measure.measure_pos_of_mem_nhds volume (inter_mem hU (hF.isOpen.mem_nhds hw₀))).ne' ?_
  refine measure_mono_null (fun w hw ↦ ?_) (hI R h0)
  exact ⟨hw.1, hR _ (hF.mapsTo hw.2)⟩

/-- **Null sets in an immersed piece.** If any `n` coordinates are algebraically dependent on the
set `Z`, then the preimage of `Z` is a null set. -/
theorem IsImmersedIn.volume_eq_zero {X : Set (Cn m)} {W : Set (Cn n)} {F : Cn n → Cn m}
    (hF : IsImmersedIn X W F) {Z : Set (Cn m)}
    (hZ : ∀ I : Fin n → Fin m, ∃ R : MvPolynomial (Fin n) ℂ, R ≠ 0 ∧
      ∀ y ∈ Z, polyEval R (coordMap I y) = 0) : volume {w | w ∈ W ∧ F w ∈ Z} = 0 := by
  refine measure_null_of_locally_null _ fun w₀ hw₀ ↦ ?_
  obtain ⟨I, U, hU, hI⟩ := hF.exists_coord hw₀.1
  obtain ⟨R, hR, hRZ⟩ := hZ I
  refine ⟨U ∩ {w | w ∈ W ∧ F w ∈ Z}, inter_mem (mem_nhdsWithin_of_mem_nhds hU)
    self_mem_nhdsWithin, measure_mono_null (fun w hw ↦ ?_) (hI R hR)⟩
  exact ⟨hw.1, hRZ _ hw.2.2⟩

end Pluripotential
