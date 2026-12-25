/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Local
import Pluripotential.Envelope
import Pluripotential.Gram
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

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

/-- The zero set of a polynomial is a null set. -/
theorem volume_polyEval_eq_zero (hD : D ≠ 0) : volume {w : Cn n | polyEval D w = 0} = 0 :=
  (PiLp.volume_preserving_symm_measurableEquiv_toLp fun _ : Fin n ↦ ℂ).quasiMeasurePreserving
    |>.preimage_null (MvPolynomial.volume_setOfPred_eval_eq_zero D hD)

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

/-- The points of `X` near a point of a sheet are in the same sheet. -/
private theorem IsSheets.eventually_eq {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) {E : Type*} {l : Filter E} {G : E → Cn m} {y : Cn m}
    (hG : Tendsto G l (𝓝 y)) (hX : ∀ᶠ x in l, G x ∈ X) (hy : π y ∈ ball z r) {i : Fin d}
    (hi : σ i (π y) = y) : ∀ᶠ x in l, σ i (π (G x)) = G x := by
  obtain ⟨U, hU, he⟩ := (h.isHolChart i).exists_isOpen
  filter_upwards [hX, hG (hU.mem_nhds (he.subset ⟨_, hy, hi⟩).2)] with x hx hxU
  obtain ⟨w, hw, hwx⟩ := he.symm.subset ⟨hx, hxU⟩
  rw [← hwx, h.proj i w hw]

/-- The sections over two balls enumerate the same points. -/
private theorem IsSheets.sum_eq {z z' : Cn n} {r r' : ℝ} {σ σ' : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (h' : IsSheets X π D z' r' σ') {w : Cn n} (hw : w ∈ ball z r)
    (hw' : w ∈ ball z' r') (f : Cn m → ℝ≥0∞) : ∑ i, f (σ i w) = ∑ i, f (σ' i w) := by
  have H : ∀ i, ∃ j, σ' j w = σ i w := fun i ↦ by
    have := h'.surjective (σ i w) (h.mem i w hw) (by rwa [h.proj i w hw])
    rwa [h.proj i w hw] at this
  choose e he using H
  have hinj : Function.Injective e := fun i j hij ↦
    h.injective w hw (by simp only [← he, hij])
  exact Fintype.sum_bijective e (Finite.injective_iff_bijective.1 hinj) _ _ fun i ↦ by rw [he]

/-- The set where `D ≠ 0` is a countable union of balls with sections. -/
private theorem IsCover.exists_iUnion_ball (hX : IsCover X π D d) :
    ∃ (z : ℕ → Cn n) (r : ℕ → ℝ) (σ : ℕ → Fin d → Cn n → Cn m),
      (∀ l, IsSheets X π D (z l) (r l) (σ l)) ∧
        ⋃ l, ball (z l) (r l) = {w | polyEval D w ≠ 0} := by
  choose! r σ hσ using hX.exists_isSheets
  obtain ⟨S, hS, hSc, hSu⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := {w : Cn n | polyEval D w ≠ 0}) (f := fun w ↦ ball w (r w)) fun w hw ↦
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w (hσ w hw).pos)
  have hne : {w : Cn n | polyEval D w ≠ 0}.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h0
    have := volume_polyEval_eq_zero hX.ne_zero
    rw [show {w : Cn n | polyEval D w = 0} = univ by
      rw [← compl_empty, ← h0]; ext; simp] at this
    exact NeZero.ne _ this
  have hSne : S.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hSu hw)
    exact ⟨x, hx⟩
  obtain ⟨z, rfl⟩ := hSc.exists_eq_range hSne
  have hz : ∀ l, polyEval D (z l) ≠ 0 := fun l ↦ hS (mem_range_self l)
  refine ⟨z, fun l ↦ r (z l), fun l ↦ σ (z l), fun l ↦ hσ _ (hz l), Subset.antisymm ?_ ?_⟩
  · exact iUnion_subset fun l w hw ↦ (hσ _ (hz l)).ne_zero w hw
  · simpa using hSu

/-- The set where `D ≠ 0` is a countable union of disjoint Borel sets with sections. -/
private theorem IsCover.exists_iUnion_disjoint (hX : IsCover X π D d) :
    ∃ (z : ℕ → Cn n) (r : ℕ → ℝ) (σ : ℕ → Fin d → Cn n → Cn m) (A : ℕ → Set (Cn n)),
      (∀ l, IsSheets X π D (z l) (r l) (σ l)) ∧ (∀ l, MeasurableSet (A l)) ∧
        (∀ l, A l ⊆ ball (z l) (r l)) ∧ Pairwise (Function.onFun Disjoint A) ∧
          ⋃ l, A l = {w | polyEval D w ≠ 0} := by
  obtain ⟨z, r, σ, hσ, hU⟩ := hX.exists_iUnion_ball
  exact ⟨z, r, σ, disjointed fun l ↦ ball (z l) (r l), hσ,
    MeasurableSet.disjointed fun l ↦ measurableSet_ball, disjointed_subset _,
    disjoint_disjointed _, by rw [iUnion_disjointed, hU]⟩

theorem IsCover.measurableSet_goodPart (hX : IsCover X π D d) :
    MeasurableSet (goodPart X π D) :=
  hX.isClosed.measurableSet.inter
    ((isOpen_ne.preimage (continuous_polyEval D)).preimage π.continuous).measurableSet

/-- The sections have values in the good part. -/
theorem IsSheets.mem_goodPart {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (i : Fin d) {w : Cn n} (hw : w ∈ ball z r) :
    σ i w ∈ goodPart X π D :=
  ⟨h.mem i w hw, by rw [h.proj i w hw]; exact h.ne_zero w hw⟩

/-- The sections are measurable on the subsets of the ball. -/
theorem IsSheets.aemeasurable {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (i : Fin d) {A : Set (Cn n)} (hA : A ⊆ ball z r) :
    AEMeasurable (σ i) (volume.restrict A) :=
  ((h.differentiableOn i).continuousOn.aemeasurable measurableSet_ball).mono_set hA

/-- The sum over the sheets of a function that is cut off over the complement of `B`. -/
private theorem IsSheets.sum_indicator {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (B : Set (Cn n)) (f : Cn m → ℝ≥0∞) {w : Cn n} (hw : w ∈ ball z r) :
    ∑ i, (π ⁻¹' B).indicator f (σ i w) = B.indicator (fun w ↦ ∑ i, f (σ i w)) w := by
  by_cases hB : w ∈ B <;> simp [indicator, h.proj _ w hw, hB]

/-- The lift of Lebesgue measure exists. -/
theorem IsCover.exists_isLift (hX : IsCover X π D d) : ∃ lam, IsLift X π D d lam := by
  obtain ⟨z, r, σ, A, hσ, hA, hAb, hAd, hAU⟩ := hX.exists_iUnion_disjoint
  have key : ∀ f : Cn m → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂(Measure.sum fun l ↦ ∑ i, (volume.restrict (A l)).map (σ l i)) =
        ∑' l, ∫⁻ w in A l, ∑ i, f (σ l i w) := fun f hf ↦ by
    rw [lintegral_sum_measure]
    refine tsum_congr fun l ↦ ?_
    have hm := fun i ↦ (hσ l).aemeasurable i (hAb l)
    rw [lintegral_finsetSum_measure]
    exact (Finset.sum_congr rfl fun i _ ↦ lintegral_map' hf.aemeasurable (hm i)).trans
      (lintegral_finsetSum' _ fun i _ ↦ hf.comp_aemeasurable (hm i)).symm
  refine ⟨Measure.sum fun l ↦ ∑ i, (volume.restrict (A l)).map (σ l i), ?_, ?_⟩
  · have hG := hX.measurableSet_goodPart.compl
    rw [← lintegral_indicator_one hG, key _ (measurable_one.indicator hG), tsum_eq_zero_iff]
    refine fun l ↦ (setLIntegral_congr_fun (hA l) fun w hw ↦ ?_).trans lintegral_zero
    exact Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem
      (notMem_compl_iff.2 ((hσ l).mem_goodPart i (hAb l hw))) _
  · intro z' r' σ' h' f hf
    have hB : MeasurableSet (π ⁻¹' ball z' r') := (isOpen_ball.preimage π.continuous).measurableSet
    rw [← lintegral_indicator hB, key _ (hf.indicator hB)]
    have h1 : ∀ l, ∫⁻ w in A l, ∑ i, (π ⁻¹' ball z' r').indicator f (σ l i w) =
        ∫⁻ w in A l, (ball z' r').indicator (fun w ↦ ∑ i, f (σ' i w)) w := fun l ↦
      setLIntegral_congr_fun (hA l) fun w hw ↦ by
        rw [(hσ l).sum_indicator _ _ (hAb l hw)]
        by_cases hw' : w ∈ ball z' r'
        · simp only [indicator_of_mem hw', (hσ l).sum_eq h' (hAb l hw) hw' f]
        · simp only [indicator_of_notMem hw']
    simp_rw [h1]
    rw [← lintegral_iUnion hA hAd, lintegral_indicator measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, hAU,
      inter_eq_left.2 fun w hw ↦ h'.ne_zero w hw]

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

/-- The integral for the lift, over disjoint Borel sets with sections. -/
private theorem IsLift.lintegral_eq_tsum {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    {z : ℕ → Cn n} {r : ℕ → ℝ} {σ : ℕ → Fin d → Cn n → Cn m} {A : ℕ → Set (Cn n)}
    (hσ : ∀ l, IsSheets X π D (z l) (r l) (σ l)) (hA : ∀ l, MeasurableSet (A l))
    (hAb : ∀ l, A l ⊆ ball (z l) (r l)) (hAd : Pairwise (Function.onFun Disjoint A))
    (hAU : ⋃ l, A l = {w | polyEval D w ≠ 0}) {f : Cn m → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂lam = ∑' l, ∫⁻ w in A l, ∑ i, f (σ l i w) := by
  have hpA : ∀ l, MeasurableSet (π ⁻¹' A l) := fun l ↦ π.continuous.measurable (hA l)
  have h0 : lam (⋃ l, π ⁻¹' A l)ᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl.2 fun y hy ↦ ?_) hl.compl_eq_zero
    rw [← preimage_iUnion, hAU]
    exact hy.2
  rw [← Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h0 : ∀ᵐ y ∂lam, y ∈ ⋃ l, π ⁻¹' A l),
    lintegral_iUnion hpA fun i j hij ↦ (hAd hij).preimage π]
  refine tsum_congr fun l ↦ ?_
  have h1 := hl.setLIntegral_eq _ _ _ (hσ l) _ (hf.indicator (hpA l))
  rw [lintegral_indicator (hpA l), Measure.restrict_restrict (hpA l),
    inter_eq_left.2 (preimage_mono (hAb l))] at h1
  rw [h1, setLIntegral_congr_fun measurableSet_ball fun w hw ↦ (hσ l).sum_indicator (A l) f hw,
    lintegral_indicator (hA l), Measure.restrict_restrict (hA l), inter_eq_left.2 (hAb l)]

/-- The integral of a function of `π y`. -/
theorem IsLift.lintegral_comp_proj {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {f : Cn n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (π y) ∂lam = d * ∫⁻ w, f w := by
  obtain ⟨z, r, σ, A, hσ, hA, hAb, hAd, hAU⟩ := hX.exists_iUnion_disjoint
  rw [hl.lintegral_eq_tsum hσ hA hAb hAd hAU (f := fun y ↦ f (π y))
    (hf.comp π.continuous.measurable)]
  have h1 : ∀ l, ∫⁻ w in A l, ∑ i, f (π (σ l i w)) = d * ∫⁻ w in A l, f w := fun l ↦ by
    rw [← lintegral_const_mul _ hf]
    exact setLIntegral_congr_fun (hA l) fun w hw ↦ by simp [(hσ l).proj _ w (hAb l hw)]
  have h2 : volume {w : Cn n | polyEval D w ≠ 0}ᶜ = 0 := by
    simpa [compl_ofPred] using volume_polyEval_eq_zero hX.ne_zero
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hA hAd, hAU,
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h2)]

/-- A property that holds almost everywhere in all the sheets holds almost everywhere. -/
theorem IsLift.ae_of_ae_sheets {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {P : Cn m → Prop}
    (h : ∀ (z : Cn n) (r : ℝ) (σ : Fin d → Cn n → Cn m), IsSheets X π D z r σ →
      ∀ i, ∀ᵐ w ∂volume.restrict (ball z r), P (σ i w)) : ∀ᵐ y ∂lam, P y := by
  obtain ⟨z, r, σ, hσ, hU⟩ := hX.exists_iUnion_ball
  have hN : volume (⋃ l, ⋃ i, {w | ¬ (w ∈ ball (z l) (r l) → P (σ l i w))}) = 0 := by
    refine measure_iUnion_null fun l ↦ measure_iUnion_null fun i ↦ ?_
    exact ae_iff.1 ((ae_restrict_iff' measurableSet_ball).1 (h _ _ _ (hσ l) i))
  obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null hN
  have h1 : lam (π ⁻¹' N) = 0 := by
    have := hl.lintegral_comp_proj hX (measurable_one.indicator hNm)
    rw [lintegral_indicator_one hNm, hN0, mul_zero] at this
    rw [← lintegral_indicator_one (π.continuous.measurable hNm), ← this]
    rfl
  refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null hl.compl_eq_zero h1)
  by_contra hc
  rw [mem_union, not_or, notMem_compl_iff] at hc
  obtain ⟨l, hyl⟩ := mem_iUnion.1 (hU.superset hc.1.2)
  obtain ⟨i, hi⟩ := (hσ l).surjective y hc.1.1 hyl
  refine hc.2 (hNs (mem_iUnion₂.2 ⟨l, i, fun hP ↦ hy ?_⟩))
  have := hP hyl
  rwa [hi] at this

/-- The section in the definition of `liftDensity` is that of the sheet. -/
private theorem IsSheets.localSection_eventuallyEq {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (i : Fin d) {w : Cn n} (hw : w ∈ ball z r) :
    localSection X π (σ i w) =ᶠ[𝓝 w] σ i := by
  have hex : ∃ s : Cn n → Cn m, s (π (σ i w)) = σ i w ∧ ∃ ρ > 0,
      DifferentiableOn ℂ s (ball (π (σ i w)) ρ) ∧
        ∀ x ∈ ball (π (σ i w)) ρ, s x ∈ X ∧ π (s x) = x := by
    rw [h.proj i w hw]
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 isOpen_ball w hw
    exact ⟨σ i, rfl, ρ, hρ, (h.differentiableOn i).mono hb,
      fun x hx ↦ ⟨h.mem i x (hb hx), h.proj i x (hb hx)⟩⟩
  obtain ⟨h1, ρ, hρ, hd, hp⟩ := hex.choose_spec
  rw [← show localSection X π (σ i w) = hex.choose from dite_eq_left hex, h.proj i w hw] at *
  have hb := ball_mem_nhds w hρ
  have ht : Tendsto (localSection X π (σ i w)) (𝓝 w) (𝓝 (σ i w)) := by
    simpa only [ContinuousAt, h1] using (hd.differentiableAt hb).continuousAt
  filter_upwards [hb, h.eventually_eq ht (by filter_upwards [hb] with x hx using (hp x hx).1)
    (by rwa [h.proj i w hw]) (by rw [h.proj i w hw])] with x hx hx'
  rw [← hx', (hp x hx).2]

/-- The density in a sheet. -/
theorem IsSheets.liftDensity_eq {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (u : Cn m → ℝ) (i : Fin d) {w : Cn n} (hw : w ∈ ball z r) :
    liftDensity X π u (σ i w) = maDensity (fun x ↦ u (σ i x)) w := by
  rw [liftDensity, h.proj i w hw]
  exact maDensity_congr ((h.localSection_eventuallyEq i hw).fun_comp u)

/-- Each point of the good part is in a sheet. -/
theorem IsCover.exists_sheet (hX : IsCover X π D d) {y : Cn m} (hy : y ∈ goodPart X π D) :
    ∃ (r : ℝ) (σ : Fin d → Cn n → Cn m) (i : Fin d),
      IsSheets X π D (π y) r σ ∧ π y ∈ ball (π y) r ∧ σ i (π y) = y := by
  obtain ⟨r, σ, h⟩ := hX.exists_isSheets _ hy.2
  have hb := mem_ball_self (x := π y) h.pos
  obtain ⟨i, hi⟩ := h.surjective y hy.1 hb
  exact ⟨r, σ, i, h, hb, hi⟩

/-- The restriction to a sheet of a plurisubharmonic function. -/
theorem IsSheets.isSmoothPshOn {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (i : Fin d) {u : Cn m → ℝ} (hu : IsSmoothPsh u) :
    IsSmoothPshOn (fun w ↦ u (σ i w)) (ball z r) :=
  (hu.isSmoothPshOn univ).comp isOpen_univ isOpen_ball (h.differentiableOn i) (mapsTo_univ _ _)

theorem IsCover.liftDensity_nonneg (hX : IsCover X π D d) {u : Cn m → ℝ} (hu : IsSmoothPsh u)
    {y : Cn m} (hy : y ∈ goodPart X π D) : 0 ≤ liftDensity X π u y := by
  obtain ⟨r, σ, i, h, hb, hi⟩ := hX.exists_sheet hy
  rw [← hi, h.liftDensity_eq u i hb]
  have := (Complex.le_def.1 ((h.isSmoothPshOn i hu).posSemidef _ hb).det_nonneg).1
  exact mul_nonneg (by positivity) (by simpa using this)

/-- The Monge–Ampère density of a smooth function on an open set is continuous. -/
theorem continuousOn_maDensity {v : Cn n → ℝ} {W : Set (Cn n)} (hW : IsOpen W)
    (hv : ContDiffOn ℝ ∞ v W) : ContinuousOn (maDensity v) W := by
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) W :=
    ((hv.fderiv_of_isOpen (m := ∞) hW (by simp)).fderiv_of_isOpen (m := 0) hW
      (by simp)).continuousOn
  have h3 : ContinuousOn (complexHessian v) W := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    have h4 : ∀ a b : Cn n, ContinuousOn (fun z ↦ ((fderiv ℝ (fderiv ℝ v) z a b : ℝ) : ℂ)) W :=
      fun a b ↦ Complex.continuous_ofReal.comp_continuousOn
        ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)
    exact (((h4 _ _).add (h4 _ _)).add
      (continuousOn_const.mul ((h4 _ _).sub (h4 _ _)))).div_const _
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    ((continuous_id.matrix_det).comp_continuousOn h3))

theorem IsCover.continuousOn_liftDensity (hX : IsCover X π D d) {u : Cn m → ℝ}
    (hu : ContDiff ℝ ∞ u) : ContinuousOn (liftDensity X π u) (goodPart X π D) := by
  intro y hy
  obtain ⟨r, σ, i, h, hb, hi⟩ := hX.exists_sheet hy
  have hc : ContinuousOn (maDensity fun x ↦ u (σ i x)) (ball (π y) r) :=
    continuousOn_maDensity isOpen_ball (hu.comp_contDiffOn
      (((h.differentiableOn i).contDiffOn_of_finiteDimensional isOpen_ball).restrict_scalars ℝ))
  have h1 : ContinuousWithinAt (fun x ↦ maDensity (fun x ↦ u (σ i x)) (π x)) (goodPart X π D) y :=
    ((hc.continuousAt (isOpen_ball.mem_nhds hb)).comp (f := π)
      π.continuous.continuousAt).continuousWithinAt
  have he : ∀ x, σ i (π x) = x → π x ∈ ball (π y) r →
      liftDensity X π u x = maDensity (fun x ↦ u (σ i x)) (π x) := fun x hx hxb ↦ by
    conv_lhs => rw [← hx]
    exact h.liftDensity_eq u i hxb
  refine h1.congr_of_eventuallyEq ?_ (he y hi hb)
  filter_upwards [h.eventually_eq (l := 𝓝[goodPart X π D] y) (G := id)
    (tendsto_id.mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun x hx ↦ hx.1)
    hb hi, nhdsWithin_le_nhds (π.continuous.continuousAt (isOpen_ball.mem_nhds hb))]
    with x hx hxb using he x hx hxb

/-- The density increases if a plurisubharmonic function is added. -/
theorem IsCover.liftDensity_le_add (hX : IsCover X π D d) {u v : Cn m → ℝ} (hu : IsSmoothPsh u)
    (hv : IsSmoothPsh v) {y : Cn m} (hy : y ∈ goodPart X π D) :
    liftDensity X π u y ≤ liftDensity X π (fun x ↦ u x + v x) y := by
  obtain ⟨r, σ, i, h, hb, hi⟩ := hX.exists_sheet hy
  rw [← hi, h.liftDensity_eq u i hb, h.liftDensity_eq _ i hb]
  exact maDensity_le_maDensity_add isOpen_ball (h.isSmoothPshOn i hu) (h.isSmoothPshOn i hv) hb

/-- The growth of a polynomial. -/
private theorem exists_sq_norm_polyEval_le_exp (D : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ z : Cn n,
      ‖polyEval D z‖ ^ 2 ≤ Real.exp (D.totalDegree * logWeight z + C) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Cn n) 1).exists_bound_of_continuousOn
    (continuous_polyEval D).continuousOn
  have hM0 : 0 < max M 1 := by positivity
  refine ⟨Real.log (max M 1 ^ 2), fun z ↦ ?_⟩
  have he : ∀ w, ‖polyEval (((max M 1 : ℝ) : ℂ)⁻¹ • D) w‖ = (max M 1)⁻¹ * ‖polyEval D w‖ :=
    fun w ↦ by simp [polyEval, abs_of_pos hM0]
  have h1 := sq_norm_polyEval_le (p := ((max M 1 : ℝ) : ℂ)⁻¹ • D) (m := D.totalDegree) (a := 0)
    (B := 0) (MvPolynomial.totalDegree_smul_le _ _) one_pos (fun w hw ↦ by
      rw [he, mul_zero, Real.exp_zero]
      refine pow_le_one₀ (by positivity) ?_
      rw [inv_mul_le_one₀ hM0]
      exact (hM w hw).trans (le_max_left _ _)) z
  rw [he, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
  rw [Real.exp_add, Real.exp_log (by positivity), mul_comm]
  refine h1.trans ?_
  gcongr
  rw [zero_add, sub_zero, div_one, logWeight,
    show 2 * Real.log (max 1 ‖z‖) = Real.log (max 1 ‖z‖ ^ 2) by rw [Real.log_pow]; norm_cast]
  refine Real.log_le_log (by positivity) ?_
  rcases le_total ‖z‖ 1 with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg ‖z‖]
  · rw [max_eq_right h]; linarith

theorem exists_le_exhaustion (X : Set (Cn m)) (π : Cn m →L[ℂ] Cn n)
    (D : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ y ∈ goodPart X π D, logWeight y - C ≤ exhaustion π D y := by
  obtain ⟨C, hC⟩ := exists_sq_norm_polyEval_le_exp D
  refine ⟨D.totalDegree * Real.log (1 + ‖π‖ ^ 2) + C, fun y hy ↦ ?_⟩
  have h1 : Real.log (‖polyEval D (π y)‖ ^ 2) ≤ D.totalDegree * logWeight (π y) + C :=
    (Real.log_le_iff_le_exp (by have := norm_pos_iff.2 hy.2; positivity)).2 (hC _)
  have h2 : logWeight (π y) ≤ Real.log (1 + ‖π‖ ^ 2) + logWeight y := by
    rw [logWeight, logWeight, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (π.le_opNorm y) 2
    nlinarith [sq_nonneg ‖π‖, sq_nonneg ‖y‖]
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) D.totalDegree)
  rw [exhaustion]
  linarith

theorem IsCover.isCompact_exhaustion_le (hX : IsCover X π D d) (A : ℝ) :
    IsCompact {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A} := by
  obtain ⟨C, hC⟩ := exists_le_exhaustion X π D
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have he : {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A} = X ∩
        {y | Real.exp ((D.totalDegree + 1) * logWeight y - A) ≤ ‖polyEval D (π y)‖ ^ 2} := by
      ext y
      simp only [goodPart, exhaustion, mem_ofPred_eq, mem_inter_iff, and_assoc]
      refine and_congr_right fun _ ↦ ⟨fun ⟨h0, _⟩ ↦ ?_, fun h ↦ ?_⟩
      · rw [← Real.le_log_iff_exp_le (by have := norm_pos_iff.2 h0; positivity)]
        linarith
      · have h0 : polyEval D (π y) ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero, zero_pow two_ne_zero] at h
          exact h.not_gt (Real.exp_pos _)
        refine ⟨h0, ?_⟩
        rw [← Real.le_log_iff_exp_le (by have := norm_pos_iff.2 h0; positivity)] at h
        linarith
    rw [he]
    exact hX.isClosed.inter (isClosed_le
      (Real.continuous_exp.comp
        ((continuous_const.mul contDiff_logWeight.continuous).sub continuous_const))
      (((continuous_polyEval D).comp π.continuous).norm.pow 2))
  · refine isBounded_closedBall (x := (0 : Cn m)) (r := √(Real.exp (A + C))) |>.subset
      fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : logWeight y ≤ A + C := by linarith [hC y hy.1, hy.2]
    have h2 := (Real.log_le_iff_le_exp (by positivity)).1 h1
    linarith

/-- The values of a chart are in `X`. -/
private theorem IsHolChart.mem {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {w : Cn n} (hw : w ∈ W) : F w ∈ X := by
  obtain ⟨U, -, hU⟩ := hF.exists_isOpen
  exact (hU.subset (mem_image_of_mem F hw)).1

/-- The part of a sheet over a Borel set is a Borel set. -/
private theorem IsSheets.measurableSet_sheet {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (i : Fin d) {A : Set (Cn n)} (hA : MeasurableSet A)
    (hAb : A ⊆ ball z r) : MeasurableSet {y | π y ∈ A ∧ σ i (π y) = y} := by
  classical
  have ho : MeasurableSet (π ⁻¹' ball z r) := (isOpen_ball.preimage π.continuous).measurableSet
  have hc : ContinuousOn (fun y ↦ σ i (π y)) (π ⁻¹' ball z r) :=
    (h.differentiableOn i).continuousOn.comp π.continuous.continuousOn fun y hy ↦ hy
  have hm : Measurable ((π ⁻¹' ball z r).piecewise (fun y ↦ σ i (π y)) fun _ ↦ 0) :=
    hc.measurable_piecewise continuousOn_const ho
  convert (π.continuous.measurable hA).inter (measurableSet_eq_fun hm measurable_id) using 1
  ext y
  refine and_congr_right fun hy ↦ ?_
  rw [mem_ofPred_eq, piecewise_eq_of_mem _ _ _ (show y ∈ π ⁻¹' ball z r from hAb hy), id]

/-- Near a point where `D ∘ π ∘ F ≠ 0` the chart `F` is a section composed with `π ∘ F`. -/
private theorem IsHolChart.exists_sheet {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) (hX : IsCover X π D d) {w : Cn n} (hw : w ∈ W)
    (h0 : polyEval D (π (F w)) ≠ 0) :
    ∃ (r : ℝ) (σ : Fin d → Cn n → Cn m) (i : Fin d), IsSheets X π D (π (F w)) r σ ∧
      π (F w) ∈ ball (π (F w)) r ∧ σ i (π (F w)) = F w ∧ F =ᶠ[𝓝 w] fun x ↦ σ i (π (F x)) := by
  obtain ⟨r, σ, i, hσ, hb, hi⟩ := hX.exists_sheet (y := F w) ⟨hF.mem hw, h0⟩
  have hc := (hF.differentiableOn.differentiableAt (hF.isOpen.mem_nhds hw)).continuousAt
  refine ⟨r, σ, i, hσ, hb, hi, ?_⟩
  filter_upwards [hσ.eventually_eq hc
    (by filter_upwards [hF.isOpen.mem_nhds hw] with x hx using hF.mem hx) hb hi] with x hx
  exact hx.symm

/-- The map `π ∘ F` of a chart is a local biholomorphic map where `D ∘ π ∘ F ≠ 0`. -/
private theorem IsHolChart.det_ne_zero {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) (hX : IsCover X π D d) {w : Cn n} (hw : w ∈ W)
    (h0 : polyEval D (π (F w)) ≠ 0) :
    LinearMap.det (fderiv ℂ (fun x ↦ π (F x)) w : Cn n →ₗ[ℂ] Cn n) ≠ 0 := by
  obtain ⟨r, σ, i, hσ, hb, -, he⟩ := hF.exists_sheet hX hw h0
  have hT : DifferentiableAt ℂ (fun x ↦ π (F x)) w := π.differentiableAt.comp w
    (hF.differentiableOn.differentiableAt (hF.isOpen.mem_nhds hw))
  have hs := (hσ.differentiableOn i).differentiableAt (isOpen_ball.mem_nhds hb)
  have h1 : fderiv ℂ F w = (fderiv ℂ (σ i) (π (F w))).comp (fderiv ℂ (fun x ↦ π (F x)) w) :=
    he.fderiv_eq.trans (hs.hasFDerivAt.comp w hT.hasFDerivAt).fderiv
  have h2 : Function.Injective (fderiv ℂ (fun x ↦ π (F x)) w) := fun a b hab ↦
    hF.injective_fderiv w hw (by rw [h1]; simp [hab])
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot]
  exact LinearMap.ker_eq_bot.2 h2

/-- The density in a chart and the density of the lift. -/
private theorem IsHolChart.maDensity_comp {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) (hX : IsCover X π D d) {u : Cn m → ℝ} (hu : ContDiff ℝ ∞ u)
    {w : Cn n} (hw : w ∈ W) (h0 : polyEval D (π (F w)) ≠ 0) :
    maDensity (fun x ↦ u (F x)) w =
      ‖LinearMap.det (fderiv ℂ (fun x ↦ π (F x)) w : Cn n →ₗ[ℂ] Cn n)‖ ^ 2 *
        liftDensity X π u (F w) := by
  obtain ⟨r, σ, i, hσ, hb, hi, he⟩ := hF.exists_sheet hX hw h0
  have hT : AnalyticAt ℂ (fun x ↦ π (F x)) w :=
    (π.differentiable.comp_differentiableOn hF.differentiableOn).analyticAt_of_finiteDimensional
      (hF.isOpen.mem_nhds hw)
  have hs : ContDiffAt ℝ 2 (fun x ↦ u (σ i x)) (π (F w)) :=
    (hu.of_le (by norm_cast)).contDiffAt.comp _
      (((hσ.differentiableOn i).analyticAt_of_finiteDimensional
        (isOpen_ball.mem_nhds hb)).contDiffAt.restrict_scalars ℝ)
  conv_rhs => rw [← hi]
  rw [hσ.liftDensity_eq u i hb, ← Pluripotential.maDensity_comp hs hT]
  exact maDensity_congr (he.fun_comp u)

/-- In a chart `D ∘ π ∘ F ≠ 0` almost everywhere. -/
private theorem IsHolChart.ae_ne_zero {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) (hX : IsCover X π D d) :
    ∀ᵐ w ∂volume.restrict W, polyEval D (π (F w)) ≠ 0 := by
  rw [ae_restrict_iff' hF.isOpen.measurableSet, ae_iff]
  convert hX.volume_eq_zero W F h hF using 3 with w
  simp

/-- The change of variables `π ∘ F` on a piece of a chart that is in one sheet. -/
private theorem IsHolChart.setLIntegral_piece_le {W : Set (Cn n)} {F : Cn n → Cn m}
    {h : Cn m → Cn n} (hF : IsHolChart X W F h) {s : Cn n → Cn m} {A V : Set (Cn n)}
    (hV : MeasurableSet V) (hVW : V ⊆ W) (hVA : ∀ w ∈ V, π (F w) ∈ A)
    (hs : ∀ w ∈ V, s (π (F w)) = F w) (g : Cn m → ℝ≥0∞) :
    ∫⁻ w in V, g (F w) * ENNReal.ofReal
      (‖LinearMap.det (fderiv ℂ (fun x ↦ π (F x)) w : Cn n →ₗ[ℂ] Cn n)‖ ^ 2) ≤
        ∫⁻ x in A, g (s x) := by
  have hd : ∀ w ∈ V, HasFDerivWithinAt (fun x ↦ π (F x))
      ((fderiv ℂ (fun x ↦ π (F x)) w).restrictScalars ℝ) V w := fun w hw ↦
    ((π.differentiableAt.comp w (hF.differentiableOn.differentiableAt
      (hF.isOpen.mem_nhds (hVW hw)))).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : InjOn (fun x ↦ π (F x)) V := fun a ha b hb hab ↦ by
    rw [← hF.leftInvOn a (hVW ha), ← hF.leftInvOn b (hVW hb), ← hs a ha, ← hs b hb]
    exact congrArg (fun x ↦ h (s x)) hab
  have hdet : ∀ L : Cn n →L[ℂ] Cn n,
      (L.restrictScalars ℝ).det = ‖LinearMap.det (L : Cn n →ₗ[ℂ] Cn n)‖ ^ 2 := fun L ↦ by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
      LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  refine le_trans (le_of_eq ?_) (lintegral_mono_set (image_subset_iff.2 hVA))
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hV hd hinj]
  refine setLIntegral_congr_fun hV fun w hw ↦ ?_
  simp only [hdet, abs_of_nonneg (sq_nonneg ‖_‖), hs w hw]
  exact mul_comm _ _

/-- The integral in a chart, with the Jacobian of `π ∘ F`, is at most the integral for the lift. -/
private theorem IsLift.setLIntegral_comp_chart_le {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {g : Cn m → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in W, g (F w) * ENNReal.ofReal
      (‖LinearMap.det (fderiv ℂ (fun x ↦ π (F x)) w : Cn n →ₗ[ℂ] Cn n)‖ ^ 2) ≤
        ∫⁻ y, g y ∂lam := by
  obtain ⟨z, r, σ, A, hσ, hA, hAb, hAd, hAU⟩ := hX.exists_iUnion_disjoint
  have hW := hF.isOpen.measurableSet
  set V : ℕ → Fin d → Set (Cn n) := fun l i ↦
    {w | w ∈ W ∧ π (F w) ∈ A l ∧ σ l i (π (F w)) = F w} with hVdef
  have hFm : Measurable (W.domRestrict F) :=
    hF.differentiableOn.continuousOn.domRestrict.measurable
  have hV : ∀ l i, MeasurableSet (V l i) := fun l i ↦ by
    convert hW.subtype_image (hFm ((hσ l).measurableSet_sheet i (hA l) (hAb l))) using 1
    ext w
    simp only [hVdef, mem_ofPred_eq, mem_image, mem_preimage, domRestrict_apply, Subtype.exists,
      exists_and_right, exists_eq_right, exists_prop]
    tauto
  have hcov : W ⊆ {w | w ∈ W ∧ polyEval D (π (F w)) = 0} ∪ ⋃ l, ⋃ i, V l i := fun w hw ↦ by
    by_cases h0 : polyEval D (π (F w)) = 0
    · exact Or.inl ⟨hw, h0⟩
    · obtain ⟨l, hlw⟩ := mem_iUnion.1 (hAU.superset h0)
      obtain ⟨i, hi⟩ := (hσ l).surjective (F w) (hF.mem hw) (hAb l hlw)
      exact Or.inr (mem_iUnion₂.2 ⟨l, i, hw, hlw, hi⟩)
  refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [setLIntegral_measure_zero _ _ (hX.volume_eq_zero W F h hF), zero_add,
    hl.lintegral_eq_tsum hσ hA hAb hAd hAU hg]
  refine (lintegral_iUnion_le _ _).trans (tsum_le_tsum fun l ↦ ?_)
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [tsum_fintype]
  refine le_trans ?_ (lintegral_finsetSum' _ fun i _ ↦
    hg.comp_aemeasurable ((hσ l).aemeasurable i (hAb l))).ge
  exact Finset.sum_le_sum fun i _ ↦ hF.setLIntegral_piece_le (hV l i) (fun w hw ↦ hw.1)
    (fun w hw ↦ hw.2.1) (fun w hw ↦ hw.2.2) g

/-- A null set of the lift is a null set in every regular chart. -/
theorem IsLift.ae_comp_chart {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {P : Cn m → Prop} (hP : ∀ᵐ y ∂lam, P y) :
    ∀ᵐ w ∂volume.restrict W, P (F w) := by
  obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hW := hF.isOpen.measurableSet
  have hg : Measurable (N.indicator (1 : Cn m → ℝ≥0∞)) := measurable_one.indicator hNm
  have h1 := hl.setLIntegral_comp_chart_le hX hF hg
  rw [lintegral_indicator_one hNm, hN0, nonpos_iff_eq_zero, lintegral_eq_zero_iff'] at h1
  · filter_upwards [h1, hF.ae_ne_zero hX, ae_restrict_mem hW] with w hw hw0 hwW
    by_contra hc
    have hd := norm_pos_iff.2 (hF.det_ne_zero hX hwW hw0)
    have hN : F w ∈ N := hNs hc
    simp only [indicator_of_mem hN, Pi.one_apply, one_mul, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at hw
    exact hw.not_gt (by positivity)
  · refine (hg.comp_aemeasurable (hF.differentiableOn.continuousOn.aemeasurable hW)).mul ?_
    exact ((ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fderiv ℂ fun x ↦ π (F x))).norm.pow_const 2).ennreal_ofReal.aemeasurable

/-- The Monge–Ampère mass in a regular chart is at most the mass on the good part of the image. -/
theorem IsLift.setLIntegral_maDensity_comp_le {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) {W : Set (Cn n)} {F : Cn n → Cn m} {h : Cn m → Cn n}
    (hF : IsHolChart X W F h) {u : Cn m → ℝ} (hu : IsSmoothPsh u) {g : Cn m → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ w in W, g (F w) * ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w) ≤
      ∫⁻ y, g y * ENNReal.ofReal (liftDensity X π u y) ∂lam := by
  classical
  set L : Cn m → ℝ := (goodPart X π D).piecewise (liftDensity X π u) fun _ ↦ 0 with hL
  have hLm : Measurable L := (hX.continuousOn_liftDensity hu.contDiff).measurable_piecewise
    continuousOn_const hX.measurableSet_goodPart
  have hW := hF.isOpen.measurableSet
  calc ∫⁻ w in W, g (F w) * ENNReal.ofReal (maDensity (fun x ↦ u (F x)) w)
      = ∫⁻ w in W, g (F w) * ENNReal.ofReal (L (F w)) * ENNReal.ofReal
          (‖LinearMap.det (fderiv ℂ (fun x ↦ π (F x)) w : Cn n →ₗ[ℂ] Cn n)‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF.ae_ne_zero hX, ae_restrict_mem hW] with w hw0 hwW
        rw [hF.maDensity_comp hX hu.contDiff hwW hw0, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc,
          hL, piecewise_eq_of_mem _ _ _ (show F w ∈ goodPart X π D from ⟨hF.mem hwW, hw0⟩)]
        congr 1
        exact mul_comm _ _
    _ ≤ ∫⁻ y, g y * ENNReal.ofReal (L y) ∂lam :=
        hl.setLIntegral_comp_chart_le hX hF (hg.mul hLm.ennreal_ofReal)
    _ ≤ ∫⁻ y, g y * ENNReal.ofReal (liftDensity X π u y) ∂lam := by
        refine lintegral_mono fun y ↦ mul_le_mul_right ?_ _
        by_cases hy : y ∈ goodPart X π D
        · rw [hL, piecewise_eq_of_mem _ _ _ hy]
        · rw [hL, piecewise_eq_of_notMem _ _ _ hy, ENNReal.ofReal_zero]
          exact zero_le

end Pluripotential
