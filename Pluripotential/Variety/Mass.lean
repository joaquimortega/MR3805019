/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Pluripotential.Variety.Cover
public import Pluripotential.Envelope
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Pluripotential.Gram
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The total Monge–Ampère mass on a branched covering

A smooth plurisubharmonic function on `ℂᵐ` with the growth `L log (1 + ‖z‖²)` has Monge–Ampère mass
at most `d Lⁿ` on a covering with `d` sheets (`IsCover.integral_liftDensity_le`). See
`blueprint/M18_Varieties.md`, section 6.2.

* Integration by parts: two functions that are equal on the good part outside a compact subset have
  the same mass (`IsCover.integral_liftDensity_sub_eq_zero`). A partition of unity on `ℂᵐ` divides
  the difference into pieces, each in one sheet; the pieces are moved one after the other, and for
  each of them this is the theorem in `ℂⁿ` (`integral_det_sub_eq_zero`).
* Gluing: the regularized maximum of `a log (1 + ‖π y‖²)`, `a = L + η (deg D + 1)`, and
  `u + η log |D ∘ π|² + T` is equal to the first function near the ends of the good part, and to the
  second one, which has the density of `u`, on a given compact subset if `T` is large
  (`IsCover.setIntegral_liftDensity_le`). The mass of the first function is `d aⁿ`; then `η → 0`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

public section

namespace Pluripotential

variable {m n : ℕ}

variable {X : Set (Cn m)} {π : Cn m →L[ℂ] Cn n} {D : MvPolynomial (Fin n) ℂ} {d : ℕ}

/-- A polynomial is analytic on `ℂⁿ`. -/
private theorem analyticAt_polyEval (p : MvPolynomial (Fin n) ℂ) (z : Cn n) :
    AnalyticAt ℂ (polyEval p) z :=
  AnalyticAt.aeval_mvPolynomial
    (fun i ↦ (EuclideanSpace.proj (𝕜 := ℂ) i : Cn n →L[ℂ] ℂ).analyticAt z) p

/-! ### Integration by parts in one sheet -/

/-- A cut-off that is `1` near a compact subset of a ball; its product with a smooth function on the
ball is smooth on `ℂⁿ`. -/
private theorem exists_cutoff {z : Cn n} {r : ℝ} {K : Set (Cn n)} (hK : IsCompact K)
    (hKr : K ⊆ ball z r) : ∃ χ : Cn n → ℝ, (∀ w ∈ K, χ =ᶠ[𝓝 w] 1) ∧ (∀ w ∉ ball z r, χ w = 0) ∧
      ∀ a : Cn n → ℝ, ContDiffOn ℝ ∞ a (ball z r) → ContDiff ℝ ∞ fun w ↦ χ w * a w := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨0, fun w hw ↦ ?_, fun _ _ ↦ rfl, fun a _ ↦ ?_⟩
    · simpa [ball_eq_empty.2 hr] using hKr hw
    · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : Cn n ↦ (0 : ℝ))
  obtain ⟨r', hr', hKr'⟩ := exists_lt_subset_ball hK.isClosed hKr
  let b : ContDiffBump z := ⟨max r' (r / 2), (max r' (r / 2) + r) / 2, by positivity, by
    have : max r' (r / 2) < r := max_lt hr' (by linarith)
    linarith⟩
  have hbr : b.rOut < r := by
    have : max r' (r / 2) < r := max_lt hr' (by linarith)
    change (max r' (r / 2) + r) / 2 < r
    linarith
  have hsub : closedBall z b.rOut ⊆ ball z r := closedBall_subset_ball hbr
  refine ⟨b, fun w hw ↦ b.eventuallyEq_one_of_mem_ball
    (ball_subset_ball (le_max_left _ _) (hKr' hw)), fun w hw ↦ ?_, fun a ha ↦ ?_⟩
  · refine b.zero_of_le_dist (not_lt.1 fun h ↦ hw (hsub (mem_closedBall.2 h.le)))
  · refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
    by_cases hw : w ∈ ball z r
    · exact b.contDiff.contDiffAt.mul (ha.contDiffAt (isOpen_ball.mem_nhds hw))
    · have h0 : (fun w ↦ b w * a w) =ᶠ[𝓝 w] fun _ ↦ 0 := by
        have : w ∉ tsupport b := by
          rw [b.tsupport_eq]
          exact fun h ↦ hw (hsub h)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with x hx
        simp [hx]
      exact contDiffAt_const.congr_of_eventuallyEq h0

/-- Two smooth functions on a ball that are equal outside a compact subset have the same
Monge–Ampère mass on it. -/
private theorem setIntegral_maDensity_sub_eq_zero {z : Cn n} {r : ℝ} {K : Set (Cn n)}
    (hK : IsCompact K) (hKr : K ⊆ ball z r) {a b : Cn n → ℝ} (ha : ContDiffOn ℝ ∞ a (ball z r))
    (hb : ContDiffOn ℝ ∞ b (ball z r)) (hab : ∀ w ∈ ball z r, w ∉ K → a w = b w) :
    IntegrableOn (fun w ↦ maDensity a w - maDensity b w) K ∧
      ∫ w in K, (maDensity a w - maDensity b w) = 0 := by
  obtain ⟨χ, h1, h0, hs⟩ := exists_cutoff hK hKr
  set u : Cn n → ℝ := fun w ↦ χ w * a w with hu
  set v : Cn n → ℝ := fun w ↦ χ w * b w with hv
  have huv : ∀ w ∉ K, u w = v w := fun w hw ↦ by
    by_cases hwr : w ∈ ball z r
    · simp only [hu, hv, hab w hwr hw]
    · simp only [hu, hv, h0 w hwr, zero_mul]
  have hc : HasCompactSupport fun w ↦ u w - v w :=
    HasCompactSupport.intro hK fun w hw ↦ sub_eq_zero.2 (huv w hw)
  have key := integral_det_sub_eq_zero (hs a ha) (hs b hb) hc
  have e (c : Cn n → ℝ) {w : Cn n} (hw : w ∈ K) : (fun w ↦ χ w * c w) =ᶠ[𝓝 w] c := by
    filter_upwards [h1 w hw] with x hx
    simp [hx]
  have hout : ∀ w ∉ K, (complexHessian u w).det - (complexHessian v w).det = 0 := fun w hw ↦ by
    have e : u =ᶠ[𝓝 w] v := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with x hx using huv x hx
    rw [complexHessian_congr e, sub_self]
  have hcont : Continuous fun w ↦ (complexHessian u w).det - (complexHessian v w).det :=
    (contDiff_det_complexHessian (hs a ha)).continuous.sub
      (contDiff_det_complexHessian (hs b hb)).continuous
  have hi : IntegrableOn (fun w ↦ (complexHessian u w).det - (complexHessian v w).det) K :=
    hcont.continuousOn.integrableOn_compact hK
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout] at key
  have hre : EqOn (fun w ↦ maDensity a w - maDensity b w) (fun w ↦ n.factorial / Real.pi ^ n *
      RCLike.re ((complexHessian u w).det - (complexHessian v w).det)) K := fun w hw ↦ by
    simp only [maDensity, hu, hv, complexHessian_congr (e a hw), complexHessian_congr (e b hw),
      map_sub, RCLike.re_eq_complex_re]
    ring
  refine ⟨IntegrableOn.congr_fun (hi.re.const_mul _) hre.symm hK.measurableSet, ?_⟩
  rw [setIntegral_congr_fun hK.measurableSet hre, integral_const_mul, integral_re hi, key]
  simp

/-- Over a compact part of one sheet, the image of the lift under `π` is Lebesgue measure. -/
private theorem IsLift.map_restrict_eq {lam : Measure (Cn m)} (hl : IsLift X π D d lam) {z : Cn n}
    {r : ℝ} {σ : Fin d → Cn n → Cn m} (h : IsSheets X π D z r σ) (i : Fin d) {C : Set (Cn m)}
    (hC : IsCompact C) (hCs : C ⊆ σ i '' ball z r) :
    (lam.restrict C).map π = volume.restrict (π '' C) := by
  have hCb : C ⊆ π ⁻¹' ball z r := fun y hy ↦ by
    obtain ⟨w, hw, rfl⟩ := hCs hy
    rwa [mem_preimage, h.proj i w hw]
  have hmem : ∀ w ∈ ball z r, (w ∈ π '' C ↔ σ i w ∈ C) := fun w hw ↦ by
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hCs hy
      rwa [h.proj i x hx]
    · exact fun hy ↦ ⟨_, hy, h.proj i w hw⟩
  have hK : IsCompact (π '' C) := hC.image π.continuous
  refine Measure.ext fun S hS ↦ ?_
  have hSm : MeasurableSet (π ⁻¹' S ∩ C) := (π.continuous.measurable hS).inter hC.measurableSet
  rw [Measure.map_apply π.continuous.measurable hS,
    Measure.restrict_apply (π.continuous.measurable hS), Measure.restrict_apply hS]
  have key := hl.setLIntegral_eq z r σ h _ ((measurable_const (a := (1 : ℝ≥0∞))).indicator hSm)
  rw [lintegral_indicator_const hSm, one_mul, Measure.restrict_apply hSm,
    inter_eq_left.2 (inter_subset_right.trans hCb)] at key
  have hsup : Function.support ((S ∩ π '' C).indicator fun _ ↦ (1 : ℝ≥0∞)) ⊆ ball z r :=
    support_indicator_subset.trans (inter_subset_right.trans (image_subset_iff.2 hCb))
  rw [key, ← one_mul (volume _), ← lintegral_indicator_const (hS.inter hK.measurableSet),
    ← setLIntegral_eq_of_support_subset hsup]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  rw [Finset.sum_eq_single i]
  · have : σ i w ∈ π ⁻¹' S ∩ C ↔ w ∈ S ∩ π '' C := by
      rw [mem_inter_iff, mem_preimage, h.proj i w hw, mem_inter_iff, hmem w hw]
    by_cases hS' : σ i w ∈ π ⁻¹' S ∩ C
    · rw [indicator_of_mem hS', indicator_of_mem (this.1 hS')]
    · rw [indicator_of_notMem hS', indicator_of_notMem fun h' ↦ hS' (this.2 h')]
  · intro j _ hj
    refine indicator_of_notMem (fun hy ↦ hj ?_) _
    obtain ⟨x, hx, he⟩ := hCs hy.2
    have hxw : x = w := by rw [← h.proj i x hx, he, h.proj j w hw]
    rw [hxw] at he
    exact (h.injective w hw he).symm
  · simp

/-! ### Densities in the sheets -/

/-- Almost every point is in the good part. -/
theorem IsLift.ae_mem_goodPart {lam : Measure (Cn m)} (hl : IsLift X π D d lam) :
    ∀ᵐ y ∂lam, y ∈ goodPart X π D :=
  ae_iff.2 hl.compl_eq_zero

/-- The density at `y` depends only on the values on the good part near `y`. -/
theorem IsCover.liftDensity_congr (hX : IsCover X π D d) {a b : Cn m → ℝ} {y : Cn m}
    (hy : y ∈ goodPart X π D) (hab : ∀ᶠ x in 𝓝 y, x ∈ goodPart X π D → a x = b x) :
    liftDensity X π a y = liftDensity X π b y := by
  obtain ⟨r, σ, i, h, h0, hi⟩ := hX.exists_sheet hy
  have hc : ContinuousAt (σ i) (π y) :=
    (h.differentiableOn i).continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
  rw [← hi, h.liftDensity_eq a i h0, h.liftDensity_eq b i h0]
  refine maDensity_congr ?_
  rw [ContinuousAt, hi] at hc
  filter_upwards [hc.eventually hab, isOpen_ball.mem_nhds h0] with w hw hwb
  exact hw (h.mem_goodPart i hwb)

/-- The sections are smooth, and a function smooth where `D ∘ π` does not vanish is smooth in the
sheets. -/
private theorem IsSheets.contDiffOn_comp {z : Cn n} {r : ℝ} {σ : Fin d → Cn n → Cn m}
    (h : IsSheets X π D z r σ) (i : Fin d) {a : Cn m → ℝ}
    (ha : ContDiffOn ℝ ∞ a {y | polyEval D (π y) ≠ 0}) :
    ContDiffOn ℝ ∞ (fun w ↦ a (σ i w)) (ball z r) :=
  ha.comp (((h.differentiableOn i).contDiffOn_of_finiteDimensional isOpen_ball).restrict_scalars ℝ)
    fun _ hw ↦ (h.mem_goodPart i hw).2

/-- **Integration by parts in one sheet.** If two functions differ only on a compact part of one
sheet, then their Monge–Ampère masses are equal. -/
private theorem IsCover.integral_liftDensity_sub_of_sheet (hX : IsCover X π D d)
    {lam : Measure (Cn m)} (hl : IsLift X π D d lam) {z : Cn n} {r : ℝ}
    {σ : Fin d → Cn n → Cn m} (h : IsSheets X π D z r σ) (i : Fin d) {C : Set (Cn m)}
    (hC : IsCompact C) (hCs : C ⊆ σ i '' ball z r) {a b : Cn m → ℝ}
    (ha : ContDiffOn ℝ ∞ a {y | polyEval D (π y) ≠ 0})
    (hb : ContDiffOn ℝ ∞ b {y | polyEval D (π y) ≠ 0})
    (hab : ∀ y ∈ goodPart X π D, y ∉ C → a y = b y) :
    Integrable (fun y ↦ liftDensity X π a y - liftDensity X π b y) lam ∧
      ∫ y, (liftDensity X π a y - liftDensity X π b y) ∂lam = 0 := by
  have hπ := π.continuous.measurable
  have hKb : π '' C ⊆ ball z r := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hCs hy
    rwa [h.proj i w hw]
  obtain ⟨hi, h0⟩ := setIntegral_maDensity_sub_eq_zero (hC.image π.continuous) hKb
    (h.contDiffOn_comp i ha) (h.contDiffOn_comp i hb) fun w hw hwC ↦
      hab _ (h.mem_goodPart i hw) fun hy ↦ hwC ⟨_, hy, h.proj i w hw⟩
  set F : Cn n → ℝ := fun w ↦ maDensity (fun x ↦ a (σ i x)) w - maDensity (fun x ↦ b (σ i x)) w
  have hin : EqOn (fun y ↦ liftDensity X π a y - liftDensity X π b y) (fun y ↦ F (π y)) C := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hCs hy
    simp only [F, h.liftDensity_eq _ i hw, h.proj i w hw]
  have hout : ∀ᵐ y ∂lam, y ∉ C → liftDensity X π a y - liftDensity X π b y = 0 := by
    filter_upwards [hl.ae_mem_goodPart] with y hy hyC
    refine sub_eq_zero.2 (hX.liftDensity_congr hy ?_)
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hyC] with x hx hxg using hab x hxg hx
  rw [IntegrableOn, ← hl.map_restrict_eq h i hC hCs] at hi
  rw [← hl.map_restrict_eq h i hC hCs, integral_map hπ.aemeasurable hi.1] at h0
  have hiC : IntegrableOn (fun y ↦ liftDensity X π a y - liftDensity X π b y) C lam :=
    IntegrableOn.congr_fun (hi.comp_measurable hπ) hin.symm hC.measurableSet
  refine ⟨hiC.integrable_of_ae_notMem_eq_zero hout, ?_⟩
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hout,
    setIntegral_congr_fun hC.measurableSet hin, h0]

/-! ### Integration by parts on the covering -/

/-- Integration by parts near a point of the good part: the mass does not change if a function is
modified in a small ball. -/
private theorem IsCover.exists_integral_liftDensity_sub (hX : IsCover X π D d)
    {lam : Measure (Cn m)} (hl : IsLift X π D d lam) {y : Cn m} (hy : y ∈ goodPart X π D) :
    ∃ δ > 0, ∀ a b : Cn m → ℝ, ContDiffOn ℝ ∞ a {y | polyEval D (π y) ≠ 0} →
      ContDiffOn ℝ ∞ b {y | polyEval D (π y) ≠ 0} →
      (∀ x ∈ goodPart X π D, x ∉ closedBall y δ → a x = b x) →
      Integrable (fun x ↦ liftDensity X π a x - liftDensity X π b x) lam ∧
        ∫ x, (liftDensity X π a x - liftDensity X π b x) ∂lam = 0 := by
  obtain ⟨r, σ, i, h, h0, hi⟩ := hX.exists_sheet hy
  obtain ⟨U, hU, hUs⟩ := (h.isHolChart i).exists_isOpen
  have hyU : y ∈ X ∩ U := hUs ▸ ⟨π y, h0, hi⟩
  obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hyU.2)
  refine ⟨δ, hδ, fun a b ha hb hab ↦ ?_⟩
  refine hX.integral_liftDensity_sub_of_sheet hl h i
    ((isCompact_closedBall y δ).inter_left hX.isClosed) ?_ ha hb fun x hx hxC ↦
      hab x hx fun hxb ↦ hxC ⟨hx.1, hxb⟩
  rw [hUs]
  exact inter_subset_inter_right X hδU

/-- **Integration by parts on the covering.** Two functions that are equal on the good part outside
a compact subset have the same Monge–Ampère mass: move the difference in small pieces, each in one
sheet. -/
private theorem IsCover.integral_liftDensity_sub_eq_zero (hX : IsCover X π D d)
    {lam : Measure (Cn m)} (hl : IsLift X π D d lam) {K : Set (Cn m)} (hK : IsCompact K)
    (hKg : K ⊆ goodPart X π D) {a b : Cn m → ℝ}
    (ha : ContDiffOn ℝ ∞ a {y | polyEval D (π y) ≠ 0})
    (hb : ContDiffOn ℝ ∞ b {y | polyEval D (π y) ≠ 0})
    (hab : ∀ y ∈ goodPart X π D, y ∉ K → a y = b y) :
    Integrable (fun y ↦ liftDensity X π a y - liftDensity X π b y) lam ∧
      ∫ y, (liftDensity X π a y - liftDensity X π b y) ∂lam = 0 := by
  choose! δ hδ hδi using fun y (hy : y ∈ K) ↦ hX.exists_integral_liftDensity_sub hl (hKg hy)
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun y ↦ ball y (δ y)) fun y hy ↦
    ball_mem_nhds y (hδ y hy)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (Cn m))
    hK.isClosed (fun y : t ↦ ball (y : Cn m) (δ y)) (fun _ ↦ isOpen_ball) fun y hy ↦ by
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hKt hy)
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩
  have hρs (l : t) : ContDiff ℝ ∞ (ρ l) := (ρ l).contMDiff.contDiff
  set f : Finset t → Cn m → ℝ := fun S y ↦ b y + ∑ l ∈ S, ρ l y * (a y - b y) with hf
  have hfs (S : Finset t) : ContDiffOn ℝ ∞ (f S) {y | polyEval D (π y) ≠ 0} :=
    hb.add (ContDiffOn.sum fun l _ ↦ (hρs l).contDiffOn.mul (ha.sub hb))
  have key (S : Finset t) :
      Integrable (fun y ↦ liftDensity X π (f S) y - liftDensity X π b y) lam ∧
        ∫ y, (liftDensity X π (f S) y - liftDensity X π b y) ∂lam = 0 := by
    induction S using Finset.induction_on with
    | empty => simp [hf]
    | insert l S hl' ih =>
      have h1 := hδi l (htK l l.property) (f (insert l S)) (f S) (hfs _) (hfs _) fun x _ hx ↦ by
        have : ρ l x = 0 := image_eq_zero_of_notMem_tsupport fun hx' ↦
          hx (ball_subset_closedBall (hρ l hx'))
        simp only [hf, Finset.sum_insert hl', this, zero_mul, zero_add]
      have e : (fun y ↦ liftDensity X π (f (insert l S)) y - liftDensity X π b y) = fun y ↦
          (liftDensity X π (f (insert l S)) y - liftDensity X π (f S) y) +
            (liftDensity X π (f S) y - liftDensity X π b y) := by
        funext y
        ring
      rw [e]
      exact ⟨h1.1.add ih.1, by rw [integral_add h1.1 ih.1, h1.2, ih.2, add_zero]⟩
  have hfa : ∀ x ∈ goodPart X π D, f Finset.univ x = a x := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · have := ρ.sum_eq_one hxK
      rw [finsum_eq_sum_of_fintype] at this
      simp only [hf, ← Finset.sum_mul, this]
      ring
    · simp [hf, hab x hx hxK]
  have hae : (fun y ↦ liftDensity X π (f Finset.univ) y - liftDensity X π b y) =ᵐ[lam]
      fun y ↦ liftDensity X π a y - liftDensity X π b y := by
    filter_upwards [hl.ae_mem_goodPart] with y hy
    rw [hX.liftDensity_congr hy (Eventually.of_forall hfa)]
  have h1 := key Finset.univ
  exact ⟨h1.1.congr hae, by rw [← integral_congr_ae hae, h1.2]⟩

/-! ### The comparison functions -/

/-- The part of `ℂᵐ` where `D ∘ π` does not vanish is open. -/
private theorem isOpen_ne_zero (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ) :
    IsOpen {y | polyEval D (π y) ≠ 0} :=
  isOpen_ne_fun ((continuous_polyEval D).comp π.continuous) continuous_const

/-- The image of the lift under `π` is `d` times Lebesgue measure. -/
private theorem IsLift.map_eq_smul {lam : Measure (Cn m)} (hl : IsLift X π D d lam)
    (hX : IsCover X π D d) : lam.map π = (d : ℝ≥0∞) • volume := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf π.continuous.measurable, hl.lintegral_comp_proj hX hf,
    lintegral_smul_measure, smul_eq_mul]

/-- The mass of a function of `π y` is `d` times its mass in `ℂⁿ`. -/
private theorem IsLift.integral_liftDensity_comp_proj {lam : Measure (Cn m)}
    (hl : IsLift X π D d lam) (hX : IsCover X π D d) {φ : Cn n → ℝ}
    (hφ : Integrable (maDensity φ)) :
    Integrable (liftDensity X π fun y ↦ φ (π y)) lam ∧
      ∫ y, liftDensity X π (fun y ↦ φ (π y)) y ∂lam = d * ∫ w, maDensity φ w := by
  have hπ := π.continuous.measurable
  have hae : (liftDensity X π fun y ↦ φ (π y)) =ᵐ[lam] fun y ↦ maDensity φ (π y) := by
    filter_upwards [hl.ae_mem_goodPart] with y hy
    obtain ⟨r, σ, i, h, h0, hi⟩ := hX.exists_sheet hy
    conv_lhs => rw [← hi]
    rw [h.liftDensity_eq _ i h0]
    refine maDensity_congr ?_
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    rw [h.proj i w hw]
  have hm : Integrable (maDensity φ) (lam.map π) := by
    rw [hl.map_eq_smul hX]
    exact hφ.smul_measure (ENNReal.natCast_ne_top d)
  refine ⟨(hm.comp_measurable hπ).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, ← integral_map hπ.aemeasurable hm.1, hl.map_eq_smul hX,
    integral_smul_measure]
  simp

/-- The function `u + η log |D ∘ π|² + T` is smooth plurisubharmonic where `D ∘ π ≠ 0`. -/
private theorem isSmoothPshOn_add_log (π : Cn m →L[ℂ] Cn n) (D : MvPolynomial (Fin n) ℂ)
    {u : Cn m → ℝ} (hu : IsSmoothPsh u) (η T : ℝ) :
    IsSmoothPshOn (fun y ↦ u y + η * Real.log (‖polyEval D (π y)‖ ^ 2) + T)
      {y | polyEval D (π y) ≠ 0} := by
  have hg (y : Cn m) : AnalyticAt ℂ (fun y ↦ polyEval D (π y)) y :=
    (analyticAt_polyEval D (π y)).comp (π.analyticAt y)
  have hl (y : Cn m) (hy : polyEval D (π y) ≠ 0) :
      ContDiffAt ℝ ∞ (fun y ↦ Real.log (‖polyEval D (π y)‖ ^ 2)) y :=
    (((hg y).contDiffAt.restrict_scalars ℝ).norm_sq ℂ).log (by positivity)
  refine ⟨fun y hy ↦ (((hu.contDiff.contDiffAt.add (contDiffAt_const.mul (hl y hy))).add
    contDiffAt_const).contDiffWithinAt), fun y hy ↦ ?_⟩
  rw [complexHessian_add_const fun y ↦ u y + η * Real.log (‖polyEval D (π y)‖ ^ 2),
    complexHessian_add (hu.contDiff.contDiffAt.of_le (by norm_cast))
      ((contDiffAt_const.mul (hl y hy)).of_le (by norm_cast)), complexHessian_const_mul,
    complexHessian_log_sq_norm (hg y) hy, smul_zero, add_zero]
  exact hu.posSemidef y

/-- A function plurisubharmonic on `ℂⁿ`, composed with `π`, is plurisubharmonic. -/
private theorem isSmoothPsh_comp_proj (π : Cn m →L[ℂ] Cn n) {φ : Cn n → ℝ} (hφ : IsSmoothPsh φ) :
    IsSmoothPsh fun y ↦ φ (π y) := by
  have h := (hφ.isSmoothPshOn univ).comp isOpen_univ isOpen_univ
    π.differentiable.differentiableOn (mapsTo_univ π univ)
  exact ⟨contDiffOn_univ.1 h.contDiffOn, fun z ↦ h.posSemidef z (mem_univ z)⟩

/-- Adding `η log |D ∘ π|² + T` does not change the density on the good part. -/
private theorem IsCover.liftDensity_add_log (hX : IsCover X π D d) {u : Cn m → ℝ}
    (hu : IsSmoothPsh u) (η T : ℝ) {y : Cn m} (hy : y ∈ goodPart X π D) :
    liftDensity X π (fun y ↦ u y + η * Real.log (‖polyEval D (π y)‖ ^ 2) + T) y =
      liftDensity X π u y := by
  obtain ⟨r, σ, i, h, h0, hi⟩ := hX.exists_sheet hy
  have hus : ContDiffAt ℝ 2 (fun w ↦ u (σ i w)) (π y) :=
    ((h.contDiffOn_comp i hu.contDiff.contDiffOn).contDiffAt (isOpen_ball.mem_nhds h0)).of_le
      (by norm_cast)
  have hlog : ContDiffAt ℝ 2 (fun w ↦ η * Real.log (‖polyEval D w‖ ^ 2)) (π y) :=
    contDiffAt_const.mul ((((analyticAt_polyEval D (π y)).contDiffAt.restrict_scalars
      ℝ).norm_sq ℂ).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hy.2)))
  rw [← hi, h.liftDensity_eq _ i h0, h.liftDensity_eq _ i h0]
  have e : (fun w ↦ u (σ i w) + η * Real.log (‖polyEval D (π (σ i w))‖ ^ 2) + T) =ᶠ[𝓝 (π y)]
      fun w ↦ u (σ i w) + η * Real.log (‖polyEval D w‖ ^ 2) + T := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    rw [h.proj i w hw]
  rw [maDensity_congr e, maDensity, maDensity,
    complexHessian_add_const fun w ↦ u (σ i w) + η * Real.log (‖polyEval D w‖ ^ 2),
    complexHessian_add hus hlog, complexHessian_const_mul,
    complexHessian_log_sq_norm (analyticAt_polyEval D (π y)) hy.2, smul_zero, add_zero]

/-- On `X` the weight is controlled by that of the projection. -/
private theorem IsCover.exists_logWeight_le (hX : IsCover X π D d) :
    ∃ C, ∀ y ∈ X, logWeight y ≤ logWeight (π y) + C := by
  obtain ⟨C, hC⟩ := hX.exists_norm_le
  refine ⟨Real.log (1 + 2 * C ^ 2), fun y hy ↦ ?_⟩
  have h1 : (0 : ℝ) < 1 + ‖π y‖ ^ 2 := by positivity
  rw [logWeight, logWeight, ← Real.log_mul h1.ne' (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have h2 : ‖y‖ ^ 2 ≤ (C * (1 + ‖π y‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) (hC y hy) 2
  nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (1 - ‖π y‖)), sq_nonneg (‖π y‖)]

/-! ### Gluing -/

/-- **Gluing.** Let `v` be smooth plurisubharmonic, and `w` the function `u + η log |D ∘ π|² + T`.
If `w + 1 < v` on the good part outside a compact subset, then the mass of `u` on the part where
`v + 1 < w` is at most the mass of `v`. -/
private theorem IsCover.setIntegral_liftDensity_le (hX : IsCover X π D d) {lam : Measure (Cn m)}
    (hl : IsLift X π D d lam) {u v : Cn m → ℝ} (hu : IsSmoothPsh u) (hv : IsSmoothPsh v)
    (hvi : Integrable (liftDensity X π v) lam) {η T : ℝ} {K Q : Set (Cn m)} (hK : IsCompact K)
    (hKg : K ⊆ goodPart X π D) (hQ : MeasurableSet Q) (hQg : Q ⊆ goodPart X π D)
    (h1 : ∀ y ∈ goodPart X π D, y ∉ K →
      u y + η * Real.log (‖polyEval D (π y)‖ ^ 2) + T + 1 ≤ v y)
    (h2 : ∀ y ∈ Q, v y + 1 < u y + η * Real.log (‖polyEval D (π y)‖ ^ 2) + T) :
    IntegrableOn (liftDensity X π u) Q lam ∧
      ∫ y in Q, liftDensity X π u y ∂lam ≤ ∫ y, liftDensity X π v y ∂lam := by
  obtain ⟨θ, hθ, h0, h1', h2', hθl, hθr, -⟩ := exists_smooth_convex_pos_part
  have hO := isOpen_ne_zero π D
  have hw := isSmoothPshOn_add_log π D hu η T
  set w : Cn m → ℝ := fun y ↦ u y + η * Real.log (‖polyEval D (π y)‖ ^ 2) + T
  set g : Cn m → ℝ := fun y ↦ v y + θ (w y - v y) with hgd
  have hgs : ContDiffOn ℝ ∞ g {y | polyEval D (π y) ≠ 0} :=
    hv.contDiff.contDiffOn.add
      (hθ.comp_contDiffOn (hw.contDiffOn.sub hv.contDiff.contDiffOn))
  -- integration by parts
  obtain ⟨hi, h3⟩ := hX.integral_liftDensity_sub_eq_zero hl hK hKg hgs hv.contDiff.contDiffOn
    fun y hy hyK ↦ by
      simp only [hgd, hθl (w y - v y) (by linarith [h1 y hy hyK]), add_zero]
  have hgi : Integrable (liftDensity X π g) lam :=
    (hi.add hvi).congr (Eventually.of_forall fun y ↦ sub_add_cancel _ _)
  rw [integral_sub hgi hvi, sub_eq_zero] at h3
  -- the glued function is plurisubharmonic
  have hpos : ∀ y ∈ goodPart X π D, 0 ≤ liftDensity X π g y := fun y hy ↦ by
    obtain ⟨r, hr, hrO⟩ := isOpen_iff.1 hO y hy.2
    obtain ⟨w', hw', he⟩ := IsSmoothPshOn.exists_isSmoothPsh_eqOn (half_lt_self hr)
      (⟨hw.contDiffOn.mono hrO, fun x hx ↦ hw.posSemidef x (hrO hx)⟩ : IsSmoothPshOn w (ball y r))
    have hc : liftDensity X π g y = liftDensity X π (fun x ↦ v x + θ (w' x - v x)) y := by
      refine hX.liftDensity_congr hy ?_
      filter_upwards [ball_mem_nhds y (half_pos hr)] with x hx _
      simp only [hgd, he hx]
    rw [hc]
    exact hX.liftDensity_nonneg (hv.regularizedMax hw' hθ h0 h1' h2') hy
  -- on `Q` the glued function is `w`
  have heq : EqOn (liftDensity X π g) (liftDensity X π u) Q := fun y hy ↦ by
    have hyg := hQg hy
    rw [← hX.liftDensity_add_log hu η T hyg]
    refine hX.liftDensity_congr hyg ?_
    have hc : ContinuousAt (fun y ↦ w y - v y) y :=
      (hw.contDiffOn.continuousOn.continuousAt (hO.mem_nhds hyg.2)).sub
        hv.contDiff.continuous.continuousAt
    filter_upwards [hc.eventually_const_lt (show 1 < w y - v y by linarith [h2 y hy])] with x hx _
    simp only [hgd, hθr _ hx.le, add_sub_cancel]
    rfl
  refine ⟨hgi.integrableOn.congr_fun heq hQ, ?_⟩
  rw [← setIntegral_congr_fun hQ heq, ← h3]
  refine setIntegral_le_integral hgi ?_
  filter_upwards [hl.ae_mem_goodPart] with y hy using hpos y hy

/-- The mass on a compact part of the exhaustion, by comparison with a multiple, a little larger
than `L`, of the logarithmic weight of `π y`. -/
private theorem IsCover.setIntegral_liftDensity_le_pow (hX : IsCover X π D d)
    {lam : Measure (Cn m)} (hl : IsLift X π D d lam) {u : Cn m → ℝ} (hu : IsSmoothPsh u) {L : ℝ}
    (hL : 0 ≤ L) (hg : HasLogGrowth L u) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    IntegrableOn (liftDensity X π u) {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A} lam ∧
      ∫ y in {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A}, liftDensity X π u y ∂lam ≤
        d * (L + η * (D.totalDegree + 1)) ^ n := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨C₁, hC₁⟩ := hX.exists_logWeight_le
  set a : ℝ := L + η * (D.totalDegree + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  have hφ : IsSmoothPsh fun z : Cn n ↦ a * logWeight z + 0 :=
    isSmoothPsh_const_mul_logWeight_add ha0 0
  have hφd : maDensity (fun z : Cn n ↦ a * logWeight z + 0) =
      fun z ↦ a ^ n * maDensity logWeight z :=
    funext fun z ↦ maDensity_const_mul_logWeight_add a 0 z
  obtain ⟨hvi, hvm⟩ := hl.integral_liftDensity_comp_proj hX
    (hφd ▸ integrable_maDensity_logWeight.const_mul (a ^ n) :
      Integrable (maDensity fun z : Cn n ↦ a * logWeight z + 0))
  rw [hφd, integral_const_mul, integral_maDensity_logWeight, mul_one] at hvm
  have hv := isSmoothPsh_comp_proj π hφ
  set v : Cn m → ℝ := fun y ↦ a * logWeight (π y) + 0 with hvd
  have hQ := hX.isCompact_exhaustion_le A
  -- the constant `T`
  have hQs : {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ A} ⊆ {y | polyEval D (π y) ≠ 0} :=
    fun y hy ↦ hy.1.2
  obtain ⟨M, hM⟩ := hQ.bddBelow_image
    (((isSmoothPshOn_add_log π D hu η 0).contDiffOn.continuousOn.mono hQs).sub
      hv.contDiff.continuous.continuousOn)
  -- the growth
  have hup : ∀ y ∈ goodPart X π D, u y + η * Real.log (‖polyEval D (π y)‖ ^ 2) - v y ≤
      a * C₁ + C - η * exhaustion π D y := fun y hy ↦ by
    have := mul_le_mul_of_nonneg_left (hC₁ y hy.1) ha0
    have := hC y
    simp only [hvd, exhaustion, ha] at *
    linarith
  rw [← hvm]
  refine hX.setIntegral_liftDensity_le hl hu hv hvi (η := η) (T := 2 - M)
    (hX.isCompact_exhaustion_le ((a * C₁ + C + (2 - M) + 1) / η)) (fun y hy ↦ hy.1)
    hQ.isClosed.measurableSet (fun y hy ↦ hy.1) (fun y hy hyK ↦ ?_) fun y hy ↦ ?_
  · have h1 : (a * C₁ + C + (2 - M) + 1) / η < exhaustion π D y :=
      not_le.1 fun h ↦ hyK ⟨hy, h⟩
    rw [div_lt_iff₀' hη] at h1
    linarith [hup y hy]
  · have := hM (mem_image_of_mem _ hy)
    simp only [Pi.sub_apply] at this
    linarith

/-- **Total mass.** -/
theorem IsCover.integral_liftDensity_le (hX : IsCover X π D d) {lam : Measure (Cn m)}
    (hl : IsLift X π D d lam) {u : Cn m → ℝ} (hu : IsSmoothPsh u) {L : ℝ} (hL : 0 ≤ L)
    (hg : HasLogGrowth L u) :
    Integrable (liftDensity X π u) lam ∧ ∫ y, liftDensity X π u y ∂lam ≤ d * L ^ n := by
  set Q : ℕ → Set (Cn m) := fun k ↦ {y | y ∈ goodPart X π D ∧ exhaustion π D y ≤ k}
  have hb (k : ℕ) : ∫ y in Q k, liftDensity X π u y ∂lam ≤ d * L ^ n := by
    have hc : Tendsto (fun η : ℝ ↦ d * (L + η * (D.totalDegree + 1)) ^ n) (𝓝[>] 0)
        (𝓝 (d * L ^ n)) := by
      have : Continuous fun η : ℝ ↦ d * (L + η * (D.totalDegree + 1)) ^ n := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun η hη ↦
      (hX.setIntegral_liftDensity_le_pow hl hu hL hg k hη).2)
  have hcov : AECover lam atTop Q := by
    refine ⟨?_, fun k ↦ (hX.isCompact_exhaustion_le k).isClosed.measurableSet⟩
    filter_upwards [hl.ae_mem_goodPart] with y hy
    filter_upwards [eventually_ge_atTop ⌈exhaustion π D y⌉₊] with k hk
    exact ⟨hy, (Nat.le_ceil _).trans (by exact_mod_cast hk)⟩
  have hi : Integrable (liftDensity X π u) lam :=
    hcov.integrable_of_integral_bounded_of_nonneg_ae (d * L ^ n)
      (fun k ↦ (hX.setIntegral_liftDensity_le_pow hl hu hL hg k one_pos).1)
      (hl.ae_mem_goodPart.mono fun y hy ↦ hX.liftDensity_nonneg hu hy) (Eventually.of_forall hb)
  exact ⟨hi, le_of_tendsto' (hcov.integral_tendsto_of_countably_generated hi) hb⟩

/-- The product of a function that is bounded on the good part with the density of the
Monge–Ampère measure of a function of logarithmic growth is integrable. -/
theorem IsCover.integrable_mul_liftDensity (hX : IsCover X π D d) {lam : Measure (Cn m)}
    (hl : IsLift X π D d lam) {u : Cn m → ℝ} (hu : IsSmoothPsh u) {L : ℝ} (hg : HasLogGrowth L u)
    {f : Cn m → ℝ} (hm : AEStronglyMeasurable f lam) {B : ℝ}
    (hB : ∀ y ∈ goodPart X π D, |f y| ≤ B) :
    Integrable (fun y ↦ f y * liftDensity X π u y) lam := by
  have h := (hX.integral_liftDensity_le hl hu (le_max_right L 0) (hg.mono (le_max_left L 0))).1
  have hae : ∀ᵐ y ∂lam, y ∈ goodPart X π D := mem_ae_iff.2 hl.compl_eq_zero
  exact h.bdd_mul hm (hae.mono hB)

end Pluripotential
